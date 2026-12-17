"""P30 trainer and held-out evaluation. Kaggle scripts inline the local imports."""
from collections import Counter, defaultdict
from contextlib import contextmanager
import gzip
import json
import os
from pathlib import Path
import random
import re
import signal
import time

import numpy as np
import torch
from torch.nn import functional as F


SEED = 0
BATCH = 8
HOURS = 3
EPOCHS = 3
LR = 2e-6
EVAL_EVERY = 50
TOLERANCE = .05


class OutOfTime(Exception):
    pass


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise OutOfTime


def gate(name, passed, detail):
    status = "SKIP" if passed is None else ("PASS" if passed else "FAIL")
    log(f"GATE {name} {status} ({detail})")


def write_json(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
    temporary.replace(path)


def read_input(name):
    root = Path(os.environ.get("P30_INPUT", "/kaggle/input"))
    files = sorted(root.rglob(name + ".json*"))
    if len(files) != 1:
        raise ValueError(f"Expected one {name}.json or .json.gz under {root}")
    opener = gzip.open if files[0].suffix == ".gz" else open
    with opener(files[0], "rt", encoding="utf-8") as source:
        return json.load(source)


def query_text(row):
    return f"Instruct: {INSTRUCTION}\nQuery: {row['text']}"


class Encoder:
    def __init__(self, model, tokenizer, device):
        if tokenizer.padding_side != "left":
            raise ValueError("Last-token pooling requires left padding")
        self.model = model
        self.tokenizer = tokenizer
        self.device = torch.device(device)

    def __call__(self, texts):
        tokens = self.tokenizer(texts, padding=True, truncation=True,
                                max_length=MAX_LENGTH, return_tensors="pt").to(self.device)
        amp = self.device.type == "cuda" and self.model.training
        with torch.autocast(self.device.type, dtype=torch.float16, enabled=amp):
            hidden = self.model(**tokens, use_cache=False).last_hidden_state[:, -1]
        return F.normalize(hidden.float(), dim=-1)

    @contextmanager
    def inference_precision(self):
        # Match P43's native FP16 parameters without rounding the master
        # weights or changing the FP32 rotary frequency buffers.
        original = []
        try:
            for parameter in self.model.parameters() if self.device.type == "cuda" else ():
                original.append((parameter, parameter.data))
                parameter.data = parameter.data.half()
            yield
        finally:
            for parameter, value in original:
                parameter.data = value

    @torch.inference_mode()
    def encode(self, texts, label, deadline):
        self.model.eval()
        vectors = np.empty((len(texts), self.model.config.hidden_size), dtype=np.float32)
        order = sorted(range(len(texts)), key=lambda i: len(texts[i]))
        with self.inference_precision():
            for start in range(0, len(order), 64):
                check_time(deadline)
                ids = order[start:start + 64]
                batch = self([texts[i] for i in ids]).cpu().numpy()
                if not np.isfinite(batch).all():
                    raise FloatingPointError(f"Non-finite embeddings in {label}")
                vectors[ids] = batch
                if start % 2048 == 0 or start + len(ids) == len(order):
                    log(f"embedded {label} {start + len(ids)}/{len(order)}")
        return vectors


def load_encoder(revision):
    from transformers import AutoModel, AutoTokenizer

    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Invalid P43 revision")
    if not torch.cuda.is_available():
        raise RuntimeError("Select one Kaggle T4")
    snapshot = os.environ.get("P30_MODEL") or None
    if snapshot is None:
        root = Path(os.environ.get("P30_INPUT", "/kaggle/input"))
        folders = {f.parent for f in root.rglob(f"{revision}/config.json")}
        folders.update(f.parent for f in root.rglob("p30-model-revision.txt") if f.read_text().strip() == revision)
        if len(folders) > 1:
            raise ValueError("Multiple offline snapshots found. Set P30_MODEL to the desired directory.")
        snapshot = str(next(iter(folders))) if folders else MODEL
    path = Path(snapshot)
    if snapshot != MODEL and not path.is_dir():
        raise ValueError(f"P30_MODEL must be a local snapshot directory: {path}")
    if path.is_dir() and revision not in (path.name, path.resolve().name):
        marker = path / "p30-model-revision.txt"
        if not marker.is_file() or marker.read_text().strip() != revision:
            raise ValueError(f"Expected an offline snapshot pinned to {revision}")
    options = dict(revision=revision, local_files_only=path.is_dir(), token=False)
    tokenizer = AutoTokenizer.from_pretrained(snapshot, padding_side="left", **options)
    model = AutoModel.from_pretrained(snapshot, torch_dtype=torch.float32, **options).to("cuda")
    if os.environ.get("P30_CHECKPOINTING", "1") == "1":
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    log(f"{MODEL}@{revision} from {snapshot}, torch {torch.__version__}, {torch.cuda.get_device_name(0)}")
    return Encoder(model, tokenizer, "cuda")


def mine(queries, rankings, common=None):
    rows, counts = [], Counts()
    for query, ranking in zip(queries, rankings, strict=True):
        gold = set(query["gold"]["all"])
        negatives = [n for n in ranking if n not in gold]
        positives = query["gold"]["physical"] if common is None else sorted(gold - common)
        if positives and negatives:
            rows.append((query_text(query), positives, negatives, gold))
            counts["accepted"] += 1
        else:
            counts["no_eligible_positive" if not positives else "no_hard_negative"] += 1
    return rows, counts.result()


def infonce(encoder, batch, documents, rng):
    queries, eligible_positives, hards, golds = zip(*batch)
    positives = [rng.choice(gold) for gold in eligible_positives]
    batch_gold = set().union(*golds)
    eligible = [[n for n in hard if n not in batch_gold][:8] for hard in hards]
    negatives = [rng.choice(hard) for hard in eligible if hard]
    names = list(dict.fromkeys(positives + negatives))
    ids = {n: i for i, n in enumerate(names)}
    targets = torch.tensor([ids[n] for n in positives], device=encoder.device)
    # A document relevant to any query in the batch is never used as a negative.
    ignored = torch.tensor([n in batch_gold for n in names], device=encoder.device).expand(len(batch), -1).clone()
    ignored.scatter_(1, targets[:, None], False)
    logits = encoder(list(queries)) @ encoder([documents[n] for n in names]).T / .05
    return F.cross_entropy(logits.masked_fill(ignored, -torch.inf), targets)


def train_epoch(encoder, rows, docs, opt, scaler, rng, deadline, label, on_step):
    encoder.model.train()
    order = rng.sample(rows, len(rows))
    loss_sum = steps = consecutive_skips = 0
    for start in range(0, len(order), BATCH):
        if time.monotonic() >= deadline:
            break
        opt.zero_grad(set_to_none=True)
        loss = infonce(encoder, order[start:start + BATCH], docs, rng)
        value = loss.item()
        if not np.isfinite(value):
            raise FloatingPointError("Non-finite InfoNCE loss")
        scaler.scale(loss).backward()
        scaler.unscale_(opt)
        torch.nn.utils.clip_grad_norm_(encoder.model.parameters(), 1., error_if_nonfinite=not scaler.is_enabled())
        scale = scaler.get_scale()
        scaler.step(opt)
        scaler.update()
        skipped = scaler.get_scale() < scale
        if skipped:
            log(f"{label}: GradScaler skipped a step, scale {scale:g} -> {scaler.get_scale():g}")
        consecutive_skips = consecutive_skips + 1 if skipped else 0
        if consecutive_skips >= 8:
            raise FloatingPointError("Eight consecutive FP16 gradient overflows")
        loss_sum += value
        steps += 1
        if steps == 1 or steps % 50 == 0:
            log(f"{label} step {steps}/{(len(order) + BATCH - 1) // BATCH}, loss {loss_sum / steps:.5f}")
        if not on_step(steps, loss_sum / steps, start + BATCH >= len(rows)):
            break
        if not encoder.model.training:
            encoder.model.train()
    opt.zero_grad(set_to_none=True)
    return dict(steps=steps, loss=loss_sum / steps if steps else None, complete=steps * BATCH >= len(rows))


def observations(queries, rankings, edges):
    """Per-query recall and all-found vectors, using P43's one-hop closure."""
    result = {"all": [], "physical": []}
    for query, ranking in zip(queries, rankings, strict=True):
        graph_sets = [closure(query, ranking, edges, k)[2] for k in CUTS]
        for target, rows in result.items():
            gold = set(query["gold"][target])
            if not gold:
                continue
            raw = [len(gold.intersection(ranking[:k])) for k in CUTS]
            graph = [len(gold & s) for s in graph_sets]
            hits = np.array([raw, graph])
            rows.append((query["module"], np.concatenate((hits / len(gold), hits == len(gold)), axis=1)))
    return result


def bands(rows):
    groups = defaultdict(list)
    for module, row in rows:
        groups[module].append(row)
    totals = np.array([np.sum(groups[m], axis=0) for m in sorted(groups)])
    sizes = np.array([len(groups[m]) for m in sorted(groups)])
    rng = np.random.default_rng(SEED)
    sample = rng.integers(len(sizes), size=(2000, len(sizes)))
    boot = totals[sample].sum(axis=1) / sizes[sample].sum(axis=1)[:, None, None]
    lo, hi = np.percentile(boot, [2.5, 97.5], axis=0)
    point = totals.sum(axis=0) / sizes.sum()
    labels = [f"{m}@{k}" for m in ("recall", "all") for k in CUTS]
    return {name: dict(zip(labels, np.stack((point[i], lo[i], hi[i]), axis=1).tolist()))
            for i, name in enumerate(("raw", "graph"))}


def evaluate(queries, rankings, edges, discarded):
    details = observations(queries, rankings, edges)
    summary = {}
    for target, rows in details.items():
        raw = metrics(((q["module"], set(q["gold"][target]), r) for q, r in zip(queries, rankings, strict=True)),
                      Counts(discarded))
        if rows:
            raw["graph"] = bands(rows)["graph"]
        summary[target] = raw
    return summary, details


def delta(current, baseline):
    return {target: bands([(module, x - y) for (module, x), (_, y) in zip(rows, baseline[target], strict=True)])
            for target, rows in current.items() if rows}


def rank_queries(encoder, queries, docs, doc_vectors, limit, deadline):
    vectors = encoder.encode([query_text(q) for q in queries], "queries", deadline)
    check_time(deadline)
    return rank(doc_vectors, vectors, docs, queries, limit)


def validation(encoder, queries, docs, edges, discarded, deadline, doc_vectors=None):
    if doc_vectors is None:
        doc_vectors = encoder.encode(["\n".join(d) for d in docs], "validation index", deadline)
    rankings = rank_queries(encoder, queries, docs, doc_vectors, CUTS[-1], deadline)
    return evaluate(queries, rankings, edges, discarded)[0], rankings


def recall20(summary):
    return summary["physical"]["graph"]["recall@20"][0]


def check_baseline(summary, reference, out):
    score = recall20(summary)
    if reference is None:
        reason = "probe uses a different index and validation sample"
        write_json(out / "baseline-full.json", dict(score=score, metrics=summary, p43="SKIP", reason=reason))
        gate("P43-baseline", None, reason)
        return
    gap = abs(score - reference["recall@20"])
    write_json(out / "baseline-full.json", dict(reference=reference, score=score, gap=gap, metrics=summary))
    log(f"full validation base {score:.5f}, reference {reference['recall@20']:.5f}, gap {gap:.5f}")
    passed = np.isfinite(gap) and gap <= TOLERANCE + 1e-12
    gate("P43-baseline", passed, f"gap={gap:.5f}, limit={TOLERANCE}")
    if not passed:
        raise RuntimeError(f"Validation baseline differs from reference by {gap:.5f} (> {TOLERANCE})")


def monitor_subset(queries, docs, base_ranks, edges):
    rng = random.Random(SEED)
    ids = sorted(rng.sample(range(len(queries)), min(64, len(queries))))
    names = {name for i in ids for name in base_ranks[i][:40]}
    names.update(d[0] for d in rng.sample(docs, min(1024, len(docs))))
    return [queries[i] for i in ids], [d for d in docs if d[0] in names], edges, {}


def fit_arm(encoder, name, rows, docs, measure, base, out, deadline, epochs, reserve):
    torch.manual_seed(SEED)
    rng = random.Random(SEED)
    opt = torch.optim.AdamW(encoder.model.parameters(), lr=LR, foreach=False)
    scaler = torch.cuda.amp.GradScaler(init_scale=4096, enabled=encoder.device.type == "cuda")
    history, best, total = [], None, 0
    reason = "epochs"
    for epoch in range(1, epochs + 1):
        if time.monotonic() >= deadline - reserve:
            reason = "time"
            break

        def on_step(steps, loss, epoch_end):
            nonlocal best, reason, reserve
            step = total + steps
            time_to_evaluate = time.monotonic() >= deadline - reserve
            if step % EVAL_EVERY and not epoch_end and not time_to_evaluate:
                return True
            opt.zero_grad(set_to_none=True)
            started = time.monotonic()
            summary, _ = measure(deadline)
            score = recall20(summary)
            best_score = best["score"] if best is not None else base
            save = score > best_score
            if save:
                temporary = out / f"{name}.tmp"
                torch.save(encoder.model.state_dict(), temporary)
                temporary.replace(out / f"{name}.pt")
                best = dict(epoch=epoch, step=step, score=score)
            gate(f"{name}/checkpoint@{step}", save, f"validation={score:.5f}, required > {best_score:.5f}")
            history.append(dict(epoch=epoch, step=step, loss=loss, score=score, validation=summary))
            write_json(out / f"{name}-history.json", history)
            log(f"{name} step {step}, validation graph recall@20 {score:.5f}, base {base:.5f}")
            reserve = max(reserve, (time.monotonic() - started) * 1.3)
            stable = base - score < TOLERANCE - 1e-12
            gate(f"{name}/regression@{step}", stable, f"drop={base - score:.5f}, limit={TOLERANCE}")
            if not stable:
                reason = "below_baseline"
            elif time_to_evaluate:
                reason = "time"
            return reason == "epochs"

        try:
            stats = train_epoch(encoder, rows, docs, opt, scaler, rng, deadline, f"{name} epoch {epoch}", on_step)
        except (OutOfTime, FloatingPointError) as error:
            reason = "time" if isinstance(error, OutOfTime) else f"numerical_error: {error}"
        else:
            total += stats["steps"]
            if not stats["complete"] and reason == "epochs":
                reason = "time"
        if reason != "epochs":
            break
    opt.zero_grad(set_to_none=True)
    gate(f"{name}/training", not reason.startswith("numerical_error") and bool(history), reason)
    log(f"{name}: stop={reason}, best={best}")
    return dict(best=best, stop=reason)


def load_weights(encoder, path):
    encoder.model.load_state_dict(torch.load(path, map_location="cpu", weights_only=True))


def test_models(data, encoder, out, test, initial, base_vectors, selection, deadline, diagnostic=False):
    docs = data["documents"]
    queries = test["queries"]
    candidate = ({k: v.detach().to(device="cpu", copy=True) for k, v in encoder.model.state_dict().items()}
                 if diagnostic else None)
    encoder.model.load_state_dict(initial)
    rankings = rank_queries(encoder, queries, docs, base_vectors, CUTS[-1], deadline)
    synthetic = test.get("synthetic", False)
    result = dict(revision=data["revision"], corpus=data["corpus"], synthetic_test=synthetic, **selection, methods={})

    def score(rankings):
        return evaluate(queries, rankings, data["edges"], test["counts"]["discarded"])

    result["methods"]["base"], baseline = score(rankings)
    methods = [name for name, arm in selection["arms"].items() if arm["best"] is not None]
    if candidate is not None:
        methods.append("probe_unsaved")
    for name in methods:
        if name == "probe_unsaved":
            encoder.model.load_state_dict(candidate)
        else:
            load_weights(encoder, out / f"{name}.pt")
        vectors = encoder.encode(["\n".join(d) for d in docs], f"{name} test index", deadline)
        rankings = rank_queries(encoder, queries, docs, vectors, CUTS[-1], deadline)
        summary, details = score(rankings)
        result["methods"][name] = dict(metrics=summary, gain=delta(details, baseline))
    primary = result["methods"][selection["winner"] or "probe_unsaved"]["gain"]["physical"]["graph"]["recall@20"]
    result["success"] = None if synthetic else primary[1] > 0
    write_json(out / "results.json", result)
    gate("test-gain", primary[1] > 0, f"paired gain and 95% CI {primary}")


def run(data, encoder, out, probe, deadline):
    out.mkdir(parents=True, exist_ok=True)
    if (out / "test.started").exists():
        raise RuntimeError("Test already started in this output directory")
    if any((out / name).exists() for name in ("selection.json", "physics.pt", "physics_mathlib.pt")):
        raise RuntimeError("Use a fresh output directory for a new run")
    queries, edges = data["validation"], data["edges"]
    reference = data["validation_reference"]
    if reference is None and not probe:
        gate("P43-baseline", False, "reference missing from full input")
        raise ValueError("Full run requires a P43 validation reference")
    if not queries or (reference is not None and len(queries) != reference["queries"]):
        gate("P43-baseline", False, "invalid validation query count")
        raise ValueError("Invalid validation query count")
    docs = data["documents"]
    doc_texts = ["\n".join(d) for d in docs]
    initial = {k: v.detach().to(device="cpu", copy=True) for k, v in encoder.model.state_dict().items()}
    started = time.monotonic()
    base_vectors = encoder.encode(doc_texts, "base index", deadline)
    index_seconds = time.monotonic() - started
    discarded = data["counts"]["validation"]["discarded"]
    summary, base_ranks = validation(encoder, queries, docs, edges, discarded, deadline, base_vectors)
    check_baseline(summary, reference, out)

    subset = monitor_subset(queries, docs, base_ranks, edges)

    def measure(stop_at):
        return validation(encoder, *subset, stop_at)

    started = time.monotonic()
    base_metrics, _ = measure(deadline)
    reserve = max(5, (time.monotonic() - started) * 1.3)
    base = recall20(base_metrics)
    write_json(out / "baseline-monitor.json", dict(score=base, metrics=base_metrics,
                                                    queries=[q["name"] for q in subset[0]],
                                                    documents=[d[0] for d in subset[1]]))
    log(f"monitor base {base:.5f}, {len(subset[0])} queries, {len(subset[1])} documents")
    mining_counts = {}
    sets = []
    for source, common in (("train", None), ("mathlib", set(data["common_dependencies"]))):
        rows = data[source]
        ranks = rank_queries(encoder, rows, docs, base_vectors, 50, deadline)
        mined, mining_counts[source] = mine(rows, ranks, common)
        if not mined:
            raise ValueError(f"No mined training examples for {source}")
        sets.append(mined)
    write_json(out / "counts.json", dict(input=data["counts"], mining=mining_counts))
    log(json.dumps(dict(input=data["counts"], mining=mining_counts), ensure_ascii=False))

    final_reserve = max(120 if probe else 300, index_seconds * 2.6)
    arms = {}
    doc_map = dict(zip((d[0] for d in docs), doc_texts, strict=True))
    for name, rows, arms_left in (("physics", sets[0], 2), ("physics_mathlib", sets[0] + sets[1], 1)):
        encoder.model.load_state_dict(initial)
        now = time.monotonic()
        arm_deadline = now + (deadline - final_reserve - now) / arms_left
        arms[name] = fit_arm(encoder, name, rows, doc_map, measure, base, out, arm_deadline,
                             1 if probe else EPOCHS, reserve)
    eligible = {name: arm["best"]["score"] for name, arm in arms.items() if arm["best"] is not None}
    winner = max(eligible, key=eligible.get) if eligible else None
    selection = dict(winner=winner, arms=arms, baseline=base)
    write_json(out / "selection.json", selection)
    gate("test-eligibility", winner is not None, winner or "no checkpoint above the validation baseline")
    if winner is None and not probe:
        return

    check_time(deadline)
    (out / "test.started").touch(exist_ok=False)
    if not probe:
        test_models(data, encoder, out, read_input("p30-test"), initial, base_vectors, selection, deadline)
        return
    try:
        test = gpu_probe_test(docs)
        test_models(data, encoder, out, test, initial, base_vectors, selection, deadline, diagnostic=winner is None)
    except Exception as error:
        gate("stub-test", False, str(error))
        raise
    gate("stub-test", True, "evaluation completed")


def gpu_probe_subset(data):
    rng = random.Random(SEED)
    common = set(data["common_dependencies"])
    cohorts = dict(train=[q for q in data["train"] if q["gold"]["physical"]],
                   mathlib=[q for q in data["mathlib"] if not common.issuperset(q["gold"]["all"])],
                   validation=data["validation"])
    docs = data["documents"]
    names = {d[0] for d in rng.sample(docs, min(768, len(docs)))}
    counts = {}
    # 264 rows in each training cohort give 33 + 66 steps at batch size 8.
    for split, size in (("train", 264), ("mathlib", 264), ("validation", 32)):
        rows = cohorts[split]
        cohorts[split] = rng.sample(rows, min(size, len(rows)))
        counts[split] = Counts(accepted=len(cohorts[split]), probe_omitted=len(data[split]) - len(cohorts[split])).result()
        for q in cohorts[split]:
            if split == "train":
                names.update(q["gold"]["physical"])
            elif split == "mathlib":
                names.update(set(q["gold"]["all"]) - common)
            else:
                names.update(q["gold"]["all"])
    sampled_docs = [d for d in docs if d[0] in names]
    counts["index"] = Counts(accepted=len(sampled_docs), probe_omitted=len(docs) - len(sampled_docs)).result()
    log(f"probe sample: {json.dumps(counts)}")
    return dict(data, **cohorts, counts=counts, validation_reference=None, documents=sampled_docs)


def gpu_probe_test(docs):
    targets = random.Random(SEED).sample(docs, min(8, len(docs)))
    queries = [dict(name=f"fixture-test-{i}", module=f"Fixture.M{i % 2}",
                    text=f"Retrieve the definition named {doc[0]}.",
                    gold=dict(all=[doc[0]], physical=[doc[0]])) for i, doc in enumerate(targets)]
    return dict(queries=queries, counts=Counts(accepted=len(queries)).result(), synthetic=True)


def main(probe):
    started = time.monotonic()
    budget = 900 if probe else HOURS * 3600

    def stop(*_):
        raise TimeoutError("P30 wall-clock limit")

    signal.signal(signal.SIGALRM, stop)
    signal.alarm(budget)
    try:
        data = read_input("p30-input")
        try:
            encoder = load_encoder(data["revision"])
        except Exception as error:
            gate("GPU-model", False, str(error))
            raise
        gate("GPU-model", True, data["revision"])
        if probe:
            data = gpu_probe_subset(data)
        run(data, encoder, Path(os.environ.get("P30_OUT", "/kaggle/working")), probe, started + budget)
        check_time(started + budget)
        gate("wall-clock", True, f"{time.monotonic() - started:.1f}s / {budget}s")
    except (TimeoutError, OutOfTime):
        gate("wall-clock", False, f"{budget}s limit")
        raise
    finally:
        signal.alarm(0)

MODEL = 'Qwen/Qwen3-Embedding-0.6B'
INSTRUCTION = 'Given a description of a mathematical or physics statement, retrieve the Lean 4 definitions needed to state it.'
MAX_LENGTH = 256
CUTS = (10, 20, 50, 200)
START = time.monotonic()
def log(message):
    print(f"[{time.monotonic() - START:.1f}s] {message}", flush=True)


def closure(query, ranking, edges, k):
    # P27 closure.py: one hop from physical seeds, already filtered in prepare.py.
    name = query["name"]
    seeds = set(ranking[:k])
    extra = {dst for seed in seeds for dst in edges.get(seed, ())} - seeds - {name}
    size = k + len(extra)
    same_size = set([n for n in ranking if n != name][:size])
    return size, seeds, seeds | extra, same_size


def rank(doc_vectors, query_vectors, documents, queries, limit):
    names = [doc[0] for doc in documents]  # alphabetically sorted by prepare.py
    excluded = {name: i for i, name in enumerate(names)}
    rankings = []
    for start in range(0, len(queries), 64):
        scores = query_vectors[start:start + 64] @ doc_vectors.T
        for query, values in zip(queries[start:start + 64], scores, strict=True):
            own = excluded.get(query["name"])
            if own is not None:
                values[own] = -np.inf
            n = min(limit, len(names) - (own is not None))
            if not n:
                rankings.append([])
                continue
            cutoff = np.partition(values, -n)[-n]
            above = np.flatnonzero(values > cutoff)
            ties = np.flatnonzero(values == cutoff)[:n - len(above)]
            ids = np.concatenate((above, ties))
            rankings.append([names[i] for i in ids[np.lexsort((ids, -values[ids]))]])
        if start % 512 == 0 or len(rankings) == len(queries):
            log(f"ranked {len(rankings)}/{len(queries)}")
    return rankings


class Counts(Counter):
    def result(self):
        return {"received": self.total(), "accepted": self["accepted"],
                "discarded": {k: v for k, v in self.items() if k != "accepted"}}


def metrics(records, counts):
    # Each nonempty gold set contributes one vector. Resample entire modules.
    groups = defaultdict(list)
    for module, gold, ranking in records:
        if not gold:
            counts["empty_gold"] += 1
            continue
        counts["accepted"] += 1
        hits = [len(set(ranking[:k]) & gold) for k in CUTS]
        groups[module].append([h / len(gold) for h in hits] + [h == len(gold) for h in hits])
    result = {**counts.result(), "modules": len(groups)}
    if groups:
        clusters = [groups[m] for m in sorted(groups)]
        totals = np.array([np.sum(group, axis=0) for group in clusters])
        sizes = np.array([len(group) for group in clusters])
        rng = np.random.default_rng(0)
        sample = rng.integers(len(clusters), size=(2000, len(clusters)))
        boot = totals[sample].sum(axis=1) / sizes[sample].sum(axis=1)[:, None]
        bands = np.percentile(boot, [2.5, 97.5], axis=0).T
        points = totals.sum(axis=0) / sizes.sum()
        for label, point, (lo, hi) in zip(
            [f"{metric}@{k}" for metric in ("recall", "all") for k in CUTS], points, bands
        ):
            result[label] = [float(point), float(lo), float(hi)]
    return result


if __name__ == '__main__':
    main(False)
