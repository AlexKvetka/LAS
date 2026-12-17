"""Shared P43 Kaggle runner. prepare.py bundles the P27 metric functions below."""
import base64
from collections import Counter, defaultdict
import gzip
import json
import os
from pathlib import Path
import random
import re
import statistics
import time

import numpy as np

MODEL = "Qwen/Qwen3-Embedding-0.6B"
INSTRUCTION = "Given a description of a mathematical or physics statement, retrieve the Lean 4 definitions needed to state it."
MAX_LENGTH = 256
START = time.monotonic()


def log(message):
    print(f"[{time.monotonic() - START:.1f}s] {message}", flush=True)


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def closure(query, ranking, edges, k):
    # P27 closure.py: one hop from physical seeds, already filtered in prepare.py.
    name = query["name"]
    seeds = set(ranking[:k])
    extra = {dst for seed in seeds for dst in edges.get(seed, ())} - seeds - {name}
    size = k + len(extra)
    same_size = set([n for n in ranking if n != name][:size])
    return size, seeds, seeds | extra, same_size


def closure_summary(rows):
    by_module = defaultdict(list)
    for module, size, seed, graph, same, all_graph, all_same in rows:
        by_module[module].append(graph - same)
    modules = sorted(by_module)
    # Same resampling and order statistics as P27 closure.py.
    totals = {m: sum(by_module[m]) for m in modules}
    sizes = {m: len(by_module[m]) for m in modules}
    rng = random.Random(0)
    boot = []
    for _ in range(2000):
        sample = rng.choices(modules, k=len(modules))
        boot.append(sum(totals[m] for m in sample) / sum(sizes[m] for m in sample))
    boot.sort()

    def pct(values):
        return round(100 * statistics.mean(values), 1)

    cols = list(zip(*rows))
    return dict(tasks=len(rows), modules=len(modules), median_size=statistics.median(cols[1]),
                recall_k=pct(cols[2]), plus_graph=pct(cols[3]), recall_same_size=pct(cols[4]),
                diff_ci95=[round(100 * boot[i], 1) for i in (50, 1949)],
                all_found_graph=pct(cols[5]), all_found_same_size=pct(cols[6]))


def assess(queries, rankings, edges, cohort_counts, metrics, counts_class, cuts):
    groups, graph = defaultdict(list), defaultdict(list)
    details = []
    for query, ranking in zip(queries, rankings, strict=True):
        cohort, module = query["cohort"], query["module"]
        row = {"cohort": cohort, "name": query["name"], "module": module}
        for target, names in query["gold"].items():
            gold = set(names)
            key = f"{cohort}/definitions/masked/{target}"
            groups[key].append((module, gold, ranking))
            row[target] = dict(gold=len(gold), hits=[len(gold.intersection(ranking[:k])) for k in cuts])
        gold = set(query["gold"]["physical"])
        row["lean"] = {}
        if gold:
            for k in cuts[:-1]:
                size, *sets = closure(query, ranking, edges, k)
                hits = [len(gold & candidates) for candidates in sets]
                graph[cohort, k].append((module, size, *(n / len(gold) for n in hits),
                                         hits[1] == len(gold), hits[2] == len(gold)))
                row["lean"][k] = [size, *hits]
        details.append(row)

    summary = {}
    for key, records in groups.items():
        cohort = key.split("/")[0]
        summary[key] = metrics(records, counts_class(cohort_counts[cohort]["discarded"]))
    return summary, {f"{c}/{k}": closure_summary(rows) for (c, k), rows in graph.items()}, details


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


def load_encoder(lock, probe):
    import torch
    import transformers
    from transformers import AutoModel, AutoTokenizer
    if not torch.cuda.is_available():
        raise RuntimeError("Select a Kaggle GPU accelerator")
    if not lock and probe:
        from huggingface_hub import HfApi
        lock = HfApi().model_info(MODEL, token=False).sha
    if not re.fullmatch(r"[0-9a-f]{40}", lock or ""):
        raise ValueError("Expected an exact Hugging Face commit SHA from the probe")
    tokenizer = AutoTokenizer.from_pretrained(MODEL, revision=lock, padding_side="left", token=False)
    model = AutoModel.from_pretrained(MODEL, revision=lock, torch_dtype=torch.float16, token=False).cuda().eval()
    log(f"{MODEL}@{lock}, torch {torch.__version__}, transformers {transformers.__version__}, {torch.cuda.get_device_name(0)}")

    @torch.inference_mode()
    def encode(texts, label):
        vectors = np.empty((len(texts), model.config.hidden_size), dtype=np.float32)
        order = sorted(range(len(texts)), key=lambda i: len(texts[i]))
        batch = 64
        for start in range(0, len(order), batch):
            ids = order[start:start + batch]
            tokens = tokenizer([texts[i] for i in ids], padding=True, truncation=True,
                               max_length=MAX_LENGTH, return_tensors="pt").to("cuda")
            hidden = model(**tokens, use_cache=False).last_hidden_state[:, -1]
            vectors[ids] = torch.nn.functional.normalize(hidden.float(), dim=-1).cpu().numpy()
            if start % 2048 == 0 or start + len(ids) == len(order):
                log(f"embedded {label} {start + len(ids)}/{len(order)}")
        return vectors

    return encode, lock


def run(data, out, encode, revision, metrics, counts_class, cuts):
    docs, queries = data["documents"], data["queries"]
    log(json.dumps(data["counts"], ensure_ascii=False))
    out.mkdir(parents=True, exist_ok=True)
    (out / "revision.txt").write_text(revision + "\n", encoding="utf-8")
    np.save(out / "documents.npy", encode(["\n".join(doc) for doc in docs], "documents"))
    np.save(out / "queries.npy", encode([f"Instruct: {INSTRUCTION}\nQuery: {q['text']}" for q in queries], "queries"))
    write_json(out / "vectors.json", dict(model=MODEL, revision=revision, max_length=MAX_LENGTH,
                                         instruction=INSTRUCTION, corpus=data["corpus"], mode=data["mode"],
                                         documents=[d[0] for d in docs],
                                         queries=[[q["cohort"], q["name"]] for q in queries]))
    log("vectors saved; computing metrics")
    dense = rank(np.load(out / "documents.npy", mmap_mode="r"), np.load(out / "queries.npy", mmap_mode="r"),
                 docs, queries, cuts[-1])
    result = dict(mode=data["mode"], corpus=data["corpus"], counts=data["counts"],
                  model=MODEL, revision=revision, cuts=cuts)
    per_method = {}
    for label, rankings in (("bm25", [q["bm25"] for q in queries]), ("qwen", dense)):
        summary, lean, per_method[label] = assess(queries, rankings, data["edges"], data["counts"]["cohorts"],
                                                 metrics, counts_class, cuts)
        for key, value in summary.items():
            result.setdefault("retrieval", {}).setdefault(key, {})[label] = value
        for key, value in lean.items():
            result.setdefault("lean", {}).setdefault(key, {})[label] = value
    write_json(out / "results.json", result)
    with (out / "per_query.jsonl").open("w", encoding="utf-8") as stream:
        for bm25, qwen in zip(per_method["bm25"], per_method["qwen"], strict=True):
            shared = {key: bm25.pop(key) for key in ("cohort", "name", "module")}
            for key in shared:
                del qwen[key]
            stream.write(json.dumps(dict(**shared, bm25=bm25, qwen=qwen), ensure_ascii=False) + "\n")
    log("done")


def main(payload, metrics, counts_class, cuts):
    probe = payload is not None
    revision = os.environ.get("P43_REVISION", "").strip()
    if probe:
        data = json.loads(gzip.decompress(base64.b85decode(payload)))
    else:
        location = os.environ.get("P43_INPUT")
        sources = [Path(location)] if location else sorted(Path("/kaggle/input").rglob("p43-input.json*"))  # Kaggle распаковывает .gz сам
        if len(sources) != 1:
            raise ValueError("Attach the P43 dataset or set P43_INPUT to p43-input.json.gz")
        opener = gzip.open if sources[0].suffix == ".gz" else open
        with opener(sources[0], "rt", encoding="utf-8") as stream:
            data = json.load(stream)
        revision_file = sources[0].with_name("revision.txt")
        if revision_file.is_file():
            locked = revision_file.read_text(encoding="utf-8").strip()
            if revision and revision != locked:
                raise ValueError("P43_REVISION disagrees with the dataset lock")
            revision = locked
    encode, revision = load_encoder(revision, probe)
    run(data, Path(os.environ.get("P43_OUT", "/kaggle/working")), encode, revision, metrics, counts_class, cuts)

CUTS = (10, 20, 50, 200)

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


PAYLOAD = None

if __name__ == "__main__":
    main(PAYLOAD, metrics, Counts, CUTS)
