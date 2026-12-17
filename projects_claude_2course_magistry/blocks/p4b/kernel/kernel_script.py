#!/usr/bin/env python3
"""Kaggle inference for LAS P4b."""

import argparse
import gc
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from threading import Event, Lock, Thread
from time import perf_counter
import traceback


SMOKE = True
SMOKE_COUNT = 100
SMOKE_TRANSLATION_COUNT = 4
STEPFUN_MAX_NEW_TOKENS = 6144
STEPFUN_SECONDS_PER_REQUEST = 79
HEARTBEAT_SECONDS = 30
INPUT_COUNTS = {"corpus": 12693, "T": 1061, "N": 300}
MODELS = {
    "stepfun": ("stepfun-ai/StepFun-Formalizer-7B", "fb0dc612761fecd64ebbc489c2a3417e9ea01968"),
    "atf": ("Buchilaguo/ATF-8B", "f2c0e32190550e9ce947a25374536e188fb829f8"),
    "qwen": ("Qwen/Qwen3-Embedding-0.6B", None),
}
POOLS = ("last", "mean")
SHA = re.compile(r"[0-9a-f]{40}")
SCHEMA = 1
SYSTEM = "You are an expert in mathematics and Lean 4."
FORMALIZE = (
    "Translate the following statement into Lean 4. Return one theorem statement "
    "named my_favorite_theorem in a Lean code block, with := by sorry as its body.\n\n"
)


def digest(value):
    data = json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(f".{path.name}.tmp")
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write("\n")
    temporary.replace(path)


def unique(paths, label):
    if len(paths) != 1:
        raise ValueError(f"Expected one {label}, found {paths}")
    return paths[0]


def read_inputs(directory, smoke):
    paths = [directory / name for name in ("corpus.jsonl.gz", "queries.json")]
    hashes = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in paths}
    with gzip.open(paths[0], "rt", encoding="utf-8") as stream:
        corpus = [json.loads(line) for line in stream]
    queries = read_json(paths[1])
    if {"corpus": len(corpus), "T": len(queries["T"]), "N": len(queries["N"])} != INPUT_COUNTS:
        raise ValueError("Unexpected input counts")
    groups = {"corpus": [{"id": r["name"], "text": f"{r['name']}\n{r['type']}"} for r in corpus],
              "T": queries["T"], "N": queries["N"]}
    if smoke:
        groups = {split: rows[:SMOKE_COUNT] for split, rows in groups.items()}
    return corpus, groups, hashes


def log_estimate(stage, seconds, count, full_count):
    per_100 = seconds * 100 / count
    estimate = seconds * full_count / count
    print(f"{stage}: {seconds:.1f} s for {count}; {per_100:.1f} s/100; "
          f"estimated full ({full_count}): {estimate:.1f} s", flush=True)
    return estimate


class Progress:
    def __init__(self, stage, total, done=0, empty=0, seconds_per_item=None):
        self.stage = stage
        self.total = total
        self.initial_done = done
        self.done = done
        self.empty = empty
        self.seconds_per_item = seconds_per_item
        self.lock = Lock()
        self.stopped = Event()
        self.worker = Thread(target=self.heartbeat, daemon=True)

    def __enter__(self):
        self.started = perf_counter()
        self.report()
        self.worker.start()
        return self

    def __exit__(self, *_error):
        self.stopped.set()
        self.worker.join()
        self.report()

    def update(self, done, empty=0):
        with self.lock:
            self.done, self.empty = done, empty

    def report(self):
        with self.lock:
            done, empty = self.done, self.empty
        elapsed = perf_counter() - self.started
        processed = done - self.initial_done
        if done == self.total:
            remaining = "0 с"
        elif processed or self.seconds_per_item is not None:
            seconds_per_item = elapsed / processed if processed else self.seconds_per_item
            remaining = f"~{seconds_per_item * (self.total - done):.0f} с"
        else:
            remaining = "ожидается замер"
        print(f"{self.stage} · готово {done}/{self.total} · пустых {empty} · остаток {remaining}", flush=True)

    def heartbeat(self):
        while not self.stopped.wait(HEARTBEAT_SECONDS):
            self.report()


def vector_spec(model, revision, split, rows, hashes, max_length, translation=None):
    meta = {
        "schema": SCHEMA,
        "model": model,
        "revision": revision,
        "split": split,
        "layer": "last_hidden_state",
        "l2_normalize": True,
        "dtype": "float16",
        "max_length": max_length,
        "input_files_sha256": hashes,
        "sha256_input": digest(rows),
        "count": len(rows),
    }
    if translation is not None:
        meta["translation_sha256"] = digest(translation)
        meta["translation_model"] = translation["meta"]["model"]
        meta["translation_revision"] = translation["meta"]["revision"]
    return meta


def saved_vectors(path, spec, ids, np):
    try:
        meta = read_json(path / "meta.json")
        if meta != spec or read_json(path / "ids.json") != ids:
            return None
        vectors = np.load(path / "vectors.npy", mmap_mode="r", allow_pickle=False)
        if vectors.dtype == np.float16 and vectors.ndim == 2 and vectors.shape == tuple(meta["shape"]):
            if vectors.shape[0] == len(ids) and vectors.shape[1] > 0:
                return vectors
    except (OSError, ValueError, KeyError, EOFError):
        pass
    return None


def completed(path, spec, ids, np):
    try:
        shape = read_json(path / "meta.json")["shape"]
    except (OSError, ValueError, KeyError):
        return False
    return saved_vectors(path, {**spec, "shape": shape}, ids, np) is not None


def save_vectors(path, vectors, ids, spec, np):
    path.mkdir(parents=True, exist_ok=True)
    (path / "meta.json").unlink(missing_ok=True)
    temporary = path / ".vectors.npy.tmp"
    with temporary.open("wb") as stream:
        np.save(stream, vectors, allow_pickle=False)
    temporary.replace(path / "vectors.npy")
    write_json(path / "ids.json", ids)
    write_json(path / "meta.json", {**spec, "shape": list(vectors.shape)})


def encode(model, tokenizer, rows, max_length, batch_size, device, progress, torch, np):
    texts = [row["text"] or tokenizer.eos_token for row in rows]
    order = sorted(range(len(rows)), key=lambda i: len(texts[i]))
    arrays = {}
    empty = 0
    with torch.inference_mode():
        for offset in range(0, len(order), batch_size):
            indices = order[offset:offset + batch_size]
            tokens = tokenizer(
                [texts[i] for i in indices], padding=True, truncation=True,
                max_length=max_length, return_tensors="pt",
            ).to(device)
            mask = tokens["attention_mask"].bool()
            hidden = model(**tokens, use_cache=False, return_dict=True).last_hidden_state
            mask = mask.to(hidden.device)
            positions = torch.arange(mask.shape[1], device=hidden.device)
            last = (positions * mask).amax(dim=1)
            batch = torch.arange(mask.shape[0], device=hidden.device)
            pooled = {
                "last": hidden[batch, last].float(),
                "mean": (hidden.float() * mask.unsqueeze(-1)).sum(dim=1) / mask.sum(dim=1, keepdim=True),
            }
            for pool, values in pooled.items():
                if pool not in arrays:
                    arrays[pool] = np.empty((len(rows), values.shape[-1]), dtype=np.float16)
                values = torch.nn.functional.normalize(values, dim=-1)
                arrays[pool][indices] = values.to(dtype=torch.float16, device="cpu").numpy()
            empty += sum(not rows[i]["text"] for i in indices)
            progress.update(offset + len(indices), empty)
    for pool, vectors in arrays.items():
        if not np.isfinite(vectors).all() or not vectors.any(axis=1).all():
            raise ValueError(f"Invalid normalized vectors for {pool} pooling")
    return arrays


def generation_spec(rows, max_length, max_new_tokens):
    model, revision = MODELS["stepfun"]
    return {
        "schema": SCHEMA, "model": model, "revision": revision, "do_sample": False,
        "max_length": max_length, "max_new_tokens": max_new_tokens,
        "sha256_input": digest(rows), "sha256_prompt": digest([SYSTEM, FORMALIZE]),
    }


def select_translation_rows(rows, smoke):
    return rows[:SMOKE_TRANSLATION_COUNT] if smoke else rows


def translation_cache(path, spec, ids):
    try:
        state = read_json(path)
        results = state["results"]
        if state["meta"] == spec and [r["id"] for r in results] == ids[:len(results)]:
            return state
    except (OSError, TypeError, ValueError, KeyError):
        pass
    return {"meta": spec, "results": []}


def extract_lean(raw):
    answer = raw.split("</think>")[-1]
    statements = list(re.finditer(r"(?m)^\s*theorem\s+my_favorite_theorem\b", answer))
    if not statements:
        return ""
    statement = answer[statements[-1].start():]
    return re.split(r":=\s*(?:by\b|sorry\b)|```", statement, maxsplit=1)[0].strip()


def translate(model, tokenizer, rows, path, state, torch):
    tokenizer.truncation_side = "left"
    results = state["results"]
    empty = sum(not row["lean"] for row in results)
    device = model.get_input_embeddings().weight.device
    with Progress("stepfun/translation", len(rows), len(results), empty,
                  STEPFUN_SECONDS_PER_REQUEST) as progress, torch.inference_mode():
        for row in rows[len(results):]:
            prompt = tokenizer.apply_chat_template(
                [{"role": "system", "content": SYSTEM},
                 {"role": "user", "content": FORMALIZE + row["text"]}],
                tokenize=False, add_generation_prompt=True,
            )
            inputs = tokenizer(
                prompt, add_special_tokens=False, truncation=True,
                max_length=state["meta"]["max_length"], return_tensors="pt",
            ).to(device)
            result = model.generate(
                **inputs, do_sample=False, num_beams=1, temperature=None, top_p=None,
                top_k=None, max_new_tokens=state["meta"]["max_new_tokens"],
                pad_token_id=tokenizer.pad_token_id,
            )
            raw = tokenizer.decode(result[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True)
            lean = extract_lean(raw)
            results.append({"id": row["id"], "lean": lean, "raw": raw})
            write_json(path, state)
            empty += not lean
            progress.update(len(results), empty)
    return state


def check_model_devices(alias, model, gpu_indices):
    mapped = set()
    for name, device in getattr(model, "hf_device_map", {}).items():
        if isinstance(device, int):
            index = device
        else:
            match = re.fullmatch(r"cuda:(\d+)", str(device))
            index = int(match[1]) if match else None
        if index not in gpu_indices:
            raise RuntimeError(f"{alias} placed {name or '<model>'} on {device}; expected CUDA on {gpu_indices}")
        mapped.add(index)
    if mapped != set(gpu_indices):
        raise RuntimeError(f"{alias} hf_device_map uses {sorted(mapped)}; expected GPUs {gpu_indices}")
    for tensors in (model.named_parameters(), model.named_buffers()):
        for name, tensor in tensors:
            if tensor.device.type != "cuda" or tensor.device.index not in gpu_indices:
                raise RuntimeError(f"{alias} tensor {name} is on {tensor.device}")


def load_model(alias, revision, directory, torch, *, generation=False):
    from huggingface_hub import snapshot_download
    from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer

    repo, _ = MODELS[alias]
    if alias in ("stepfun", "atf"):
        if torch.cuda.device_count() < 2:
            raise RuntimeError(f"{alias} needs two visible CUDA GPUs for FP16")
        gpu_indices = (0, 1)
        strategy = "balanced"
    else:
        gpu_indices = (0,)
        strategy = "auto"
    memory = {i: max(0, torch.cuda.mem_get_info(i)[0] - 512 * 2**20) for i in gpu_indices}
    stage = f"{alias}/translation" if generation else alias
    started = perf_counter()
    with Progress(f"{stage}/download", 1) as progress:
        path = snapshot_download(
            repo_id=repo, revision=revision, local_dir=directory / "snapshot",
            cache_dir=directory / "cache",
            allow_patterns=["*.safetensors", "*.json", "*.model", "*.txt", "*.tiktoken"],
        )
        progress.update(1)
    with Progress(f"{stage}/load", 1) as progress:
        tokenizer = AutoTokenizer.from_pretrained(path, local_files_only=True, padding_side="left")
        if tokenizer.pad_token_id is None:
            tokenizer.pad_token = tokenizer.eos_token
        loader = AutoModelForCausalLM if generation else AutoModel
        model = loader.from_pretrained(
            path, local_files_only=True, use_safetensors=True, torch_dtype=torch.float16,
            attn_implementation="sdpa", device_map=strategy, max_memory={**memory, "cpu": 0},
        ).eval()
        check_model_devices(alias, model, gpu_indices)
        print(f"{stage}: FP16 placement verified on CUDA GPUs {gpu_indices}", flush=True)
        progress.update(1)
    seconds = perf_counter() - started
    print(f"{stage}: download and load {seconds:.1f} s", flush=True)
    return model, tokenizer, seconds


def run_model(alias, revision, directory, args, groups, hashes, out,
              translations, failures, torch, np):
    repo, _ = MODELS[alias]
    tasks = []
    for split, rows in groups.items():
        ids = [row["id"] for row in rows]
        provenance = translations if split == "N_lean" else None
        spec = vector_spec(repo, revision, split, rows, hashes, args.max_length, provenance)
        pending = {}
        for pool in POOLS:
            path = out / alias / pool / split
            pool_spec = {**spec, "pooling": pool}
            if not completed(path, pool_spec, ids, np):
                pending[pool] = (path, pool_spec)
        if pending:
            tasks.append((split, rows, ids, pending))

    if not tasks:
        print(f"{alias}/{','.join(groups)}: cached", flush=True)
        return

    model, tokenizer, setup_seconds = load_model(alias, revision, directory, torch)
    device = model.get_input_embeddings().weight.device
    estimates = []
    for split, rows, ids, pending in tasks:
        try:
            started = perf_counter()
            with Progress(f"{alias}/{split}", len(ids)) as progress:
                arrays = encode(model, tokenizer, rows, args.max_length,
                                args.batch_size, device, progress, torch, np)
                for pool, (destination, spec) in pending.items():
                    save_vectors(destination, arrays[pool], ids, spec, np)
            seconds = perf_counter() - started
            if args.smoke:
                full_count = INPUT_COUNTS["N" if split == "N_lean" else split]
                estimates.append(log_estimate(f"{alias}/{split}", seconds, len(rows), full_count))
        except Exception:
            failures[f"{alias}/{split}"] = traceback.format_exc()
            torch.cuda.empty_cache()
    if args.smoke and len(estimates) == len(groups):
        estimate = setup_seconds + sum(estimates)
        print(f"{alias}: estimated full run {estimate:.1f} s ({estimate / 3600:.2f} h), "
              "including download and load", flush=True)
        return estimate


def run_translation(directory, args, rows, out, torch):
    path = out / "stepfun" / "translations.json"
    spec = generation_spec(rows, args.max_length, args.max_new_tokens)
    state = translation_cache(path, spec, [row["id"] for row in rows])
    remaining = len(rows) - len(state["results"])
    if not remaining:
        print("stepfun/translation: cached", flush=True)
        return state, None
    model, tokenizer, setup_seconds = load_model("stepfun", spec["revision"], directory, torch, generation=True)
    started = perf_counter()
    state = translate(model, tokenizer, rows, path, state, torch)
    estimate = None
    if args.smoke:
        estimate = setup_seconds + log_estimate(
            "stepfun/translation", perf_counter() - started, remaining, INPUT_COUNTS["N"],
        )
    return state, estimate


def main():
    kaggle_input = Path("/kaggle/input")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=os.environ.get("P4B_DATA"))
    parser.add_argument("--out", type=Path, default=os.environ.get("P4B_OUT", "/kaggle/working/p4b"))
    parser.add_argument("--max-length", type=int, default=512)
    parser.add_argument("--max-new-tokens", type=int, default=STEPFUN_MAX_NEW_TOKENS)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--smoke", action=argparse.BooleanOptionalAction, default=SMOKE)
    args = parser.parse_args()
    if min(args.max_length, args.batch_size, args.max_new_tokens) < 1:
        parser.error("lengths and batch size must be positive")
    if args.data is None:
        matches = [p.parent for p in kaggle_input.rglob("queries.json")
                   if (p.parent / "corpus.jsonl.gz").is_file()]
        args.data = unique(sorted(matches), "P4b data directory")
    with Progress("input", 1) as progress:
        _, groups, hashes = read_inputs(args.data, args.smoke)
        progress.update(1)
    out = args.out / ("smoke" if args.smoke else "full")

    os.environ["HF_HUB_DISABLE_XET"] = "1"
    from huggingface_hub import HfApi
    import numpy as np
    import torch

    if not torch.cuda.is_available():
        raise RuntimeError("Enable a CUDA GPU for inference")
    print(f"P4b {'smoke' if args.smoke else 'full'}: "
          + ", ".join(f"{split}={len(rows)}" for split, rows in groups.items()), flush=True)
    failures = {}
    revisions = {alias: revision for alias, (_, revision) in MODELS.items()}
    qwen_repo, _ = MODELS["qwen"]
    try:
        with Progress("qwen/revision", 1) as progress:
            sha = HfApi().model_info(qwen_repo, revision="main").sha
            if not sha or not SHA.fullmatch(sha):
                raise ValueError(f"Invalid Qwen commit SHA: {sha!r}")
            revisions["qwen"] = sha
            write_json(out / "qwen-revision.json", {"model": qwen_repo, "revision": sha})
            progress.update(1)
    except Exception:
        failures["qwen"] = traceback.format_exc()

    estimates = []

    def run_embeddings(alias, model_groups, *, translations=None):
        stage = alias if translations is None else "qwen/N_lean"
        try:
            with TemporaryDirectory(prefix=f"p4b-{alias}-", dir="/tmp") as directory:
                estimate = run_model(alias, revisions[alias], Path(directory), args, model_groups,
                                     hashes, out, translations, failures, torch, np)
            if estimate is not None:
                estimates.append(estimate)
        except Exception:
            failures[stage] = traceback.format_exc()
        finally:
            gc.collect()
            torch.cuda.empty_cache()

    for alias in MODELS:
        if alias not in failures:
            run_embeddings(alias, groups)

    translations = None
    if not failures:
        try:
            rows = select_translation_rows(groups["N"], args.smoke)
            with TemporaryDirectory(prefix="p4b-stepfun-translation-", dir="/tmp") as directory:
                translations, estimate = run_translation(Path(directory), args, rows, out, torch)
            if estimate is not None:
                estimates.append(estimate)
        except Exception:
            failures["stepfun/translation"] = traceback.format_exc()
        finally:
            gc.collect()
            torch.cuda.empty_cache()

    if translations is not None:
        lean_rows = [{"id": row["id"], "text": row["lean"]} for row in translations["results"]]
        run_embeddings("qwen", {"N_lean": lean_rows}, translations=translations)

    if len(estimates) == len(MODELS) + 2 and not failures:
        print(f"P4b: estimated full run {sum(estimates):.1f} s "
              f"({sum(estimates) / 3600:.2f} h)", flush=True)
    write_json(out / "errors.json", failures)
    if failures:
        for stage, failure in failures.items():
            print(f"{stage}: {failure}", flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
