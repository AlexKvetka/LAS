"""Appended to the P11 StepFun kernel template by build.py."""

from collections import Counter
import hashlib
import json
from pathlib import Path


HOURS_8 = 8 * 3600
RECEIPT = "probe_success.json"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def pack_json(data, *, sort_keys=False):
    return json.dumps(data, ensure_ascii=True, separators=(",", ":"), sort_keys=sort_keys)


def payload_sha(data):
    return sha256(pack_json(data, sort_keys=True).encode())


def probe_payload(data):
    arms = ("empty", "gold50")
    prompts = [row for row in data["prompts"] if row["attempt"] == 1 and row["arm"] in arms]
    seeds = {row["id"]: data["meta"]["seeds"][row["id"]] for row in prompts}
    contexts = {task: {arm: context[arm] for arm in arms} for task, context in data["contexts"].items()}
    return {"prompts": prompts, "contexts": contexts, "meta": {**data["meta"], "seeds": seeds}}


def save_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def probe_receipt(root, identity):
    for path in sorted(root.rglob(RECEIPT)):
        try:
            receipt = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if (isinstance(receipt, dict) and receipt.get("status") == "success"
                and receipt.get("identity") == identity
                and receipt.get("sent") == receipt.get("received") == 2
                and receipt.get("discarded") == 0):
            return receipt
    raise RuntimeError("Attach probe_success.json from a successful P31 probe of this build")


def probe_rows(rows, tokenizer):
    candidates = [row for row in rows if row["arm"] == "gold50" and row["attempt"] == 1]

    def input_length(row):
        prompt = build_prompt(tokenizer, row["prompt"])
        return len(tokenizer(prompt, add_special_tokens=False)["input_ids"])

    longest = max(candidates, key=lambda row: (input_length(row), row["task_id"]))
    empty = next(row for row in rows if row["task_id"] == longest["task_id"]
                 and row["arm"] == "empty" and row["attempt"] == 1)
    return [empty, longest]


def execute(rows, output, meta, model, tokenizer, clock, deadline, set_seed, oom):
    params = meta["generation_params"]
    eos_ids = model.generation_config.eos_token_id
    eos_ids = {eos_ids} if isinstance(eos_ids, int) else set(eos_ids or ())
    counts = {"planned": len(rows), "sent": 0, "received": 0, "discarded": 0}
    reasons = Counter()
    results = []
    started = clock()
    status = "error"

    def progress():
        return {**counts, "discarded": sum(reasons.values()),
                "discarded_by_reason": dict(reasons), "unsent": len(rows) - counts["sent"],
                "status": status}

    try:
        with (output / "answers.jsonl").open("w", encoding="utf-8") as answers:
            for row in rows:
                remaining = deadline - clock()
                if remaining <= 0:
                    break
                set_seed(meta["seeds"][row["id"]])
                counts["sent"] += 1
                answer = {k: row[k] for k in ("id", "prompt_id")}
                answer.update(lean_type="", input_tokens=None, output_tokens=None)
                error = None
                try:
                    (input_tokens,), (tokens,) = generate_batch(
                        model, tokenizer, [row], {**params, "max_time": remaining})
                    counts["received"] += 1
                    eos = next((i for i, token in enumerate(tokens) if token in eos_ids), None)
                    if eos is not None:
                        tokens = tokens[:eos + 1]
                    raw = tokenizer.decode(tokens, skip_special_tokens=True)
                    timed_out = eos is None and clock() >= deadline
                    truncated = timed_out or (eos is None and len(tokens) >= params["max_new_tokens"])
                    lean_type = extract_type(raw, truncated=truncated)
                    answer.update(lean_type=lean_type, input_tokens=input_tokens, output_tokens=len(tokens))
                    if not lean_type:
                        answer["reason"] = ("deadline" if timed_out else
                                            "token_limit" if truncated else "no_lean_type")
                except Exception as exc:
                    answer["reason"] = "gpu_oom" if isinstance(exc, oom) else "request_error"
                    error = exc
                if reason := answer.get("reason"):
                    reasons[reason] += 1
                write_row(answers, answer)
                results.append(answer)
                done = counts["sent"]
                print(f"{done}/{len(rows)} · {(clock() - started) / done:.2f} с/запрос · "
                      f"получено {counts['received']} · отброшено {dict(reasons)}", flush=True)
                if error is not None:
                    raise error
        status = "complete" if counts["sent"] == len(rows) else "deadline"
    finally:
        save_json(output / "run_summary.json", progress())
    return progress(), results


PREFILL_CHUNK = 1024


def generate_batch(model, tokenizer, rows, params):
    """Как в шаблоне P11, но длинная подсказка прогоняется кусками: на T4 внимание иначе строит матрицу n x n."""
    import torch
    from transformers import DynamicCache

    if len(rows) != 1:
        raise ValueError("Chunked prefill expects one request at a time")
    text = build_prompt(tokenizer, rows[0]["prompt"])
    ids = tokenizer(text, return_tensors="pt", add_special_tokens=False)["input_ids"]
    ids = ids.to(model.get_input_embeddings().weight.device)
    length, cache = ids.shape[1], DynamicCache()
    for start in range(0, length - 1, PREFILL_CHUNK):
        model(input_ids=ids[:, start:min(start + PREFILL_CHUNK, length - 1)], past_key_values=cache,
              use_cache=True, logits_to_keep=1)
    # новые transformers запрещают передавать свой кэш вместе с cache_implementation из конфига модели
    model.generation_config.cache_implementation = None
    # тот же параметр приходит и в params (build.py): кэш мы передаём сами, это тот же DynamicCache
    params = {key: value for key, value in params.items() if key != "cache_implementation"}
    generated = model.generate(input_ids=ids, attention_mask=torch.ones_like(ids), past_key_values=cache,
                               pad_token_id=tokenizer.pad_token_id, **params)
    return [length], generated[:, length:].tolist()


def p31_main(data, mode, source, output=Path("/kaggle/working"), inputs=Path("/kaggle/input")):
    started = perf_counter()
    code, settings = source.read_bytes().split(b"\n# P31 frozen inputs\n", 1)
    _, entry = settings.split(b"\n# P31 entry point\n", 1)
    launch = f", {mode!r}, Path(__file__)".encode()
    full_sha = payload_sha(data) if mode == "full" else data["full_inputs_sha256"]
    projected = probe_payload(data)
    identity = {"code_sha256": sha256(code + b"\n" + entry.replace(launch, b", MODE, Path(__file__)", 1)),
                "full_inputs_sha256": full_sha, "probe_inputs_sha256": payload_sha(projected)}
    receipt = probe_receipt(inputs, identity) if mode == "full" else None
    if mode == "probe":
        data = projected
    output.mkdir(parents=True, exist_ok=True)
    if mode == "probe":
        (output / RECEIPT).unlink(missing_ok=True)

    import torch
    from transformers import set_seed

    meta = data["meta"]
    rows = [{**row, "prompt": data["contexts"][row["task_id"]][row["arm"]]}
            for row in data["prompts"]]
    model, tokenizer = load_model(meta)
    profile = {k: meta[k] for k in ("dtype", "accelerators")}
    if receipt and receipt.get("profile") != profile:
        raise RuntimeError("The full run requires the accelerator and dtype tested in the probe")
    if mode == "probe":
        rows = probe_rows(rows, tokenizer)
    save_json(output / "meta.json", {**meta, **identity, "mode": mode,
                                   "request_ids": [row["id"] for row in rows]})
    with torch.inference_mode():
        counts, results = execute(rows, output, meta, model, tokenizer, perf_counter,
                                  started + HOURS_8, set_seed, torch.cuda.OutOfMemoryError)
    if mode == "probe":
        if counts["received"] != 2 or counts["discarded"] or not all(r["output_tokens"] for r in results):
            raise RuntimeError("P31 probe did not produce two usable translations")
        save_json(output / RECEIPT, {**counts, "status": "success", "identity": identity,
                                    "profile": profile, "results": results})
