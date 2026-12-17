"""Teacher-forced log probability of the bare Lean type as continuation tokens."""
import math
from inspect import signature


def token_logprobs(model, prompt_ids, target_ids, chunk=1024, score_chunk=128):
    import torch
    from transformers import DynamicCache

    if min(prompt_ids.shape[1], target_ids.shape[1], chunk, score_chunk) < 1:
        raise ValueError("Expected nonempty prompt and target and positive chunk sizes")
    cache = DynamicCache()
    forward_args = signature(model.forward).parameters
    limit_kw = next((k for k in ("logits_to_keep", "num_logits_to_keep") if k in forward_args), None)
    prefix = prompt_ids.shape[1] - 1
    for start in range(0, prefix, chunk):
        model(input_ids=prompt_ids[:, start:min(start + chunk, prefix)], past_key_values=cache,
              use_cache=True, **({limit_kw: 1} if limit_kw else {}))

    inputs = torch.cat((prompt_ids[:, -1:], target_ids[:, :-1]), dim=1)
    scores = []
    for start in range(0, inputs.shape[1], score_chunk):
        end = start + score_chunk
        logits = model(input_ids=inputs[:, start:end], past_key_values=cache, use_cache=True).logits.float()
        labels = target_ids[:, start:end, None].to(logits.device)
        scores.append((logits.gather(-1, labels).squeeze(-1) - logits.logsumexp(-1)).cpu())
    return torch.cat(scores, dim=1)


def score_reference(model, tokenizer, row, prompt):
    device = model.get_input_embeddings().weight.device
    ids = [tokenizer(text, add_special_tokens=False, return_tensors="pt")["input_ids"].to(device)
           for text in (prompt, row["target"])]
    scores = token_logprobs(model, *ids)
    return {"input_tokens": ids[0].shape[1], "target_tokens": ids[1].shape[1],
            "mean_logprob": scores.mean().item()}


def logprob_main(data, output=None):
    import torch

    output = output if output is not None else Path("/kaggle/working")
    output.mkdir(parents=True, exist_ok=True)
    (output / "logprob_probe_summary.json").unlink(missing_ok=True)
    meta = {**data["meta"]}
    model, tokenizer = load_model(meta)
    rows = []
    for row in data["rows"]:
        task = row["task_id"]
        gold = data["gold"][task]
        prompt = gold
        if row["arm"] != "gold":
            i = int(row["arm"].removeprefix("drop")) - 1
            prompt = {**gold, "context": gold["context"][:i] + gold["context"][i + 1:]}
        rows.append({**row, "prompt": prompt, "target": data["targets"][task]})
    prompts = {r["id"]: build_prompt(tokenizer, r["prompt"]) for r in rows}
    full = max((r for r in rows if r["arm"] == "gold"), key=lambda r: len(
        tokenizer(prompts[r["id"]], add_special_tokens=False)["input_ids"]))
    drop = next(r for r in rows if r["task_id"] == full["task_id"] and r["arm"] != "gold")
    ordered = [full, drop, *(r for r in rows if r not in (full, drop))]
    counts = Counter(planned=len(rows), sent=0, received=0, discarded=0)
    reasons = Counter()
    status = "error"

    def summary():
        return {**counts, "unsent": len(rows) - counts["sent"], "discarded_by_reason": dict(reasons)}

    save_json(output / "logprob_meta.json", {**meta, "inputs_sha256": payload_sha(data),
                                            "probe_ids": [full["id"], drop["id"]]})
    try:
        with torch.inference_mode(), (output / "logprobs.jsonl").open("w", encoding="utf-8") as out:
            for row in ordered:
                counts["sent"] += 1
                result = {key: row[key] for key in ("id", "prompt_id")}
                try:
                    result.update(score_reference(model, tokenizer, row, prompts[row["id"]]))
                    counts["received"] += 1
                    if not math.isfinite(result["mean_logprob"]):
                        del result["mean_logprob"]
                        raise ValueError("Non-finite log-probability")
                except Exception as error:
                    reason = ("gpu_oom" if isinstance(error, torch.cuda.OutOfMemoryError)
                              else "nonfinite" if "target_tokens" in result else "request_error")
                    reasons[reason] += 1
                    counts["discarded"] += 1
                    write_row(out, {**result, "reason": reason})
                    raise
                write_row(out, result)
                print(summary(), flush=True)
                if counts["sent"] == 2:
                    save_json(output / "logprob_probe_summary.json",
                              {**summary(), "planned": 2, "unsent": 0, "status": "success",
                               "request_ids": [full["id"], drop["id"]]})
        status = "complete"
    finally:
        save_json(output / "logprob_summary.json", {**summary(), "status": status})
