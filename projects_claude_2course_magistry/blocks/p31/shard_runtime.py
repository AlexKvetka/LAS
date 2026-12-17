"""Runtime appended to the P11 template for each P31 shard."""

from collections import Counter


HOURS_8 = 8 * 3600


def longest_first(rows, tokenizer):
    def length(row):
        text = build_prompt(tokenizer, row["prompt"])
        return len(tokenizer(text, add_special_tokens=False)["input_ids"])

    # All four attempts share the same input. Use attempt 1 for the probe.
    probe = max((row for row in rows if row["attempt"] == 1), key=length)
    return [probe, *(row for row in rows if row is not probe)]


def run_shard(data, output=Path("/kaggle/working")):
    import torch
    from transformers import set_seed

    started = perf_counter()
    deadline = started + HOURS_8
    output.mkdir(parents=True, exist_ok=True)
    meta = dict(data["meta"])
    params = meta["generation_params"]
    counts = {"planned": len(data["prompts"]), "sent": 0, "received": 0, "discarded": 0}
    reasons = Counter()
    status = "error"
    try:
        with (output / "answers.jsonl").open("w", encoding="utf-8") as answers:
            model, tokenizer = load_model(meta)
            rows = longest_first([{**row, "prompt": data["contexts"][row["task_id"]]}
                                  for row in data["prompts"]], tokenizer)
            save_json(output / "meta.json", {**meta, "probe_id": rows[0]["id"],
                                            "request_ids": [row["id"] for row in rows]})
            eos = model.generation_config.eos_token_id
            eos_ids = {eos} if isinstance(eos, int) else set(eos or ())
            generation_started = perf_counter()
            print(f"Probe {rows[0]['id']}", flush=True)
            with torch.inference_mode():
                for row in rows:
                    remaining = deadline - perf_counter()
                    if remaining <= 0:
                        break
                    answer = {k: row[k] for k in ("id", "prompt_id")}
                    answer.update(lean_type="", input_tokens=None, output_tokens=None)
                    counts["sent"] += 1
                    try:
                        set_seed(meta["seeds"][row["id"]])
                        (input_tokens,), (tokens,) = generate_batch(
                            model, tokenizer, [row], {**params, "max_time": remaining})
                        counts["received"] += 1
                        eos_at = next((i for i, token in enumerate(tokens) if token in eos_ids), None)
                        if eos_at is not None:
                            tokens = tokens[:eos_at + 1]
                        raw = tokenizer.decode(tokens, skip_special_tokens=True)
                        timed_out = eos_at is None and perf_counter() >= deadline
                        truncated = timed_out or (eos_at is None and len(tokens) >= params["max_new_tokens"])
                        lean_type = extract_type(raw, truncated=truncated)
                        answer.update(lean_type=lean_type, input_tokens=input_tokens,
                                      output_tokens=len(tokens))
                        if not lean_type:
                            answer["reason"] = ("deadline" if timed_out else
                                                "token_limit" if truncated else "no_lean_type")
                    except Exception as exc:
                        reason = "gpu_oom" if isinstance(exc, torch.cuda.OutOfMemoryError) else "request_error"
                        counts["discarded"] += 1
                        reasons[reason] += 1
                        write_row(answers, {**answer, "reason": reason})
                        raise
                    if reason := answer.get("reason"):
                        reasons[reason] += 1
                    write_row(answers, answer)
                    done = counts["sent"]
                    print(f"{done}/{len(rows)} · {(perf_counter() - generation_started) / done:.2f} с/запрос · "
                          f"получено {counts['received']} · отброшено {counts['discarded']} · причины {dict(reasons)}",
                          flush=True)
        status = "complete" if counts["sent"] == counts["planned"] else "deadline"
    finally:
        save_json(output / "run_summary.json", {**counts, "unsent": counts["planned"] - counts["sent"],
                                                "status": status, "reasons": dict(reasons)})
