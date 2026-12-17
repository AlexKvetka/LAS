"""Appended to the frozen P45 StepFun runtime by build.py."""

from collections import Counter
from copy import deepcopy
from inspect import signature

PREFILL_CHUNK = 1024
HOURS_8 = 8 * 3600


def seeded_sampler(params, seeds):
    import torch
    from transformers import TemperatureLogitsWarper, TopKLogitsWarper, TopPLogitsWarper

    warpers = []
    for key, default, disabled, warper in (
        ("temperature", 1.0, 1.0, TemperatureLogitsWarper),
        ("top_k", 0, 0, TopKLogitsWarper),
        ("top_p", 1.0, 1.0, TopPLogitsWarper),
    ):
        value = params.pop(key, default)
        if value != disabled:
            warpers.append(warper(value))
    # Give each row its original seed even when other rows finish or move after OOM.
    generators = []

    def sample(input_ids, scores):
        if not generators:
            generators.extend(torch.Generator(device=scores.device).manual_seed(seed) for seed in seeds)
        for warper in warpers:
            scores = warper(input_ids, scores)
        probabilities = scores.softmax(dim=-1)
        choices = torch.stack([torch.multinomial(row, 1, generator=generator)
                               for row, generator in zip(probabilities, generators)])
        return torch.full_like(scores, -torch.inf).scatter_(1, choices, 0)

    return sample


def generate_batch(model, tokenizer, rows, params, seeds=()):
    import torch
    from transformers import DynamicCache

    params = dict(params)
    if len(rows) > 1 and params.get("do_sample"):
        if len(seeds) != len(rows):
            raise ValueError("Batched sampling needs one seed per request")
        params["logits_processor"] = [seeded_sampler(params, seeds)]
        params["do_sample"] = False
    tokenizer.padding_side = "left"
    texts = [build_prompt(tokenizer, row["prompt"]) for row in rows]
    encoded = tokenizer(texts, return_tensors="pt", padding=True, add_special_tokens=False)
    device = model.get_input_embeddings().weight.device
    ids = encoded["input_ids"].to(device)
    mask = encoded["attention_mask"].to(device)
    lengths = mask.sum(dim=1).tolist()
    width = ids.shape[1]
    if width > 1:
        positions = (mask.cumsum(dim=1) - 1).clamp_min_(0)
        slots = torch.arange(width, device=device)
        cache = DynamicCache()
        forward = signature(model.forward).parameters
        logit_limit = {key: 1 for key in ("logits_to_keep", "num_logits_to_keep") if key in forward}
        for start in range(0, width - 1, PREFILL_CHUNK):
            end = min(start + PREFILL_CHUNK, width - 1)
            cache = model(input_ids=ids[:, start:end], attention_mask=mask[:, :end],
                          position_ids=positions[:, start:end], cache_position=slots[start:end],
                          past_key_values=cache, use_cache=True, **logit_limit).past_key_values
        params.pop("cache_implementation", None)
        config = deepcopy(model.generation_config)
        config.cache_implementation = None
        params.update(past_key_values=cache, generation_config=config)
    generated = model.generate(input_ids=ids, attention_mask=mask,
                               pad_token_id=tokenizer.pad_token_id, **params)
    return lengths, generated[:, width:].tolist()


def answer_for(row, length, tokens, eos_ids, tokenizer, params, expired):
    eos_at = next((i for i, token in enumerate(tokens) if token in eos_ids), None)
    if eos_at is not None:
        tokens = tokens[:eos_at + 1]
    timed_out = eos_at is None and expired
    truncated = timed_out or (eos_at is None and len(tokens) >= params["max_new_tokens"])
    lean_type = extract_type(tokenizer.decode(tokens, skip_special_tokens=True), truncated=truncated)
    answer = dict(id=row["id"], prompt_id=row["prompt_id"], lean_type=lean_type,
                  input_tokens=length, output_tokens=len(tokens))
    if not lean_type:
        answer["reason"] = ("deadline" if timed_out else "token_limit" if truncated else "no_lean_type")
    return answer


def execute(rows, meta, model, tokenizer, batch, deadline, emit,
            *, generate=generate_batch, clock=None):
    import gc
    import torch
    from transformers import set_seed

    clock = clock or perf_counter
    params = meta["generation_params"]
    eos = params.get("eos_token_id", model.generation_config.eos_token_id)
    eos_ids = {eos} if isinstance(eos, int) else set(eos or ())
    counts = dict(planned=len(rows), sent=0, received=0, discarded=0,
                  calls=0, oom=0, max_batch=0, output_tokens=0)
    reasons = Counter()
    started = clock()
    while counts["sent"] < len(rows) and (remaining := deadline - clock()) > 0:
        offset = counts["sent"]
        group = rows[offset:offset + batch]
        seeds = [meta["seeds"][row["id"]] for row in group]
        set_seed(seeds[0])
        counts["calls"] += 1
        try:
            lengths, tokens = generate(model, tokenizer, group, {**params, "max_time": remaining}, seeds)
        except torch.cuda.OutOfMemoryError:
            counts["oom"] += 1
        else:
            expired = clock() >= deadline
            for row, length, output in zip(group, lengths, tokens, strict=True):
                answer = answer_for(row, length, output, eos_ids, tokenizer, params, expired)
                emit(answer)
                counts["output_tokens"] += answer["output_tokens"]
                if reason := answer.get("reason"):
                    reasons[reason] += 1
            counts["received"] += len(group)
            counts["max_batch"] = max(counts["max_batch"], len(group))
            group = []
        if group:
            # Leave the exception handler before freeing the failed call's cache.
            gc.collect()
            torch.cuda.empty_cache()
            if len(group) > 1:
                batch = len(group) // 2
                print(f"OOM: batch {len(group)} -> {batch} at {group[0]['id']}; retry", flush=True)
                continue
            row = group[0]
            print(f"OOM: batch 1 at {row['id']}; discarded", flush=True)
            emit(dict(id=row["id"], prompt_id=row["prompt_id"], lean_type="",
                      input_tokens=None, output_tokens=None, reason="gpu_oom"))
            reasons["gpu_oom"] += 1
        counts["sent"] = counts["received"] + reasons["gpu_oom"]
        counts["discarded"] = sum(reasons.values())
        print(f"{counts['sent']}/{len(rows)} · "
              f"{(clock() - started) / counts['sent']:.2f} s/request · "
              f"received={counts['received']} discarded={counts['discarded']}", flush=True)
    return {**counts, "unsent": len(rows) - counts["sent"], "reasons": dict(reasons),
            "status": "complete" if counts["sent"] == len(rows) else "deadline"}


def run_shard(data, batch=1, output=Path("/kaggle/working")):
    import torch

    started = perf_counter()
    output.mkdir(parents=True, exist_ok=True)
    rows, meta = data["rows"], data["meta"]
    model, tokenizer = load_model(meta)
    save_json(output / "meta.json", {**meta, "batch": batch, "request_ids": [row["id"] for row in rows]})
    with torch.inference_mode(), (output / "answers.jsonl").open("w", encoding="utf-8") as stream:
        counts = execute(rows, meta, model, tokenizer, batch, started + HOURS_8,
                         lambda row: write_row(stream, row))
    save_json(output / "run_summary.json", counts)


def longest_prompts(rows, tokenizer):
    texts = {}
    for row in rows:
        texts.setdefault(build_prompt(tokenizer, row["prompt"]), row)
    longest = sorted(texts, key=lambda text: len(tokenizer(text, add_special_tokens=False)["input_ids"]),
                     reverse=True)[:4]
    if len(longest) != 4:
        raise ValueError("Probe needs four distinct prompts")
    return [texts[text] for text in longest]


def run_probe(data, output=Path("/kaggle/working")):
    import torch

    output.mkdir(parents=True, exist_ok=True)
    meta = data["meta"]
    model, tokenizer = load_model(meta)
    rows = longest_prompts(data["rows"], tokenizer)
    devices = range(torch.cuda.device_count())
    report = {"request_ids": [row["id"] for row in rows]}
    with torch.inference_mode():
        # Initialize kernels before timing either configuration.
        warmup = {**meta, "generation_params": {**meta["generation_params"], "max_new_tokens": 1}}
        execute(rows[-1:], warmup, model, tokenizer, 1, float("inf"), lambda _: None)
        for batch in (1, 4):
            torch.cuda.empty_cache()
            for device in devices:
                torch.cuda.synchronize(device)
                torch.cuda.reset_peak_memory_stats(device)
            started = perf_counter()
            counts = execute(rows, meta, model, tokenizer, batch, started + HOURS_8, lambda _: None)
            for device in devices:
                torch.cuda.synchronize(device)
            report[f"batch_{batch}"] = {
                **counts, "seconds_per_request": (perf_counter() - started) / len(rows),
                "peak_allocated_bytes_per_gpu": [torch.cuda.max_memory_allocated(i) for i in devices],
                "peak_reserved_bytes_per_gpu": [torch.cuda.max_memory_reserved(i) for i in devices],
            }
    one, four = report["batch_1"], report["batch_4"]
    report["speedup"] = (one["seconds_per_request"] / four["seconds_per_request"]
                         if one["received"] == four["received"] == len(rows) else None)
    save_json(output / "probe.json", report)
    print(json.dumps(report, ensure_ascii=False), flush=True)
