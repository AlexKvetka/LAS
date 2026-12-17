"""Appended to the unchanged P31 kernel. Run only after a matching P39 probe."""

HOURS_4 = 4 * 3600


def prompt_sizes(tokenizer, rows):
    measurements = []
    for row in rows:
        prompt = build_prompt(tokenizer, row["prompt"])
        measurements.append({
            "id": row["id"], "arm": row["arm"], "characters": len(prompt),
            "tokens": len(tokenizer(prompt, add_special_tokens=False)["input_ids"]),
        })
    return measurements


def longest_by_arm(measurements):
    return {
        arm: max((r for r in measurements if r["arm"] == arm), key=lambda r: (r["tokens"], r["id"]))
        for arm in sorted({r["arm"] for r in measurements})
    }


def matching_probe(inputs, identity):
    for path in sorted(inputs.rglob(RECEIPT)):
        try:
            receipt = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if (isinstance(receipt, dict) and receipt.get("status") == "success"
                and receipt.get("identity") == identity
                and receipt.get("planned") == receipt.get("sent") == receipt.get("received") == 2
                and receipt.get("discarded") == 0):
            return receipt
    raise RuntimeError("Attach a successful korol2000bc/p39-probe receipt for this code and design")


def p39_main(data, mode, source, output=Path("/kaggle/working"), inputs=Path("/kaggle/input")):
    started = perf_counter()
    code = source.read_bytes().split(b"\n# P39 frozen inputs\n", 1)[0]
    identity = {"code_sha256": sha256(code), "inputs_sha256": payload_sha(data)}
    receipt = matching_probe(inputs, identity) if mode == "full" else None
    output.mkdir(parents=True, exist_ok=True)
    if mode == "probe":
        (output / RECEIPT).unlink(missing_ok=True)

    import torch
    from transformers import set_seed

    meta = dict(data["meta"])
    rows = [{**row, "prompt": data["contexts"][row["task_id"]][row["arm"]]}
            for row in data["prompts"]]
    model, tokenizer = load_model(meta)
    profile = {k: meta[k] for k in ("dtype", "accelerators")}
    first = [r for r in rows if r["attempt"] == 1]
    measurements = prompt_sizes(tokenizer, first)
    plans = longest_by_arm(measurements)
    if receipt:
        expected = {r["id"]: r["tokens"] for r in plans.values()}
        results = receipt.get("results", [])
        if (receipt.get("profile") != profile or len(results) != len(expected)
                or {r["id"]: r["input_tokens"] for r in results} != expected
                or not all(r.get("lean_type") and r.get("output_tokens") and not r.get("reason")
                           for r in results)):
            raise RuntimeError("P39 probe must cover the longest prompt of each arm with this GPU profile")
    if mode == "probe":
        baseline = [{"id": task, "arm": "gold50", "prompt": prompt}
                    for task, prompt in data["p31_gold50"].items()]
        comparison = {
            "p31_gold50": prompt_sizes(tokenizer, baseline), "p39": measurements,
        }
        save_json(output / "prompt_sizes.json", comparison)
        # Omit the comparators from generation. Only the two P39 requests are sent.
        wanted = {r["id"] for r in plans.values()}
        rows = [r for r in first if r["id"] in wanted]
    save_json(output / "meta.json", {**meta, **identity, "mode": mode,
                                    "request_ids": [r["id"] for r in rows]})
    with torch.inference_mode():
        counts, results = execute(rows, output, meta, model, tokenizer, perf_counter,
                                  started + HOURS_4, set_seed, torch.cuda.OutOfMemoryError)
    if mode == "probe":
        if (counts["received"] != 2 or counts["discarded"]
                or not all(r.get("output_tokens") and r["lean_type"] for r in results)):
            raise RuntimeError("P39 probe did not produce two usable translations")
        save_json(output / RECEIPT, {**counts, "status": "success", "identity": identity,
                                     "profile": profile, "results": results})
