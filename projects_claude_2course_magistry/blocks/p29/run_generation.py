"""P29 scheduling and probe gate, appended to the unchanged P31 kernel code."""


def generation_main(data, mode, source, output=Path("/kaggle/working"), inputs=Path("/kaggle/input")):
    import torch
    from transformers import set_seed

    started = perf_counter()
    code = source.read_bytes().split(b"\n# P29 frozen inputs\n", 1)[0]
    identity = {"code_sha256": sha256(code), "full_inputs_sha256": payload_sha(data)}
    receipt = None
    if mode == "full":
        try:
            receipt = probe_receipt(inputs, identity)
        except RuntimeError as error:
            raise RuntimeError("Attach probe_success.json from this P29 build") from error
    output.mkdir(parents=True, exist_ok=True)
    if mode == "probe":
        (output / RECEIPT).unlink(missing_ok=True)

    meta = {**data["meta"]}
    rows = [{**row, "prompt": data["contexts"][row["task_id"]][row["arm"]]}
            for row in data["prompts"]]
    model, tokenizer = load_model(meta)
    profile = {key: meta[key] for key in ("dtype", "accelerators")}
    if receipt and receipt["profile"] != profile:
        raise RuntimeError("Use the GPU and dtype validated by the P29 probe")
    if mode == "probe":
        candidates = [r for r in rows if r["attempt"] == 1]
        rows = sorted(candidates, key=lambda r: len(tokenizer(
            build_prompt(tokenizer, r["prompt"]), add_special_tokens=False)["input_ids"]), reverse=True)[:2]
    save_json(output / "meta.json", {**meta, **identity, "mode": mode,
                                   "request_ids": [r["id"] for r in rows]})
    with torch.inference_mode():
        counts, results = execute(rows, output, meta, model, tokenizer, perf_counter,
                                  started + 7 * 3600, set_seed, torch.cuda.OutOfMemoryError)
    if mode == "probe":
        if counts["received"] != 2 or counts["discarded"] or not all(r["output_tokens"] for r in results):
            raise RuntimeError("P29 probe did not return two usable translations")
        save_json(output / RECEIPT, {**counts, "status": "success", "identity": identity,
                                    "profile": profile, "results": results})
