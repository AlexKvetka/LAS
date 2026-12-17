"""Repackage frozen P45 dev inputs without rebuilding their prompts."""

import argparse
import ast
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "p45/shards"
VARIANTS = ("header", "gold_header", "gold_body", "gold_usage", "gold_all")


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def local_output(path):
    path = path.resolve()
    if not path.is_relative_to(HERE):
        raise ValueError(f"Output must be inside {HERE}: {path}")
    return path


def positive(value):
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return number


def load_variant(variant):
    folder = SOURCE / variant
    code, payload = (folder / "kernel_script.py").read_text(encoding="utf-8").rsplit("\nP45_INPUTS = ", 1)
    call = ast.parse(payload.splitlines()[0], mode="eval").body
    data = json.loads(ast.literal_eval(call.args[0]))
    # Retain the P45 renderer, model loader and answer parser, without its runners.
    unused = {"translation_groups", "generate_batch", "run", "longest_first", "run_shard"}
    tree = ast.parse(code)
    drop = [(node.lineno, node.end_lineno) for node in tree.body
            if getattr(node, "name", None) in unused]
    shared = "".join(line for i, line in enumerate(code.splitlines(keepends=True), 1)
                     if not any(start <= i <= end for start, end in drop))
    metadata = json.loads((folder / "kernel-metadata.json").read_text(encoding="utf-8"))
    return shared, data, metadata


def split(data, parts=1, screen=False):
    tasks = list(dict.fromkeys(row["task_id"] for row in data["prompts"]))
    rows = [row for row in data["prompts"] if not screen or row["attempt"] == 1]
    if not 1 <= parts <= len(tasks):
        raise ValueError(f"parts must be between 1 and {len(tasks)}")
    if screen and (len(rows) != len(tasks) or {row["task_id"] for row in rows} != set(tasks)):
        raise ValueError("Expected exactly one first attempt per task")
    owner = {task: i % parts for i, task in enumerate(tasks)}
    groups = [[row for row in rows if owner[row["task_id"]] == i] for i in range(parts)]
    return rows, groups


def payload(data, rows):
    meta = data["meta"]
    return {"rows": [{**row, "prompt": data["contexts"][row["task_id"]]}
                     for row in rows],
            "meta": {**meta, "seeds": {row["id"]: meta["seeds"][row["id"]] for row in rows}}}


def package(out, slug, code, data, metadata, batch, probe=False):
    folder = local_output(out / slug)
    folder.mkdir(parents=True, exist_ok=True)
    blob = json.dumps(data, ensure_ascii=True, separators=(",", ":"))
    call = "run_probe(INPUTS)" if probe else f"run_shard(INPUTS, batch={batch})"
    local_output(folder / "kernel_script.py").write_text(
        f"{code}\nINPUTS = json.loads({blob!r})\n\nif __name__ == '__main__':\n    {call}\n",
        encoding="utf-8")
    write_json(local_output(folder / "kernel-metadata.json"),
               {**metadata, "id": f"OWNER/{slug}", "title": slug})


def build(out, variants, parts=1, screen=False, batch=1, probe=False):
    out = local_output(out)
    runtime = (HERE / "runtime.py").read_text(encoding="utf-8")
    manifest = {}
    candidates = {"rows": [], "meta": {}}
    for variant in variants:
        shared, data, metadata = load_variant(variant)
        if probe:
            first, _ = split(data, screen=True)
            projected = payload(data, first)
            seeds = {**candidates["meta"].get("seeds", {}), **projected["meta"]["seeds"]}
            candidates["rows"].extend(projected["rows"])
            candidates["meta"] = {**projected["meta"], "seeds": seeds}
            continue
        ordered, groups = split(data, parts, screen)
        shards = {}
        for k, rows in enumerate(groups, 1):
            slug = f"{variant}-{k}of{parts}"
            package(out, slug, shared + runtime, payload(data, rows), metadata, batch)
            shards[slug] = {row["id"]: row["prompt_id"] for row in rows}
        manifest[variant] = {"order": [row["id"] for row in ordered], "shards": shards}
        print(f"{variant}: tasks={len({r['task_id'] for r in ordered})} "
              f"planned={len(ordered)} parts={[len(g) for g in groups]}")
    if probe:
        package(out, "p47-probe", shared + runtime, candidates, metadata, 4, probe=True)
        print(f"p47-probe: candidates={len(candidates['rows'])} planned=4 batches=1,4")
    else:
        write_json(local_output(out / "manifest.json"), manifest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=VARIANTS, action="append")
    parser.add_argument("--parts", type=positive, default=1)
    parser.add_argument("--screen", action="store_true")
    parser.add_argument("--batch", type=positive, default=1)
    parser.add_argument("--probe", action="store_true")
    parser.add_argument("--out", type=Path, default=HERE / "shards")
    args = parser.parse_args()
    try:
        build(args.out, args.variant or VARIANTS, args.parts, args.screen, args.batch, args.probe)
    except ValueError as error:
        parser.error(str(error))
