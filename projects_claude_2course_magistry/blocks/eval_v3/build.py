"""Build eval v3 prompts and package p47-format generation shards (batch=1).

Prompt rows, rendering and shard packaging reuse the frozen P47 machinery
(read-only import, the same way P50 does): the 'header' variant renderer plus
the P50 variable-declaration patch. Generation params stay exactly as frozen
in P45/P47 (temperature 0.6, top_p 0.95, max_new_tokens 6144).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from design import (ATTEMPTS, BLOCKS, HERE, OUT, P11, SHARDS, VARIANTS, load_module, load_tasks,
                    p11, seed_for, write_json)
from contexts import build_contexts

p47 = load_module("p47/build.py")


def render_code() -> str:
    """P47 'header' renderer + the P50 variables patch (both frozen, read-only)."""
    shared, _, _ = p47.load_variant("header")
    marker = '    problem.extend(header_lines(prompt))'
    if shared.count(marker) != 1:
        raise ValueError("P45/P47 prompt renderer changed")
    return shared.replace(marker, marker + '''
    if prompt.get("variables"):
        problem.extend(["Variable and instance declarations:", *prompt["variables"]])''')


def make_rows(tasks: list[dict], contexts: dict[str, dict], variant: str) -> list[dict]:
    rows = []
    for task in tasks:
        context = contexts.get(task["id"])
        if context is None:
            continue  # omissions are counted by build_contexts, never silent
        for attempt in range(1, ATTEMPTS + 1):
            row = {"id": f"e3-{task['id'].split(':')[-1]}-{variant}-a{attempt}",
                   "task_id": task["id"], "arm": variant, "round": 1, "attempt": attempt}
            rows.append({**row, "prompt_id": p11.digest({**row, "prompt": context})})
    return rows


def build(out: Path = SHARDS, variants: tuple[str, ...] = VARIANTS, parts: int = 1,
          tasks: list[dict] | None = None) -> dict:
    tasks = tasks if tasks is not None else load_tasks()
    _, baseline, metadata = p47.load_variant("header")
    meta = baseline["meta"]
    if meta["generation_params"]["max_new_tokens"] != 6144:
        raise ValueError("Unexpected frozen token limit")
    metadata["enable_internet"] = True  # the pinned revision is fetched on Kaggle, as in P45/P50
    runtime = (BLOCKS / "p47/runtime.py").read_text(encoding="utf-8")

    built_contexts, counters = build_contexts(tasks, variants)
    write_json(OUT / "context_counters.json", counters)
    for variant in variants:
        write_json(OUT / f"contexts-{variant}.json", built_contexts[variant])

    manifest, plan = {}, []
    p47.HERE = HERE  # local_output guard: shards must live inside eval_v3
    for variant in variants:
        contexts = built_contexts[variant]
        rows = make_rows(tasks, contexts, variant)
        data = {"prompts": rows,
                "contexts": contexts,
                "meta": {**meta, "variant": variant,
                         "seeds": {row["id"]: seed_for(row) for row in rows}}}
        ordered, groups = p47.split(data, parts=parts)
        shards = {}
        for k, group in enumerate(groups, 1):
            slug = f"e3-{variant}-{k}of{len(groups)}"
            p47.package(out / "shards", slug, render_code() + runtime, p47.payload(data, group),
                        metadata, batch=1)
            shards[slug] = {row["id"]: row["prompt_id"] for row in group}
        manifest[variant] = {"order": [row["id"] for row in ordered], "shards": shards}
        plan.extend({k: v for k, v in row.items() if k != "prompt"} | {"prompt_id": row["prompt_id"]}
                    for row in ordered)
        task_count = len({row["task_id"] for row in ordered})
        print(f"{variant}: tasks={task_count} planned={len(ordered)} parts={[len(g) for g in groups]}")
    write_json(out / "shards/manifest.json", manifest)
    write_json(out / "plan.json", plan)
    print(json.dumps({"received": counters["received"], "accepted": counters["accepted"],
                      "discarded": counters["discarded"], "omitted": counters["omitted"],
                      "sent": 0}, ensure_ascii=False))
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variants", nargs="*", choices=VARIANTS, default=list(VARIANTS))
    parser.add_argument("--parts", type=int, default=1)
    args = parser.parse_args()
    build(variants=tuple(args.variants), parts=args.parts)
