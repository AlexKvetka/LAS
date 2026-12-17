"""Context sources for eval v3: empty / gold / vars.

- empty: docstring only, no context (P31 'empty' arm semantics).
- vars: taken from the P50 package (acceptance: P50 tasks.json and its
  plain/vars variants are the source of the 'vars' contexts). P50 covers a
  40-task subset of the 84 P49-main tasks; the remaining tasks are reported
  as omitted by the caller, never silently dropped.
- gold: pluggable provider -- reads blocks/eval_v3/gold_contexts.json
  ({task_id: {"docstring": ..., "context": [...]}}) when the main zone
  materialises gold contexts (E1/T3 territory). Requesting gold without the
  file is an explicit error, not a silent fallback.

Every returned context carries "context_ids": stable identifiers of its
entries, journaled per attempt so usefulness analysis can trace which
context items were shown.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path

from design import BLOCKS, P50, HERE, p11

GOLD_PATH = HERE / "gold_contexts.json"


def context_ids(context: dict) -> list[str]:
    ids = [entry.get("name", "") for entry in context.get("context", [])]
    variables = context.get("variables") or []
    return [*ids, *(f"Variable: {decl}" for decl in variables)]


def check_context(task_id: str, context: dict, require_variables=False) -> dict:
    doc = context.get("docstring")
    entries = context.get("context")
    if not isinstance(doc, str) or not doc.strip() or not isinstance(entries, list):
        raise ValueError(f"Malformed context for {task_id}")
    variables = context.get("variables")
    if require_variables and not (isinstance(variables, list) and variables):
        raise ValueError(f"Expected variables in vars context for {task_id}")
    return {"docstring": doc, "context": entries, **({"variables": variables} if variables else {})}


def empty_contexts(tasks: list[dict]) -> dict[str, dict]:
    return {task["id"]: {"docstring": task["docstring"], "context": []} for task in tasks}


def gold_contexts(tasks: list[dict]) -> dict[str, dict]:
    if not GOLD_PATH.is_file():
        raise ValueError(
            f"Gold contexts not materialised yet ({GOLD_PATH}). "
            "Gold is produced by the E1/T3 line; create the file before requesting variant 'gold'."
        )
    raw = json.loads(GOLD_PATH.read_text(encoding="utf-8"))
    expected = {task["id"] for task in tasks}
    if set(raw) != expected:
        missing = expected - set(raw)
        extra = set(raw) - expected
        raise ValueError(f"Gold contexts do not cover the 84 tasks: missing {len(missing)}, extra {len(extra)}")
    return {task_id: check_context(task_id, context) for task_id, context in raw.items()}


def _load_p50_payload(shard_file: Path) -> dict:
    code, payload = shard_file.read_text(encoding="utf-8").rsplit("\nINPUTS = ", 1)
    call = ast.parse(payload.splitlines()[0], mode="eval").body
    return json.loads(ast.literal_eval(call.args[0]))


def vars_contexts(tasks: list[dict]) -> tuple[dict[str, dict], dict]:
    """vars contexts from the frozen P50 shards, with omission accounting.

    Returns (contexts, counters); contexts only covers tasks present in P50.
    P50 shard rows carry no task_id (lineage stays in the local plan), so the
    row -> task mapping is restored through p50/out/plan.json.
    """
    plan_rows = {row["id"]: row for row in p11.read_json(P50 / "out/plan.json")}
    manifest = p11.read_json(P50 / "out/shards/manifest.json")
    contexts, received, accepted, discarded = {}, 0, 0, []
    for arm, plan in manifest.items():
        if arm != "vars":
            continue
        for slug in plan["shards"]:
            payload = _load_p50_payload(P50 / "out/shards" / slug / "kernel_script.py")
            for row in payload["rows"]:
                received += 1
                planned = plan_rows.get(row["id"])
                if planned is None or planned["prompt_id"] != row["prompt_id"]:
                    discarded.append({"id": row["id"], "reason": "plan_mismatch"})
                    continue
                task_id = planned["task_id"]
                prompt = row["prompt"]
                try:
                    contexts[task_id] = check_context(task_id, prompt, require_variables=True)
                except ValueError as error:
                    discarded.append({"id": row["id"], "reason": str(error)})
                    continue
                accepted += 1
    counters = {"received": received, "accepted": accepted, "discarded": len(discarded),
                "discarded_rows": discarded,
                "omitted": sorted({task["id"] for task in tasks} - set(contexts))}
    return contexts, counters


def build_contexts(tasks: list[dict], variants: tuple[str, ...]) -> tuple[dict[str, dict[str, dict]], dict]:
    """variant -> task_id -> context, plus build counters (no silent losses)."""
    built, counters = {}, {"received": 0, "accepted": 0, "discarded": 0, "omitted": 0,
                           "by_variant": {}}
    for variant in variants:
        if variant == "empty":
            contexts = empty_contexts(tasks)
            variant_counters = {"source": "docstring", "received": len(tasks),
                                "accepted": len(contexts), "discarded": 0,
                                "omitted": sorted({t["id"] for t in tasks} - set(contexts))}
        elif variant == "vars":
            contexts, variant_counters = vars_contexts(tasks)
            variant_counters["source"] = str(P50.relative_to(BLOCKS))
        elif variant == "gold":
            contexts = gold_contexts(tasks)
            variant_counters = {"source": str(GOLD_PATH), "received": len(tasks),
                                "accepted": len(contexts), "discarded": 0,
                                "omitted": sorted({t["id"] for t in tasks} - set(contexts))}
        else:
            raise ValueError(f"Unknown variant: {variant}")
        built[variant] = contexts
        counters["by_variant"][variant] = variant_counters
        counters["received"] += variant_counters["received"]
        counters["accepted"] += len(contexts)
        counters["discarded"] += variant_counters["discarded"]
        counters["omitted"] += len(variant_counters["omitted"])
    return built, counters
