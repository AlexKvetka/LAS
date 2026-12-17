"""Repeat the P31 'empty' evaluation through the eval v3 stats core.

Acceptance: re-evaluating P31's existing dev artifacts (same seeds, same
answers, same Lean/P28 results) reproduces the published empty = 8/80.
P31 plan rows (blocks/p31/shards/design.json) and observed answers
(blocks/p31/out/observed.json) are converted into the eval v3 plan/answers
layout in a scratch directory, then stats.summarize does the counting.
Bootstrap unit falls back to the task itself when no module is known (P31
dev task ids are anonymous d01..d20).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent
P31 = BLOCKS / "p31"
sys.path.insert(0, str(HERE))

from design import p11, write_json  # noqa: E402
import stats as stats_mod  # noqa: E402


def convert(scratch: Path) -> tuple[list[dict], Path]:
    design = p11.read_json(P31 / "shards/design.json")
    prompts = design["prompts"]
    observed = p11.read_json(P31 / "out/observed.json")
    rows = [row for row in observed["rows"] if row["variant"] == "empty"]
    if len(rows) != 80:
        raise ValueError(f"Expected 80 P31-empty observed rows, got {len(rows)}")
    root = scratch / "p31_repeat"
    (root / "shards").mkdir(parents=True, exist_ok=True)
    plan = [{k: v for k, v in prompt.items() if k != "prompt"} for prompt in prompts
            if prompt["arm"] == "empty"]
    if len(plan) != 80:
        raise ValueError(f"Expected 80 P31-empty planned prompts, got {len(plan)}")
    write_json(root / "shards/plan.json", plan)
    answers = root / "answers/e3-empty"
    answers.mkdir(parents=True, exist_ok=True)
    order = {row["id"]: row for row in rows}
    answers.joinpath("answers.jsonl").write_text(
        "".join(json.dumps(order[row["id"]], ensure_ascii=False) + "\n" for row in plan),
        encoding="utf-8")
    tasks = [{"id": task_id, "module": task_id} for task_id in observed["tasks"]]
    return tasks, root


def main() -> dict:
    tasks, root = convert(HERE / "out" / "p31_repeat")
    lean_rows = p11.read_json(P31 / "out/run-p31-eval-lean/out/results.json")["results"]
    strict_rows = p11.read_json(P31 / "out/run-p31-eval-strict/out/summary.json")["results"]
    lean = {row["id"]: row for row in lean_rows}
    strict = {row["id"]: row for row in strict_rows}
    original_here, original_out = stats_mod.HERE, stats_mod.OUT
    stats_mod.HERE, stats_mod.OUT = root, root / "out"
    try:
        table, journal = stats_mod.summarize(root / "answers", tasks, lean, strict, None,
                                             variants=("empty",))
    finally:
        stats_mod.HERE, stats_mod.OUT = original_here, original_out
    row = table["empty"]
    write_json(HERE / "out" / "p31_repeat" / "table.json", table)
    print(json.dumps({k: row[k] for k in ("planned", "sent", "received", "discarded",
                                          "accepted", "lean_checked", "strict_equivalent",
                                          "strict_checked")}, ensure_ascii=False))
    if not (row["accepted"] == 8 and row["lean_checked"] == 80):
        raise SystemExit(f"P31-empty repeat mismatch: expected 8/80, got "
                         f"{row['accepted']}/{row['lean_checked']}")
    print("P31-empty repeat OK: 8/80 reproduced through the eval v3 stats core.")
    return table


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    main()
