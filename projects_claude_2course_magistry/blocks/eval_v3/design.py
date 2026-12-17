"""Eval v3 design constants and task loading.

E2/E3 harness for the 84 P49-main tasks: context variants (empty/gold/vars),
p47-format shards (batch=1), answer collection, module-level bootstrap stats,
triviality flag, usefulness-journal fields.

Write mode: everything this harness produces lives under blocks/eval_v3/.
Neighbouring blocks are read-only (executed templates from p47, data from
p49/p50), ~/.env and splits.json test modules stay untouched.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent
P11 = BLOCKS / "p11"
P49 = BLOCKS / "p49"
P50 = BLOCKS / "p50"
OUT = HERE / "out"
SHARDS = HERE / "shards"

VARIANTS = ("empty", "gold", "vars")
ATTEMPTS = 2  # E2: 84 tasks × 3 variants × 2 attempts = 504 answers
REPS = 10000
BOOTSTRAP_SEED = 42

sys.path.insert(0, str(P11))
import p11  # noqa: E402
from stepfun.make import seed_for  # noqa: E402


def load_module(relative: str):
    """Execute a sibling block script read-only, the way p50 loads p47."""
    path = BLOCKS / relative
    spec = importlib.util.spec_from_file_location(path.parent.name + "_" + path.stem, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def write_json(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_tasks() -> list[dict]:
    """The 84 P49-main tasks with the module field (no splits.json involved)."""
    rows = p11.read_jsonl(P49 / "tasks_v2_main.jsonl")
    required = {"id", "name", "module", "file", "docstring", "lean_type"}
    if len(rows) != 84 or any(not required <= set(row) for row in rows):
        raise ValueError(f"Expected 84 P49-main tasks, got {len(rows)}")
    if len({row["id"] for row in rows}) != len(rows):
        raise ValueError("Duplicate task ids in tasks_v2_main.jsonl")
    return rows


def modules_of(tasks: list[dict]) -> dict[str, str]:
    return {task["id"]: task["module"] for task in tasks}
