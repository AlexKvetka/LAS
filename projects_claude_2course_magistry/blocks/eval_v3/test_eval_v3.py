"""Fixture tests for the eval v3 harness (acceptance: pytest green on a fixture).

The fixture is self-contained (tmp_path): two tasks in two modules, a fake
P50 package for vars, synthetic answers/lean/strict results. No real p49/p50
data is needed except design.load_tasks staying untouched -- every test
injects its own tasks.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import contexts  # noqa: E402
import collect as collect_mod  # noqa: E402
import stats as stats_mod  # noqa: E402
from triviality import scan  # noqa: E402


TASKS = [
    {"id": "fx:t1", "name": "Phys.Fx.t1", "module": "Phys.Fx.A", "file": "Physlib/Fx/A.lean",
     "docstring": "First task.", "lean_type": "∀ n : ℕ, n = n"},
    {"id": "fx:t2", "name": "Phys.Fx.t2", "module": "Phys.Fx.B", "file": "Physlib/Fx/B.lean",
     "docstring": "Second task.", "lean_type": "∀ n : ℕ, n + 0 = n"},
]

VARS_CONTEXTS = {
    "fx:t1": {"docstring": "First task.", "context": [{"name": "Phys.Fx.aux"}], "variables": ["(x : ℝ)"]},
}


@pytest.fixture()
def p50_package(tmp_path, monkeypatch):
    shard = tmp_path / "out/shards/p50-vars-1of1"
    shard.mkdir(parents=True)
    payload = {"rows": [{"id": "p50-01-vars-a1", "prompt_id": "pid1", "prompt": VARS_CONTEXTS["fx:t1"]}],
               "meta": {"variant": "vars"}}
    blob = json.dumps(payload, ensure_ascii=True)
    shard.joinpath("kernel_script.py").write_text(f"code\nINPUTS = json.loads({blob!r})\n", encoding="utf-8")
    (tmp_path / "out/plan.json").write_text(json.dumps(
        [{"id": "p50-01-vars-a1", "task_id": "fx:t1", "arm": "vars", "round": 1, "attempt": 1,
          "prompt_id": "pid1"}]), encoding="utf-8")
    (tmp_path / "out/shards/manifest.json").write_text(json.dumps(
        {"plain": {"order": [], "shards": {}}, "vars": {"order": ["p50-01-vars-a1"],
         "shards": {"p50-vars-1of1": {"p50-01-vars-a1": "pid1"}}}}), encoding="utf-8")
    monkeypatch.setattr(contexts, "P50", tmp_path)
    return tmp_path


def test_vars_contexts_from_p50(p50_package):
    built, counters = contexts.vars_contexts(TASKS)
    assert built == VARS_CONTEXTS
    assert counters["received"] == 1 and counters["accepted"] == 1 and counters["discarded"] == 0
    assert counters["omitted"] == ["fx:t2"]


def test_vars_rejects_rows_not_in_plan(p50_package):
    plan = json.loads((p50_package / "out/plan.json").read_text(encoding="utf-8"))
    plan[0]["prompt_id"] = "tampered"
    (p50_package / "out/plan.json").write_text(json.dumps(plan), encoding="utf-8")
    _, counters = contexts.vars_contexts(TASKS)
    assert counters["accepted"] == 0 and counters["discarded"] == 1
    assert counters["discarded_rows"][0]["reason"] == "plan_mismatch"


def test_gold_requires_materialised_file(tmp_path, monkeypatch):
    monkeypatch.setattr(contexts, "GOLD_PATH", tmp_path / "nope.json")
    with pytest.raises(ValueError, match="not materialised"):
        contexts.gold_contexts(TASKS)


def test_empty_contexts_cover_all_tasks():
    built = contexts.empty_contexts(TASKS)
    assert set(built) == {task["id"] for task in TASKS}
    assert all(ctx["context"] == [] for ctx in built.values())


def _manifest():
    return {"empty": {"order": ["a1", "a2"], "shards": {"s1": {"a1": "p1", "a2": "p2"}}}}


def test_collect_merges_and_counts(tmp_path, monkeypatch):
    monkeypatch.setattr(collect_mod, "HERE", tmp_path)
    results = tmp_path / "results"
    answers = [
        {"id": "a1", "prompt_id": "p1", "lean_type": "T", "input_tokens": 10, "output_tokens": 20},
        {"id": "a2", "prompt_id": "p2", "lean_type": "T", "input_tokens": 5, "output_tokens": None,
         "reason": "token_limit"},
    ]
    (results / "s1").mkdir(parents=True)
    (results / "s1/answers.jsonl").write_text(
        "".join(json.dumps(row) + "\n" for row in answers), encoding="utf-8")
    out = tmp_path / "out"
    counters = collect_mod.collect(_manifest(), results, out)
    assert counters["empty"] == {"planned": 2, "merged": 2, "received": 1, "discarded": 1,
                                 "discarded_by_reason": {"token_limit": 1}}
    merged = (out / "e3-empty/answers.jsonl").read_text(encoding="utf-8").splitlines()
    assert [json.loads(line)["id"] for line in merged] == ["a1", "a2"]


def test_collect_fails_on_missing_answer(tmp_path, monkeypatch):
    monkeypatch.setattr(collect_mod, "HERE", tmp_path)
    results = tmp_path / "results"
    (results / "s1").mkdir(parents=True)
    (results / "s1/answers.jsonl").write_text(
        json.dumps({"id": "a1", "prompt_id": "p1"}) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="missing 1 answers"):
        collect_mod.collect(_manifest(), results, tmp_path / "out")


def _write_stats_fixture(tmp_path, monkeypatch):
    root = tmp_path / "eval"
    (root / "shards").mkdir(parents=True)
    plan = [
        {"id": "e3-t1-empty-a1", "task_id": "fx:t1", "arm": "empty", "round": 1, "attempt": 1},
        {"id": "e3-t2-empty-a1", "task_id": "fx:t2", "arm": "empty", "round": 1, "attempt": 1},
    ]
    (root / "shards/plan.json").write_text(json.dumps(plan), encoding="utf-8")
    (root / "out").mkdir(parents=True)
    (root / "out/contexts-empty.json").write_text(json.dumps(
        contexts.empty_contexts(TASKS)), encoding="utf-8")
    answers = tmp_path / "answers/e3-empty"
    answers.mkdir(parents=True)
    rows = [
        {"id": "e3-t1-empty-a1", "prompt_id": "x", "lean_type": "T", "input_tokens": 10,
         "output_tokens": 30},
        {"id": "e3-t2-empty-a1", "prompt_id": "y", "lean_type": "T", "input_tokens": 20,
         "output_tokens": 40},
    ]
    answers.joinpath("answers.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows),
                                                 encoding="utf-8")
    monkeypatch.setattr(stats_mod, "HERE", root)
    monkeypatch.setattr(stats_mod, "OUT", root / "out")
    lean = {"results": [
        {"id": "e3-t1-empty-a1", "accepted": True, "errors": [],
         "forward": True, "backward": True, "equivalent": True, "reference_ok": True},
        {"id": "e3-t2-empty-a1", "accepted": False,
         "errors": ["Unknown identifier `LeviCivita`"], "forward": None, "backward": None,
         "equivalent": None, "reference_ok": None},
    ]}
    strict = {"results": [
        {"id": "e3-t1-empty-a1", "verdict": "эквивалентно"},
        {"id": "e3-t2-empty-a1", "verdict": "не установлено", "reason": "not_established"},
    ]}
    return lean, strict


def test_summarize_counters_journal_and_module_bootstrap(tmp_path, monkeypatch):
    lean, strict = _write_stats_fixture(tmp_path, monkeypatch)
    table, journal = stats_mod.summarize(tmp_path / "answers", TASKS, lean["results"] and
                                         {r["id"]: r for r in lean["results"]},
                                         {r["id"]: r for r in strict["results"]}, None,
                                         variants=("empty",), reps=100)
    row = table["empty"]
    assert row["planned"] == 2 and row["received"] == 2 and row["discarded"] == 0
    assert row["accepted"] == 1 and row["lean_checked"] == 2
    assert row["strict_equivalent"] == 1 and row["strict_checked"] == 2
    assert row["accepted_bootstrap"]["units"] == 2  # bootstrap clusters by module
    assert [j["attempt_id"] for j in journal] == ["e3-t1-empty-a1", "e3-t2-empty-a1"]
    assert journal[0]["module"] == "Phys.Fx.A"
    assert journal[1]["first_error_category"] == "unknown_identifier"
    assert journal[0]["trivial_reference"] is None
    assert row["triviality"]["unknown_no_source"] == 2


def test_summarize_fails_on_missing_planned_answer(tmp_path, monkeypatch):
    _write_stats_fixture(tmp_path, monkeypatch)
    answers = tmp_path / "answers/e3-empty/answers.jsonl"
    answers.write_text("", encoding="utf-8")
    with pytest.raises(ValueError, match="missing from"):
        stats_mod.summarize(tmp_path / "answers", TASKS, {}, {}, None, variants=("empty",))


def test_triviality_flag(tmp_path):
    src = tmp_path / "Physlib/Fx"
    src.mkdir(parents=True)
    src.joinpath("A.lean").write_text(
        "theorem t1 : 1 = 1 := by simp\n"
        "theorem t2 (h : 2 = 2) : 3 = 3 := by simp\n"
        "theorem t3 (n : ℕ) : n = n := by trivial\n"
        "theorem t4 : 4 = 4 := by\n  simp\n  trivial\n"
        "theorem t5 : 5 = 5 := by simp [Nat.add_comm]\n", encoding="utf-8")
    flags = scan(tmp_path)
    assert flags["t1"] is True       # simp, no hypotheses
    assert flags["t2"] is False      # hypothesis (h : 2 = 2)
    assert flags["t3"] is False      # (n : ℕ): binder not provably a type -> conservative "has hypothesis"
    assert flags["t4"] is False      # two tactics
    assert flags["t5"] is True       # simp with args, no hypotheses
