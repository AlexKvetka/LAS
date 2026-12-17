#!/usr/bin/env python3
"""repair_demo.py — сквозной прогон контура ремонта на eval-семействах SPIKE-набора.

Prover здесь скриптованный (демо-проводка, не LLM): первая попытка возвращает
повреждённый draft, вторая — эталон. Проверка — через SpikeOracle (результаты
run3, реальные диагностики Lean как feedback). Сравниваются best_of_n и
feedback_loop при равном бюджете вызовов; траектории пишутся в trajectory.jsonl.

Реальный LLM-prover подключается заменой make_prover() — интерфейс тот же:
callable(prompt: str) -> draft proof.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).parent
sys.path.insert(0, str(ROOT.parents[3] / "tools"))   # tools/las_repair_loop.py
sys.path.insert(0, str(ROOT))

from las_repair_loop import run_repair          # noqa: E402
from oracle import SpikeOracle                  # noqa: E402


def make_prover(draft_bad: str, draft_good: str):
    state = {"n": 0}

    def prover(prompt: str) -> str:
        state["n"] += 1
        if state["n"] == 1:
            return draft_bad
        return draft_good
    return prover


def main():
    orc = SpikeOracle(ROOT).load_results("run3/out/results.json")
    targets = orc.repair_targets(split="eval")
    assert targets, "run3/out/results.json не загружен — сначала las_run.py fetch run3"

    traj = ROOT / "trajectory_demo.jsonl"
    traj.unlink(missing_ok=True)

    summary = []
    for t in targets:
        base = t["task_id"][:-4] + "_OK"
        good = orc.by_id[base]["proof"]

        r1 = run_repair(t["task_id"], t["statement"],
                        make_prover(t["draft"], good), orc.verify,
                        mode="best_of_n", n=2, max_calls=2, trajectory=traj)
        r2 = run_repair(t["task_id"], t["statement"],
                        make_prover(t["draft"], good), orc.verify,
                        mode="feedback_loop", max_calls=2, trajectory=traj)
        summary.append({"task_id": t["task_id"],
                        "best_of_n": {"ok": r1.ok, "used": r1.budget_used},
                        "feedback_loop": {"ok": r2.ok, "used": r2.budget_used}})

    n = len(summary)
    ok1 = sum(1 for s in summary if s["best_of_n"]["ok"])
    ok2 = sum(1 for s in summary if s["feedback_loop"]["ok"])
    eq = all(s["best_of_n"]["used"] == s["feedback_loop"]["used"] for s in summary)
    print(f"targets: {n} (eval-семейства)")
    print(f"best_of_n ok:     {ok1}/{n}")
    print(f"feedback_loop ok: {ok2}/{n}")
    print(f"бюджет вызовов равен: {eq}")
    (ROOT / "repair_demo_summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=1))
    print(f"trajectory -> {traj}")


if __name__ == "__main__":
    main()
