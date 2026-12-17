#!/usr/bin/env python3
"""run_real_experiment.py — сравнение best_of_n vs feedback_loop (LAS-064, День 3–4).

Два eval-набора:
  - spike eval-семейства: spike_repair_2026_12_15 (32 BAD-цели, oracle verify);
  - реальные ошибки: b2_error_corpus_2026_12_15/repair_eval_targets.json
    (verify = «unknown draft → нужен прогон»; для оценки без Kaggle используйте
    --dry-run: вердикт только на точном совпадении с известными proof).

Равный бюджет: max_calls одинаковый у обоих режимов (см. test в las_repair_loop).

Перед реальным прогоном заполнить FREEZE_PROTOCOL.md (модель, ключ, параметры).
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

SPIKE = Path(__file__).resolve().parent
LAS = SPIKE.parent
sys.path.insert(0, str(LAS.parents[2] / "tools"))   # repo tools/: las_v2 -> agent_formalized_tasks -> thesis -> repo
sys.path.insert(0, str(LAS / "b2_error_corpus_2026_12_15"))

from las_prover_adapters import get_prover          # noqa: E402
from las_repair_loop import run_repair              # noqa: E402
from oracle import SpikeOracle                      # noqa: E402


def load_targets(oracle):
    targets = [{"task_id": t["task_id"], "statement": t["statement"],
                "draft": t["draft"], "origin": "spike_eval"}
               for t in oracle.repair_targets(split="eval")]
    p = LAS / "b2_error_corpus_2026_12_15" / "repair_eval_targets.json"
    if p.exists():
        for t in json.loads(p.read_text()):
            targets.append({"task_id": "real__" + t["task_id"],
                            "statement": t["statement"],
                            "draft": t["original_answer"], "origin": "real_b2"})
    return targets


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", choices=("scripted", "openai", "anthropic"),
                    default="scripted")
    ap.add_argument("--max-calls", type=int, default=2)
    ap.add_argument("--n", type=int, default=2, help="попыток best_of_n")
    ap.add_argument("--limit", type=int, default=0, help="ограничить число целей (smoke)")
    ap.add_argument("--trajectory", default=str(SPIKE / "trajectory_real.jsonl"))
    ap.add_argument("--out", default=str(SPIKE / "real_experiment_summary.json"))
    ap.add_argument("--drafts", default=None,
                    help="JSON-файл с последовательностью drafts для scripted-режима")
    args = ap.parse_args()

    oracle = SpikeOracle(SPIKE).load_results("run3/out/results.json")
    targets = load_targets(oracle)
    if args.limit:
        targets = targets[: args.limit]

    if args.kind == "scripted":
        drafts = json.loads(Path(args.drafts).read_text()) if args.drafts else ["draft-a", "draft-b"]
        prover = get_prover("scripted", drafts=drafts)
    else:
        prover = get_prover(args.kind)

    def verify(task_id, statement, draft):
        if task_id.startswith("real__"):
            return {"ok": False, "error": "unknown draft: verdict requires a Lean run"}
        return oracle.verify(task_id, statement, draft)

    Path(args.trajectory).unlink(missing_ok=True)
    summary = []
    for t in targets:
        r1 = run_repair(t["task_id"], t["statement"], prover, verify,
                        mode="best_of_n", n=args.n, max_calls=args.max_calls,
                        trajectory=args.trajectory)
        r2 = run_repair(t["task_id"], t["statement"], prover, verify,
                        mode="feedback_loop", max_calls=args.max_calls,
                        trajectory=args.trajectory)
        summary.append({"task_id": t["task_id"], "origin": t["origin"],
                        "best_of_n": {"ok": r1.ok, "used": r1.budget_used},
                        "feedback_loop": {"ok": r2.ok, "used": r2.budget_used}})
    usage = getattr(prover, "usage", None)
    Path(args.out).write_text(json.dumps(
        {"summary": summary,
         "usage": usage.to_dict() if usage else None}, ensure_ascii=False, indent=1))
    ok1 = sum(1 for s in summary if s["best_of_n"]["ok"])
    ok2 = sum(1 for s in summary if s["feedback_loop"]["ok"])
    print(f"targets: {len(summary)}; best_of_n ok: {ok1}; feedback_loop ok: {ok2}")
    print(f"summary -> {args.out}")


if __name__ == "__main__":
    main()
