#!/usr/bin/env python3
"""Блок 3 по контракту: stdin {step_id, text, symbols} -> stdout {step_id, context}. BM25 + добор из p38.
Из symbols в запрос идут пары «symbol lean_type» с непустым lean_type (замер: REPORT.md); meaning не измерялся. Режим embeddings требует готовых векторов и здесь не подключён."""
import argparse
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "p38"))
from p38 import load_index, make_pipeline, p27  # noqa: E402


def target(step_id):
    """Имя объявления в `source:имя/шаг`, чтобы целевая теорема не попала в свой контекст."""
    return step_id.removeprefix("source:").partition("/")[0]


def addition(symbols):
    return " ".join(f"{s['symbol']} {s['lean_type']}" for s in symbols or () if s.get("lean_type"))


def run(rows, pipeline, top_k=20, max_chars=12_000):
    for row in rows:
        step_id, text = row.get("step_id"), row.get("text")
        if row.get("status") == "abstain" or not isinstance(text, str) or not text.strip():
            yield {"step_id": step_id, "status": "abstain", "reason": row.get("reason") or "empty_text"}
            continue
        name = target(step_id)
        # Как в замере: маскируется только описание, добавка идёт как есть.
        query = f"{p27.mask(text.strip())} {addition(row.get('symbols'))}".strip()
        ranking, reason = pipeline.search([(name, query)], top_k)[0]
        context = pipeline.context(name, ranking, max_chars, reason)["context"]
        if context:
            yield {"step_id": step_id, "context": context}
        else:
            yield {"step_id": step_id, "status": "abstain", "reason": reason or "empty_context"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", type=Path, help="PhysKG вместо графа из дампа Lean")
    args = parser.parse_args()
    pipeline = make_pipeline(load_index(args.graph), "bm25")
    rows = [json.loads(line) for line in sys.stdin if line.strip()]
    accepted = 0
    out = list(run(rows, pipeline))
    for result in out:
        accepted += "context" in result
        print(json.dumps(result, ensure_ascii=False))
    reasons = {}
    for result in out:
        if "reason" in result:
            reasons[result["reason"]] = reasons.get(result["reason"], 0) + 1
    print(json.dumps({"received": len(rows), "accepted": accepted, "discarded": reasons}), file=sys.stderr)


if __name__ == "__main__":
    main()
