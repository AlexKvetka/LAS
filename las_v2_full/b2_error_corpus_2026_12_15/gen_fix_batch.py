#!/usr/bin/env python3
"""gen_fix_batch.py — детерминированная попытка автоисправления для SPIKE-гейта.

Для каждой карточки корпуса без проверенного фикса (но с сохранённым statement)
создаёт задачу с портфелем тактик первого порядка. Результат прогона Kaggle
превращает прошедшие задачи в подтверждённые исправления (merge_fix_results.py).

Портфель сознательно слабее модельного ремонта: это детерминированный фильтр
«ошибка переживает дешёвые исправления», который требует LAS-064.
"""
import json
from pathlib import Path

HERE = Path(__file__).parent
LAS = HERE.parent

PORTFOLIO = ("first\n"
             "  | simp\n"
             "  | aesop\n"
             "  | norm_num\n"
             "  | omega\n"
             "  | ring\n"
             "  | nlinarith\n"
             "  | tauto\n"
             "  | (simp_all)\n"
             "  | (intro; simp_all)\n"
             "  | (intro; aesop)")

DEFAULT_HEADER = "import Mathlib\n"


def source_header(card):
    src = card["source"]
    p = LAS / src / "tasks.json"
    try:
        d = json.loads(p.read_text())
    except OSError:
        return DEFAULT_HEADER
    tasks = d["tasks"] if isinstance(d, dict) else d
    for t in tasks:
        if t.get("id") == card["id"] and t.get("header"):
            return t["header"]
    if isinstance(tasks, list) and tasks and tasks[0].get("header"):
        return tasks[0]["header"]
    meta = d.get("meta", {}) if isinstance(d, dict) else {}
    return meta.get("header") or DEFAULT_HEADER


def main():
    corpus = json.loads((HERE / "corpus.json").read_text())
    out = []
    seen, fmap = set(), {}
    for i, c in enumerate(corpus):
        if c["fix_verified"] is True or not c.get("statement"):
            continue
        tid = "FIX__" + c["id"].replace("@@", "_at_").replace("__", "_")
        while tid in seen:
            tid += f"_{i}"
        seen.add(tid)
        fmap[tid] = c["id"]
        out.append({"step_id": tid, "mode": "prove", "model": "portfolio_fix+k3",
                    "statement": c["statement"], "header": source_header(c),
                    "proof": PORTFOLIO})
    (HERE / "fix_batch.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
    (HERE / "fix_map.json").write_text(json.dumps(fmap, ensure_ascii=False, indent=1))
    print(f"fix batch: {len(out)} tasks -> fix_batch.json + fix_map.json")


if __name__ == "__main__":
    main()
