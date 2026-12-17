#!/usr/bin/env python3
"""extract_b2_corpus.py — сбор реальных ошибок B2 для SPIKE-гейта (LAS-064).

Источники (все локальные, read-only):
  - case3_planes:  pilot_b2/repair_log_iter1.json (old/new) + e2e2/out{1,2,3}
  - case1_2HDM:    provenance/replay_16/repair_p08 (P08, оба варианта)
  - case1_adapters: nversion/case1/run (18 fails, tasks+results рядом)
  - defauthor:     defauthor/build1/run, defauthor/build2/run
  - direction:     direction/case1/run, direction/case2/run
  - adapters:      adapters/run, adapters/run2
  - case2_anomaly: e2e1/out1 fails, зафиксированные в out2 (исходники R1 утеряны)

Выход: corpus.json — список карточек ошибок; карточка фиксирует исходный ответ,
ошибку Lean, неизменное утверждение, семейство, категорию (proof/translation),
исправление и статус его независимой проверки (если есть).
"""
import json
from pathlib import Path

LAS = Path(__file__).resolve().parents[1]   # las_v2/
OUT = Path(__file__).parent / "corpus.json"


def card(cid, family, source, category, statement, original, error,
         fix=None, fix_verified=None, fix_evidence=None, note=None, root_cause=None):
    return {"id": cid, "family": family, "source": source, "category": category,
            "statement": statement, "original_answer": original, "lean_error": error,
            "fix": fix, "fix_verified": fix_verified, "fix_evidence": fix_evidence,
            "root_cause": root_cause, "note": note}


def load_tasks(p):
    t = json.loads(Path(p).read_text())
    return t["tasks"] if isinstance(t, dict) and "tasks" in t else t


def load_results(p):
    return {r["id"]: r for r in json.loads(Path(p).read_text())}


def results_list(p):
    return json.loads(Path(p).read_text())


def simple_extraction(tag, family, tasks_path, results_path, source):
    """Карточки для упавших задач с сохранённым tasks.json."""
    tasks = {t["id"]: t for t in load_tasks(LAS / tasks_path)}
    results = load_results(LAS / results_path)
    out = []
    for tid, r in results.items():
        if r.get("ok") or tid not in tasks:
            continue
        t = tasks[tid]
        err = "\n".join(r.get("errors") or []) or (r.get("errors_full") or "")[:2000]
        out.append(card(tid, family, source,
                        "proof" if t.get("proof") else "translation",
                        t.get("statement", ""), t.get("proof") or t.get("header") or "",
                        err))
    return out


def main():
    corpus = []

    # --- case3_planes: 5 ошибок, old/new в repair_log_iter1.json, фикс проверен out3
    rep = json.loads((LAS / "pilot_b2/repair_log_iter1.json").read_text())
    res3 = {r["id"]: r for r in results_list(LAS / "e2e2/out3/out/results.json")}
    for e in rep:
        tid = e["task"]
        ok = bool(res3.get(tid, {}).get("ok"))
        corpus.append(card(
            tid, "case3_planes", "pilot_b2/repair_log_iter1.json",
            "translation" if e["field"] != "proof" else "proof",
            None, e.get("old", ""), e.get("evidence", ""),
            fix=e.get("new"), fix_verified=ok, fix_evidence="e2e2/out3 ok=%s" % ok,
            root_cause=e.get("reason"), note=e.get("kind")))

    # --- case1_2HDM: P08 (первый кандидат упал, второй прошёл)
    p08dir = LAS / "provenance/replay_16/repair_p08"
    p08_res = load_results(p08dir / "run_p08/out/results.json")
    p08_tasks = load_tasks(p08dir / "run_p08/tasks.json")
    failed_first = [r for r in load_results(LAS / "provenance/replay_16/run_core15/out/results.json").values()
                    if r["id"] == "P08" and not r.get("ok")]
    ext = json.loads((p08dir / "p08.json").read_text()) if (p08dir / "p08.json").exists() else []
    ext0 = ext[0] if isinstance(ext, list) and ext else (ext or {})
    corpus.append(card(
        "P08_accGrav", "case1_2HDM", "provenance/replay_16",
        "proof", ext0.get("statement") or (p08_tasks[0].get("statement") if p08_tasks else None),
        ext0.get("proof") or "первый вариант в external_rehearsal/source_snapshot (не раскрыт в p08.json)",
        "sorryAx у неуспешного кандидата; тактика не раскрыла одноэлементную сумму в accGrav",
        fix=(p08_tasks[0].get("proof") if p08_tasks else None),
        fix_verified=any(r.get("ok") for r in p08_res.values()),
        fix_evidence="repair_p08/run_p08 ok",
        note="первый прогон run_core15: 14/15, P08 упала"))

    # --- пакетные источники
    corpus += simple_extraction(None, "case1_adapters",
                                "nversion/case1/run/tasks.json",
                                "nversion/case1/run/out/results.json",
                                "nversion/case1/run")
    corpus += simple_extraction(None, "defauthor_defs",
                                "defauthor/build1/run/tasks.json",
                                "defauthor/build1/run/out/results.json",
                                "defauthor/build1/run")
    corpus += simple_extraction(None, "defauthor_defs",
                                "defauthor/build2/run/tasks.json",
                                "defauthor/build2/run/out/results.json",
                                "defauthor/build2/run")
    corpus += simple_extraction(None, "direction",
                                "direction/case1/run/tasks.json",
                                "direction/case1/run/out/results.json",
                                "direction/case1/run")
    corpus += simple_extraction(None, "direction",
                                "direction/case2/run/tasks.json",
                                "direction/case2/run/out/results.json",
                                "direction/case2/run")
    corpus += simple_extraction(None, "adapters",
                                "adapters/run/tasks.json",
                                "adapters/run/out/results.json",
                                "adapters/run")
    corpus += simple_extraction(None, "adapters",
                                "adapters/run2/tasks.json",
                                "adapters/run2/out/results.json",
                                "adapters/run2")

    # --- case2_anomaly: 3 задачи, упавшие в out1 и прошедшие в out2 (исходник R1 утерян)
    res1 = load_results(LAS / "e2e1/out1/out/results.json")
    res2 = load_results(LAS / "e2e1/out2/out/results.json")
    final = {t["id"]: t for t in load_tasks(LAS / "e2e1/harness2_case2/tasks.json")}
    for tid in ("M01_main", "S13b_curve_to_fermat", "S20_real_irrational"):
        if tid in res1 and not res1[tid].get("ok") and res2.get(tid, {}).get("ok"):
            corpus.append(card(
                tid, "case2_anomaly", "e2e1/out1",
                "proof", final.get(tid, {}).get("statement"),
                None, "\n".join(res1[tid].get("errors") or []),
                fix=final.get(tid, {}).get("proof"), fix_verified=True,
                fix_evidence="e2e1/out2 ok=true",
                note="исходный ответ R1 не сохранён — карточка частичная"))

    OUT.write_text(json.dumps(corpus, ensure_ascii=False, indent=1))
    from collections import Counter
    print(f"corpus: {len(corpus)} карточек -> {OUT}")
    print("families:", dict(Counter(c["family"] for c in corpus)))
    print("categories:", dict(Counter(c["category"] for c in corpus)))
    print("fix_verified:", dict(Counter(str(c["fix_verified"]) for c in corpus)))
    print("proof & verified:",
          sum(1 for c in corpus if c["category"] == "proof" and c["fix_verified"] is True))


if __name__ == "__main__":
    main()
