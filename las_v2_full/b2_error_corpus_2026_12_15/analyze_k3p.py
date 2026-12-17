#!/usr/bin/env python3
"""analyze_k3p.py — свести результаты run_k3p: best_of_n vs feedback_loop (k3 self-prover).

Метрика по цели: режим «успел», если хотя бы один его драфт ok=true.
Равный бюджет: оба режима = 2 вызова. Дополнительно: классификация целей
(недоказуемо vs почти) по паттернам ошибок b4.
"""
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).parent


def main():
    res = {r["id"]: r for r in json.loads((HERE / "run_k3p/out/results.json").read_text())}
    vmap = json.loads((HERE / "k3_verify_map.json").read_text())
    rows = {}
    for tid, meta in vmap.items():
        r = res.get(tid, {})
        rows.setdefault(meta["task_id"], {})[meta["mode"]] = bool(r.get("ok"))
    summary = []
    for cid, m in sorted(rows.items()):
        bon = any(m.get(k) for k in ("bon1", "bon2"))
        fb = any(m.get(k) for k in ("fb1", "fb2"))
        fb2 = m.get("fb2", False)
        summary.append({"task_id": cid, "best_of_n_ok": bon, "feedback_ok": fb,
                        "feedback_second_try": fb2,
                        "detail": m})
    n = len(summary)
    bon_ok = sum(1 for s in summary if s["best_of_n_ok"])
    fb_ok = sum(1 for s in summary if s["feedback_ok"])
    fb2_only = sum(1 for s in summary if s["feedback_ok"] and not s["feedback_second_try"] is True and s["detail"].get("fb1") is False)
    print(f"targets: {n}")
    print(f"best_of_n ok:     {bon_ok}/{n}")
    print(f"feedback_loop ok: {fb_ok}/{n}  (второй попыткой: {sum(1 for s in summary if s['detail'].get('fb2'))})")
    per_family = Counter()
    fam_ok_b = Counter(); fam_ok_f = Counter()
    fams = {t["task_id"]: t["family"] for t in json.loads((HERE / "k3_prover_targets.json").read_text())}
    for s in summary:
        f = fams.get(s["task_id"], "?")
        per_family[f] += 1
        fam_ok_b[f] += s["best_of_n_ok"]
        fam_ok_f[f] += s["feedback_ok"]
    for f in per_family:
        print(f"  {f}: best_of_n {fam_ok_b[f]}/{per_family[f]}, feedback {fam_ok_f[f]}/{per_family[f]}")
    (HERE / "k3_experiment_summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=1))
    print("-> k3_experiment_summary.json")


if __name__ == "__main__":
    main()
