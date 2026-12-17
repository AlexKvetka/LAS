#!/usr/bin/env python3
"""merge_fix_results.py — слить результаты run_fix1 в corpus.json.

Прошедшие портфельные задачи становятся подтверждёнными исправлениями:
fix = портфель, fix_verified = True, fix_evidence = run_fix1 ok=true.
"""
import json
from pathlib import Path

HERE = Path(__file__).parent


def main():
    corpus = json.loads((HERE / "corpus.json").read_text())
    fmap = json.loads((HERE / "fix_map.json").read_text())
    res = {r["id"]: r for r in json.loads((HERE / "run_fix1/out/results.json").read_text())}
    fixed = 0
    for tid, cid in fmap.items():
        r = res.get(tid)
        if not r or not r.get("ok"):
            continue
        for c in corpus:
            if c["id"] == cid:
                c["fix"] = "deterministic portfolio (see gen_fix_batch.py)"
                c["fix_verified"] = True
                c["fix_evidence"] = f"{tid} ok=true (run_fix1)"
                c["note"] = (c.get("note") or '') + ' | survives: нет — исправлен портфелем'
                fixed += 1
    (HERE / "corpus.json").write_text(json.dumps(corpus, ensure_ascii=False, indent=1))
    n_ver = sum(1 for c in corpus if c["fix_verified"] is True)
    n_pv = sum(1 for c in corpus if c["category"] == "proof" and c["fix_verified"] is True)
    print(f"portfolio fixed: {fixed}; total verified: {n_ver}; proof&verified: {n_pv}")


if __name__ == "__main__":
    main()
