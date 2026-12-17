#!/usr/bin/env python3
"""gen_fix_batch2.py — раунд 2 детерминированного ремонта (LAS-065).

Отличия от run_fix1:
  - карточки с ошибками УРОВНЯ STATEMENT (type mismatch/unknown constant внутри
    утверждения) исключены — они не repair-able в категории (1) и переклассифицированы
    в translation при merge;
  - портфель расширен вторым порядком: positivity/gcongr/norm_cast/push_cast/
    field_simp/decide/polyrith + повтор aesop после norm_cast;
  - фиксируются сигнатуры ошибок (sig) для отчёта.
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).parent
LAS = HERE.parent

PORTFOLIO2 = ("first\n"
              "  | (norm_cast; aesop)\n"
              "  | (push_cast; norm_num)\n"
              "  | positivity\n"
              "  | gcongr\n"
              "  | field_simp\n"
              "  | polyrith\n"
              "  | decide\n"
              "  | (ring_nf; aesop)\n"
              "  | (intro; norm_cast; aesop)\n"
              "  | nlinarith [sq_nonneg _]\n"
              "  | (simp_all; aesop)\n"
              "  | (intro; gcongr <;> aesop)")

DEFAULT_HEADER = "import Mathlib\n"


def sig_of(e):
    e = e or ''
    for pat in (r'Application type mismatch', r'unknown constant',
                r'unknown identifier', r'expected token',
                r'unsolved goals', r'failed to synthesize'):
        if re.search(pat, e):
            return pat
    return 'other'


def source_header(card):
    p = LAS / card["source"] / "tasks.json"
    try:
        d = json.loads(p.read_text())
    except OSError:
        return DEFAULT_HEADER
    tasks = d["tasks"] if isinstance(d, dict) else d
    for t in tasks:
        if t.get("id") == card["id"] and t.get("header"):
            return t["header"]
    meta = d.get("meta", {}) if isinstance(d, dict) else {}
    return meta.get("header") or DEFAULT_HEADER


def main():
    corpus = json.loads((HERE / "corpus.json").read_text())
    out, fmap, sigs = [], {}, {}
    seen = set()
    for i, c in enumerate(corpus):
        if c["fix_verified"] is True or not c.get("statement"):
            continue
        sg = sig_of(c.get("lean_error"))
        sigs[c["id"]] = sg
        if sg in ('Application type mismatch', 'unknown constant', 'unknown identifier'):
            continue  # statement-level, не proof-repairable
        tid = "FIX2__" + c["id"].replace("@@", "_at_").replace("__", "_").replace(".", "_")
        while tid in seen:
            tid += f"_{i}"
        seen.add(tid)
        fmap[tid] = c["id"]
        out.append({"step_id": tid, "mode": "prove", "model": "guardfix2+k3",
                    "statement": c["statement"], "header": source_header(c),
                    "proof": PORTFOLIO2})
    (HERE / "fix_batch2.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
    (HERE / "fix_map2.json").write_text(json.dumps(fmap, ensure_ascii=False, indent=1))
    (HERE / "fix_sigs.json").write_text(json.dumps(sigs, ensure_ascii=False, indent=1))
    print(f"fix batch 2: {len(out)} tasks (skip statement-level: "
          f"{sum(1 for s in sigs.values() if s in ('Application type mismatch','unknown constant','unknown identifier'))})")


if __name__ == "__main__":
    main()
