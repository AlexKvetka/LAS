#!/usr/bin/env python3
"""D2: las_guards и las_exec на 20 «верных» парах из noise_sample.md и их кодовых порчах (las_oracles.mutate). Без LLM и Lean.
Запуск: python3 d2_run.py -> out/D2.json. Порчи НЕ проверены на тайпчек и на реальное изменение смысла."""
import json, random, re, sys, pathlib, collections
H = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(H.parents[3] / "tools"))
import las_oracles as O, las_guards as G, las_exec as X
md = (H / "noise_sample.md").read_text()
items = re.findall(r"## \d+\. `([^`]+)`\n(.*?)\n\n```lean\n(.*?)\n```", md, re.S)
assert len(items) == 20
def guards(s, text):
    return {(f["code"], f["severity"]) for f in G.check(s, step_text=text, dumps=[])["findings"] if f["severity"] in ("error", "warn")}
def run_exec(s):
    try:
        r = X.check_stmt(s, n=100)
    except Exception as e:
        return "crash"
    if r.get("counterexample"): return "cex"
    if r.get("tested", 0) == 0: return "n/a"
    return "pass"
rows = []; rng = random.Random(20261203)
for name, doc, st in items:
    base = guards(st, doc); ex = run_exec(st)
    ms = O.mutate(st); by = collections.defaultdict(list)
    for m in ms: by[m["kind"]].append(m)
    chosen = [rng.choice(by[k]) for k in sorted(by)]   # по одной порче каждого вида
    muts = []
    for m in chosen:
        new = guards(m["mutant"], doc) - base
        muts.append({"kind": m["kind"], "mutant": m["mutant"], "guard_new_error": sorted(c for c, s in new if s == "error"),
                     "guard_new_any": sorted(c for c, s in new), "exec": run_exec(m["mutant"])})
    rows.append({"name": name, "guard_base": sorted(base), "exec_base": ex, "n_mutants": len(muts), "mutants": muts})
M = [m for r in rows for m in r["mutants"]]
summ = {"statements": 20, "with_mutant": sum(bool(r["mutants"]) for r in rows), "mutants": len(M),
 "guards_false_error": sum(any(s == "error" for _, s in r["guard_base"]) for r in rows),
 "guards_false_any": sum(bool(r["guard_base"]) for r in rows),
 "guards_caught_error": sum(bool(m["guard_new_error"]) for m in M), "guards_caught_any": sum(bool(m["guard_new_any"]) for m in M),
 "exec_base": dict(collections.Counter(r["exec_base"] for r in rows)), "exec_mutants": dict(collections.Counter(m["exec"] for m in M)),
 "by_kind": {k: sum(m["kind"] == k for m in M) for k in sorted({m["kind"] for m in M})},
 "guard_codes_on_originals": dict(collections.Counter(c for r in rows for c, s in r["guard_base"])),
 "guard_codes_on_mutants": dict(collections.Counter(c for m in M for c in m["guard_new_any"]))}
(H / "out/D2.json").write_text(json.dumps({"summary": summ, "rows": rows}, ensure_ascii=False, indent=1))
print(json.dumps(summ, ensure_ascii=False, indent=1))
