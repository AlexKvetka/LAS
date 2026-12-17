#!/usr/bin/env python3
"""B3-CORPUS-001: ранг эталонных лемм для запросов S05/S06 в трёх корпусах. eval.py <дамп Mathlib+Physlib>"""
import sys, gzip, json, math, re, collections, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[4] / "tools"))
import las_search as L
GOLD = {"even sum of two integers": ["Even.add", "Int.even_add"], "even difference of integers": ["Even.sub", "Int.even_sub"]}
decls = [json.loads(l) for l in gzip.open(sys.argv[1], "rt")]
by = {d["name"]: d for d in decls}
out = {"gold": {g: (None if g not in by else {"module": by[g]["module"], "doc": bool(by[g].get("docstring")), "type": by[g]["type"][:200]}) for gs in GOLD.values() for g in gs}, "runs": {}}
def run(label, keep):
    names, inv, dl = [], collections.defaultdict(list), []
    for d in decls:
        if not keep(d): continue
        w = collections.Counter()
        for t in L.toks(d["name"]): w[t] += 3
        for t in L.toks(d.get("docstring") or ""): w[t] += 1
        for t in L.toks(d.get("type") or ""): w[t] += 1
        i = len(names); names.append(d["name"]); dl.append(sum(w.values()))
        for t, c in w.items(): inv[t].append((i, c))
    idx = ([{"name": n, "kind": by[n]["kind"], "is_theorem": by[n].get("is_theorem")} for n in names], dict(inv), dl, sum(dl) / len(dl))
    res = {"size": len(names)}
    for q, gs in GOLD.items():
        hits = L.bm25(idx, q, len(names))
        order = [(h[1] if isinstance(h, tuple) else h) for h in hits]
        order = [o["name"] if isinstance(o, dict) else names[o] for o in order]
        res[q] = {"ranks": {g: (order.index(g) + 1 if g in order else None) for g in gs}, "top10": order[:10]}
    out["runs"][label] = res
run("physlib", lambda d: d["module"].startswith("Physlib"))
run("all_doc_only", lambda d: not (d["module"].startswith("Mathlib") and not d.get("docstring")))
run("all_full", lambda d: True)
print(json.dumps(out, ensure_ascii=False, indent=1))
