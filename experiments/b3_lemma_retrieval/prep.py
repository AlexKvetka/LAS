#!/usr/bin/env python3
"""prep.py <дамп> <outdir>: урезанный корпус + запросы и эталоны (фиксируются ДО прогона). Seed 20261203."""
import sys, gzip, json, random, pathlib
out = pathlib.Path(sys.argv[2]); out.mkdir(parents=True, exist_ok=True)
R = [json.loads(l) for l in gzip.open(sys.argv[1], "rt")]
names = {r["name"] for r in R}
deps = lambda r: sorted({x for x in (r.get("type_deps") or []) if x in names and x != r["name"]})
words = lambda r: len((r.get("docstring") or "").split())
rng = random.Random(20261203)
phys = [r for r in R if r["module"].startswith("Physlib") and r["is_theorem"] and words(r) >= 8 and len(deps(r)) >= 3]
math_ = [r for r in R if r["module"].startswith("Mathlib") and r["is_theorem"] and words(r) >= 8]
Q = []
for r in rng.sample(phys, 300):
    Q.append({"set": "statement_deps", "q": r["docstring"], "gold": deps(r), "drop": r["name"]})
strip = set()
for r in rng.sample(math_, 300):
    Q.append({"set": "find_lemma", "q": r["docstring"], "gold": [r["name"]], "drop": None}); strip.add(r["name"])
# S05/S06: три формулировки одного запроса, эталон из B3-CORPUS-001
S = {"S05": (["Even.add", "Int.even_add"], {"orig": "even sum of two integers", "nl": "The sum of two even integers is even.", "formal": "∀ u d : ℤ, Even (u + d)"}),
     "S06": (["Even.sub", "Int.even_sub"], {"orig": "even difference of integers", "nl": "If a sum of two integers is even then their difference is even.", "formal": "∀ u d : ℤ, Even (u + d) → Even (u - d)"})}
for sid, (gold, vs) in S.items():
    for v, q in vs.items():
        Q.append({"set": f"{sid}_{v}", "q": q, "gold": gold, "drop": None})
with gzip.open(out / "corpus.jsonl.gz", "wt") as f:
    for r in R:
        f.write(json.dumps({"n": r["name"], "d": "" if r["name"] in strip else (r.get("docstring") or "")[:600], "t": (r.get("type") or "")[:600]}, ensure_ascii=False) + "\n")
json.dump(Q, open(out / "queries.json", "w"), ensure_ascii=False)
print(len(R), len(Q), len(phys), len(math_))
