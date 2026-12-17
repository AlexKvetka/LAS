#!/usr/bin/env python3
"""Измерение G9/G10 на dev (LAS-034). Запуск: python3 -I thesis/agent_formalized_tasks/las_v2/G9_G10_eval.py
(a) direction/case1: 30 пар cand vs ref; (b) textsynth2: переводы из RUN_report.md против текста шага, метки truth.json;
(c) мутанты las_oracles.mutate на 11 утверждениях. truth.json читается (разрешено), KEY_private/~/.las_private/SEALED не читаются."""
import json, os, re, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools"))
import las_guards as G, las_oracles as O, las_conventions as C
import las_guards_mutation as M

def g910(fs): return [f for f in (fs["findings"] if isinstance(fs, dict) else fs) if f["code"].startswith(("G9", "G10"))]

out = {}
# (a)
pairs = json.load(open(f"{HERE}/direction/case1/pairs.json", encoding="utf-8"))
lab = {x["id"]: x["label"] for x in json.load(open(f"{HERE}/direction/case1/direction.json", encoding="utf-8"))["pairs"]}
rows = []
for p in pairs:
    fs = G.g10_cand_vs_ref(p["cand"], p["ref"])
    rows.append({"id": p["id"], "label": lab.get(p["id"]), "codes": sorted({f["code"] for f in fs}), "msgs": [f["msg"] for f in fs]})
out["a_pairs"] = rows
agg = collections.defaultdict(lambda: [0, 0])
for r in rows:
    agg[r["label"]][1] += 1; agg[r["label"]][0] += bool(r["codes"])
out["a_summary"] = {k: f"{a}/{b}" for k, (a, b) in agg.items()}
# (b)
tr, steps = M.load()
st_full = json.load(open(f"{M.BASE}/input/blind_steps.json", encoding="utf-8"))
case = {e["id"]: e["case"] for e in st_full}
truth = json.load(open(f"{M.BASE}/run/truth.json", encoding="utf-8"))
def conv_for(i):  # leave-one-out: словарь по текстам того же кейса без проверяемого шага
    return C.build_dictionary([e for e in st_full if e["case"] == case[i] and e["id"] != i])
brows = []
for i in sorted(tr):
    fs = g910(G.check(tr[i], step_text=steps[i], dumps=[], conventions=conv_for(i)))
    fs0 = g910(G.check(tr[i], step_text=steps[i], dumps=[]))
    brows.append({"id": i, "truth": truth[i], "in11": i in M.IDS, "codes": sorted({f["code"] for f in fs}),
                  "codes_noconv": sorted({f["code"] for f in fs0}), "msgs": [f["msg"][:110] for f in fs]})
out["b_rows"] = brows
def summ(rows, key):
    d = collections.Counter()
    for r in rows:
        d[(r["truth"], bool(r[key]))] += 1
    return {"incorrect_flagged": f'{d[("incorrect", True)]}/{d[("incorrect", True)] + d[("incorrect", False)]}',
            "correct_flagged": f'{d[("correct", True)]}/{d[("correct", True)] + d[("correct", False)]}'}
for name, rs in (("11", [r for r in brows if r["in11"]]), ("all36", brows)):
    out[f"b_{name}"] = {"with_conv": summ(rs, "codes"), "no_conv": summ(rs, "codes_noconv")}
# (c)
tot = collections.defaultdict(lambda: [0, 0]); base_fa = 0
for i in M.IDS:
    base = {(f["code"], f["msg"]) for f in g910(G.check(tr[i], step_text=steps[i], dumps=[]))}
    base_fa += bool(base)
    for m in O.mutate(tr[i]):
        new = {(f["code"], f["msg"]) for f in g910(G.check(m["mutant"], step_text=steps[i], dumps=[]))} - base
        for k in (m["kind"], "ALL"):
            tot[k][1] += 1; tot[k][0] += bool(new)
out["c_mutants"] = {k: f"{a}/{b}" for k, (a, b) in sorted(tot.items())}
out["c_base_flagged_originals"] = f"{base_fa}/{len(M.IDS)}"
json.dump(out, open(f"{HERE}/G9_G10_eval.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps({k: v for k, v in out.items() if k not in ("a_pairs", "b_rows")}, ensure_ascii=False, indent=1))
