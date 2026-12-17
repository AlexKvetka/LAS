#!/usr/bin/env python3
"""LAS-049 измерение блока подсказок (без модели) на dev-шагах. Запуск: python3 -I hints_eval.py WORKDIR
WORKDIR: T_maniatis.json, T_allanach.json, T_rehearsal.json (las_symbols build). Только dev-статьи."""
import json, sys, re, yaml, statistics as st
from pathlib import Path
from collections import Counter
sys.path.insert(0, "/home/arapus/claude_2course_magistry/tools")
import las_pipeline as P, las_symbols as LS

W = Path(sys.argv[1]); HERE = Path(__file__).parent
T = {n: json.load(open(W / f"T_{n}.json")) for n in ("maniatis", "allanach", "rehearsal")}
reh = [{"id": x["id"], "text": x["text"]} for x in json.load(open(HERE / "rehearsal/pred_steps.json"))]
tsl = json.load(open(HERE / "textsynth2/input/blind_steps.json"))
CASE = {"case1": "maniatis", "case2": "rehearsal", "case3": "allanach"}
ts = [{"id": x["id"], "text": x["text"], "paper": CASE[x["case"]]} for x in tsl]
e1 = [{"id": s["id"], "text": s["text_span"] + " " + s["claim"], "paper": "maniatis"} for s in yaml.safe_load(open(HERE / "e1_splitter/blind_steps.yaml"))["steps"]]
e2 = [{"id": x["step_id"], "text": x["desc"], "paper": "allanach"} for x in json.load(open(HERE / "e2e2/steps.json"))]
sets = [("rehearsal", [dict(s, paper="rehearsal") for s in reh]), ("textsynth2", ts), ("e2e1", e1), ("e2e2", e2)]

def run(step, prior, conv, paper, link, maxc=P.HINTS_MAX_CHARS):
    return P.build_hints(step, T[paper], prior, conv, link=link, max_chars=maxc)

allrows = []
for name, steps in sets:
    for k, s in enumerate(steps):
        same = [x for x in steps if x["paper"] == s["paper"]]
        j = [x["id"] for x in same].index(s["id"])
        conv = P.conventions_dict(same)
        b = run(s, same[max(0, j - 5):j], conv, s["paper"], False)
        allrows.append((name, s, b, same[max(0, j - 5):j], conv))
N = len(allrows)
nonempty = sum(1 for r in allrows if r[2]["items"])
lens = [len(json.dumps(r[2], ensure_ascii=False, separators=(",", ":"))) for r in allrows]
bytype = Counter(); itemsby = Counter(); dropped_steps = 0; dropped_t = Counter()
for _, s, b, _, _ in allrows:
    ts_ = {i["t"] for i in b["items"]}
    for t in ts_: bytype[t] += 1
    for i in b["items"]: itemsby[i["t"]] += 1
    if b.get("dropped"): dropped_steps += 1; dropped_t.update(b["dropped"])
out = dict(N=N, nonempty=nonempty, mean_len=st.mean(lens), median_len=st.median(lens), max_len=max(lens), over1500=sum(l > 1500 for l in lens),
           steps_with_type=dict(bytype), items_by_type=dict(itemsby), steps_trimmed=dropped_steps, dropped_items=dict(dropped_t),
           per_set={n: dict(N=len(ss), nonempty=sum(1 for r in allrows if r[0] == n and r[2]["items"])) for n, ss in sets})
# трим-проверка: без ограничения
full = [run(r[1], r[3], r[4], r[1]["paper"], False, 10**9) for r in allrows]
out["untrimmed_mean_len"] = st.mean(len(json.dumps(b, ensure_ascii=False, separators=(",", ":"))) for b in full)
out["untrimmed_over1500"] = sum(len(json.dumps(b, ensure_ascii=False, separators=(",", ":"))) > 1500 for b in full)

# ---- (а) 28 шагов причины a и 7 шагов d: попал ли нужный объект в блок
src = open(HERE / "symbols_eval.py").read()
ns = {}
pre = src.split("def has(")[0].replace("W = Path(sys.argv[1]); HERE = Path(__file__).parent", f"W = Path({str(W)!r}); HERE = Path({str(HERE)!r})")
exec(compile(pre, "se", "exec"), ns)
A = ns["A"]
def gold_in(block, g):
    for i in block["items"]:
        if g.startswith("#"):
            if i["t"] == "equation" and i["x"].startswith(f"({g[1:]})"): return True
        elif i["t"] in ("definition", "term") and i["x"].startswith(g): return True
    return False
arows = []
for src_, i, p, txt, gold in A:
    same = next(s for n, ss in sets for s in ss if s["id"] == i and (s.get("paper") == p)) if False else None
    step = {"id": i, "text": txt}
    b = P.build_hints(step, T[p], None, None, link=False)
    bu = P.build_hints(step, T[p], None, None, link=False, max_chars=10**9)
    arows.append(dict(src=src_, id=i, gold=gold, in_block=[g for g in gold if gold_in(b, g)], in_untrimmed=[g for g in gold if gold_in(bu, g)], len=len(json.dumps(b, ensure_ascii=False)), dropped=b.get("dropped", {})))
n = len(arows)
out["a"] = dict(N=n, strict=sum(len(r["in_block"]) == len(r["gold"]) for r in arows), lenient=sum(len(r["in_block"]) > 0 for r in arows),
                strict_untrimmed=sum(len(r["in_untrimmed"]) == len(r["gold"]) for r in arows),
                objects=sum(len(r["gold"]) for r in arows), objects_found=sum(len(r["in_block"]) for r in arows), rows=arows)
# (d)
D = ns_d = [("rehearsal", "P01", "rehearsal", "GaugeGroup"), ("rehearsal", "P02", "rehearsal", "SMCharges"), ("rehearsal", "P07", "rehearsal", "Irrational"),
            ("rehearsal", "P32", "rehearsal", "SMRHN"), ("rehearsal", "P37", "rehearsal", "BL"), ("e2e2", "S26", "allanach", "LineInCubicPerm"), ("e2e2", "S27", "allanach", "LineInCubicPerm")]
byid = {s["id"]: s for n_, ss in sets for s in ss}
drows = []
for _, i, p, gold in D:
    s = byid[i]
    b = P.build_hints({"id": i, "text": s["text"]}, T[p], None, None, link=True)
    cs = [c["m"] for c in b["items"] if c["t"] == "candidate"]
    ok = any(gold in c.split(".") or (gold == "GaugeGroup" and any(x in ("GaugeGroupI", "GaugeGroupQuot") for x in c.split("."))) for c in cs)
    drows.append(dict(id=i, gold=gold, hit=ok, cands=cs[:6], len=len(json.dumps(b, ensure_ascii=False)), dropped=b.get("dropped", {})))
out["d"] = dict(N=len(drows), hit=sum(r["hit"] for r in drows), rows=drows)
# идиомные шаги
idi = [r for r in allrows if any(i["t"] == "idiom" for i in r[2]["items"])]
out["idiom_steps_total"] = len(idi)
out["idiom_examples"] = [dict(name=r[0], id=r[1]["id"], text=r[1]["text"][:200],
                             block=P.build_hints(r[1], T[r[1]["paper"]], r[3], r[4], link=False)) for r in idi[:10]]
# детерминизм и кэш
r0 = allrows[0]; b1 = run(r0[1], r0[3], r0[4], r0[1]["paper"], False); b2 = run(r0[1], r0[3], r0[4], r0[1]["paper"], False)
out["deterministic"] = b1 == b2
json.dump(out, open(HERE / "hints_eval_result.json", "w"), ensure_ascii=False, indent=1)
print({k: v for k, v in out.items() if k not in ("idiom_examples",) and k not in ("a", "d")})
print("a:", {k: v for k, v in out["a"].items() if k != "rows"}); print("d:", out["d"]["hit"], out["d"]["N"], [(r["id"], r["hit"]) for r in drows])

# ---- с кандидатами (link=True): доля шагов, длина, обрезка
import time; t0 = time.time()
lk = []
for name, s, b, prior, conv in allrows:
    bl = run(s, prior, conv, s["paper"], True); lk.append(bl)
ll = [len(json.dumps(b, ensure_ascii=False, separators=(",", ":"))) for b in lk]
out["link"] = dict(N=N, nonempty=sum(1 for b in lk if b["items"]), with_candidate=sum(1 for b in lk if any(i["t"] == "candidate" for i in b["items"])),
                   mean_len=st.mean(ll), max_len=max(ll), over1500=sum(l > 1500 for l in ll), seconds=round(time.time() - t0, 1),
                   candidate_dropped_steps=sum(1 for b in lk if b.get("dropped", {}).get("candidate")),
                   mean_candidates=st.mean(sum(1 for i in b["items"] if i["t"] == "candidate") for b in lk))
json.dump(out, open(HERE / "hints_eval_result.json", "w"), ensure_ascii=False, indent=1)
print(out["link"])
