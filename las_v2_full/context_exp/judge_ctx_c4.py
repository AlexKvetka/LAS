import json, tempfile, collections, pathlib, run as R, judge as J, metrics as M
H = pathlib.Path(__file__).resolve().parent
T = [json.loads(l) for l in open(H / "data/translations.jsonl")]
tc = {r["id"]: r["ok"] for r in json.load(open(H / "data/typecheck.json"))}
f = H / "data/judge_c4ctx.json"; V = json.load(open(f)) if f.exists() else {}
cwd = tempfile.mkdtemp()
for r in T:
    k = f"{r['id']}_{r['cond']}"
    if r["status"] != "translated" or not tc.get(k) or k in V: continue
    u = R.build("C4", r["id"], r["paper"], r["text"]) + f"\nLean statement to check:\n{r['lean'][:4000]}"
    res = J.call(J.SYSTEM, u, cwd)[0]; V[k] = {"verdict": J.parse(res), "raw": res[:600]}
    f.write_text(json.dumps(V, ensure_ascii=False, indent=1))
ids = [a[1] for a in R.A]; by = {(r["id"], r["cond"]): r for r in T}
def good(i, c, level):
    r = by[(i, c)]; k = f"{i}_{c}"
    if r["status"] != "translated": return False
    if level == "translated": return True
    if not tc.get(k): return False
    return level == "typecheck" or V[k]["verdict"] == "yes"
out = {"n": len(ids), "counts": {c: {l: sum(good(i, c, l) for i in ids) for l in ("translated", "typecheck", "judge_yes")} for c in ("C1", "C2", "C3", "C4")}, "paired": {}}
for a, b in (("C2", "C1"), ("C3", "C2"), ("C4", "C3"), ("C4", "C2")):
    for l in ("translated", "judge_yes"):
        x = sum(good(i, a, l) and not good(i, b, l) for i in ids); y = sum(good(i, b, l) and not good(i, a, l) for i in ids)
        out["paired"][f"{a}-{b} {l}"] = {"only_first": x, "only_second": y, "p": round(M.mcnemar(x, y), 3)}
out["judge_verdicts"] = {c: dict(collections.Counter(v["verdict"] for k, v in V.items() if k.endswith(c))) for c in ("C1", "C2", "C3", "C4")}
out["no_textsynth_counts"] = {c: sum(good(a[1], c, "judge_yes") for a in R.A if a[0] != "textsynth2") for c in ("C1", "C2", "C3", "C4")}
(H / "data/results_c4.json").write_text(json.dumps(out, ensure_ascii=False, indent=1)); print(json.dumps(out, ensure_ascii=False))
for k, v in V.items(): print(k, v["verdict"], "|", json.loads(json.dumps(v["raw"])).replace("\n", " ")[28:200])
