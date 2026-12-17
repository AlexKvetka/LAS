import sys, json, re, hashlib, pathlib
sys.path.insert(0, "/home/arapus/claude_2course_magistry/tools")
import las_guards as G
H = pathlib.Path(__file__).resolve().parent.parent
E = H.parent / "e2e2"
tasks = json.load(open(sys.argv[1] if len(sys.argv) > 1 else H / "gen" / "tasks_r1.json"))
steps = {s["step_id"]: s for s in json.load(open(E / "steps.json"))}
pack = str(E / "pack_u1_bodies.md")
res = {}
for t in tasks:
    sid = t["id"].split("_")[0]
    st = t["statement"]
    txt = f"theorem {t['id']} : {st}" if not st.strip().startswith(("(", "{", "[")) else f"theorem {t['id']} {st}"
    stext = steps[sid]["desc"] if sid in steps else ""
    r = G.check(txt, pack=pack, step_text=stext, context=t.get("header", ""))
    res[t["id"]] = {"ok": r["ok"], "findings": r["findings"]}
json.dump(res, open(H / (sys.argv[2] if len(sys.argv) > 2 else "guards_r1.json"), "w"), ensure_ascii=False, indent=1)
import collections
c = collections.Counter(f["code"] + "/" + f["severity"] for v in res.values() for f in v["findings"])
print(c)
for k, v in res.items():
    if any(f["severity"] != "info" for f in v["findings"]): print(k, [(f["code"], f["severity"], f["msg"][:90]) for f in v["findings"] if f["severity"] != "info"])
