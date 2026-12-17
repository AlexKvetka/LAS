#!/usr/bin/env python3
"""Перевод 28 шагов в трёх условиях. run.py <каталог с T_*.json в context_exp/data> -> data/translations.jsonl"""
import sys, json, re, pathlib, tempfile, hashlib
from concurrent.futures import ThreadPoolExecutor
H = pathlib.Path(__file__).resolve().parent; V = H.parent
sys.path.insert(0, str(H.parents[3] / "tools")); sys.path.insert(0, str(V / "article_plan_2026_12"))
import las_symbols as LS, judge as J
src = (V / "symbols_eval_v2.py").read_text()
ns = {}; head = src[src.index("# (источник, id, paper"):src.index("def has(")]
import yaml
reh = {x["id"]: x["text"] for x in json.load(open(V / "rehearsal/pred_steps.json"))}
ts = {x["id"]: (x["case"], x["text"]) for x in json.load(open(V / "textsynth2/input/blind_steps.json"))}
e1 = {s["id"]: s["text_span"] + " " + s["claim"] for s in yaml.safe_load(open(V / "e1_splitter/blind_steps.yaml"))["steps"]}
e2 = {x["step_id"]: x["desc"] for x in json.load(open(V / "e2e2/steps.json"))}
ns = {"reh": reh, "ts": ts, "e1": e1, "e2": e2, "CASE": {"case1": "maniatis", "case2": "rehearsal", "case3": "allanach"}}
exec(head, ns); A = ns["A"]; assert len(A) == 28
PACK = {"maniatis": V / "textsynth2/input/packs/case1_pack.md", "rehearsal": H / "data/pack_rehearsal.md", "allanach": V / "e2e2/pack_u1_bodies.md"}
SYSTEM = """You translate one step of a physics/mathematics paper into a Lean 4 theorem (Mathlib and PhysLib available).
Output a single theorem `theorem step ... : ... := by sorry`, preceded only by `open` lines if needed. Do not define new objects (no def/structure/axiom).
The theorem must state what the step claims, using library objects from the definitions given, or explicit variables and hypotheses whose meaning you actually know from the material.
Never invent the content of a referenced equation, symbol or assumption. If the material does not determine the claim, answer not_formalizable and list what is missing.
Reply with JSON only: {"status":"translated|not_formalizable","lean":"...","missing":["..."]}"""
def ctx_text(table, step):
    out = []
    for e in LS.context_for_step(table, step, max_entries=12)["entries"]:
        out.append(f"- [{e['kind']}] {e.get('symbol') or e['term']}: {(e.get('definition_text') or '')[:350]}")
    return "\n".join(out)
assert any(l.split(': ',1)[1] for l in ctx_text(json.load(open(H / 'data/T_rehearsal.json')), 'equations (1) and (2)').split('\n')), 'empty context'
def build(cond, sid, paper, text):
    u = f"Step:\n{text}\n"
    if cond in ("C2", "C3", "C4"): u += f"\nLibrary definitions:\n{PACK[paper].read_text()[:24000]}\n"
    if cond == "C4": u += f"\nEarlier in the same paper (extracted automatically, may be incomplete):\n{ctx_latex(paper, text)}\n"
    if cond == "C3": u += f"\nEarlier in the same paper (extracted automatically, may be incomplete):\n{ctx_text(json.load(open(H / f'data/T_{paper}.json')), text)}\n"
    return u
def ctx_latex(paper, step):
    eqs = json.load(open(H / f"data/eqs_{paper}.json")); table = json.load(open(H / f"data/T_{paper}.json"))
    out, seen = [], set()
    for e in LS.context_for_step(table, step, max_entries=12)["entries"]:
        d = e.get("definition_text") or ""
        if e["kind"] == "equation" and e["term"] in eqs: d = eqs[e["term"]]; seen.add(e["term"])
        out.append(f"- [{e['kind']}] {e.get('symbol') or e['term']}: {d[:700 if e['kind'] == 'equation' else 350]}")
    for n in sorted(set(map(str, LS.step_refs(step))) - seen):
        if n in eqs: out.append(f"- [equation] {n}: {eqs[n][:700]}")
    return "\n".join(out)
def parse(s):
    try:
        j = json.loads(s[s.index("{"):s.rindex("}") + 1], strict=False); assert j["status"] in ("translated", "not_formalizable"); return j
    except Exception: return {"status": "parse_error"}
if __name__ == "__main__":
    out = H / "data/translations.jsonl"; done = {json.loads(l)["key"] for l in out.read_text().splitlines()} if out.exists() else set()
    jobs = [(c, sid, p, txt, src_) for src_, sid, p, txt, _ in A for c in ("C1", "C2", "C3", "C4")]
    cwd = tempfile.mkdtemp(); errs = []
    def one(job):
        c, sid, p, txt, src_ = job; u = build(c, sid, p, txt); k = hashlib.sha256((SYSTEM + u + c).encode()).hexdigest()[:20]
        if k in done: return None
        try: res, usage, cost, _ = J.call(SYSTEM, u, cwd)
        except Exception as e: errs.append(str(e)[:150]); return None
        return {"key": k, "cond": c, "id": sid, "paper": p, "source": src_, "text": txt, "context_chars": len(u), **parse(res), "usage": usage, "cost_usd_list": cost, "raw": res[:3000]}
    with out.open("a") as f, ThreadPoolExecutor(4) as ex:
        for r in ex.map(one, jobs):
            if r: f.write(json.dumps(r, ensure_ascii=False) + "\n"); f.flush()
    import collections
    R = [json.loads(l) for l in out.read_text().splitlines()]
    print(len(R), "errors", len(errs), errs[:2], sorted(collections.Counter((r["cond"], r["status"]) for r in R).items()))
