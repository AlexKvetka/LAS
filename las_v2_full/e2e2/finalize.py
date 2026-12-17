#!/usr/bin/env python3
"""Сводка E2E-2: steps.json + out3/out/results.json -> results_case3.json, table.md, stats."""
import json, pathlib, collections
H = pathlib.Path(__file__).resolve().parent
steps = json.load(open(H / "steps.json"))
res = {r["id"]: r for r in json.load(open(H / "out3/out/results.json"))}
LIB = {"D01b_accCube", "S15_planes_in_X_even", "S15o_planes_in_X_odd", "S16_decomp_even", "S16o_decomp_odd", "S18_disjoint_even"}  # exact лемм PhysLib
rows, out = [], []
for s in steps:
    sid = s["step_id"]
    ts = [r for k, r in res.items() if k.startswith(sid + "_")]
    ts_prove = [r for r in ts if r["task"] == "prove" and not r["id"].endswith("_alt_sum")]
    eq = [r for r in ts if r["task"] == "equiv"]
    if not ts:
        proof = "—"
    elif all(r["ok"] for r in ts_prove) and ts_prove:
        proof = "closed_by_library" if all(r["id"] in LIB for r in ts_prove) else "proved_generated"
    else:
        proof = "unproven"
    if sid == "S20b": proof = "proved_generated" if all(r["ok"] for r in ts_prove) else "unproven"
    if s["trans"] == "imported_premise": proof = "— (цитата)"
    if s["trans"] == "not_formalized": proof = "—"
    eqs = ", ".join(f"equiv {'OK' if r['ok'] else 'FAIL'}" for r in eq)
    ax = sorted({a for r in ts_prove for a in (r.get("axioms") or [])})
    rows.append((sid, s["ref"], s["desc"], s["trans"], proof, eqs, s["note"], ax))
    out.append({"step_id": sid, "status": s["trans"], "proof_status": proof, "equiv": eqs or None})
json.dump(out, open(H / "results_case3.json", "w"), ensure_ascii=False, indent=1)
with open(H / "table.md", "w") as f:
    f.write("| id | где в статье | шаг | перевод | Lean-доказательство | equiv | примечание |\n|---|---|---|---|---|---|---|\n")
    for sid, ref, d, tr, pr, eqs, note, ax in rows:
        f.write(f"| {sid} | {ref} | {d} | {tr} | {pr} | {eqs} | {note} |\n")
c = collections.Counter(r["status"] for r in out); n = len(out)
p = collections.Counter(r["proof_status"] for r in out)
print(n, dict(c)); print(dict(p))
allax = sorted({a for r in res.values() for a in (r.get("axioms") or [])}); print("axioms:", allax)
print("tasks ok", sum(r["ok"] for r in res.values()), "/", len(res))
for r in res.values():
    if not r["ok"]: print("FAIL", r["id"])
