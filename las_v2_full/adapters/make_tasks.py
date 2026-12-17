#!/usr/bin/env python3
"""LAS-046: задачи Lean для проверки переходников (один пакетный запуск las_run). Запуск: python3 -I make_tasks.py
Состав: (1) rfl: переходник = определению в конвенции статьи (NG и SM, по 5); (2) пары направления las_direction для D01-D03:
«формула статьи через переходники» <-> «определение библиотеки acc*» (доказательства те же, что у direction/case2, проверены в ядре);
(3) P03/P05/P08 в форме переходников (to_adapter_form от перевода репетиции) с исходным доказательством: проверка, что замена сохраняет смысл."""
import json, os, re, sys
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "..", "..", "..", "..", "tools"))
import las_adapters as A
NG, SM = A.load_spec(f"{H}/adapters_ng.json"), A.load_spec(f"{H}/adapters_sm.json")
HDR = ("import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas\nopen SM SMCharges SMACCs\n"
       "set_option backward.isDefEq.respectTransparency false\n\n" + A.gen_lean(NG) + "\n" + A.gen_lean(SM))
open(f"{H}/header.lean", "w", encoding="utf-8").write(HDR)

def raw(body, s):
    for e in s["symbols"]:
        body = body.replace(f"{A.adapter_name(s, e)} S", f"({A.lean_body(s, e)})")
    return body

def alt(*tacs): return "first\n" + "\n".join("  | (" + t.replace("\n", "; ") + ")" for t in tacs)
SO = "LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one"
def lin(acc): return alt(f"simp only [{acc}, {SO}] <;> ring", f"simp [{acc}, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring", "rfl")
HC = alt("simp only [HomogeneousCubic, accCube, cubeTriLin, TriLinearSymm.toCubic_apply, TriLinearSymm.mk₃_toFun_apply_apply]\n"
         "simp only [toSpecies_apply_eq, Fin.isValue, sum_SMSpecies_numberCharges_one, Fin.zero_eta, neg_mul]\nring",
         "simp [accCube, cubeTriLin, TriLinearSymm.toCubic_apply, TriLinearSymm.mk₃_toFun_apply_apply, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one]\nring")
Q0 = "Q S (0:Fin 1)"
LEMS = {"SU3": (f"accSU3 S = 2 * {Q0} + U S (0:Fin 1) + D S (0:Fin 1)", lin("accSU3")),
        "SU2": (f"accSU2 S = 3 * {Q0} + L S (0:Fin 1)", lin("accSU2")),
        "Grav": (f"accGrav S = 6 * {Q0} + 3 * U S (0:Fin 1) + 3 * D S (0:Fin 1) + 2 * L S (0:Fin 1) + E S (0:Fin 1)", lin("accGrav")),
        "Cube": (f"accCube S = 6 * {Q0}^3 + 3 * U S (0:Fin 1)^3 + 3 * D S (0:Fin 1)^3 + 2 * L S (0:Fin 1)^3 + E S (0:Fin 1)^3", HC)}
def have(k): st, pr = LEMS[k]; return f"have h{k} : {st} := by\n" + "\n".join("  " + l for l in pr.splitlines())
P = lambda t: t.replace("@", "PaperNG.")
STEPS = [("D01", "(2*@q S - @u S - @d S = 0 ∧ 3*@q S + @l S = 0)", "(accSU3 S = 0 ∧ accSU2 S = 0)", ["SU3", "SU2"], "constructor <;> linarith [h.1, h.2]"),
         ("D02", "(6*(@q S)^3+2*(@l S)^3-3*(@u S)^3-3*(@d S)^3-(@x S)^3 = 0)", "(accCube S = 0)", ["Cube"], "linear_combination h"),
         ("D03", "(6*@q S + 2*@l S - 3*(@u S+@d S) - @x S = 0)", "(accGrav S = 0)", ["Grav"], "linarith")]
cases = []
for sid, cand, ref, lems, cl in STEPS:
    cand = P(cand); rc = raw(cand, NG)
    hv = "\n".join(have(k) for k in lems); rw = ", ".join(f"h{k}" for k in lems)
    cases.append({"id": sid + "_adp", "cand": cand, "ref": ref, "model": "las_adapters",
                  "proof_c2r": f"intro S h\nhave h : {rc} := h\n{hv}\nrw [{rw}]\n{cl}",
                  "proof_r2c": f"intro S h\nshow {rc}\n{hv}\nrw [{rw}] at h\n{cl}"})
tasks = A.defeq_tasks(NG)
tasks += [dict(t, step_id="SM_" + t["step_id"]) for t in A.defeq_tasks(SM)]
tasks += A.pair_tasks(NG, cases)
core = {x["step_id"]: x for x in json.load(open(f"{H}/../provenance/replay_16/core15.json"))}
rehe = {x["step_id"]: x for x in json.load(open(f"{H}/../rehearsal/translations.json"))}
P03 = alt("simp [accSU3, Fin.sum_univ_one]; constructor <;> intro h <;> linarith", "unfold accSU3; simp [Fin.sum_univ_one]; constructor <;> intro h <;> linarith",
          f"simp only [accSU3, {SO}] <;> constructor <;> intro h <;> linarith")
for sid in ("P03", "P05", "P08"):
    stmt = rehe[sid]["statement"]
    body = stmt.split(") : ", 1)[1]
    proof = core[sid]["proof"] if sid in core else P03
    ad = A.to_adapter_form(stmt, SM)
    tasks.append({"step_id": f"{sid}_adp", "statement": ad, "proof": f"show {body}\n{proof}", "model": "las_adapters"})
json.dump(tasks, open(f"{H}/translations.json", "w"), ensure_ascii=False, indent=1)
print(len(tasks), "tasks:", [t["step_id"] for t in tasks])
