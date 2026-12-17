#!/usr/bin/env python3
"""Пары (кандидат, эталон) для dev-прогона направления. case1: e2/inputs.yaml ref_lean x candidates_{sonnet,haiku,atf,stepfun}.json
(те же 28 пар, что в equiv E2); case2: D01-D03 (знаковая _sgn и наивная _lit, pointwise по S) из e2e1/D_equiv_report.md."""
import json, pathlib, sys, yaml
H = pathlib.Path(__file__).resolve().parent; L = H.parent
sys.path.insert(0, str(H.parents[3] / "tools"))
import las_direction as D

# ---- case 1
ref = {s["id"]: s["ref_lean"] for s in yaml.safe_load(open(L / "e2/inputs.yaml"))["steps"]}
pairs1 = []
for m in ("sonnet", "haiku", "atf", "stepfun"):
    for c in json.load(open(L / f"e2/candidates_{m}.json")):
        st = (c.get("lean_statement") or "").strip()
        if "sorry" in st: print("skip (sorry in candidate):", m, c["step_id"]); continue
        pairs1.append({"id": f"{m}_{c['step_id']}", "cand": st, "ref": ref[c["step_id"]], "model": m})
(H / "case1").mkdir(exist_ok=True)
json.dump(pairs1, open(H / "case1/pairs.json", "w"), ensure_ascii=False, indent=1)
HDR1 = "import Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential\nopen TwoHiggsDoublet\n"
(H / "case1/header.lean").write_text(HDR1)

# ---- case 2 (pointwise: общие binders, cand/ref - тела)
HDR2 = ("import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas\nopen SM SMCharges SMACCs\n"
        "set_option backward.isDefEq.respectTransparency false\n")
(H / "case2").mkdir(exist_ok=True)
(H / "case2/header.lean").write_text(HDR2)
BIND = "(S : (SMNoGrav 1).Charges) (q l u d x : ℚ) (hq : q = Q S (0 : Fin 1)) (hl : l = L S (0 : Fin 1)) (hu : u = {s}U S (0 : Fin 1)) (hd : d = {s}D S (0 : Fin 1)) (hx : x = {s}E S (0 : Fin 1))"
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
EX = ("have hex : ∀ a b c e f : ℚ, ∃ S : (SMNoGrav 1).Charges, Q S (0:Fin 1) = a ∧ U S (0:Fin 1) = b ∧ D S (0:Fin 1) = c ∧ L S (0:Fin 1) = e ∧ E S (0:Fin 1) = f := by\n"
      "  intro a b c e f\n  refine ⟨(toSpeciesEquiv (n := 1)).symm (fun s _ => ![a, b, c, e, f] s), ?_⟩\n"
      "  have key := Equiv.apply_symm_apply (toSpeciesEquiv (n := 1)) (fun s _ => ![a, b, c, e, f] s)\n"
      "  simp only [SMCharges.toSpecies_apply_eq, key]\n  simp")
INTRO = "intro S q l u d x hq hl hu hd hx h\nsubst hq hl hu hd hx\n"
# шаги: (id, cand-тело, ref-тело, леммы, закрытие c2r, закрытие r2c, контрпримеры lit (c2r, r2c) как (Q,U,D,L,E))
STEPS = [
 ("D01", "(2*q - u - d = 0 ∧ 3*q + l = 0)", "(accSU3 S = 0 ∧ accSU2 S = 0)", ["SU3", "SU2"],
  "constructor <;> linarith [h.1, h.2]", "constructor <;> linarith [h.1, h.2]", ("1 2 0 (-3) 0", "1 (-2) 0 (-3) 0")),
 ("D02", "(6*q^3+2*l^3-3*u^3-3*d^3-x^3 = 0)", "(accCube S = 0)", ["Cube"],
  "linear_combination h", "linear_combination h", ("1 1 1 0 0", "1 (-1) (-1) 0 0")),
 ("D03", "(6*q + 2*l - 3*(u+d) - x = 0)", "(accGrav S = 0)", ["Grav"],
  "linarith", "linarith", ("1 2 0 0 0", "1 (-2) 0 0 0")),
]
pairs2 = []
for tag, s in (("sgn", "-"), ("lit", "")):
    for sid, cand, rf, lems, c2r, r2c, cex in STEPS:
        hv = "\n".join(have(k) for k in lems); rw = ", ".join(f"h{k}" for k in lems)
        p = {"id": f"{sid}_{tag}", "binders": BIND.format(s=s), "cand": cand, "ref": rf, "model": "claude-sonnet",
             "proof_c2r": f"{INTRO}{hv}\nrw [{rw}]\n{c2r}",
             "proof_r2c": f"{INTRO}{hv}\nrw [{rw}] at h\n{r2c}"}
        if tag == "lit":
            for key, vals in (("c2r", cex[0]), ("r2c", cex[1])):
                allh = ", ".join(f"h{k}" for k in ("SU3", "SU2", "Grav", "Cube")) 
                p["neg_" + key] = (f"intro h\n{EX}\n{hv}\nobtain ⟨S, h1, h2, h3, h4, h5⟩ := hex {vals}\n"
                                   f"have h' := h S ({Q0}) (L S (0:Fin 1)) (U S (0:Fin 1)) (D S (0:Fin 1)) (E S (0:Fin 1)) rfl rfl rfl rfl rfl\n"
                                   f"have hh := h' (by norm_num [{rw}, h1, h2, h3, h4, h5])\n"
                                   f"norm_num [{rw}, h1, h2, h3, h4, h5] at hh")
        pairs2.append(p)
json.dump(pairs2, open(H / "case2/pairs_v2.json", "w"), ensure_ascii=False, indent=1)
for c in ("case1", "case2"):
    ps = json.load(open(H / c / ("pairs_v2.json" if c=="case2" else "pairs.json")))
    ts = D.direction_tasks(ps)
    json.dump(ts, open(H / c / ("translations_v2.json" if c=="case2" else "translations.json"), "w"), ensure_ascii=False, indent=1)
    print(c, len(ps), "pairs", len(ts), "tasks")
