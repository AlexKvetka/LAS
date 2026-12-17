#!/usr/bin/env python3
"""D_equiv: доказательство эквивалентности «перевод статьи <-> определение PhysLib» для D01-D03 (кейс 2).
_sgn: u=-U, d=-D, x=-E (знаковая конвенция статьи 2q-u-d...); _lit: u=U (наивный перевод) - ожидаем неэквивалентность."""
import json, pathlib
H = pathlib.Path(__file__).resolve().parent
HDR = ("import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas\nopen SM SMCharges SMACCs\n"
       "set_option backward.isDefEq.respectTransparency false\n\n")
EQ = "6*q^3+2*l^3-3*u^3-3*d^3-x^3=0"
BIND = "(S : (SMNoGrav 1).Charges) (q l u d x : ℚ) (hq : q = Q S (0 : Fin 1)) (hl : l = L S (0 : Fin 1)) (hu : u = {s}U S (0 : Fin 1)) (hd : d = {s}D S (0 : Fin 1)) (hx : x = {s}E S (0 : Fin 1))"
PV, PVs = BIND.format(s=""), BIND.format(s="-")
def alt(*tacs): return "first\n" + "\n".join("  | (" + t.replace("\n", "; ") + ")" for t in tacs)
SO = "LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one"
def lin(acc, rhs):
    return alt(f"simp only [{acc}, {SO}] <;> ring", f"simp [{acc}, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring", "rfl")
CUBE_RHS = "6 * Q S (0:Fin 1)^3 + 3 * U S (0:Fin 1)^3 + 3 * D S (0:Fin 1)^3 + 2 * L S (0:Fin 1)^3 + E S (0:Fin 1)^3"
HC = alt("simp only [HomogeneousCubic, accCube, cubeTriLin, TriLinearSymm.toCubic_apply, TriLinearSymm.mk₃_toFun_apply_apply]\n"
         "simp only [toSpecies_apply_eq, Fin.isValue, sum_SMSpecies_numberCharges_one, Fin.zero_eta, neg_mul]\nring",
         "simp [accCube, cubeTriLin, TriLinearSymm.toCubic_apply, TriLinearSymm.mk₃_toFun_apply_apply, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one]\nring",
         "simp [accCube, cubeTriLin, TriLinearSymm.toCubic, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one]\nring")
LEMS = {
 "SU3": ("accSU3 S = 2 * Q S (0:Fin 1) + U S (0:Fin 1) + D S (0:Fin 1)", lin("accSU3", "")),
 "SU2": ("accSU2 S = 3 * Q S (0:Fin 1) + L S (0:Fin 1)", lin("accSU2", "")),
 "Grav": ("accGrav S = 6 * Q S (0:Fin 1) + 3 * U S (0:Fin 1) + 3 * D S (0:Fin 1) + 2 * L S (0:Fin 1) + E S (0:Fin 1)", lin("accGrav", "")),
 "Cube": (f"accCube S = {CUBE_RHS}", HC),
}
def have(k):
    st, pr = LEMS[k]
    return f"have h{k} : {st} := by\n" + "\n".join("  " + l for l in pr.splitlines())
T = []
def add(id, statement, proof, **kw):
    T.append(dict({"task": "prove", "id": id, "model": "claude-sonnet", "header": HDR, "statement": statement, "proof": proof}, **kw))
# диагностика: леммы-разложения отдельно (S : (SMNoGrav 1).Charges)
for k, (st, pr) in []:
    add(f"H_{k}", f"(S : (SMNoGrav 1).Charges) : {st}", pr)
SUB = "subst hq hl hu hd hx"
C2 = "constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith"
C1 = "constructor <;> intro h <;> linarith"
CC = "constructor <;> intro h <;> linear_combination h"
for tag, P in ():
    add(f"D01_{tag}", f"{P} : (accSU3 S = 0 ∧ accSU2 S = 0) ↔ (2*q - u - d = 0 ∧ 3*q + l = 0)",
        f"{SUB}\n{have('SU3')}\n{have('SU2')}\nrw [hSU3, hSU2]\n{C2}")
    add(f"D02_{tag}", f"{P} : accCube S = 0 ↔ {EQ}", f"{SUB}\n{have('Cube')}\nrw [hCube]\n{CC}")
    add(f"D03_{tag}", f"{P} : accGrav S = 0 ↔ 6*q + 2*l - 3*(u+d) - x = 0", f"{SUB}\n{have('Grav')}\nrw [hGrav]\n{C1}")
# неэквивалентность наивного перевода u=U: нужен заряд с заданными видами
EXT = "toSpeciesEquiv (n := 1)"
EX = ("have hex : ∀ a b c e f : ℚ, ∃ S : (SMNoGrav 1).Charges, Q S (0:Fin 1) = a ∧ U S (0:Fin 1) = b ∧ D S (0:Fin 1) = c ∧ L S (0:Fin 1) = e ∧ E S (0:Fin 1) = f := by\n"
      "  intro a b c e f\n  refine ⟨(toSpeciesEquiv (n := 1)).symm (fun s _ => ![a, b, c, e, f] s), ?_⟩\n"
      "  have key := Equiv.apply_symm_apply (toSpeciesEquiv (n := 1)) (fun s _ => ![a, b, c, e, f] s)\n"
      "  simp only [SMCharges.toSpecies_apply_eq, key]\n  simp")
add("N01_lit_neg", "¬ (∀ (S : (SMNoGrav 1).Charges), (accSU3 S = 0 ∧ accSU2 S = 0) ↔ (2*Q S (0:Fin 1) - (U S (0:Fin 1)) - (D S (0:Fin 1)) = 0 ∧ 3*Q S (0:Fin 1) + L S (0:Fin 1) = 0))",
    f"intro h\n{EX}\nobtain ⟨S, h1, h2, h3, h4, h5⟩ := hex 1 (-2) 0 (-3) 0\n{have('SU3')}\n{have('SU2')}\nhave := (h S).mp (by rw [hSU3, hSU2, h1, h2, h3, h4]; norm_num)\nrw [h1, h2, h3] at this\nnorm_num at this")
add("N02_lit_neg_grav", "¬ (∀ (S : (SMNoGrav 1).Charges), accGrav S = 0 ↔ 6*Q S (0:Fin 1) + 2*L S (0:Fin 1) - 3*((U S (0:Fin 1)) + (D S (0:Fin 1))) - (E S (0:Fin 1)) = 0)",
    f"intro h\n{EX}\nobtain ⟨S, h1, h2, h3, h4, h5⟩ := hex 1 (-2) 0 0 0\n{have('Grav')}\nhave := (h S).mp (by rw [hGrav, h1, h2, h3, h4, h5]; norm_num)\nrw [h1, h2, h3, h4, h5] at this\nnorm_num at this")
json.dump(T, open(H / "harness2_dequiv" / "tasks.json", "w"), ensure_ascii=False, indent=1)
print(len(T), "tasks")
