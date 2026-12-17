#!/usr/bin/env python3
"""Генерация tasks.json для E2E-1 (кейс 2, Lohitsiri-Tong). Перевод шагов сделан Claude (Sonnet) по тексту статьи + пакету определений."""
import json, pathlib
H = pathlib.Path(__file__).resolve().parent
EQ = "6*q^3+2*l^3-3*u^3-3*d^3-x^3=0"
T = []
LEM = {}
def lem(name, ids):
    out = "import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas\nopen SM SMCharges SMACCs\n\n"
    for i in ids:
        st, pr = LEM[i]
        out += f"theorem L_{i} : {st} := by\n" + "\n".join("  " + l for l in pr.splitlines()) + "\n\n"
    return out
def add(id, statement, proof=None, kind=None, **kw):
    if proof and not proof.startswith("term:"): LEM[id] = (statement, proof)
    t = {"task": "prove" if proof else "typecheck", "id": id, "model": "claude-sonnet", "statement": statement}
    if proof: t["proof"] = proof
    t.update(kw); T.append(t)

# ---- определения (пакет): уравнения (1)-(3) в терминах SMNoGrav 1 ----
PV = "(S : (SMNoGrav 1).Charges) (q l u d x : ℚ) (hq : q = Q S (0 : Fin 1)) (hl : l = L S (0 : Fin 1)) (hu : u = U S (0 : Fin 1)) (hd : d = D S (0 : Fin 1)) (hx : x = E S (0 : Fin 1))"
PVs = "(S : (SMNoGrav 1).Charges) (q l u d x : ℚ) (hq : q = Q S (0 : Fin 1)) (hl : l = L S (0 : Fin 1)) (hu : u = -U S (0 : Fin 1)) (hd : d = -D S (0 : Fin 1)) (hx : x = -E S (0 : Fin 1))"
SUMS = "sum_SMSpecies_numberCharges_one, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue"
SIMP = None
def lin(name_defs, concl):
    return alt(
      f"subst hq hl hu hd hx\nsimp only [{name_defs}, {SUMS}]\n{concl}",
      f"subst hq hl hu hd hx\nsimp only [{name_defs}, SMCharges.toSpecies_apply_eq, {SUMS}]\n{concl}",
      f"subst hq hl hu hd hx\nsimp [{name_defs}, {SUMS}]\n{concl}")
C2 = "constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith"
C1 = "constructor <;> intro h <;> linarith"
CUBE = ("subst hq hl hu hd hx\nsimp [accCube, cubeTriLin, TriLinearSymm.toCubic, HomogeneousCubic.toFun, sum_SMSpecies_numberCharges_one, SMCharges.toSpecies_apply_eq]\nconstructor <;> intro h <;> nlinarith [h]",
        "subst hq hl hu hd hx\nsimp [accCube, cubeTriLin, TriLinearSymm.toCubic, sum_SMSpecies_numberCharges_one]\nring_nf\nconstructor <;> intro h <;> nlinarith [h]",
        "subst hq hl hu hd hx\nsimp [accCube, cubeTriLin, TriLinearSymm.toCubic, sum_SMSpecies_numberCharges_one]\nconstructor <;> intro h <;> linear_combination h",
        "subst hq hl hu hd hx\nsimp [accCube, cubeTriLin, TriLinearSymm.toCubic, sum_SMSpecies_numberCharges_one]\nconstructor <;> intro h <;> linear_combination (-1:ℚ) * h")
def alt(*tacs): return "first\n" + "\n".join("  | (" + t.replace("\n", "; ") + ")" for t in tacs)
add("D01_lit", f"{PV} : (accSU3 S = 0 ∧ accSU2 S = 0) ↔ (2*q - u - d = 0 ∧ 3*q + l = 0)", proof=lin("accSU3, accSU2", C2))
add("D01_sgn", f"{PVs} : (accSU3 S = 0 ∧ accSU2 S = 0) ↔ (2*q - u - d = 0 ∧ 3*q + l = 0)", proof=lin("accSU3, accSU2", C2))
add("D02_lit", f"{PV} : accCube S = 0 ↔ {EQ}", proof=alt(*CUBE))
add("D02_sgn", f"{PVs} : accCube S = 0 ↔ {EQ}", proof=alt(*CUBE))
add("D03_lit", f"{PV} : accGrav S = 0 ↔ 6*q + 2*l - 3*(u+d) - x = 0", proof=lin("accGrav", C1))
add("D03_sgn", f"{PVs} : accGrav S = 0 ↔ 6*q + 2*l - 3*(u+d) - x = 0", proof=lin("accGrav", C1))
# ---- главная теорема (в терминах пакета; целочисленность заряда как гипотеза) ----
add("M01_main", "∀ S : (SMNoGrav 1).Sols, ((∃ a : ℤ, Q S.val (0 : Fin 1) = a) ∧ (∃ a : ℤ, U S.val (0 : Fin 1) = a) ∧ (∃ a : ℤ, D S.val (0 : Fin 1) = a) ∧ (∃ a : ℤ, L S.val (0 : Fin 1) = a) ∧ (∃ a : ℤ, E S.val (0 : Fin 1) = a)) → accGrav S.val = 0",
    proof="intro S _\nexact SM.SMNoGrav.One.accGravSatisfied")
add("M01_main_noint", "∀ S : (SMNoGrav 1).Sols, accGrav S.val = 0", proof="intro S\nexact SM.SMNoGrav.One.accGravSatisfied")

# ---- шаги доказательства (чистая арифметика над ℤ/ℚ в обозначениях статьи) ----
add("S05_sum_even", "∀ q u d : ℤ, 2*q - u - d = 0 → Even (u + d)", proof="intro q u d h\nexact ⟨q, by omega⟩")
add("S06_diff_even", "∀ u d : ℤ, Even (u + d) → Even (u - d)", proof="rintro u d ⟨k, hk⟩\nexact ⟨u - k, by omega⟩")
add("S07_y", "∀ u d : ℤ, Even (u - d) → ∃ y : ℤ, u - d = 2 * y", proof="rintro u d ⟨k, hk⟩\nexact ⟨k, by omega⟩")
add("S08_l", "∀ q l : ℤ, 3*q + l = 0 → l = -3*q", proof="intro q l h\nomega")
add("S09_eq6", f"∀ q l u d x y : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → u - d = 2*y → {EQ} → x^3 + 18*q*y^2 + 54*q^3 = 0",
    proof="intro q l u d x y h1 h2 h3 h4\nhave hl : l = -3*q := by omega\nhave hu : u = q + y := by omega\nhave hd : d = q - y := by omega\nsubst hl hu hd\nlinear_combination (-1 : ℤ) * h4")
add("S10a_triv", "∀ q l u d x : ℤ, x = 0 → q = 0 → 3*q + l = 0 → 2*q - u - d = 0 → (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d)",
    proof="intro q l u d x hx hq h1 h2\nrefine ⟨hq, ?_, hx, ?_⟩ <;> omega")
add("S10b_triv", "∀ q l u d x : ℤ, (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) → x = 0 ∧ q = 0", proof="rintro q l u d x ⟨h1, h2, h3, h4⟩\nexact ⟨h3, h1⟩")
add("S11_qne0", "∀ q x y : ℤ, x^3 + 18*q*y^2 + 54*q^3 = 0 → q = 0 → x = 0",
    proof=alt("intro q x y h hq\nsubst hq\nsimpa using h", "intro q x y h hq\nsubst hq\nnorm_num at h\nexact h", "intro q x y h hq\nsubst hq\nnlinarith [h]"))
add("S12_scale", "∀ q x y : ℚ, q ≠ 0 → x^3 + 18*q*y^2 + 54*q^3 = 0 → (x/q)^3 + 18*(y/q)^2 + 54 = 0",
    proof="intro q x y hq h\nhave key : (x/q)^3 + 18*(y/q)^2 + 54 = (x^3 + 18*q*y^2 + 54*q^3)/q^3 := by field_simp\nrw [key, h]\nsimp")
add("S13a_fermat_to_curve", "∀ v w : ℚ, v + w ≠ 0 → v^3 + w^3 = 1 → (-6/(v+w))^3 + 18*(3*(v-w)/(v+w))^2 + 54 = 0",
    proof="intro v w hs h\nhave key : (-6/(v+w))^3 + 18*(3*(v-w)/(v+w))^2 + 54 = 216*(v^3+w^3-1)/(v+w)^3 := by\n  field_simp\n  ring\nrw [key, h]\nsimp")
add("S13b_curve_to_fermat", "∀ x y : ℚ, x^3 + 18*y^2 + 54 = 0 → ∃ v w : ℚ, v + w ≠ 0 ∧ x = -6/(v+w) ∧ y = 3*(v-w)/(v+w) ∧ v^3 + w^3 = 1",
    proof=("intro x y h\nhave hx : x ≠ 0 := by\n  rintro rfl\n  nlinarith [sq_nonneg y]\n"
           "have hs : -(3+y)/x + (y-3)/x = -6/x := by field_simp; ring\n"
           "have hd : -(3+y)/x - (y-3)/x = -2*y/x := by field_simp; ring\n"
           "refine ⟨-(3+y)/x, (y-3)/x, ?_, ?_, ?_, ?_⟩\n"
           "· rw [hs]; exact div_ne_zero (by norm_num) hx\n"
           "· rw [hs]; field_simp\n"
           "· rw [hd, hs]; field_simp; ring\n"
           "· field_simp\n  first | linear_combination h | linear_combination (-1 : ℚ) * h | nlinarith [h]"))
DEN = ("have e : (((v.num * w.den : ℤ):ℚ))^3 + (((w.num * v.den : ℤ):ℚ))^3 = ((((v.den * w.den : ℕ) : ℤ)):ℚ)^3 := by\n"
       "  push_cast\n  rw [← Rat.mul_den_eq_num v, ← Rat.mul_den_eq_num w]\n  linear_combination ((v.den:ℚ) * w.den)^3 * h\n"
       "have e' : (v.num * w.den)^3 + (w.num * v.den)^3 = (((v.den * w.den : ℕ) : ℤ))^3 := by exact_mod_cast e\n"
       "have ha : v.num * w.den ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hv) (by exact_mod_cast w.den_nz)\n"
       "have hb : w.num * v.den ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hw) (by exact_mod_cast v.den_nz)\n"
       "have hc : (((v.den * w.den : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero v.den_nz w.den_nz\n")
add("S14a_clear_denominators", "∀ v w : ℚ, v^3 + w^3 = 1 → v ≠ 0 → w ≠ 0 → ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^3 + b^3 = c^3",
    proof="intro v w h hv hw\n" + DEN + "exact ⟨_, _, _, ha, hb, hc, e'⟩")
add("S14b_FLT3_external", "FermatLastTheoremFor 3", proof="term: fermatLastTheoremThree", kind="imported_premise")
add("S14c_nontrivial_none", "∀ v w : ℚ, v^3 + w^3 = 1 → v = 0 ∨ w = 0",
    proof="intro v w h\nby_contra hcon\npush_neg at hcon\nobtain ⟨hv, hw⟩ := hcon\n" + DEN + "exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) _ _ _ ha hb hc e'")
add("S15_trivial_sols", "∀ v w : ℚ, v^3 + w^3 = 1 → (v = 0 ∨ w = 0) → (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 1)",
    proof=("intro v w h hvw\nrcases hvw with rfl | rfl\n"
           "· right\n  refine ⟨rfl, ?_⟩\n  have h' : w^3 = 1 := by linarith\n  have : (w-1)*(w^2+w+1) = 0 := by ring_nf; linarith\n"
           "  rcases mul_eq_zero.mp this with h1 | h1\n  · linarith\n  · nlinarith [sq_nonneg (w + 1/2)]\n"
           "· left\n  refine ⟨?_, rfl⟩\n  have h' : v^3 = 1 := by linarith\n  have : (v-1)*(v^2+v+1) = 0 := by ring_nf; linarith\n"
           "  rcases mul_eq_zero.mp this with h1 | h1\n  · linarith\n  · nlinarith [sq_nonneg (v + 1/2)]"))
add("S16a_unscale", "∀ q x y : ℚ, q ≠ 0 → ((x/q = -6/(1+0) ∧ y/q = 3*(1-0)/(1+0)) ∨ (x/q = -6/(0+1) ∧ y/q = 3*(0-1)/(0+1))) → x = -6*q ∧ (y = 3*q ∨ y = -3*q)",
    proof=("intro q x y hq h\nhave ex : x = x/q*q := (div_mul_cancel₀ x hq).symm\nhave ey : y = y/q*q := (div_mul_cancel₀ y hq).symm\n"
           "rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩\n"
           "· rw [h1] at ex\n  rw [h2] at ey\n  norm_num at ex ey\n  exact ⟨by linarith, Or.inl (by linarith)⟩\n"
           "· rw [h1] at ex\n  rw [h2] at ey\n  norm_num at ex ey\n  exact ⟨by linarith, Or.inr (by linarith)⟩"))
add("S16b_is_eq5", "∀ q l u d x y : ℤ, q ≠ 0 → 3*q + l = 0 → u - d = 2*y → u + d = 2*q → (x = -6*q ∧ (y = 3*q ∨ y = -3*q)) → (x = 2*l ∧ x = -3*(u+d) ∧ x = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q))",
    proof="intro q l u d x y hq h1 h2 h3 h4\nobtain ⟨hx, hy | hy⟩ := h4\n· refine ⟨by omega, by omega, hx, Or.inl (by omega)⟩\n· refine ⟨by omega, by omega, hx, Or.inr (by omega)⟩")
add("S17a_eq4_grav", "∀ q l u d x : ℚ, q = 0 → l = 0 → x = 0 → u = -d → 6*q + 2*l - 3*(u+d) - x = 0",
    proof="intro q l u d x hq hl hx hu\nsubst hq hl hx hu\nring")
add("S17b_eq5_grav", "∀ q l u d x : ℚ, x = 2*l → x = -3*(u+d) → x = -6*q → (u - d = 6*q ∨ u - d = -6*q) → 6*q + 2*l - 3*(u+d) - x = 0",
    proof="intro q l u d x h1 h2 h3 h4\nlinarith")
S18P = """intro q l u d x h1 h2 h4
have hy : u - d = 2 * (u - q) := by omega
have h6 := L_S09_eq6 q l u d x (u - q) h1 h2 hy h4
by_cases hq : q = 0
· left
  have hx := L_S11_qne0 q x (u - q) h6 hq
  refine ⟨hq, by omega, hx, by omega⟩
· right
  have hqQ : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have h6Q : (x:ℚ)^3 + 18*(q:ℚ)*((u-q : ℤ):ℚ)^2 + 54*(q:ℚ)^3 = 0 := by exact_mod_cast h6
  have h7 := L_S12_scale (q:ℚ) (x:ℚ) ((u-q:ℤ):ℚ) hqQ h6Q
  obtain ⟨v, w, hs, hxv, hyv, hf⟩ := L_S13b_curve_to_fermat _ _ h7
  have hvw := L_S15_trivial_sols v w hf (L_S14c_nontrivial_none v w hf)
  have hu' : ((x:ℚ) = -6*(q:ℚ)) ∧ (((u-q:ℤ):ℚ) = 3*(q:ℚ) ∨ ((u-q:ℤ):ℚ) = -3*(q:ℚ)) := by
    apply L_S16a_unscale (q:ℚ) (x:ℚ) ((u-q:ℤ):ℚ) hqQ
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨hxv, hyv⟩
    · right; exact ⟨hxv, hyv⟩
  obtain ⟨hx6, hy3⟩ := hu'
  have hx6' : x = -6*q := by exact_mod_cast hx6
  have hy3' : (u - q = 3*q) ∨ (u - q = -3*q) := by
    rcases hy3 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  exact L_S16b_is_eq5 q l u d x (u - q) hq h2 hy (by omega) ⟨hx6', hy3'⟩"""
S18S = f"∀ q l u d x : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → {EQ} → (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ x = -3*(u+d) ∧ x = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q))"
DEPS = ["S09_eq6","S11_qne0","S12_scale","S13b_curve_to_fermat","S14c_nontrivial_none","S15_trivial_sols","S16a_unscale","S16b_is_eq5"]
add("S18_classification", S18S, proof=S18P, header=lem("", DEPS))
add("S19_main_int", f"∀ q l u d x : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → {EQ} → 6*q + 2*l - 3*(u+d) - x = 0",
    proof="intro q l u d x h1 h2 h4\nrcases L_S18_classification q l u d x h1 h2 h4 with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;> omega", header=lem("", DEPS + ["S18_classification"]))
add("S20_real_irrational", f"∃ q l u d x : ℝ, 2*q - u - d = 0 ∧ 3*q + l = 0 ∧ 6*q^3+2*l^3-3*u^3-3*d^3-x^3 = 0 ∧ _root_.Irrational (x/q)", header="import Mathlib\nimport Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas")
add("S21_known_classification_external", f"∀ q l u d x : ℚ, 2*q - u - d = 0 → 3*q + l = 0 → {EQ} → 6*q + 2*l - 3*(u+d) - x = 0 → (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ x = -3*(u+d) ∧ x = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q))", kind="imported_premise")
json.dump(T, open(H / "harness2_case2" / "tasks.json", "w"), ensure_ascii=False, indent=1)
print(len(T), "tasks")
