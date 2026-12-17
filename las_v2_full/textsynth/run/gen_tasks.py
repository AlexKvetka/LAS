#!/usr/bin/env python3
"""Генерация tasks.json для слепого прогона: переводы шагов T01..T24 + попытки доказательства S и отрицания NEG."""
import json, sys
H2 = "import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas\nimport Mathlib.NumberTheory.FLT.Three\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\nset_option linter.deprecated false\n"
LINT = "set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\nset_option linter.deprecated false\n"
H3_BASE = ("import Physlib.QFT.QED.AnomalyCancellation.Even.Parameterization\n"
           "import Physlib.QFT.QED.AnomalyCancellation.Odd.Parameterization\nopen PureU1\n" + LINT)
CUBE_EQ = r'''
/-- Вспомогательная лемма: кубическое ограничение PhysLib развёрнуто в сумму кубов. -/
theorem cube_eq (n : ℕ) (z : (PureU1 n).Charges) : accCube n z = ∑ i, z i ^ 3 := by
  first
    | (show (∑ i, z i * z i * z i) = ∑ i, z i ^ 3
       exact Finset.sum_congr rfl (fun i _ => by ring))
    | (simp only [HomogeneousCubic, accCube, TriLinearSymm.toCubic, accCubeTriLinSymm, TriLinearSymm.mk₃_toFun_apply_apply]
       exact Finset.sum_congr rfl (fun i _ => by ring))
    | (simp [accCube, accCubeTriLinSymm, TriLinearSymm.toCubic, pow_three])
    | rfl
'''
CUBICX = r'''
/-- Кубика X (после исключения последней координаты z_n = -Σ x_i): F(x) = Σ x_i^3 + (-Σ x_i)^3. -/
def cubicX (m : ℕ) (x : Fin m → ℚ) : ℚ := ∑ i, x i ^ 3 + (-∑ i, x i) ^ 3
'''
H3 = H3_BASE + CUBE_EQ + CUBICX

def alt(*blocks):
    out = ["first"]
    for b in blocks:
        ls = b.strip("\n").splitlines()
        out.append("  | (" + ls[0])
        out += ["     " + l for l in ls[1:]]
        out[-1] += ")"
    return "\n".join(out)

GEN_S = alt("intros; omega", "intros; nlinarith", "intros; simp_all", "aesop", "intros; norm_num")
GEN_N = alt("intro h; simp at h", "intro h; omega", "intro h; aesop", "intro h; norm_num at h", "intro h; nlinarith [h]")

steps = {}
def step(i, case, stmt, S=None, N=None, note=""):
    steps[i] = dict(case=case, stmt=stmt.strip(), S=S or GEN_S, N=N or GEN_N, note=note)

# ---------------- case 2 ----------------
step("T01","case2","∀ q l : ℤ, 3*q + l = 0 → l = 3*q",
  N="intro h\nhave := h 1 (-3) (by norm_num)\nomega")
step("T03","case2","∀ v w : ℚ, v^3 + w^3 = 1 ∧ (v = 0 ∨ w = 0) → (v, w) = (1, 0) ∨ (v, w) = (0, 1)",
  S=r'''
have key : ∀ t : ℚ, t^3 = 1 → t = 1 := by
  intro t ht
  have h1 : (t - 1) * (t^2 + t + 1) = 0 := by linear_combination ht
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · nlinarith [sq_nonneg (t + 1/2)]
rintro v w ⟨h, hv | hw⟩
· subst hv
  have h' : w^3 = 1 := by simpa using h
  right
  rw [key w h']
· subst hw
  have h' : v^3 = 1 := by simpa using h
  left
  rw [key v h']
''')
step("T04","case2","∀ u d : ℤ, Even (u + d) → Odd (u - d)",
  N=r'''
intro h
have := h 0 0 ⟨0, by norm_num⟩
obtain ⟨k, hk⟩ := this
omega
''')
step("T05","case2","∀ q l u d x : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → 6*q + 2*l - 3*(u + d) - x = 0",
  N="intro h\nhave := h 0 0 0 0 1 (by norm_num) (by norm_num)\nomega",
  note="(1),(2) прочитаны как 2q-u-d=0 и 3q+l=0 (по соседним шагам набора)")
step("T09","case2",
 "∀ q l u d x : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0 → (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ 2*l = -3*(u + d) ∧ -3*(u + d) = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q))",
 S=r'''
rintro q l u d x h1 h2 h3
obtain ⟨y, hu, hd⟩ : ∃ y, u = q + y ∧ d = q - y := ⟨q - d, by omega, by omega⟩
have hl : l = -3*q := by omega
have key : x^3 + 18*q*y^2 + 54*q^3 = 0 := by
  rw [hl, hu, hd] at h3
  linear_combination (-1:ℤ) * h3
have hfl : FermatLastTheoremWith ℤ 3 := by
  first
    | exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
    | exact (((fermatLastTheoremWith_nat_int_rat_tfae 3).out 0 1 : FermatLastTheoremWith ℕ 3 ↔ FermatLastTheoremWith ℤ 3)).mp fermatLastTheoremThree
have cube_inj : ∀ a b : ℤ, a^3 = b^3 → a = b := fun a b h => (Odd.strictMono_pow (by decide : Odd 3)).injective h
by_cases hx : x = 0
· have h18 : 18 * (q * (y^2 + 3*q^2)) = 0 := by rw [hx] at key; linear_combination key
  have h18' : q * (y^2 + 3*q^2) = 0 := by linarith
  rcases mul_eq_zero.mp h18' with hq | hq
  · omega
  · have hq2 : q^2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg q]
    have : q = 0 := by simpa using hq2
    omega
· by_cases hq : q = 0
  · exfalso
    rw [hq] at key
    exact hx (by simpa using key)
  · have e : (-(3*q+y))^3 + (y-3*q)^3 = x^3 := by linear_combination (-1:ℤ) * key
    have hab : -(3*q+y) = 0 ∨ y - 3*q = 0 := by
      by_contra hcon
      push_neg at hcon
      exact hfl _ _ _ hcon.1 hcon.2 hx e
    rcases hab with ha | hb
    · have hy : y = -3*q := by omega
      have e2 : x^3 = (-6*q)^3 := by
        rw [hy] at e
        linear_combination (-1:ℤ) * e
      have := cube_inj _ _ e2
      omega
    · have hy : y = 3*q := by omega
      have e2 : x^3 = (-6*q)^3 := by
        rw [hy] at e
        linear_combination (-1:ℤ) * e
      have := cube_inj _ _ e2
      omega
''')
step("T12","case2",
 "∀ q l u d x y : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → u - d = 2*y → q ≠ 0 → x = -6*q → (y = 3*q ∨ y = -3*q) → x = 2*l ∧ 2*l = -3*(u + d) ∧ -3*(u + d) = -6*q ∧ (u - d = 3*q ∨ u - d = -3*q)",
 N="intro h\nhave := h 1 (-3) 4 (-2) (-6) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))\nomega",
 note="контекст: (1),(2) как 2q-u-d=0, 3q+l=0; y из шага T14 (u-d=2y); ± как независимая дизъюнкция")
step("T14","case2",
 "∀ q l u d x y : ℤ, l = -3*q → u + d = 2*q → u - d = 2*y → 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0 → x^3 + 18*q*y^2 - 54*q^3 = 0",
 N="intro h\nhave := h 1 (-3) 4 (-2) (-6) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)\nnorm_num at this")
step("T15","case2","∀ q x y : ℤ, x^3 + 18*q*y^2 + 54*q^3 = 0 → q = 0 → y = 0",
  N="intro h\nhave := h 0 0 1 (by norm_num) rfl\nnorm_num at this")
step("T18","case2","∀ q u d : ℤ, 2*q - u - d = 0 → Even (u + d)",
  S="intro q u d h\nexact ⟨q, by omega⟩")
step("T20","case2","∀ v w : ℚ, v^3 + w^3 = 1 → v + w ≠ 0 → (-6/(v+w))^3 + 18*(2*(v-w)/(v+w))^2 + 54 = 0",
  N="intro h\nhave := h 1 0 (by norm_num) (by norm_num)\nnorm_num at this")
step("T23","case2","∀ q l u d x : ℤ, 2*q - u - d = 0 → 3*q + l = 0 → x = 0 → q = 0 → (l = 0 ∧ u = -d) ∧ (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d)",
  S="intro q l u d x h1 h2 hx hq\nomega")
step("T24","case2","∀ v w : ℚ, v ≠ 0 → w ≠ 0 → v^3 + w^3 = 1 → ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^3 + b^3 = c^3",
  S=r'''
intro v w hv hw h
have hdv : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
have hdw : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_nz
have e : ((v.num : ℚ) / v.den)^3 + ((w.num : ℚ) / w.den)^3 = 1 := by
  rw [Rat.num_div_den, Rat.num_div_den]; exact h
field_simp at e
have key : ((v.num : ℚ) * w.den)^3 + ((w.num : ℚ) * v.den)^3 = ((v.den : ℚ) * w.den)^3 := by
  first | linear_combination e | linear_combination (-1:ℚ) * e
refine ⟨v.num * w.den, w.num * v.den, ((v.den * w.den : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
· exact mul_ne_zero (Rat.num_ne_zero.mpr hv) (by exact_mod_cast w.den_nz)
· exact mul_ne_zero (Rat.num_ne_zero.mpr hw) (by exact_mod_cast v.den_nz)
· exact_mod_cast Nat.mul_ne_zero v.den_nz w.den_nz
· exact_mod_cast key
''')

# ---------------- case 3 ----------------
step("T02","case3","∀ (n : ℕ) (z : (PureU1 n).Charges), accCube n z = 0 ↔ ∑ i, z i ^ 3 = 0",
  S="intro n z\nrw [cube_eq]")
step("T06","case3","∀ (n : ℕ) (z : (PureU1 n).Charges) (lam : ℚ), lam ≠ 0 → accGrav n z = 0 → accCube n z = 0 → accGrav n (lam • z) = 0 ∧ accCube n (lam • z) = 0",
  S=alt(r'''
intro n z lam hl h1 h2
refine ⟨?_, ?_⟩
· rw [map_smul, h1, smul_zero]
· rw [map_smulₛₗ, h2]
  simp
''', r'''
intro n z lam hl h1 h2
refine ⟨?_, ?_⟩
· rw [map_smul, h1, smul_zero]
· rw [cube_eq] at h2 ⊢
  show ∑ i, (lam * z i) ^ 3 = 0
  simp only [mul_pow]
  rw [← Finset.mul_sum, h2, mul_zero]
''', r'''
intro n z lam hl h1 h2
refine ⟨?_, ?_⟩
· rw [map_smul, h1, smul_zero]
· have e : accCube n (lam • z) = lam ^ 3 * accCube n z := (accCube n).map_smul' lam z
  rw [e, h2, mul_zero]
'''))
step("T08","case3","∀ z : (PureU1 2).Charges, (accGrav 2 z = 0 ∧ accCube 2 z = 0) ↔ z (0 : Fin 2) - z (1 : Fin 2) = 0",
  N=r'''
intro h
have hz := (h (fun _ => (1:ℚ))).mpr (by norm_num)
have h2 : (∑ i : Fin 2, (1:ℚ)) = 0 := hz.1
norm_num at h2
''',
  note="вторая часть («форма (2.2) тождественно нулю») не определена в тексте; переведена только первая конъюнкция. Её опровержение опровергает всю конъюнкцию; её доказательство не дало бы accept")
step("T11","case3","cubicX 5 ![3, -2, 0, -2, 2] = 0 ∧ cubicX 5 ![0, 1, -1, -1, 1] = 0",
  S=alt("constructor <;> norm_num [cubicX, Fin.sum_univ_five]", "constructor <;> simp [cubicX, Fin.sum_univ_five] <;> norm_num"),
  N=alt("intro h\nhave := h.1\nnorm_num [cubicX, Fin.sum_univ_five] at this", "intro h\nhave := h.1\nsimp [cubicX, Fin.sum_univ_five] at this\nnorm_num at this"),
  note="X = {x ∈ P^{n-2}: Σ x_i^3 + (-Σ x_i)^3 = 0}, n=6, координаты p — первые n-1 компонент z (z_n исключается); в тексте X не определена")
step("T16","case3","∀ (n : ℕ) (z : (PureU1 n).Charges), accGrav n z = 0 → accCube n z = 0 → ∃ (D : ℕ) (w : Fin n → ℤ), 0 < D ∧ (∀ i, (w i : ℚ) = D * z i) ∧ ∑ i, w i = 0 ∧ ∑ i, (w i)^3 = 0",
  S=r'''
intro n z h1 h2
have hs : ∑ i, z i = 0 := h1
have hc : ∑ i, z i ^ 3 = 0 := by rw [← cube_eq]; exact h2
have hex : ∃ (D : ℕ) (w : Fin n → ℤ), 0 < D ∧ ∀ i, (w i : ℚ) = D * z i := by
  refine ⟨∏ i, (z i).den, fun i => (z i).num * ∏ j ∈ Finset.univ.erase i, ((z j).den : ℤ), ?_, ?_⟩
  · exact Finset.prod_pos (fun i _ => (z i).den_pos)
  · intro i
    have hD : ((∏ j, (z j).den : ℕ) : ℚ) = ((z i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((z j).den : ℚ) := by
      push_cast
      exact (Finset.mul_prod_erase Finset.univ (fun j => ((z j).den : ℚ)) (Finset.mem_univ i)).symm
    rw [hD]
    push_cast
    have hq : (z i) * ((z i).den : ℚ) = ((z i).num : ℚ) := Rat.mul_den_eq_num (z i)
    rw [← hq]
    ring
obtain ⟨D, w, hD, hw⟩ := hex
refine ⟨D, w, hD, hw, ?_, ?_⟩
· have : ((∑ i, w i : ℤ) : ℚ) = 0 := by
    push_cast
    simp_rw [hw]
    rw [← Finset.mul_sum, hs]
    simp
  exact_mod_cast this
· have : ((∑ i, (w i)^3 : ℤ) : ℚ) = 0 := by
    push_cast
    simp_rw [hw, mul_pow]
    rw [← Finset.mul_sum, hc]
    simp
  exact_mod_cast this
''')
step("T17","case3","∀ z : (PureU1 1).Charges, (accGrav 1 z = 0 ∧ accCube 1 z = 0) ↔ z (0 : Fin 1) = 0",
  S=r'''
intro z
constructor
· rintro ⟨h1, _⟩
  have h : ∑ i : Fin 1, z i = 0 := h1
  simpa using h
· intro h
  refine ⟨?_, ?_⟩
  · have h' : ∑ i : Fin 1, z i = 0 := by simpa using h
    exact h'
  · rw [cube_eq]
    simp [h]
''')
step("T22","case3","∀ a b : ℚ, cubicX 3 (fun i => a * (![1, 1, -1] : Fin 3 → ℚ) i + b * (![0, 1, -1] : Fin 3 → ℚ) i) = 0",
  S=alt("intro a b\nsimp [cubicX, Fin.sum_univ_three]\nring", "intro a b\nsimp [cubicX, Fin.sum_univ_three]", "intro a b\nnorm_num [cubicX, Fin.sum_univ_three]\nring"),
  N=alt("intro h\nhave := h 1 1\nnorm_num [cubicX, Fin.sum_univ_three] at this", "intro h\nhave := h 1 0\nnorm_num [cubicX, Fin.sum_univ_three] at this"),
  note="n=4: X ⊂ P^2, точка [x1:x2:x3] -> z=(x1,x2,x3,-Σx); L = {α1 v1 + α2 v2}")

NOTFORM = {"T07":"форма (2.2) не определена ни в тексте, ни в пакете",
           "T10":"хорда L1, плоскости Γ1,Γ2, величины k_i,l_i и кубика (2.3) не определены",
           "T13":"плоскости Γ1,Γ2 не определены в тексте/пакете",
           "T19":"d, R_i, r_i, X не определены",
           "T21":"форма F, точки d, r, R_i не определены"}

def build(step_ids=None):
    tasks = []
    for i, s in sorted(steps.items()):
        hdr = H2 if s["case"] == "case2" else H3
        tasks.append(dict(id=f"{i}_typecheck", task="typecheck", header=hdr, statement=s["stmt"]))
        tasks.append(dict(id=f"{i}_S", task="prove", header=hdr, statement=s["stmt"], proof=s["S"]))
        tasks.append(dict(id=f"{i}_N", task="prove", header=hdr, statement="¬ (" + s["stmt"] + ")", proof=s["N"]))
    probe_h = H3_BASE
    tasks.append(dict(id="P1", task="raw", src=probe_h + "\n#print accCube\n#print TriLinearSymm.toCubic\n#check @HomogeneousCubic\n#print HomogeneousCubic\n"
        "example (n : ℕ) (z : (PureU1 n).Charges) : accCube n z = ∑ i, z i ^ 3 := by\n  simp? [accCube, accCubeTriLinSymm, TriLinearSymm.toCubic]\n"))
    import os
    only = os.environ.get("ONLY")
    if only: tasks = [t for t in tasks if t["id"].split("_")[0] in only.split(",")]
    return tasks

if __name__ == "__main__":
    t = build()
    json.dump(t, open("/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/textsynth/run/" + __import__("os").environ.get("TASKS","tasks.json"), "w"), ensure_ascii=False, indent=1)
    json.dump({k: dict(case=v["case"], stmt=v["stmt"], note=v["note"]) for k, v in steps.items()}, open("/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/textsynth/run/translations.json", "w"), ensure_ascii=False, indent=1)
    json.dump(NOTFORM, open("/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/textsynth/run/notformalized.json", "w"), ensure_ascii=False, indent=1)
    print(len(t), "tasks;", len(steps), "translated")
