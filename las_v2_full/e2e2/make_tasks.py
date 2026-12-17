#!/usr/bin/env python3
"""E2E-2 (кейс 3, Allanach-Gripaios-Tooby-Smith arXiv:1912.04804): tasks.json + steps.json. Перевод шагов сделан Claude (Sonnet) по тексту статьи + пакету (--bodies).
Раунд задаётся переменной окружения ROUND (1..3); вариации доказательств для раундов 2-3 лежат в FIX (словарь id -> proof)."""
import json, pathlib, os, sys
H = pathlib.Path(__file__).resolve().parent
RND = int(os.environ.get("ROUND", "1"))
BASE = ("import Physlib.QFT.QED.AnomalyCancellation.Even.Parameterization\n"
        "import Physlib.QFT.QED.AnomalyCancellation.Odd.Parameterization\n"
        "open PureU1\n\n"
        "/-- (2.2): кубика после исключения z_n (m = n-1 координат). -/\n"
        "def Fc (m : ℕ) (x : Fin m → ℚ) : ℚ := ∑ i, x i ^ 3 - (∑ i, x i) ^ 3\n\n")
T, LEM, STEPS = [], {}, []
FIX = {}
if (H / "fix.json").exists(): FIX = json.load(open(H / "fix.json"))
def lem(ids, base=None):
    out = base or BASE
    for i in ids:
        st, pr = LEM[i]
        out += f"theorem L_{i} : {st} := by\n" + "\n".join("  " + l for l in pr.splitlines()) + "\n\n"
    return out
def alt(*tacs): return "first\n" + "\n".join("  | (" + t.replace("\n", "; ") + ")" for t in tacs)
def step(sid, ref, desc, status, note=""):
    STEPS.append(dict(step_id=sid, ref=ref, desc=desc, trans=status, note=note))
def add(id, statement, proof=None, deps=(), task=None, **kw):
    if id in FIX: proof = FIX[id]
    if proof and not proof.startswith("term:"): LEM[id] = (statement, proof)
    t = {"task": task or ("prove" if proof else "typecheck"), "id": id, "model": "claude-sonnet", "statement": statement, "header": lem(deps)}
    if proof: t["proof"] = proof
    t.update(kw); T.append(t)

# ---------------- определения и сведения (1.1)-(1.2), замечания о целых/рациональных
step("D01a", "(1.1)", "гравитационная ACC = сумма зарядов; PhysLib accGrav", "translated_ok")
add("D01a_accGrav", "∀ (n : ℕ) (S : (PureU1 n).Charges), accGrav n S = ∑ i, S i", proof=alt("intro n S\nrfl", "intro n S\nsimp [accGrav]"))
step("D01b", "(1.2)", "кубическая ACC = сумма кубов; PhysLib accCube", "translated_ok")
add("D01b_accCube", "∀ (n : ℕ) (S : (PureU1 n).Charges), accCube n S = ∑ i, S i ^ 3", proof="intro n S\nexact accCube_explicit n S")
step("D02a", "§2 (стр.3)", "U(1) компактна => заряды соизмеримы (физическая посылка)", "imported_premise", "физика, не математика")
step("D02b", "§2 + сн.2", "соизмеримые вещественные заряды масштабируются в рациональные", "translated_ok")
add("D02b_commensurate", "∀ (n : ℕ) (z : Fin n → ℝ) (j : Fin n), z j ≠ 0 → (∀ i, ∃ q : ℚ, z i = (q : ℝ) * z j) → ∃ (c : ℝ) (w : Fin n → ℚ), c ≠ 0 ∧ ∀ i, z i = c * (w i : ℝ)",
    proof="intro n z j hj h\nchoose q hq using h\nexact ⟨z j, q, hj, fun i => by rw [hq i]; ring⟩", header="import Mathlib\n" + BASE)
step("D03", "§2 сн.2, §3", "очистка знаменателей: рациональное решение => целое (R17)", "translated_ok")
add("D03_clear_denominators", "∀ (n : ℕ) (z : Fin n → ℚ), ∃ (d : ℕ) (w : Fin n → ℤ), 0 < d ∧ ∀ i, (w i : ℚ) = (d : ℚ) * z i",
    proof=("intro n z\nrefine ⟨∏ i, (z i).den, fun i => (z i).num * ∏ j ∈ Finset.univ.erase i, ((z j).den : ℤ), Finset.prod_pos (fun i _ => (z i).den_pos), ?_⟩\n"
           "intro i\nhave h2 := Rat.mul_den_eq_num (z i)\n"
           "have h3 := Finset.mul_prod_erase Finset.univ (fun j => ((z j).den : ℚ)) (Finset.mem_univ i)\n"
           "push_cast\nrw [← h3]\nlinear_combination (-(∏ j ∈ Finset.univ.erase i, ((z j).den : ℚ))) * h2"))
step("D04", "§2 (проективность)", "(1.1),(1.2) однородны: масштабирование сохраняет решения", "translated_ok")
add("D04_homog", "∀ (n : ℕ) (c : ℚ) (z : Fin n → ℚ), ∑ i, c * z i = c * ∑ i, z i ∧ ∑ i, (c * z i) ^ 3 = c ^ 3 * ∑ i, z i ^ 3",
    proof="intro n c z\nconstructor\n· rw [Finset.mul_sum]\n· rw [Finset.mul_sum]\n  exact Finset.sum_congr rfl (fun i _ => by ring)")
step("S01", "(2.2)", "исключение z_n: при ∑z=0 условие ∑z³=0 равносильно (2.2) (⟺: два направления, R3')", "translated_ok", "PhysLib pureU1_last (в обозначениях LinSols)")
add("S01_eliminate", "∀ (m : ℕ) (z : Fin (m+1) → ℚ), ∑ i, z i = 0 → ((∑ i, z i ^ 3 = 0) ↔ Fc m (fun i => z i.castSucc) = 0)",
    proof=("intro m z h\nrw [Fin.sum_univ_castSucc] at h\nhave hl : z (Fin.last m) = -∑ i : Fin m, z i.castSucc := by linarith\n"
           "rw [Fin.sum_univ_castSucc (f := fun i => z i ^ 3), hl]\nsimp only [Fc]\n"
           "have e : (-∑ i : Fin m, z i.castSucc) ^ 3 = -(∑ i : Fin m, z i.castSucc) ^ 3 := by ring\nrw [e]\n"
           "constructor <;> intro h' <;> linarith"))
step("S02", "(2.2) стр.3", "(2.2) однородно степени 3 (корректно на проективном пространстве)", "translated_ok")
add("S02_homog_Fc", "∀ (m : ℕ) (c : ℚ) (x : Fin m → ℚ), Fc m (fun i => c * x i) = c ^ 3 * Fc m x",
    proof=("intro m c x\nsimp only [Fc]\nhave h1 : ∑ i, (c * x i) ^ 3 = c ^ 3 * ∑ i, x i ^ 3 := by\n  rw [Finset.mul_sum]\n  exact Finset.sum_congr rfl (fun i _ => by ring)\n"
           "have h2 : ∑ i, c * x i = c * ∑ i, x i := by rw [Finset.mul_sum]\nrw [h1, h2]\nring"))
# ---------------- метод хорд
step("S03", "§2.1, (2.6)", "метод хорд: F(a p + b q) вдоль прямой через две точки (разложение кубики)", "translated_ok", "формула перед (2.6)")
S03 = ("∀ (m : ℕ) (p q : Fin m → ℚ) (a b : ℚ), Fc m (fun i => a * p i + b * q i) = a ^ 3 * Fc m p + b ^ 3 * Fc m q + 3 * a * b * (a * ∑ i, q i * (p i ^ 2 - (∑ j, p j) ^ 2) + b * ∑ i, p i * (q i ^ 2 - (∑ j, q j) ^ 2))")
add("S03_chord_expand", S03, proof=(
    "intro m p q a b\nsimp only [Fc]\n"
    "have e1 : ∑ i, (a * p i + b * q i) ^ 3 = a ^ 3 * ∑ i, p i ^ 3 + 3 * a ^ 2 * b * ∑ i, q i * p i ^ 2 + 3 * a * b ^ 2 * ∑ i, p i * q i ^ 2 + b ^ 3 * ∑ i, q i ^ 3 := by\n"
    "  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]\n  exact Finset.sum_congr rfl (fun i _ => by ring)\n"
    "have e2 : ∑ i, (a * p i + b * q i) = a * ∑ i, p i + b * ∑ i, q i := by\n  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]\n"
    "have e3 : ∑ i, q i * (p i ^ 2 - (∑ j, p j) ^ 2) = ∑ i, q i * p i ^ 2 - (∑ i, q i) * (∑ j, p j) ^ 2 := by\n  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]\n"
    "have e4 : ∑ i, p i * (q i ^ 2 - (∑ j, q j) ^ 2) = ∑ i, p i * q i ^ 2 - (∑ i, p i) * (∑ j, q j) ^ 2 := by\n  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]\n"
    "rw [e1, e2, e3, e4]\nring"))
step("S04", "(2.6)", "третья рациональная точка хорды: при F(p)=F(q)=0 точка [B:−A] лежит на кубике", "translated_ok")
A_ = "(∑ j, q j * (p j ^ 2 - (∑ k, p k) ^ 2))"; B_ = "(∑ j, p j * (q j ^ 2 - (∑ k, q k) ^ 2))"
add("S04_third_point", f"∀ (m : ℕ) (p q : Fin m → ℚ), Fc m p = 0 → Fc m q = 0 → Fc m (fun i => {B_} * p i + (-{A_}) * q i) = 0",
    proof=f"intro m p q hp hq\nrw [L_S03_chord_expand m p q {B_} (-{A_}), hp, hq]\nring", deps=["S03_chord_expand"])
step("S04b", "(2.6) и далее", "если A=B=0, вся прямая лежит в X; иначе только 2 точки + третья (критерий «прямая в X» ⟺ A=B=0)", "translated_ok")
add("S04b_line_in_X", f"∀ (m : ℕ) (p q : Fin m → ℚ), Fc m p = 0 → Fc m q = 0 → ((∀ a b : ℚ, Fc m (fun i => a * p i + b * q i) = 0) ↔ ({A_} = 0 ∧ {B_} = 0))",
    proof=(f"intro m p q hp hq\nconstructor\n· intro h\n  have h1 := h 1 1\n  have h2 := h 1 2\n  rw [L_S03_chord_expand m p q 1 1, hp, hq] at h1\n  rw [L_S03_chord_expand m p q 1 2, hp, hq] at h2\n"
           "  constructor <;> nlinarith [h1, h2]\n· rintro ⟨hA, hB⟩ a b\n  rw [L_S03_chord_expand m p q a b, hp, hq, hA, hB]\n  ring"), deps=["S03_chord_expand"])
step("S05", "(1.3), §2.3", "«merge» ⊕ равно третьей точке хорды (в координатах z_1..z_{n-1}, z_n=−∑)", "translated_ok")
add("S05_merge_is_chord", "∀ (n : ℕ) (x y : Fin (n+1) → ℚ), ∑ i, x i = 0 → ∑ i, y i = 0 → ∑ i, x i * y i ^ 2 = ∑ i : Fin n, x i.castSucc * (y i.castSucc ^ 2 - (∑ j : Fin n, y j.castSucc) ^ 2)",
    proof=("intro n x y hx hy\nrw [Fin.sum_univ_castSucc] at hx hy ⊢\nhave hxl : x (Fin.last n) = -∑ i : Fin n, x i.castSucc := by linarith\n"
           "have hyl : y (Fin.last n) = -∑ i : Fin n, y i.castSucc := by linarith\nrw [hxl, hyl]\nsimp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]\nring"))
# ---------------- n=1,2,3
step("S06", "§2.1 n=1", "n=1: решение z_1=0", "translated_ok")
add("S06_n1", "∀ z : Fin 1 → ℚ, (∑ i, z i = 0 ∧ ∑ i, z i ^ 3 = 0) ↔ z 0 = 0",
    proof=alt("intro z\nsimp [Fin.sum_univ_one]", "intro z\nsimp only [Fin.sum_univ_one]\nconstructor\n· exact fun h => h.1\n· intro h\n  rw [h]\n  norm_num"))
step("S07", "§2.1 n=2", "n=2: (1.1),(1.2) ⟺ z_1+z_2=0 ((2.2) тождественно нулевая)", "translated_ok")
add("S07_n2", "∀ z : Fin 2 → ℚ, (∑ i, z i = 0 ∧ ∑ i, z i ^ 3 = 0) ↔ z 0 + z 1 = 0",
    proof=("intro z\nsimp only [Fin.sum_univ_two]\nconstructor\n· exact fun h => h.1\n· intro h\n  refine ⟨h, ?_⟩\n  have h1 : z 1 = -z 0 := by linarith\n  rw [h1]\n  ring"))
add("S07b_n2_Fc", "∀ x : Fin 1 → ℚ, Fc 1 x = 0", proof=alt("intro x\nsimp [Fc]", "intro x\nsimp only [Fc, Fin.sum_univ_one]\nring"))
step("S07b", "§2.1 n=2", "(2.2) при n=2 тождественно равно 0", "translated_ok")
step("S08", "§2.1 n=3", "n=3: решения = сумма 0 и один из зарядов равен 0 (три решения ~ перестановки)", "translated_ok")
add("S08_n3", "∀ z : Fin 3 → ℚ, (∑ i, z i = 0 ∧ ∑ i, z i ^ 3 = 0) ↔ (∑ i, z i = 0 ∧ (z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0))",
    proof=("intro z\nsimp only [Fin.sum_univ_three]\nconstructor\n· rintro ⟨h1, h2⟩\n  refine ⟨h1, ?_⟩\n  have h3 : z 2 = -z 0 - z 1 := by linarith\n  rw [h3] at h2 ⊢\n"
           "  have h4 : z 0 * z 1 * (z 0 + z 1) = 0 := by linarith\n  rcases mul_eq_zero.mp h4 with h5 | h5\n  · rcases mul_eq_zero.mp h5 with h6 | h6\n    · exact Or.inl h6\n    · exact Or.inr (Or.inl h6)\n"
           "  · right\n    right\n    linarith\n· rintro ⟨h1, h2⟩\n  refine ⟨h1, ?_⟩\n  have h3 : z 2 = -z 0 - z 1 := by linarith\n  rw [h3] at h2 ⊢\n  rcases h2 with h | h | h\n  · rw [h]\n    ring\n  · rw [h]\n    ring\n  · have h4 : z 1 = -z 0 := by linarith\n    rw [h4]\n    ring"))
# ---------------- n=4
step("S09", "(2.3)", "n=4: Γ1=[k1:k2:−k1], Γ2=[0:l1:−l1] лежат на кубике (2.3) («easily seen»)", "translated_ok")
add("S09_n4_on_cubic", "∀ k1 k2 l1 : ℚ, Fc 3 ![k1, k2, -k1] = 0 ∧ Fc 3 ![0, l1, -l1] = 0",
    proof="intro k1 k2 l1\nconstructor <;> simp [Fc, Fin.sum_univ_three] <;> ring")
step("S10", "(2.4)", "подстановка хорды L1=α1Γ1+α2Γ2 в (2.3): −3(k1−k2)l1α1α2[(k1+k2)α1+l1α2]", "translated_ok")
add("S10_n4_chord", "∀ k1 k2 l1 a1 a2 : ℚ, Fc 3 (fun i => a1 * (![k1, k2, -k1] : Fin 3 → ℚ) i + a2 * (![0, l1, -l1] : Fin 3 → ℚ) i) = -3 * (k1 - k2) * l1 * a1 * a2 * ((k1 + k2) * a1 + l1 * a2)",
    proof="intro k1 k2 l1 a1 a2\nsimp [Fc, Fin.sum_univ_three]\n<;> ring")
step("S11", "(2.5)", "третья точка хорды [α1:α2]=[l1:−(k1+k2)] лежит на кубике", "translated_ok")
add("S11_n4_third", "∀ k1 k2 l1 : ℚ, Fc 3 (fun i => l1 * (![k1, k2, -k1] : Fin 3 → ℚ) i + (-(k1 + k2)) * (![0, l1, -l1] : Fin 3 → ℚ) i) = 0",
    proof="intro k1 k2 l1\nsimp [Fc, Fin.sum_univ_three]\n<;> ring")
step("S12", "§2.2 (после 2.5)", "прямая L2=β1Γ2+β2[a1:a2:a3] пересекает Γ1 при [β1:β2]=[a3−a1:l1] (как напечатано)", "translated_ok", "утверждение как напечатано ЛОЖНО (опечатка: надо a1+a3); доказано отрицание")
add("S12_printed_false", "∃ a1 a2 a3 l1 : ℚ, ¬ ∃ x y : ℚ, (fun i : Fin 3 => (a3 - a1) * (![0, l1, -l1] : Fin 3 → ℚ) i + l1 * (![a1, a2, a3] : Fin 3 → ℚ) i) = ![x, y, -x]",
    proof=("refine ⟨1, 0, 0, 1, ?_⟩\nrintro ⟨x, y, h⟩\nhave h0 := congrFun h 0\nhave h2 := congrFun h 2\nsimp at h0 h2\nlinarith"))
step("S12c", "§2.2 (исправлено)", "то же с [β1:β2]=[a1+a3:l1]", "translated_ok")
add("S12c_corrected", "∀ a1 a2 a3 l1 : ℚ, ∃ x y : ℚ, (fun i : Fin 3 => (a1 + a3) * (![0, l1, -l1] : Fin 3 → ℚ) i + l1 * (![a1, a2, a3] : Fin 3 → ℚ) i) = ![x, y, -x]",
    proof=("intro a1 a2 a3 l1\nrefine ⟨l1 * a1, (a1 + a3) * l1 + l1 * a2, ?_⟩\nfunext i\nfin_cases i <;> simp <;> ring"))
step("S13", "§2.2 итог", "n=4: любая точка P^2(ℚ) = сумма точки конуса Γ1 и точки конуса Γ2 (лежит на хорде)", "translated_ok")
add("S13_n4_decomp", "∀ p : Fin 3 → ℚ, ∃ k1 k2 l1 : ℚ, p = fun i => (![k1, k2, -k1] : Fin 3 → ℚ) i + (![0, l1, -l1] : Fin 3 → ℚ) i",
    proof=("intro p\nrefine ⟨p 0, p 0 + p 1 + p 2, -(p 0) - p 2, ?_⟩\nfunext i\nfin_cases i <;> simp <;> ring"))
step("S14", "§2.1", "результат Морделла (все рациональные точки кубики в P^2 — хорды между прямой и точкой)", "imported_premise", "цитата [9]")
# ---------------- общая теорема (плоскости Γ1,Γ2 библиотеки PhysLib = (2.7))
step("S15", "Thm §2.3 (n чётно)", "Γ1,Γ2 (2.7) лежат на кубике X (чётное n)", "translated_ok", "неявный шаг (R15); плоскости = Unshifted/Shifted PhysLib")
add("S15_planes_in_X_even", "∀ (n : ℕ) (f : Fin n.succ → ℚ) (g : Fin n → ℚ), accCube (2 * n.succ) (VectorLikeEvenPlane.Unshifted.planeCharges f) = 0 ∧ accCube (2 * n.succ) (VectorLikeEvenPlane.Shifted.planeCharges g) = 0",
    proof="intro n f g\nexact ⟨VectorLikeEvenPlane.Unshifted.planeCharges_accCube f, VectorLikeEvenPlane.Shifted.planeCharges_accCube g⟩")
step("S15o", "Thm §2.3 (n нечётно)", "Γ1,Γ2 (2.7) лежат на кубике X (нечётное n)", "translated_ok", "неявный (R15)")
add("S15o_planes_in_X_odd", "∀ (n : ℕ) (f g : Fin n.succ → ℚ), accCube (2 * n.succ + 1) (VectorLikeOddPlane.Unshifted.planeCharges f) = 0 ∧ accCube (2 * n.succ + 1) (VectorLikeOddPlane.Shifted.planeCharges g) = 0",
    proof="intro n f g\nexact ⟨VectorLikeOddPlane.Unshifted.planeCharges_accCube f, VectorLikeOddPlane.Shifted.planeCharges_accCube g⟩")
step("S16", "Thm §2.3 (n чётно), доказательство", "размерности + пересечение: всякая точка = p1 + p2, p1∈Γ1, p2∈Γ2 (чётное n)", "translated_ok", "эталонная формулировка в PhysLib: span_basis (equiv)")
EV = "∀ (n : ℕ) (S : (PureU1 (2 * n.succ)).LinSols), ∃ (g : Fin n.succ → ℚ) (f : Fin n → ℚ), S.val = {} g f"
add("S16_decomp_even", EV.format("VectorLikeEvenPlane.Pa"), proof="intro n S\nobtain ⟨g, f, h⟩ := VectorLikeEvenPlane.span_basis S\nexact ⟨g, f, h⟩")
add("S16_equiv_even", EV.format("VectorLikeEvenPlane.Pa"), task="equiv", ref_statement="∀ (n : ℕ) (S : (PureU1 (2 * n.succ)).LinSols), ∃ (g : Fin n.succ → ℚ) (f : Fin n → ℚ), S.val = VectorLikeEvenPlane.Unshifted.planeCharges g + VectorLikeEvenPlane.Shifted.planeCharges f", header=BASE)
step("S16o", "Thm §2.3 (n нечётно), доказательство", "то же для нечётного n", "translated_ok")
OD = "∀ (n : ℕ) (S : (PureU1 (2 * n.succ + 1)).LinSols), ∃ (g f : Fin n.succ → ℚ), S.val = {} g f"
add("S16o_decomp_odd", OD.format("VectorLikeOddPlane.Pa"), proof="intro n S\nobtain ⟨g, f, h⟩ := VectorLikeOddPlane.span_basis S\nexact ⟨g, f, h⟩")
add("S16o_equiv_odd", OD.format("VectorLikeOddPlane.Pa"), task="equiv", ref_statement="∀ (n : ℕ) (S : (PureU1 (2 * n.succ + 1)).LinSols), ∃ (g f : Fin n.succ → ℚ), S.val = VectorLikeOddPlane.Unshifted.planeCharges g + VectorLikeOddPlane.Shifted.planeCharges f", header=BASE)
step("S17", "Thm §2.3 итог", "каждое решение (1.1),(1.2) чётного n есть p1+p2 с p1∈Γ1⊂X, p2∈Γ2⊂X, т.е. лежит на хорде", "translated_ok")
add("S17_every_solution_on_chord", "∀ (n : ℕ) (S : (PureU1 (2 * n.succ)).Sols), ∃ (g : Fin n.succ → ℚ) (f : Fin n → ℚ), S.val = VectorLikeEvenPlane.Unshifted.planeCharges g + VectorLikeEvenPlane.Shifted.planeCharges f ∧ accCube (2 * n.succ) (VectorLikeEvenPlane.Unshifted.planeCharges g) = 0 ∧ accCube (2 * n.succ) (VectorLikeEvenPlane.Shifted.planeCharges f) = 0",
    proof=("intro n S\nobtain ⟨g, f, h⟩ := VectorLikeEvenPlane.span_basis S.1.1\nexact ⟨g, f, h, VectorLikeEvenPlane.Unshifted.planeCharges_accCube g, VectorLikeEvenPlane.Shifted.planeCharges_accCube f⟩"))
step("S17o", "Thm §2.3 итог (нечётное n)", "то же для нечётного n", "translated_ok")
add("S17o_every_solution_on_chord_odd", "∀ (n : ℕ) (S : (PureU1 (2 * n.succ + 1)).Sols), ∃ (g f : Fin n.succ → ℚ), S.val = VectorLikeOddPlane.Unshifted.planeCharges g + VectorLikeOddPlane.Shifted.planeCharges f ∧ accCube (2 * n.succ + 1) (VectorLikeOddPlane.Unshifted.planeCharges g) = 0 ∧ accCube (2 * n.succ + 1) (VectorLikeOddPlane.Shifted.planeCharges f) = 0",
    proof=("intro n S\nobtain ⟨g, f, h⟩ := VectorLikeOddPlane.span_basis S.1.1\nexact ⟨g, f, h, VectorLikeOddPlane.Unshifted.planeCharges_accCube g, VectorLikeOddPlane.Shifted.planeCharges_accCube f⟩"))
step("S18", "§2.3 после (2.7)", "Γ1∩Γ2 = {0} (плоскости не пересекаются)", "translated_ok", "неявный (R15)")
add("S18_disjoint_even", "∀ (n : ℕ) (f : Fin n.succ → ℚ) (g : Fin n → ℚ), VectorLikeEvenPlane.Pa f g = 0 → (∀ i, f i = 0) ∧ (∀ j, g j = 0)",
    proof="intro n f g h\nexact ⟨VectorLikeEvenPlane.Pa_zero f g h, VectorLikeEvenPlane.Pa_zero! f g h⟩")
# ---------------- §2.4 сравнение с CDF; пример n=6
step("S19", "§2.4 (2.8)-(2.9)", "n=6: p1=[3,−2,0,−3,2], p2=[0:1:−1:−1:1] лежат на X", "translated_ok")
add("S19_n6_on_X", "Fc 5 (![3, -2, 0, -3, 2] : Fin 5 → ℚ) = 0 ∧ Fc 5 (![0, 1, -1, -1, 1] : Fin 5 → ℚ) = 0",
    proof=alt("constructor <;> simp [Fc, Fin.sum_univ_five] <;> norm_num", "constructor <;> (simp only [Fc, Fin.sum_univ_five]; norm_num)"))
step("S20", "§2.4 стр.6", "третья точка хорды p1,p2 даёт (0,−9,7,−1,8,−5) «напрямую» (как напечатано)", "translated_ok", "как напечатано ЛОЖНО: хорда даёт (−9,7,−1,8,−5,0) — циклический сдвиг; доказано отрицание и сдвиг")
add("S20_n6_example_literal_false", "¬ ∃ a b : ℚ, ∀ i, a * (![3, -2, 0, -3, 2] : Fin 5 → ℚ) i + b * (![0, 1, -1, -1, 1] : Fin 5 → ℚ) i = (![0, -9, 7, -1, 8] : Fin 5 → ℚ) i",
    proof="rintro ⟨a, b, h⟩\nhave h0 := h 0\nhave h1 := h 1\nhave h2 := h 2\nsimp at h0 h1 h2\nlinarith")
add("S20b_n6_example_shift", "(∀ i, (-3 : ℚ) * (![3, -2, 0, -3, 2] : Fin 5 → ℚ) i + 1 * (![0, 1, -1, -1, 1] : Fin 5 → ℚ) i = (![-9, 7, -1, 8, -5] : Fin 5 → ℚ) i) ∧ Fc 5 (![-9, 7, -1, 8, -5] : Fin 5 → ℚ) = 0",
    proof="constructor\n· intro i\n  fin_cases i <;> simp <;> norm_num\n· simp [Fc, Fin.sum_univ_five] <;> norm_num")
step("S20b", "§2.4", "хорда даёт точку с точностью до перестановки (циклический сдвиг) — исправленное утверждение", "translated_ok")
step("S21", "§2.4 (2.10),(2.11)", "точки, не лежащие на хордах CDF: a1+…+a_{n−1}=0 или a1+a_{n−2}=0 / a_{m0+2}=0", "not_formalized", "условия на kme+1=−l1: нужна параметризация CDF как отдельный объект; не пробовалось")
step("S22", "§2.4 (2.12)", "прямая L=α1[1:1:−1]+α2[0:1:−1] целиком в X (n=4)", "translated_ok")
add("S22_line_in_X_n4", "∀ a b : ℚ, Fc 3 (fun i => a * (![1, 1, -1] : Fin 3 → ℚ) i + b * (![0, 1, -1] : Fin 3 → ℚ) i) = 0",
    proof="intro a b\nsimp [Fc, Fin.sum_univ_three]\n<;> ring")
step("S23", "§2.4 (2.13)", "параметризация CDF (n=4) никогда не даёт упорядоченные решения (A,−A,B,−B) (z1+z2=0 ⇒ вектор нулевой)", "translated_ok")
add("S23_cdf_n4_never", "∀ k l : ℚ, -l ^ 3 * (k + l) + (-(k * l ^ 2 * (k + l))) = 0 → (-l ^ 3 * (k + l) = 0 ∧ -(k * l ^ 2 * (k + l)) = 0)",
    proof=("intro k l h\nhave h1 : l ^ 2 * (k + l) ^ 2 = 0 := by linear_combination (-1 : ℚ) * h\nrcases mul_eq_zero.mp h1 with h2 | h2\n"
           "· have : l = 0 := pow_eq_zero_iff (by norm_num) |>.mp h2\n  subst this\n  simp\n· have : k + l = 0 := pow_eq_zero_iff (by norm_num) |>.mp h2\n  rw [this]\n  simp"))
step("S24", "§2.4 конец; §3", "параметризация CDF даёт все точки с точностью до перестановок", "not_formalized", "требует (2.10)-(2.11) и S21")
step("S25", "§3 (первое предл.)", "геометрический метод даёт все рациональные решения; после очистки знаменателей — все целые", "translated_ok", "= S17/S17o + D03; сборка не оформлена одной теоремой")
step("S26", "§3 замечание 1; App. A.1", "чётное n≥4: решение на прямой в X получается перестановкой координат решения на прямой не в X", "not_formalized", "переиндексация x_i,y_i, перестановки φ_e: не пробовалось (в PhysLib есть lineInCubicPerm, но формулировка иная)")
step("S27", "App. A.2", "то же для нечётного n", "not_formalized", "то же")
# ---------------- Приложение B
add("S28_alt_sum", "∀ m : ℕ, ∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ) = 1",
    proof=("intro m\nrw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℚ) ^ i) (2 * m + 1)]\ninduction m with\n| zero => simp\n"
           "| succ k ih =>\n  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]\n  ring"))
step("S28", "App. B (B.1)", "n чётно: d=[+1:−1:…:+1] — двойная точка (F(d)=0 и ∂F=0)", "translated_ok")
add("S28_double_point", "∀ m : ℕ, Fc (2 * m + 1) (fun i => (-1 : ℚ) ^ (i : ℕ)) = 0 ∧ ∀ j : Fin (2 * m + 1), 3 * ((-1 : ℚ) ^ (j : ℕ)) ^ 2 - 3 * (∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ)) ^ 2 = 0",
    proof=("intro m\nhave hs : ∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ) = 1 := by\n  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℚ) ^ i) (2 * m + 1)]\n  induction m with\n  | zero => simp\n"
           "  | succ k ih =>\n    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]\n    ring\n"
           "have h3 : ∀ i : ℕ, ((-1 : ℚ) ^ i) ^ 3 = (-1 : ℚ) ^ i := by\n  intro i\n  rcases neg_one_pow_eq_or ℚ i with h | h <;> rw [h] <;> norm_num\n"
           "have h2 : ∀ i : ℕ, ((-1 : ℚ) ^ i) ^ 2 = 1 := by\n  intro i\n  rcases neg_one_pow_eq_or ℚ i with h | h <;> rw [h] <;> norm_num\n"
           "refine ⟨?_, ?_⟩\n· simp only [Fc, h3, hs]\n  norm_num\n· intro j\n  rw [h2, hs]\n  norm_num"))
step("S29", "App. B (B.2)", "F(γ1 d + γ2 r) = γ2²(3γ1 Σ d_i R_i + γ2 Σ r_i R_i)", "translated_ok")
B2 = ("∀ (m : ℕ) (r : Fin (2 * m + 1) → ℚ) (g1 g2 : ℚ), Fc (2 * m + 1) (fun i => g1 * (-1 : ℚ) ^ (i : ℕ) + g2 * r i) = g2 ^ 2 * (3 * g1 * ∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ) * (r i ^ 2 - (∑ j, r j) ^ 2) + g2 * ∑ i, r i * (r i ^ 2 - (∑ j, r j) ^ 2))")
add("S29_line_through_double", B2, proof=(
    "intro m r g1 g2\nhave hd := L_S28_double_point m\nhave hs := L_S28_alt_sum m\n"
    "have h2 : ∀ i : ℕ, ((-1 : ℚ) ^ i) ^ 2 = 1 := by\n  intro i\n  rcases neg_one_pow_eq_or ℚ i with h | h <;> rw [h] <;> norm_num\n"
    "have hc := L_S03_chord_expand (2 * m + 1) (fun i => (-1 : ℚ) ^ (i : ℕ)) r g1 g2\n"
    "have hz : ∑ i : Fin (2 * m + 1), r i * (((-1 : ℚ) ^ (i : ℕ)) ^ 2 - (∑ j : Fin (2 * m + 1), (-1 : ℚ) ^ (j : ℕ)) ^ 2) = 0 := by\n  simp only [h2, hs]\n  norm_num\n"
    "have hF : ∑ i, r i * (r i ^ 2 - (∑ j, r j) ^ 2) = Fc (2 * m + 1) r := by\n  simp only [Fc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]\n  have : ∀ i, r i * r i ^ 2 = r i ^ 3 := fun i => by ring\n  simp only [this]\n  ring\n"
    "rw [hc, hd.1, hz, hF]\nring"), deps=["S03_chord_expand", "S28_alt_sum", "S28_double_point"])
step("S30", "App. B (B.3)", "второе пересечение [γ1:γ2]=[Σ r_i R_i : −3 Σ d_i R_i] лежит на X", "translated_ok")
XD = "∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ) * (r i ^ 2 - (∑ j, r j) ^ 2)"; YR = "∑ i, r i * (r i ^ 2 - (∑ j, r j) ^ 2)"
add("S30_second_point", f"∀ (m : ℕ) (r : Fin (2 * m + 1) → ℚ), Fc (2 * m + 1) (fun i => ({YR}) * (-1 : ℚ) ^ (i : ℕ) + (-3 * ({XD})) * r i) = 0",
    proof="intro m r\nrw [L_S29_line_through_double m r]\nring", deps=["S03_chord_expand", "S28_alt_sum", "S28_double_point", "S29_line_through_double"])
step("S31", "App. B (после B.3)", "прямая через d лежит в X ⟺ Σ d_i R_i = 0 = Σ r_i R_i", "translated_ok", "R11: недостающее направление")
add("S31_line_in_X_B", f"∀ (m : ℕ) (r : Fin (2 * m + 1) → ℚ), (∀ g1 g2 : ℚ, Fc (2 * m + 1) (fun i => g1 * (-1 : ℚ) ^ (i : ℕ) + g2 * r i) = 0) ↔ (({XD}) = 0 ∧ ({YR}) = 0)",
    proof=("intro m r\nconstructor\n· intro h\n  have h1 := h 0 1\n  have h2 := h 1 1\n  rw [L_S29_line_through_double m r] at h1 h2\n  constructor <;> nlinarith [h1, h2]\n· rintro ⟨hx, hy⟩ g1 g2\n  rw [L_S29_line_through_double m r, hx, hy]\n  ring"),
    deps=["S03_chord_expand", "S28_alt_sum", "S28_double_point", "S29_line_through_double"])
step("S32", "App. B, n=6 (B.4)-(B.5)", "n=6 частный случай (B.2) для d=[1:−1:1:−1:1]", "translated_ok")
add("S32_n6_double", "Fc 5 (![1, -1, 1, -1, 1] : Fin 5 → ℚ) = 0", proof=alt("simp [Fc, Fin.sum_univ_five]\nnorm_num", "simp only [Fc, Fin.sum_univ_five]\nnorm_num"))
step("S33", "§1, (1.4)-(1.5)", "параметризации CDF и операция merger (результат предшествующей работы [8])", "imported_premise", "цитата CDF")
json.dump(T, open(H / "harness2_case3" / "tasks.json", "w"), ensure_ascii=False, indent=1)
json.dump(STEPS, open(H / "steps.json", "w"), ensure_ascii=False, indent=1)
print(len(T), "tasks;", len(STEPS), "steps")
