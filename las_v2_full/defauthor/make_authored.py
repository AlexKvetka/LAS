#!/usr/bin/env python3
"""Генератор authored.json: определения Lean для 10 шагов, написанные агентом (Claude) строго по тексту статей.
ВАЖНО: определения написал тот же агент, что и оценивает результат (см. DEFAUTHOR_report.md, оговорки).
Запуск: python3 -I make_authored.py  -> authored.json рядом."""
import json, pathlib

PREAMBLE = "import Mathlib\nset_option autoImplicit false\nopen BigOperators\n"
Q = "LasNew."

# ---------------------------------------------------------------- Allanach et al. (n-charges, rational points)
CUBIC = '''/-- Allanach et al., (2.2): F(z) = sum_{i=1}^{N} z_i^3 - (sum_i z_i)^3 with z in Q^N, N = n-1
(z_n eliminated by the linear condition (1.1)). Rational points: the field is Q. -/
def LasNew.cubicF (N : ℕ) (z : Fin N → ℚ) : ℚ := (∑ i, z i ^ 3) - (∑ i, z i) ^ 3

/-- helper: point of Q^N from a list (missing entries 0). -/
def LasNew.vec (N : ℕ) (l : List ℚ) : Fin N → ℚ := fun q => l.getD q.val 0

/-- helper: parameter sequence k_1,k_2,... (0-based) from a list. -/
def LasNew.lst (l : List ℚ) : ℕ → ℚ := fun j => l.getD j 0
'''

GAMMA = '''/-- (2.7), n odd, h = m_o + 1 = (n-1)/2 parameters, N = 2h coordinates (0-based indices):
Gamma_o1 = [k_1 : ... : k_h : -k_1 : ... : -k_h]. -/
def LasNew.gammaO1 (N h : ℕ) (k : ℕ → ℚ) : Fin N → ℚ :=
  fun q => if q.val < h then k q.val else -k (q.val - h)

/-- (2.7), n odd: Gamma_o2 = [l_2 : ... : l_h : 0 : -l_1 : ... : -l_h] (positions 0..h-2 hold l_2..l_h). -/
def LasNew.gammaO2 (N h : ℕ) (l : ℕ → ℚ) : Fin N → ℚ :=
  fun q => if q.val + 1 < h then l (q.val + 1) else if q.val + 1 = h then 0 else -l (q.val - h)

/-- (2.7), n even, m_e = (n-2)/2, N = 2 m_e + 1 coordinates:
Gamma_e1 = [k_1 : ... : k_me : k_{me+1} : -k_1 : ... : -k_me]. -/
def LasNew.gammaE1 (N me : ℕ) (k : ℕ → ℚ) : Fin N → ℚ :=
  fun q => if q.val ≤ me then k q.val else -k (q.val - me - 1)

/-- (2.7), n even: Gamma_e2 = [0 : l_1 : ... : l_me : -l_1 : ... : -l_me]. -/
def LasNew.gammaE2 (N me : ℕ) (l : ℕ → ℚ) : Fin N → ℚ :=
  fun q => if q.val = 0 then 0 else if q.val ≤ me then l (q.val - 1) else -l (q.val - me - 1)

/-- the planes as sets of points of Q^N (all parameter values). -/
def LasNew.GammaO1 (N h : ℕ) : Set (Fin N → ℚ) := Set.range (LasNew.gammaO1 N h)
def LasNew.GammaO2 (N h : ℕ) : Set (Fin N → ℚ) := Set.range (LasNew.gammaO2 N h)
def LasNew.GammaE1 (N me : ℕ) : Set (Fin N → ℚ) := Set.range (LasNew.gammaE1 N me)
def LasNew.GammaE2 (N me : ℕ) : Set (Fin N → ℚ) := Set.range (LasNew.gammaE2 N me)

/-- vector dimension over Q of the linear span of a set of points of Q^N. -/
noncomputable def LasNew.vdim (N : ℕ) (S : Set (Fin N → ℚ)) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ S)
'''

CHORD = '''/-- (2.5): P^a_i = (p^a_i)^2 - (sum_j p^a_j)^2. -/
def LasNew.Pc (N : ℕ) (p : Fin N → ℚ) (i : Fin N) : ℚ := p i ^ 2 - (∑ j, p j) ^ 2

/-- coefficient A = sum_i q_i P_i(p) of the chord p,q in F(a p + b q) = 3ab(aA + bB)
(reconstructed from (2.5)-(2.6): alpha_1 sum p^2_i P^1_i + alpha_2 sum p^1_i P^2_i). -/
def LasNew.chordA (N : ℕ) (p q : Fin N → ℚ) : ℚ := ∑ i, q i * LasNew.Pc N p i

/-- coefficient B = sum_i p_i P_i(q). -/
def LasNew.chordB (N : ℕ) (p q : Fin N → ℚ) : ℚ := ∑ i, p i * LasNew.Pc N q i
'''

RBLK = '''/-- (B.1): the double point d = [+1 : -1 : +1 : ... : +1] in P(Q^N), N = n-1 odd (n even). -/
def LasNew.dpt (N : ℕ) : Fin N → ℚ := fun i => if i.val % 2 = 0 then 1 else -1

/-- (B.2): R_i := r_i^2 - (sum_{j=1}^{n-1} r_j)^2. -/
def LasNew.Rco (N : ℕ) (r : Fin N → ℚ) (i : Fin N) : ℚ := r i ^ 2 - (∑ j, r j) ^ 2
'''

# ---------------------------------------------------------------- Maniatis et al. (THDM stability), real 3-vectors
MAN_F = '''/-- E - u*1 for a real 3x3 matrix E (the paper's "E - u"). -/
noncomputable def LasNew.Mshift (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  E - u • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- regular value: det(E - u) ≠ 0 (domain of the formulas (4.15)-(4.20)). -/
noncomputable def LasNew.RegU (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) : Prop :=
  (LasNew.Mshift E u).det ≠ 0

/-- Euclidean scalar product on R^3. -/
noncomputable def LasNew.dot (a b : Fin 3 → ℝ) : ℝ := ∑ i, a i * b i

/-- |k|^2. -/
noncomputable def LasNew.nsq (k : Fin 3 → ℝ) : ℝ := ∑ i, k i ^ 2

/-- (4.3): J4(k) = eta00 + 2 eta^T k + k^T E k. -/
noncomputable def LasNew.J4 (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) : ℝ :=
  η00 + 2 * LasNew.dot η k + LasNew.dot k (E.mulVec k)

/-- (4.13): F4(k,u) = J4(k) + u (1 - k^2). -/
noncomputable def LasNew.F4 (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  LasNew.J4 η00 η E k + u * (1 - LasNew.nsq k)

/-- (4.15): k(u) = -(E - u)^{-1} eta (meaningful for regular u; Matrix inverse is 0 for singular). -/
noncomputable def LasNew.kOf (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) : Fin 3 → ℝ :=
  -((LasNew.Mshift E u)⁻¹.mulVec η)

/-- (4.19): f(u) = u + eta00 - eta^T (E - u)^{-1} eta (regular u). -/
noncomputable def LasNew.fF (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) : ℝ :=
  u + η00 - LasNew.dot η ((LasNew.Mshift E u)⁻¹.mulVec η)

/-- (4.20): f'(u) = 1 - eta^T (E - u)^{-2} eta (regular u). -/
noncomputable def LasNew.fD (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) : ℝ :=
  1 - LasNew.dot η ((LasNew.Mshift E u)⁻¹.mulVec ((LasNew.Mshift E u)⁻¹.mulVec η))
'''

MAN_G = '''/-- (4.2): J2(k) = xi0 + xi^T k. -/
noncomputable def LasNew.J2 (ξ0 : ℝ) (ξ : Fin 3 → ℝ) (k : Fin 3 → ℝ) : ℝ := ξ0 + LasNew.dot ξ k

/-- (4.40): g(u) = xi0 - xi^T (E - u)^{-1} eta (regular u). -/
noncomputable def LasNew.gG (ξ0 : ℝ) (ξ η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) : ℝ :=
  ξ0 - LasNew.dot ξ ((LasNew.Mshift E u)⁻¹.mulVec η)
'''

MAN_STAT = '''/-- (4.11): interior stationary point of J4: E k = -eta with |k| < 1. -/
noncomputable def LasNew.IsStatIn (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) : Prop :=
  LasNew.nsq k < 1 ∧ E.mulVec k = -η

/-- (4.14): boundary stationary point with Lagrange multiplier u: (E - u) k = -eta with |k| = 1. -/
noncomputable def LasNew.IsStatBd (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) (u : ℝ) : Prop :=
  LasNew.nsq k = 1 ∧ (LasNew.Mshift E u).mulVec k = -η
'''

MAN_I = '''/-- u is an eigenvalue of E: det(E - u) = 0. -/
noncomputable def LasNew.IsEig (E : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) : Prop :=
  (LasNew.Mshift E μ).det = 0

/-- f has a finite limit at mu (no pole; "f(mu_a) finite"). -/
noncomputable def LasNew.FFin (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (LasNew.fF η00 η E) (nhdsWithin μ {μ}ᶜ) (nhds L)

/-- f' has a finite limit at mu. -/
noncomputable def LasNew.FDFin (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (LasNew.fD η E) (nhdsWithin μ {μ}ᶜ) (nhds L)

/-- value of f at mu by continuity (the punctured limit chosen via Classical.choose; 0 if no finite limit). -/
noncomputable def LasNew.fFx (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) : ℝ :=
  @dite ℝ (LasNew.FFin η00 η E μ) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

/-- value of f' at mu by continuity (as above). -/
noncomputable def LasNew.fDx (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) : ℝ :=
  @dite ℝ (LasNew.FDFin η E μ) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

/-- (4.38): I = {u : f'(u) = 0} ∪ {0 if f'(0) > 0} ∪ {mu_a eigenvalue : f(mu_a) finite, f'(mu_a) >= 0}. -/
noncomputable def LasNew.Iset (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Set ℝ :=
  ({u | LasNew.RegU E u ∧ LasNew.fD η E u = 0} ∪
   {u | u = 0 ∧ LasNew.FDFin η E 0 ∧ 0 < LasNew.fDx η E 0}) ∪
  {u | LasNew.IsEig E u ∧ LasNew.FFin η00 η E u ∧ LasNew.FDFin η E u ∧ 0 ≤ LasNew.fDx η E u}
'''

KEY = '''have key : ∀ (μ : Fin 3 → ℝ) (u : ℝ), (∀ a, μ a - u ≠ 0) → ∀ v : Fin 3 → ℝ,
    (LasNew.Mshift (Matrix.diagonal μ) u)⁻¹.mulVec v = fun a => v a / (μ a - u) := by
  intro μ u hμ v
  have h1 : LasNew.Mshift (Matrix.diagonal μ) u = Matrix.diagonal (fun a => μ a - u) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [LasNew.Mshift, Matrix.diagonal_apply, Matrix.one_apply]
    · simp [LasNew.Mshift, Matrix.diagonal_apply, Matrix.one_apply, h]
  have h2 : Matrix.diagonal (fun a => μ a - u) * Matrix.diagonal (fun a => 1 / (μ a - u)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_one_div_cancel (hμ a)
  rw [h1, Matrix.inv_eq_right_inv h2]
  funext a
  rw [Matrix.mulVec_diagonal]
  ring
'''

def hmu(mu, u):
    return (f"have hμ : ∀ a, ({mu} : Fin 3 → ℝ) a - {u} ≠ 0 := by\n  intro a\n  fin_cases a <;> norm_num\n")

FIN = "first\n  | (simp [Fin.sum_univ_three]; norm_num)\n  | norm_num [Fin.sum_univ_three]\n  | simp [Fin.sum_univ_three]\n  | (simp [Fin.sum_univ_three, Matrix.mulVec_diagonal]; norm_num)"
DEC = "first\n  | decide\n  | rfl\n  | norm_num [{D}]\n  | simp [{D}]"

DEC2 = "first\n  | decide\n  | (simp [{D}, List.ofFn_succ]; done)\n  | (norm_num [{D}, List.ofFn_succ]; done)\n  | (simp [{D}, List.finRange, List.ofFn_succ]; done)"
FIN2 = "first\n  | (simp [Fin.sum_univ_three, Matrix.mulVec_diagonal, Matrix.mulVec_neg]; norm_num; done)\n  | (norm_num [Fin.sum_univ_three, Matrix.mulVec_diagonal, Matrix.mulVec_neg]; done)\n  | (simp [Fin.sum_univ_three, Matrix.mulVec_diagonal, Matrix.mulVec_neg]; done)"
def dec2(D): return DEC2.replace("{D}", D)
def dec(D): return DEC.replace("{D}", D)

P5 = "(LasNew.vec 5 [3,-2,0,-3,2])"
Q5 = "(LasNew.vec 5 [0,1,-1,-1,1])"
P3 = "(LasNew.vec 3 [1,1,-1])"
Q3 = "(LasNew.vec 3 [0,1,-1])"
MU1 = "![1/100, 2/100, 3/100]"
ETA1 = "(fun _ => (2/1000 : ℝ))"

DG = "LasNew.cubicF, LasNew.vec, LasNew.lst, LasNew.gammaO1, LasNew.gammaO2, LasNew.gammaE1, LasNew.gammaE2, Fin.sum_univ_succ"
DC = "LasNew.cubicF, LasNew.vec, LasNew.chordA, LasNew.chordB, LasNew.Pc, Fin.sum_univ_succ"
DR = "LasNew.cubicF, LasNew.vec, LasNew.dpt, LasNew.Rco, Fin.sum_univ_succ"

blocks = {
 "cubic": {"requires": [], "defs": CUBIC, "defined_in_paper": "Allanach et al. (2.2), Sect.2.1-2.3", "tests": []},
 "gamma": {"requires": ["cubic"], "defs": GAMMA, "source": "Allanach (2.7), Sect. 2.3-2.4, theorem of Sect. 2.3", "tests": [
   {"id": "g_cubic_paper_sol", "kind": "paper_example", "source": "Sect.2.4: point (0,-9,7,-1,8,-5) of n=6, 6th coordinate eliminated",
    "statement": "LasNew.cubicF 5 (LasNew.vec 5 [0,-9,7,-1,8]) = 0", "proof": dec(DG)},
   {"id": "g_cubic_paper_planes_n6", "kind": "paper_example", "source": "Sect.2.4: p1=[3,-2,0,-3,2], p2=[0:1:-1:-1:1] lie on the cubic",
    "statement": f"LasNew.cubicF 5 {P5} = 0 ∧ LasNew.cubicF 5 {Q5} = 0", "proof": dec(DG)},
   {"id": "g_cubic_paper_line_n4", "kind": "paper_example", "source": "(2.12): line alpha1[1:1:-1]+alpha2[0:1:-1] lies in X (n=4)",
    "statement": f"LasNew.cubicF 3 {P3} = 0 ∧ LasNew.cubicF 3 {Q3} = 0 ∧ LasNew.cubicF 3 (LasNew.vec 3 [1,2,-2]) = 0", "proof": dec(DG)},
   {"id": "g_cubic_negative", "kind": "boundary", "source": "negative control: [1,1,0,0,0] is not on the cubic (2 - 8 != 0)",
    "statement": "LasNew.cubicF 5 (LasNew.vec 5 [1,1,0,0,0]) ≠ 0", "proof": dec(DG)},
   {"id": "g_gammaE_paper_n6", "kind": "paper_example", "source": "Sect.2.4: k3=0,k1=3,k2=-2 -> p1=[3,-2,0,-3,2]; l1=1,l2=-1 -> p2=[0:1:-1:-1:1] in (2.7)",
    "statement": "(List.finRange 5).map (LasNew.gammaE1 5 2 (LasNew.lst [3,-2,0])) = [3,-2,0,-3,2] ∧ (List.finRange 5).map (LasNew.gammaE2 5 2 (LasNew.lst [1,-1])) = [0,1,-1,-1,1]", "proof": dec(DG)},
   {"id": "g_gammaO_n5_constructed", "kind": "constructed", "source": "no numeric example for odd n in the paper; (2.7) read for n=5 (h=2): Gamma_o1=[k1:k2:-k1:-k2], Gamma_o2=[l2:0:-l1:-l2]",
    "statement": "(List.finRange 4).map (LasNew.gammaO1 4 2 (LasNew.lst [1,2])) = [1,2,-1,-2] ∧ (List.finRange 4).map (LasNew.gammaO2 4 2 (LasNew.lst [1,2])) = [2,0,-1,-2]", "proof": dec(DG)},
   {"id": "g_gammaO_on_cubic", "kind": "constructed", "source": "text: planes lie in X (Gamma1, Gamma2 subset X), checked at a point for n=5",
    "statement": "LasNew.cubicF 4 (LasNew.gammaO1 4 2 (LasNew.lst [1,2])) = 0 ∧ LasNew.cubicF 4 (LasNew.gammaO2 4 2 (LasNew.lst [1,2])) = 0", "proof": dec(DG)},
   {"id": "g_gammaO_boundary_n3", "kind": "boundary", "source": "smallest odd case n=3 (h=1): Gamma_o1=[k:-k], Gamma_o2=[0:-l]",
    "statement": "(List.finRange 2).map (LasNew.gammaO1 2 1 (LasNew.lst [5])) = [5,-5] ∧ (List.finRange 2).map (LasNew.gammaO2 2 1 (LasNew.lst [7])) = [0,-7]", "proof": dec(DG)},
 ]},
 "chord": {"requires": ["cubic"], "defs": CHORD, "source": "Allanach (2.5)-(2.6); A,B not named in the text (reconstructed)", "tests": [
   {"id": "c_paper_n6_AB", "kind": "paper_example", "source": "Sect.2.4 n=6 points p1,p2 (the paper's example) -> A=-1, B=-3 (hand/python computed from (2.5))",
    "statement": f"LasNew.chordA 5 {P5} {Q5} = -1 ∧ LasNew.chordB 5 {P5} {Q5} = -3", "proof": dec(DC)},
   {"id": "c_paper_third_point", "kind": "paper_example", "source": "Sect.2.4: third point of intersection is (0,-9,7,-1,8,-5) up to permutation: [B:-A] chord",
    "statement": f"(List.finRange 5).map (fun i => LasNew.chordB 5 {P5} {Q5} * {P5} i - LasNew.chordA 5 {P5} {Q5} * {Q5} i) = [-9,7,-1,8,-5]", "proof": dec2(DC)},
   {"id": "c_paper_line_in_X", "kind": "paper_example", "source": "(2.6) text: if both sums vanish the whole line lies in X; n=4 line of (2.12)",
    "statement": f"LasNew.chordA 3 {P3} {Q3} = 0 ∧ LasNew.chordB 3 {P3} {Q3} = 0", "proof": dec(DC)},
   {"id": "c_identity_numeric", "kind": "constructed", "source": "F(ap+bq)=3ab(aA+bB) for cubic points p,q at a=2,b=3 (value -198)",
    "statement": f"LasNew.cubicF 5 ((2 : ℚ) • {P5} + (3 : ℚ) • {Q5}) = 3 * 2 * 3 * (2 * LasNew.chordA 5 {P5} {Q5} + 3 * LasNew.chordB 5 {P5} {Q5})", "proof": dec(DC)},
 ]},
 "rco": {"requires": ["cubic"], "defs": RBLK, "source": "Allanach Appendix B (B.1)-(B.4)", "tests": [
   {"id": "r_paper_B4", "kind": "paper_example", "source": "(B.4), n=6: coefficients of 3 gamma1 and gamma2 for r=[1,2,3,4,5]",
    "statement": "∑ i, LasNew.dpt 5 i * LasNew.Rco 5 (LasNew.vec 5 [1,2,3,4,5]) i = ((1:ℚ)^2 - 2^2 + 3^2 - 4^2 + 5^2) - (1+2+3+4+5)^2 ∧ ∑ i, LasNew.vec 5 [1,2,3,4,5] i * LasNew.Rco 5 (LasNew.vec 5 [1,2,3,4,5]) i = ((1:ℚ)^3 + 2^3 + 3^3 + 4^3 + 5^3) - (1+2+3+4+5)^3", "proof": dec(DR)},
   {"id": "r_paper_d_pattern", "kind": "paper_example", "source": "(B.1): for n=6 d=[+1:-1:+1:-1:+1]",
    "statement": "(List.finRange 5).map (LasNew.dpt 5) = [1,-1,1,-1,1]", "proof": dec(DR)},
   {"id": "r_paper_double_point", "kind": "paper_example", "source": "text before (B.1): d is a double point: F(d)=0 and all partials 3z_i^2-3(sum z)^2 vanish",
    "statement": "LasNew.cubicF 5 (LasNew.dpt 5) = 0 ∧ (List.finRange 5).map (fun i => (3:ℚ) * LasNew.dpt 5 i ^ 2 - 3 * (∑ j, LasNew.dpt 5 j) ^ 2) = [0,0,0,0,0]", "proof": dec(DR)},
   {"id": "r_boundary_r_eq_d", "kind": "boundary", "source": "r = d: R_i = 1 - 1 = 0 for all i (line degenerates)",
    "statement": "(List.finRange 5).map (fun i => LasNew.Rco 5 (LasNew.dpt 5) i) = [0,0,0,0,0]", "proof": dec2(DR)},
 ]},
 "man_f": {"requires": [], "defs": MAN_F, "source": "Maniatis et al. (4.3), (4.13)-(4.20), Fig.1", "tests": [
   {"id": "f_diag_formula", "kind": "constructed", "source": "(4.23): f(u) = u + eta00 - sum eta_a^2/(mu_a-u) in a basis with E=diag(mu)",
    "statement": "∀ (η00 u : ℝ) (μ η : Fin 3 → ℝ), (∀ a, μ a - u ≠ 0) → LasNew.fF η00 η (Matrix.diagonal μ) u = u + η00 - ∑ a, η a ^ 2 / (μ a - u)",
    "proof": KEY + "intro η00 u μ η hμ\nunfold LasNew.fF LasNew.dot\nrw [key μ u hμ η]\ncongr 1\napply Finset.sum_congr rfl\nintro a _\nshow η a * (η a / (μ a - u)) = η a ^ 2 / (μ a - u)\nring"},
   {"id": "f_paper_fig1_f0", "kind": "paper_example", "source": "Fig.1 parameters eta00=0.05, mu=(0.01,0.02,0.03), eta=(0.002,0.002,0.002): f(0) = 739/15000 (python Fraction)",
    "statement": f"LasNew.fF (5/100) {ETA1} (Matrix.diagonal {MU1}) 0 = 739/15000",
    "proof": KEY + hmu("![1/100, 2/100, 3/100]", "0") + f"unfold LasNew.fF LasNew.dot\nrw [key (![1/100, 2/100, 3/100] : Fin 3 → ℝ) 0 hμ]\n" + FIN},
   {"id": "f_paper_fig1_fd0", "kind": "paper_example", "source": "Fig.1 parameters: f'(0) = 851/900 (python Fraction), formula (4.24)",
    "statement": f"LasNew.fD {ETA1} (Matrix.diagonal {MU1}) 0 = 851/900",
    "proof": KEY + hmu("![1/100, 2/100, 3/100]", "0") + "unfold LasNew.fD LasNew.dot\nsimp only [key (![1/100, 2/100, 3/100] : Fin 3 → ℝ) 0 hμ]\n" + FIN},
   {"id": "f_F4_equals_f", "kind": "constructed", "source": "(4.17)-(4.19): f(u) := F4(k(u),u); E=diag(1,2,3), eta=0.1 (all), eta00=1, u=0",
    "statement": "LasNew.F4 1 (fun _ => (1/10 : ℝ)) (Matrix.diagonal ![1,2,3]) (LasNew.kOf (fun _ => (1/10 : ℝ)) (Matrix.diagonal ![1,2,3]) 0) 0 = LasNew.fF 1 (fun _ => (1/10 : ℝ)) (Matrix.diagonal ![1,2,3]) 0",
    "proof": KEY + hmu("![1, 2, 3]", "0") + "unfold LasNew.F4 LasNew.J4 LasNew.kOf LasNew.fF LasNew.dot LasNew.nsq\nrw [key (![1, 2, 3] : Fin 3 → ℝ) 0 hμ]\n" + FIN2},
 ]},
 "man_g": {"requires": ["man_f"], "defs": MAN_G, "source": "Maniatis (4.2), (4.40)-(4.41)", "tests": [
   {"id": "g_eta_zero", "kind": "constructed", "source": "eta=0 => g(u)=xi0 (no paper numbers for g)",
    "statement": "∀ (ξ0 u : ℝ) (ξ : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), LasNew.gG ξ0 ξ (0 : Fin 3 → ℝ) E u = ξ0",
    "proof": "intro ξ0 u ξ E\nsimp [LasNew.gG, LasNew.dot, Matrix.mulVec_zero]"},
   {"id": "g_diag_numeric", "kind": "constructed", "source": "E=diag(1,2,3), eta=(1,2,3), xi=(1,1,1), xi0=5, u=0: g = 5-(1+1+1) = 2",
    "statement": "LasNew.gG 5 ![1,1,1] ![1,2,3] (Matrix.diagonal ![1,2,3]) 0 = 2",
    "proof": KEY + hmu("![1, 2, 3]", "0") + "unfold LasNew.gG LasNew.dot\nrw [key (![1, 2, 3] : Fin 3 → ℝ) 0 hμ]\n" + FIN},
   {"id": "g_J2_equals_g", "kind": "constructed", "source": "(4.36)/(4.41): J2(k(u)) = g(u) at the same data",
    "statement": "LasNew.J2 5 ![1,1,1] (LasNew.kOf ![1,2,3] (Matrix.diagonal ![1,2,3]) 0) = 2",
    "proof": KEY + hmu("![1, 2, 3]", "0") + "unfold LasNew.J2 LasNew.kOf LasNew.dot\nrw [key (![1, 2, 3] : Fin 3 → ℝ) 0 hμ]\n" + FIN},
 ]},
 "man_stat": {"requires": ["man_f"], "defs": MAN_STAT, "source": "Maniatis (4.11), (4.14), (4.21)-(4.22)", "tests": [
   {"id": "s_interior_example", "kind": "constructed", "source": "(4.11): E=diag(1,2,3), eta=0.1 each, k=(-1/10,-1/20,-1/30): E k = -eta, |k|<1",
    "statement": "LasNew.IsStatIn (fun _ => (1/10 : ℝ)) (Matrix.diagonal ![1,2,3]) ![-1/10, -1/20, -1/30]",
    "proof": "unfold LasNew.IsStatIn LasNew.nsq\nconstructor\n· norm_num [Fin.sum_univ_three]\n· funext a\n  fin_cases a <;> simp [Matrix.mulVec_diagonal] <;> norm_num"},
   {"id": "s_boundary_example", "kind": "constructed", "source": "(4.14): E=diag(2,2,2), eta=(-1,0,0), k=(1,0,0), u=1: (E-u)k=-eta, |k|=1",
    "statement": "LasNew.IsStatBd ![-1, 0, 0] (Matrix.diagonal ![2,2,2]) ![1, 0, 0] 1",
    "proof": "unfold LasNew.IsStatBd LasNew.nsq\nconstructor\n· norm_num [Fin.sum_univ_three]\n· have h1 : LasNew.Mshift (Matrix.diagonal (![2,2,2] : Fin 3 → ℝ)) 1 = 1 := by\n    ext i j\n    fin_cases i <;> fin_cases j <;> simp [LasNew.Mshift, Matrix.diagonal_apply, Matrix.one_apply] <;> norm_num\n  rw [h1, Matrix.one_mulVec]\n  funext a\n  fin_cases a <;> simp"},
   {"id": "s_boundary_fD_zero", "kind": "constructed", "source": "(4.22): f'(u) = 1 - k^2 = 0 at the boundary stationary point of the previous example",
    "statement": "LasNew.fD ![-1, 0, 0] (Matrix.diagonal ![2,2,2]) 1 = 0",
    "proof": KEY + hmu("![2, 2, 2]", "1") + "unfold LasNew.fD LasNew.dot\nsimp only [key (![2, 2, 2] : Fin 3 → ℝ) 1 hμ]\n" + FIN},
   {"id": "s_boundary_J4_eq_f", "kind": "constructed", "source": "(4.21): J4(k)|stat = f(u): both equal eta00 = 0 here",
    "statement": "LasNew.J4 0 ![-1, 0, 0] (Matrix.diagonal ![2,2,2]) ![1, 0, 0] = LasNew.fF 0 ![-1, 0, 0] (Matrix.diagonal ![2,2,2]) 1",
    "proof": KEY + hmu("![2, 2, 2]", "1") + "unfold LasNew.J4 LasNew.fF LasNew.dot\nrw [key (![2, 2, 2] : Fin 3 → ℝ) 1 hμ]\n" + "first\n  | (simp [Fin.sum_univ_three, Matrix.mulVec_diagonal]; norm_num)\n  | norm_num [Fin.sum_univ_three, Matrix.mulVec_diagonal]\n  | simp [Fin.sum_univ_three, Matrix.mulVec_diagonal]"},
 ]},
 "man_I": {"requires": ["man_stat"], "defs": MAN_I, "source": "Maniatis (4.38), Theorem 1", "tests": [
   {"id": "I_zero_in_set", "kind": "constructed", "source": "(4.38) rule 2: eta=0, E=diag(0.01,0.02,0.03), eta00=0.05: f'=1>0 so 0 in I",
    "statement": "(0 : ℝ) ∈ LasNew.Iset (5/100) (0 : Fin 3 → ℝ) (Matrix.diagonal ![1/100, 2/100, 3/100])",
    "proof": "have hD : LasNew.fD (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) = fun _ => 1 := by\n  funext u\n  simp [LasNew.fD, LasNew.dot]\nhave hlim : Filter.Tendsto (LasNew.fD (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ))) (nhdsWithin (0:ℝ) {(0:ℝ)}ᶜ) (nhds 1) := by\n  rw [hD]\n  exact tendsto_const_nhds\nunfold LasNew.Iset\nrefine Or.inl (Or.inr ⟨rfl, ⟨1, hlim⟩, ?_⟩)\nunfold LasNew.fDx\nrw [dif_pos ⟨1, hlim⟩]\nrw [tendsto_nhds_unique (Classical.choose_spec (⟨1, hlim⟩ : LasNew.FDFin (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) 0)) hlim]\nnorm_num"},
   {"id": "I_eigenvalue_in_set", "kind": "constructed", "source": "(4.38) rule 3: same data, mu=0.02 is an eigenvalue, f finite there (eta=0), f'=1>=0 so 0.02 in I",
    "statement": "(2/100 : ℝ) ∈ LasNew.Iset (5/100) (0 : Fin 3 → ℝ) (Matrix.diagonal ![1/100, 2/100, 3/100])",
    "proof": "have hD : LasNew.fD (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) = fun _ => 1 := by\n  funext u\n  simp [LasNew.fD, LasNew.dot]\nhave hF : LasNew.fF (5/100) (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) = fun u => u + 5/100 := by\n  funext u\n  simp [LasNew.fF, LasNew.dot]\nhave hlimD : Filter.Tendsto (LasNew.fD (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ))) (nhdsWithin (2/100:ℝ) {(2/100:ℝ)}ᶜ) (nhds 1) := by\n  rw [hD]\n  exact tendsto_const_nhds\nhave hlimF : Filter.Tendsto (LasNew.fF (5/100) (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ))) (nhdsWithin (2/100:ℝ) {(2/100:ℝ)}ᶜ) (nhds (2/100 + 5/100)) := by\n  rw [hF]\n  exact (((continuous_id.add continuous_const).tendsto (2/100:ℝ))).mono_left nhdsWithin_le_nhds\nhave hdet : LasNew.IsEig (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) (2/100) := by\n  unfold LasNew.IsEig LasNew.Mshift\n  have : (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) - (2/100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun a => (![1/100, 2/100, 3/100] : Fin 3 → ℝ) a - 2/100) := by\n    ext i j\n    by_cases h : i = j\n    · subst h\n      simp [Matrix.diagonal_apply, Matrix.one_apply]\n    · simp [Matrix.diagonal_apply, Matrix.one_apply, h]\n  rw [this, Matrix.det_diagonal, Fin.prod_univ_three]\n  norm_num\nunfold LasNew.Iset\nrefine Or.inr ⟨hdet, ⟨_, hlimF⟩, ⟨1, hlimD⟩, ?_⟩\nunfold LasNew.fDx\nrw [dif_pos ⟨1, hlimD⟩]\nrw [tendsto_nhds_unique (Classical.choose_spec (⟨1, hlimD⟩ : LasNew.FDFin (0 : Fin 3 → ℝ) (Matrix.diagonal (![1/100, 2/100, 3/100] : Fin 3 → ℝ)) (2/100))) hlimD]\nnorm_num"},
 ]},
}

# ---------------------------------------------------------------- steps (text from textsynth2/input/blind_steps.json; do not edit text)
steps = {
 "T004": {"paper": "allanach", "case": "case3", "block": "gamma", "symbols": ["Γ1", "Γ2", "(2.7)"],
   "lean_statement": "(N h : ℕ) (hN : N = 2 * h) (hh : 1 ≤ h) : LasNew.vdim N (LasNew.GammaO1 N h) = h ∧ LasNew.vdim N (LasNew.GammaO2 N h) = h - 1 ∧ LasNew.vdim N (LasNew.GammaO1 N h) + LasNew.vdim N (LasNew.GammaO2 N h) = Module.finrank ℚ (Fin N → ℚ)",
   "note": "translation of the step AS STATED (dims m and m-1, sum n-1); by (2.7) both planes have h parameters, so the step's claim is false (checked with sympy rank)"},
 "T020": {"paper": "allanach", "case": "case3", "block": "gamma", "symbols": ["Γ1", "Γ2", "(2.7)"],
   "lean_statement": "(N h : ℕ) (hN : N = 2 * h) (hh : 1 ≤ h) : LasNew.GammaO1 N h ∩ LasNew.GammaO2 N h = {0} ∧ Disjoint (Submodule.span ℚ (LasNew.GammaO1 N h)) (Submodule.span ℚ (LasNew.GammaO2 N h))",
   "note": "disjointness of planes for odd n"},
 "T015": {"paper": "allanach", "case": "case3", "block": "chord", "symbols": ["A", "B", "p", "q"],
   "lean_statement": "(N : ℕ) (p q : Fin N → ℚ) (a b : ℚ) (hp : LasNew.cubicF N p = 0) (hq : LasNew.cubicF N q = 0) : LasNew.cubicF N (a • p + b • q) = 3 * a * b * (a * LasNew.chordA N p q + b * LasNew.chordB N p q) ∧ LasNew.cubicF N (LasNew.chordA N p q • p - LasNew.chordB N p q • q) = 0",
   "note": "translation AS STATED: third point A p - B q; per (2.6) it should be B p - A q (second conjunct is false in general; unit test c_paper_third_point checks the paper's version)"},
 "T028": {"paper": "allanach", "case": "case3", "block": "rco", "symbols": ["R_i", "d", "r"],
   "lean_statement": "(N : ℕ) (hN : N % 2 = 1) (r : Fin N → ℚ) : LasNew.cubicF N ((∑ i, r i * LasNew.Rco N r i) • LasNew.dpt N - (3 * ∑ i, LasNew.dpt N i * LasNew.Rco N r i) • r) = 0",
   "note": "(B.3)"},
 "T039": {"paper": "allanach", "case": "case3", "block": "rco", "symbols": ["R_i", "d", "r", "X"],
   "lean_statement": "(N : ℕ) (hN : N % 2 = 1) (r : Fin N → ℚ) : (∀ g1 g2 : ℚ, LasNew.cubicF N (g1 • LasNew.dpt N + g2 • r) = 0) ↔ ((∑ i, LasNew.dpt N i * LasNew.Rco N r i = 0) ∧ (∑ i, r i * LasNew.Rco N r i = 0))",
   "note": "line in X iff both sums vanish"},
 "T013": {"paper": "maniatis", "case": "case1", "block": "man_f", "symbols": ["f", "F4", "k(u)", "η", "E"],
   "lean_statement": "(η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) (hu : LasNew.RegU E u) : LasNew.F4 η00 η E (LasNew.kOf η E u) u = LasNew.fF η00 η E u ∧ HasDerivAt (LasNew.fF η00 η E) (LasNew.fD η E u) u",
   "note": "definition of f and its derivative (4.19)-(4.20)"},
 "T023": {"paper": "maniatis", "case": "case1", "block": "man_g", "symbols": ["g", "J2", "u_i"],
   "lean_statement": "(ξ0 : ℝ) (ξ η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ) (hu : LasNew.RegU E u) (k : Fin 3 → ℝ) (hk : k = LasNew.kOf η E u) : LasNew.J2 ξ0 ξ k = LasNew.gG ξ0 ξ η E u",
   "note": "g(u) at stationary point gives J2 (4.36),(4.41)"},
 "T011": {"paper": "maniatis", "case": "case1", "block": "man_stat", "symbols": ["f", "J4", "k", "u"],
   "lean_statement": "(η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.transpose = E) (k : Fin 3 → ℝ) : (LasNew.RegU E 0 → LasNew.IsStatIn η E k → 0 < LasNew.fD η E 0 ∧ LasNew.J4 η00 η E k = LasNew.fF η00 η E 0) ∧ (∀ u : ℝ, LasNew.RegU E u → LasNew.IsStatBd η E k u → LasNew.fD η E u = 0 ∧ LasNew.J4 η00 η E k = LasNew.fF η00 η E u)",
   "note": "(4.21)-(4.22); symmetric E assumed as in the paper (eta_ab = eta_ba)"},
 "T005": {"paper": "maniatis", "case": "case1", "block": "man_I", "symbols": ["I", "u_i", "µ_a", "J4", "f"],
   "lean_statement": "(η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.transpose = E) : (LasNew.Iset η00 η E).Finite ∧ (LasNew.Iset η00 η E).ncard ≤ 10 ∧ ∀ k : Fin 3 → ℝ, (LasNew.IsStatIn η E k ∨ ∃ u, LasNew.IsStatBd η E k u) → ∃ u ∈ LasNew.Iset η00 η E, LasNew.J4 η00 η E k = LasNew.fFx η00 η E u",
   "note": "(4.38)-(4.35); mixes rule sets; ncard of an infinite set is 0 in Lean, hence Finite is stated separately"},
 "T002": {"paper": "rehearsal", "case": "case2", "block": "rehearsal_eq", "symbols": ["(1)", "(2)", "(4)", "(5)"],
   "lean_statement": "(q l u d x : ℤ) (h1 : LasNew.Eq1 q l u d) (h2 : LasNew.Eq2 q l u d x) : LasNew.Sol4 q l u d x ∨ LasNew.Sol5 q l u d x",
   "note": "integer charges; equations (1),(2),(4),(5) from the 5-charge paper"},
}

REH = '''/-- (1): 2q - u - d = 0 and 3q + l = 0 (integer charges q,l,u,d,x). -/
def LasNew.Eq1 (q l u d : ℤ) : Prop := 2 * q - u - d = 0 ∧ 3 * q + l = 0

/-- (2): 6q^3 + 2l^3 - 3u^3 - 3d^3 - x^3 = 0. -/
def LasNew.Eq2 (q l u d x : ℤ) : Prop := 6 * q ^ 3 + 2 * l ^ 3 - 3 * u ^ 3 - 3 * d ^ 3 - x ^ 3 = 0

/-- (4): q = l = x = 0 and u = -d. -/
def LasNew.Sol4 (q l u d x : ℤ) : Prop := q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d

/-- (5): x = 2l = -3(u+d) = -6q and u - d = ±6q. -/
def LasNew.Sol5 (q l u d x : ℤ) : Prop :=
  x = 2 * l ∧ 2 * l = -3 * (u + d) ∧ -3 * (u + d) = -6 * q ∧ (u - d = 6 * q ∨ u - d = -6 * q)
'''
blocks["rehearsal_eq"] = {"requires": [], "defs": REH, "source": "rehearsal paper (1),(2),(4),(5)", "tests": [
   {"id": "e_sol4_zero", "kind": "paper_example", "source": "(4): q=l=x=0, u=-d, e.g. u=7,d=-7 satisfies (1),(2)",
    "statement": "LasNew.Eq1 0 0 7 (-7) ∧ LasNew.Eq2 0 0 7 (-7) 0 ∧ LasNew.Sol4 0 0 7 (-7) 0", "proof": "unfold LasNew.Eq1 LasNew.Eq2 LasNew.Sol4\nrefine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num"},
   {"id": "e_sol5_q1", "kind": "paper_example", "source": "(5) with q=1 (text 'q = 1 and look'): l=-3, x=-6, u+d=2, u-d=6 -> u=4,d=-2; satisfies (1),(2)",
    "statement": "LasNew.Eq1 1 (-3) 4 (-2) ∧ LasNew.Eq2 1 (-3) 4 (-2) (-6) ∧ LasNew.Sol5 1 (-3) 4 (-2) (-6)", "proof": "unfold LasNew.Eq1 LasNew.Eq2 LasNew.Sol5\nrefine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num | (left; norm_num) | (right; norm_num)"},
   {"id": "e_negative", "kind": "boundary", "source": "negative control: q=1,l=-3,u=1,d=1,x=0 satisfies (1) but not (2)",
    "statement": "LasNew.Eq1 1 (-3) 1 1 ∧ ¬ LasNew.Eq2 1 (-3) 1 1 0", "proof": "unfold LasNew.Eq1 LasNew.Eq2\nrefine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num"},
]}

_ts = {x["id"]: x["text"] for x in json.load(open(pathlib.Path(__file__).resolve().parent.parent / "textsynth2/input/blind_steps.json"))}
for _k, _v in steps.items():
    _v["text"] = _ts[_k]
out = {"preamble": PREAMBLE, "blocks": blocks, "steps": steps,
       "disclaimer": "definitions written by the same agent (Claude) that evaluates them; reviewed=false"}
pathlib.Path(__file__).with_name("authored.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
print("authored.json:", len(blocks), "blocks,", len(steps), "steps")
