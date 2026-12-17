import @@MOD@@
import Mathlib.NumberTheory.FLT.Three
open SMCharges SMACCs

theorem P11a (q l u d x : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hc : 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0) : (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ 2*l = -3*(u+d) ∧ -3*(u+d) = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q)) := by
  have hd : d = 2*q - u := by linarith
  have hl : l = -3*q := by linarith
  subst hd
  subst hl
  have key : (u - q - 3*q)^3 + (-(u - q + 3*q))^3 = x^3 := by linear_combination hc
  by_cases hA : u - q - 3*q = 0
  · have hu : u = 4*q := by linarith
    subst hu
    have hx3 : x^3 = (-6*q)^3 := by rw [← key]; ring
    have hx : x = -6*q := (Odd.strictMono_pow (by decide : Odd 3)).injective hx3
    right
    refine ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
  by_cases hB : u - q + 3*q = 0
  · have hu : u = -2*q := by linarith
    subst hu
    have hx3 : x^3 = (-6*q)^3 := by rw [← key]; ring
    have hx : x = -6*q := (Odd.strictMono_pow (by decide : Odd 3)).injective hx3
    right
    refine ⟨by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
  by_cases hX : x = 0
  · have h3 : (u - q - 3*q)^3 = (u + 2*q)^3 := by
      have : (-(u - q + 3*q))^3 = -(u+2*q)^3 := by ring
      rw [hX] at key
      linarith
    have h4 : u - q - 3*q = u + 2*q := (Odd.strictMono_pow (by decide : Odd 3)).injective h3
    have hq : q = 0 := by linarith
    subst hq
    left
    refine ⟨rfl, by ring, hX, by ring⟩
  exfalso
  have FLT : FermatLastTheoremWith ℤ 3 := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
  have hB' : -(u - q + 3*q) ≠ 0 := by
    intro h
    apply hB
    linarith
  exact FLT (u - q - 3*q) (-(u - q + 3*q)) x hA hB' hX key

theorem P11b (q l u d x : ℤ) (h : (q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d) ∨ (x = 2*l ∧ 2*l = -3*(u+d) ∧ -3*(u+d) = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q))) : 2*q - u - d = 0 ∧ 3*q + l = 0 ∧ 6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0 := by
  rcases h with ⟨hq, hl, hx, hud⟩ | ⟨h1, h2, h3, h4⟩
  · subst hq
    subst hl
    subst hx
    subst hud
    refine ⟨by ring, by ring, by ring⟩
  · have hl : l = -3*q := by linarith
    have hx : x = -6*q := by linarith
    rcases h4 with h4 | h4
    · have hu : u = 4*q := by linarith
      have hd : d = -2*q := by linarith
      subst hu
      subst hd
      subst hl
      subst hx
      refine ⟨by ring, by ring, by ring⟩
    · have hu : u = -2*q := by linarith
      have hd : d = 4*q := by linarith
      subst hu
      subst hd
      subst hl
      subst hx
      refine ⟨by ring, by ring, by ring⟩
