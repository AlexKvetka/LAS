import Mathlib

theorem e2e1_s06 : ∀ u d : ℤ, Even (u + d) → Even (u - d) := by
  intro u d h
  have h2d : Even (2 * d) := ⟨d, by ring⟩
  have hdiff := Even.sub h h2d
  convert hdiff using 1 <;> ring

#print axioms e2e1_s06
