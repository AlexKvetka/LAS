import Mathlib

-- Pre-registered paired negative control for S06:
-- Corrupt the conclusion by adding 1, while keeping the same premise.
-- This universal statement is false at u = 0, d = 0:
-- Even (0 + 0) holds, but Even (0 - 0 + 1) = Even 1 does not.
theorem e2e1_s06_corrupted : ∀ u d : ℤ, Even (u + d) → Even (u - d + 1) := by
  intro u d h
  have h2d : Even (2 * d) := ⟨d, by ring⟩
  have hdiff := Even.sub h h2d
  convert hdiff using 1 <;> ring

#print axioms e2e1_s06_corrupted
