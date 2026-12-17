import Mathlib

set_option maxHeartbeats 800000

abbrev I3 : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Quadratic 2HDM form J4(k) = eta00 + 2 eta.k + k^T E k (20years/v2_steps.yaml:108). -/
def J4 (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) : ℝ :=
  η00 + 2 * (∑ i : Fin 3, η i * k i) + ∑ i : Fin 3, (E.mulVec k) i * k i
