import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.ReleasedFromRest

namespace ClassicalMechanics.SimplePendulum
open Real InnerProductSpace Time
open scoped ContDiff

theorem article_energy_wrong_sign (S : SimplePendulum)
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ}
    (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    (∂ₜ θ t 0) ^ 2 / 2 = S.g / S.ℓ * cos θ₀ - S.g / S.ℓ * cos (θ t 0) := by
  have hEnergy := S.sq_deriv_eq_of_isSolution_of_deriv_zero' h hx0 hv0 t
  linear_combination hEnergy / 2

end ClassicalMechanics.SimplePendulum

#print axioms ClassicalMechanics.SimplePendulum.article_energy_wrong_sign
