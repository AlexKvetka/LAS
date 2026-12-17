import Physlib.FluidDynamics.Euler.Basic
import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Physlib.SpaceAndTime.Space.CrossProduct

/-!
An external bridge for the pinned PhysLib corpus. This file is outside the
frozen retrieval corpus and does not change its annotations or rankings.
-/

open Space
open Time
open scoped InnerProductSpace

namespace FluidDynamics.FluidFlow

/-- Vorticity of a three-dimensional fluid flow at a fixed time. -/
noncomputable def vorticity (flow : FluidFlow 3) (t : Time) :
    Space → EuclideanSpace ℝ (Fin 3) :=
  Space.curl (flow.velocity t)

/-- The components of vorticity use PhysLib's Levi-Civita convention. -/
theorem vorticity_component (flow : FluidFlow 3) (t : Time)
    (x : Space) (i : Fin 3) :
    (vorticity flow t x) i =
      ∑ j, ∑ k, (leviCivitaSymbol ![i, j, k] : ℝ) *
        ∂[j] (fun y => flow.velocity t y k) x := by
  exact Space.curl_eq_sum_leviCivitaSymbol (flow.velocity t) x i

/-- Twice continuously differentiable velocity has solenoidal vorticity. -/
theorem div_vorticity_eq_zero (flow : FluidFlow 3) (t : Time)
    (hvel : ContDiff ℝ 2 (flow.velocity t)) :
    Space.div (vorticity flow t) = 0 := by
  exact Space.div_of_curl_eq_zero (flow.velocity t) hvel

/-- A rotating velocity field checks the nonzero curl and its orientation. -/
def rotationVelocity (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 1, x 0, (0 : ℝ)]

theorem curl_rotationVelocity (x : Space) :
    Space.curl rotationVelocity x = WithLp.toLp 2 ![(0 : ℝ), 0, 2] := by
  ext i
  fin_cases i
  all_goals simp [Space.curl, Space.deriv, rotationVelocity, Space.basis_apply]
  all_goals norm_num

theorem curl_rotationVelocity_ne_zero (x : Space) :
    Space.curl rotationVelocity x ≠ 0 := by
  rw [curl_rotationVelocity]
  intro h
  have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  norm_num at h₂

/-- Component form of the Euclidean cross product; the imported `⨯₃`
elaborator is unavailable in this isolated build. -/
noncomputable def euclideanCross (a b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

@[simp] theorem euclideanCross_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp] theorem euclideanCross_one (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp] theorem euclideanCross_two (a b : EuclideanSpace ℝ (Fin 3)) :
    euclideanCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- Each gradient component of specific kinetic energy is `u · ∂ᵢu`. -/
theorem kinetic_gradient_component (flow : FluidFlow 3) (t : Time)
    (hvel : ContDiff ℝ 1 (flow.velocity t)) (x : Space) (i : Fin 3) :
    (Space.grad (fun y => (1 / 2 : ℝ) *
      ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x) i =
      ⟪flow.velocity t x, ∂[i] (flow.velocity t) x⟫_ℝ := by
  have hv : DifferentiableAt ℝ (flow.velocity t) x :=
    (hvel.differentiable (by norm_num)) x
  rw [Space.grad_apply, Space.deriv_eq, fderiv_const_mul (hv.inner ℝ hv) (1 / 2 : ℝ)]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ hv hv]
  simp only [← Space.deriv_eq]
  rw [real_inner_comm (∂[i] (flow.velocity t) x) (flow.velocity t x)]
  ring

/-- The convective-vorticity rewrite. The cross-product order fixes the sign
convention. -/
def ConvectiveVorticityIdentity (flow : FluidFlow 3) : Prop :=
  ∀ t, ContDiff ℝ 1 (flow.velocity t) → ∀ x,
    convectiveTerm 3 flow t x =
      euclideanCross (vorticity flow t x) (flow.velocity t x) +
        Space.grad (fun y => (1 / 2 : ℝ) *
          ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x

theorem convective_vorticity_identity (flow : FluidFlow 3) :
    ConvectiveVorticityIdentity flow := by
  intro t ht x
  ext i
  fin_cases i
  all_goals
    simp only [PiLp.add_apply]
    rw [kinetic_gradient_component flow t ht x]
    simp [convectiveTerm, euclideanCross, vorticity, Space.curl,
      Fin.sum_univ_three, PiLp.inner_apply]
    simp only [← Space.deriv_euclid (ht.differentiable (by norm_num)) x]
    ring

/-- The momentum equation as stated in the source article, before rewriting. -/
def ArticleEulerMomentum (flow : FluidFlow 3) (pressure : ScalarField 3) : Prop :=
  ∀ t x, ∂ₜ (flow.velocity · x) t + convectiveTerm 3 flow t x =
    -Space.grad (pressure t) x

/-- Rewrite the source momentum equation into its total-pressure form. -/
theorem article_euler_momentum_rewrite (flow : FluidFlow 3)
    (pressure : ScalarField 3)
    (hvel : ∀ t, ContDiff ℝ 1 (flow.velocity t))
    (hpressure : ∀ t, Differentiable ℝ (pressure t))
    (hmomentum : ArticleEulerMomentum flow pressure) :
    ∀ t x, ∂ₜ (flow.velocity · x) t +
      euclideanCross (vorticity flow t x) (flow.velocity t x) =
        -Space.grad (fun y => pressure t y + (1 / 2 : ℝ) *
          ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x := by
  intro t x
  have hv : Differentiable ℝ (flow.velocity t) :=
    (hvel t).differentiable (by norm_num)
  have hkin : Differentiable ℝ (fun y => (1 / 2 : ℝ) *
      ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) :=
    (hv.inner ℝ hv).const_mul _
  have hg := congrFun (Space.grad_add (pressure t)
    (fun y => (1 / 2 : ℝ) * ⟪flow.velocity t y, flow.velocity t y⟫_ℝ)
    (hpressure t) hkin) x
  change Space.grad (fun y => pressure t y + (1 / 2 : ℝ) *
      ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x = _ at hg
  have hm := hmomentum t x
  rw [convective_vorticity_identity flow t (hvel t) x] at hm
  rw [hg]
  simp only [Pi.add_apply]
  calc
    ∂ₜ (flow.velocity · x) t +
        euclideanCross (vorticity flow t x) (flow.velocity t x) =
        (∂ₜ (flow.velocity · x) t +
          (euclideanCross (vorticity flow t x) (flow.velocity t x) +
            Space.grad (fun y => (1 / 2 : ℝ) *
              ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x)) -
          Space.grad (fun y => (1 / 2 : ℝ) *
            ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x := by abel
    _ = -Space.grad (pressure t) x -
          Space.grad (fun y => (1 / 2 : ℝ) *
            ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x := by rw [hm]
    _ = _ := by abel

/-- Unit density and zero body force specialize PhysLib's convective Euler
momentum equation to the source article's momentum equation. -/
theorem article_momentum_of_convectiveEuler (flow : CauchyFlow 3)
    (pressure : ScalarField 3)
    (heuler : ConvectiveEuler 3 flow pressure)
    (hrho : ∀ t x, flow.rho t x = 1)
    (hforce : ∀ t x, flow.specificBodyForce t x = 0) :
    ArticleEulerMomentum flow.toFluidFlow pressure := by
  intro t x
  have hm := heuler.2.1 t x
  have hs := CauchyFlow.matrixDiv_stress_eq_neg_grad_pressure_of_is_inviscid
    3 flow pressure heuler.2.2 t
  rw [hs] at hm
  simp only [hrho t x, hforce t x, one_smul, add_zero,
    FluidFlow.materialAcceleration] at hm
  exact hm

/-- The source article's total-pressure momentum form under explicit physical
and regularity hypotheses. -/
theorem article_rewrite_of_convectiveEuler (flow : CauchyFlow 3)
    (pressure : ScalarField 3)
    (heuler : ConvectiveEuler 3 flow pressure)
    (hrho : ∀ t x, flow.rho t x = 1)
    (hforce : ∀ t x, flow.specificBodyForce t x = 0)
    (hvel : ∀ t, ContDiff ℝ 1 (flow.velocity t))
    (hpressure : ∀ t, Differentiable ℝ (pressure t)) :
    ∀ t x, ∂ₜ (flow.velocity · x) t +
      euclideanCross (vorticity flow.toFluidFlow t x) (flow.velocity t x) =
        -Space.grad (fun y => pressure t y + (1 / 2 : ℝ) *
          ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x :=
  article_euler_momentum_rewrite flow.toFluidFlow pressure hvel hpressure
    (article_momentum_of_convectiveEuler flow pressure heuler hrho hforce)

/-- Constant unit density turns PhysLib's continuity equation into the
source article's divergence-free condition. -/
theorem incompressible_of_unit_density_convectiveEuler (flow : CauchyFlow 3)
    (pressure : ScalarField 3)
    (heuler : ConvectiveEuler 3 flow pressure)
    (hrho : ∀ t x, flow.rho t x = 1)
    (hvel : ∀ t, Differentiable ℝ (flow.velocity t)) :
    ∀ t x, Space.div (flow.velocity t) x = 0 := by
  intro t x
  have htime : (flow.rho · x) = fun _ => (1 : ℝ) := by
    funext s
    exact hrho s x
  have hspace : (fun y => flow.rho t y • flow.velocity t y) =
      flow.velocity t := by
    funext y
    simp [hrho t y]
  have ht : DifferentiableAt ℝ (flow.rho · x) t := by
    rw [htime]
    fun_prop
  have hx : DifferentiableAt ℝ
      (fun y => flow.rho t y • flow.velocity t y) x := by
    rw [hspace]
    exact hvel t x
  have hc := heuler.1 t x ht hx
  rw [htime, hspace] at hc
  simpa using hc

/-- Both equations displayed in the source's Euler rewrite follow from the
specialized PhysLib model. -/
theorem article_euler_system_of_convectiveEuler (flow : CauchyFlow 3)
    (pressure : ScalarField 3)
    (heuler : ConvectiveEuler 3 flow pressure)
    (hrho : ∀ t x, flow.rho t x = 1)
    (hforce : ∀ t x, flow.specificBodyForce t x = 0)
    (hvel : ∀ t, ContDiff ℝ 1 (flow.velocity t))
    (hpressure : ∀ t, Differentiable ℝ (pressure t)) :
    (∀ t x, Space.div (flow.velocity t) x = 0) ∧
    (∀ t x, ∂ₜ (flow.velocity · x) t +
      euclideanCross (vorticity flow.toFluidFlow t x) (flow.velocity t x) =
        -Space.grad (fun y => pressure t y + (1 / 2 : ℝ) *
          ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x) := by
  constructor
  · exact incompressible_of_unit_density_convectiveEuler flow pressure
      heuler hrho (fun t => (hvel t).differentiable (by norm_num))
  · exact article_rewrite_of_convectiveEuler flow pressure heuler hrho
      hforce hvel hpressure

/-- The source Euler system read as a classical PDE: the time derivative of
velocity exists at every space-time point, in addition to the displayed
equations. This avoids interpreting `∂ₜ` at nondifferentiable curves. -/
def ClassicalArticleEulerSystem (flow : CauchyFlow 3)
    (pressure : ScalarField 3) : Prop :=
  (∀ x, Differentiable ℝ (flow.velocity · x)) ∧
  (∀ t x, Space.div (flow.velocity t) x = 0) ∧
  (∀ t x, ∂ₜ (flow.velocity · x) t +
    euclideanCross (vorticity flow.toFluidFlow t x) (flow.velocity t x) =
      -Space.grad (fun y => pressure t y + (1 / 2 : ℝ) *
        ⟪flow.velocity t y, flow.velocity t y⟫_ℝ) x)

/-- The PhysLib specialization also yields the classical reading when
temporal differentiability is supplied explicitly. -/
theorem classical_article_euler_system_of_convectiveEuler (flow : CauchyFlow 3)
    (pressure : ScalarField 3)
    (heuler : ConvectiveEuler 3 flow pressure)
    (hrho : ∀ t x, flow.rho t x = 1)
    (hforce : ∀ t x, flow.specificBodyForce t x = 0)
    (hvel : ∀ t, ContDiff ℝ 1 (flow.velocity t))
    (htime : ∀ x, Differentiable ℝ (flow.velocity · x))
    (hpressure : ∀ t, Differentiable ℝ (pressure t)) :
    ClassicalArticleEulerSystem flow pressure := by
  exact ⟨htime, article_euler_system_of_convectiveEuler flow pressure heuler
    hrho hforce hvel hpressure⟩

/-- A concrete equilibrium with unit density, zero velocity, zero pressure,
and zero stress. It witnesses that the bridge hypotheses are consistent. -/
def restFlow : CauchyFlow 3 where
  rho := fun _ _ => 1
  velocity := fun _ _ => 0
  stress := fun _ _ => 0
  specificBodyForce := fun _ _ => 0

def restPressure : ScalarField 3 := fun _ _ => 0

theorem restFlow_convectiveEuler : ConvectiveEuler 3 restFlow restPressure := by
  constructor
  · intro t x ht hx
    simp [restFlow, Space.div, Time.deriv]
  constructor
  · intro t x
    ext i
    simp [restFlow, FluidFlow.materialAcceleration, FluidFlow.convectiveTerm,
      matrixDiv, Time.deriv]
  · intro t x
    simp [restFlow, restPressure]

theorem restFlow_classical_article_euler_system :
    ClassicalArticleEulerSystem restFlow restPressure := by
  apply classical_article_euler_system_of_convectiveEuler
  · exact restFlow_convectiveEuler
  · intro t x; rfl
  · intro t x; rfl
  · intro t
    change ContDiff ℝ 1 (fun _ : Space => (0 : EuclideanSpace ℝ (Fin 3)))
    exact contDiff_const
  · intro x; simp [restFlow]
  · intro t
    change Differentiable ℝ (fun _ : Space => (0 : ℝ))
    exact differentiable_const _

end FluidDynamics.FluidFlow

#print axioms FluidDynamics.FluidFlow.vorticity_component
#print axioms FluidDynamics.FluidFlow.div_vorticity_eq_zero
#print axioms FluidDynamics.FluidFlow.curl_rotationVelocity
#print axioms FluidDynamics.FluidFlow.curl_rotationVelocity_ne_zero
#print axioms FluidDynamics.FluidFlow.kinetic_gradient_component
#print axioms FluidDynamics.FluidFlow.convective_vorticity_identity
#print axioms FluidDynamics.FluidFlow.article_euler_momentum_rewrite
#print axioms FluidDynamics.FluidFlow.article_momentum_of_convectiveEuler
#print axioms FluidDynamics.FluidFlow.article_rewrite_of_convectiveEuler
#print axioms FluidDynamics.FluidFlow.incompressible_of_unit_density_convectiveEuler
#print axioms FluidDynamics.FluidFlow.article_euler_system_of_convectiveEuler
#print axioms FluidDynamics.FluidFlow.classical_article_euler_system_of_convectiveEuler
#print axioms FluidDynamics.FluidFlow.restFlow_convectiveEuler
#print axioms FluidDynamics.FluidFlow.restFlow_classical_article_euler_system
