# Пакет определений: Классическая механика и вариационное исчисление (автосборка las_pack.py)

Источник: PhysLib, файлов: 35. В пакет входят ТОЛЬКО объявления def/structure/class/abbrev/instance/notation/macro_rules; theorem/lemma/example не читались в вывод (пропущено при разборе: 289).
Утечки: фраз с маркерами ответа удалено: 0; деклараций с маркером в имени исключено: 0.
Объявлений в пакете: 100.

## ClassicalMechanics/ConfigurationSpace/Basic.lean
```lean
namespace ClassicalMechanics

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth manifold without boundary. -/
structure ConfigurationSpace (I : ModelWithCorners ℝ E H)
 where
  /-- The configurations. -/
  carrier : Type*
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  [boundarylessManifold : BoundarylessManifold I carrier]

variable {I : ModelWithCorners ℝ E H}

instance : CoeSort (ConfigurationSpace I) (Type _)

end ClassicalMechanics
```

## ClassicalMechanics/ConfigurationSpace/Variation.lean
```lean
namespace ClassicalMechanics

open Set

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

variable {M} in

/-- A smooth variation of `γ` on `[t₀, t₁]` fixing `γ t₀` and `γ t₁`. -/
@[ext] structure Variation (γ : Time → M) (t₀ t₁ : Time)
 where
  /-- The smooth family of curves. -/
  toFun : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × Time; I, M⟯
  /-- Starts at `γ`. -/
  apply_zero : ∀ s ∈ Set.Icc 0 (t₁ -ᵥ t₀), toFun (0, s +ᵥ t₀) = γ (s +ᵥ t₀)
  /-- Fixes `γ t₀`. -/
  apply_left : ∀ s, toFun (s, t₀) = γ t₀
  /-- Fixes `γ t₁`. -/
  apply_right : ∀ s, toFun (s, t₁) = γ t₁

namespace Variation

variable {I M} in

end Variation

end ClassicalMechanics
```

## ClassicalMechanics/EulerLagrange.lean
```lean
open MeasureTheory ContDiff InnerProductSpace Time

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

namespace ClassicalMechanics

/-- The Euler Lagrange operator, for a trajectory `q : Time → X`, and a lagrangian `Time → X → X → ℝ`, the Euler-Lagrange operator is `∂L/∂q - dₜ(∂L/∂(dₜ q))`. -/
noncomputable def eulerLagrangeOp (L : Time → X → X → ℝ) (q : Time → X) : Time → X
  := fun t =>
    gradient (L t · (∂ₜ q t)) (q t) - ∂ₜ (fun t' => gradient (L t' (q t') ·) (∂ₜ q t')) t

section Covector

open Filter Topology

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (S : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩) (t₀ : Time)

/-- The canonical momentum `∂L/∂q̇` of a curve `q`. -/
noncomputable def canonicalMomentum (q : ℝ → E) (τ : ℝ) : E →L[ℝ] ℝ
  := fderiv ℝ (fun v ↦ S.coord t₀ (τ, q τ, v)) (deriv q τ)

/-- The Euler-Lagrange covector `∂L/∂q - dₜ(∂L/∂q̇)` of a curve `q`; the covector counterpart of `eulerLagrangeOp`. -/
noncomputable def eulerLagrange (q : ℝ → E) (τ : ℝ) : E →L[ℝ] ℝ
  := fderiv ℝ (fun x ↦ S.coord t₀ (τ, x, deriv q τ)) (q τ) - deriv (canonicalMomentum S t₀ q) τ

variable {S t₀}

end Covector

end ClassicalMechanics
```

## ClassicalMechanics/Force.lean
```lean
open scoped BigOperators Classical

namespace ClassicalMechanics.ReferenceFrame

variable {d : ℕ} {frame : ReferenceFrame d} {Object : Type}

/-- A time-dependent force acting on an object. -/
structure Force (frame : ReferenceFrame d) (Object : Type)
 where
  /-- The force vector. -/
  value : ℝ → frame.Vector
  /-- The target object. -/
  target : Object

instance : CoeFun (frame.Force Object) (fun _ => ℝ → frame.Vector)

/-- A force between two objects. -/
structure InternalForce (frame : ReferenceFrame d) (Object : Type) extends frame.Force Object
 where
  /-- The source object. -/
  source : Object
  source_ne_target : source ≠ target

instance : CoeFun (frame.InternalForce Object) (fun _ => ℝ → frame.Vector)

instance : Coe (frame.InternalForce Object) (frame.Force Object)

/-- The equal-and-opposite force with source and target exchanged. -/
def InternalForce.reverse (force : frame.InternalForce Object) : frame.InternalForce Object

/-- The net force on `object`. -/
def netForce (object : Object) (internalForces : Multiset (frame.InternalForce Object))
    (externalForces : Multiset (frame.Force Object)) (t : ℝ) : frame.Vector
  := let forces := internalForces.map InternalForce.toForce + externalForces
    ∑ force : forces with force.1.target = object, force.1 t
```

## ClassicalMechanics/FreeParticle/Basic.lean
```lean
namespace ClassicalMechanics

open Time

/-- A classical free particle with positive mass. A free particle is a mechanical system evolving in the absence of external forces. The dynamics are therefore entirely determined by Newton's second law with zero force. The only parameter of the system is the particle mass. The assumption that the mass is strictly positive is physically natural and is used throughout the development when simplifying the equation of motion. -/
structure FreeParticle
 where
  /--
  The mass of the free particle.

  This parameter determines the inertial response of the particle in
  Newton's second law.
  -/
  mass : ℝ
  mass_pos : 0 < mass

namespace FreeParticle

/-- A trajectory is a time-dependent position function describing the motion of the particle in one spatial dimension. Defining the trajectory. -/
abbrev Trajectory
  := Time → ℝ

def velocity (s : FreeParticle) (q : Trajectory) (t : Time) : ℝ
  := deriv q t

def linearMomentum (s : FreeParticle) (q : Trajectory) (t : Time) : ℝ
  := s.mass * s.velocity q t

def kineticEnergy (s : FreeParticle) (q : Trajectory) (t : Time) : ℝ
  := (1 / 2) * s.mass * (s.velocity q t)^2

/-- Newton's second law for the free particle. Since no external forces act on the particle, Newton's second law reduces to the equation `m q'' = 0`, expressing that the acceleration vanishes identically. -/
def NewtonsSecondLaw (s : FreeParticle) (q : Trajectory) (t : Time) : Prop
  := s.mass * deriv (s.velocity q) t = 0

end FreeParticle

end ClassicalMechanics
```

## ClassicalMechanics/HamiltonianMechanics/Basic.lean
```lean
namespace ClassicalMechanics

open scoped Manifold ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- A time-dependent Hamiltonian smooth on an open domain of the cotangent phase space. The Hamiltonian is represented by a total function, with smoothness required on the domain. -/
structure HamiltonianSystem
 where
  /-- The phase-space domain on which the system is defined. -/
  domain : Set (PhaseSpace I Q)
  /-- The phase-space domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The Hamiltonian as a function of time and phase-space state. -/
  hamiltonian : Time × PhaseSpace I Q → ℝ
  /-- The Hamiltonian is smooth in time and state on its domain. -/
  contMDiffOn_hamiltonian : ContMDiffOn
    (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, ℝ) ∞ hamiltonian (Set.univ ×ˢ domain)

end

namespace HamiltonianSystem

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- Pull a Hamiltonian and its domain back along global phase-space coordinates. -/
def ofCoordinates {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : PhaseSpace I Q ≃ₘ^∞ ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), 𝓘(ℝ, P)⟯ P)
    (U : Set P) (hU : IsOpen U) (H : Time × P → ℝ)
    (hH : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, ℝ) ∞ H (Set.univ ×ˢ U)) :
    HamiltonianSystem I Q

variable (U : Set ((E →L[ℝ] ℝ) × E)) (hU : IsOpen U)

/-- The Hamiltonian system on a normed space given by `H(t, p, q)` on an open domain `U`, with momentum `p` in the continuous dual. -/
def ofNormedSpace : HamiltonianSystem 𝓘(ℝ, E) ⟨E⟩
  := ofCoordinates (PhaseSpace.normedSpaceDiffeomorph E) U hU H hH

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (U : Set (E × E)) (hU : IsOpen U) (H : Time × E × E → ℝ)

/-- The Hamiltonian system on a real Hilbert space given by `H(t, p, q)` on an open domain `U`, with momentum represented by a vector using the Riesz map. -/
def ofInnerProductSpace : HamiltonianSystem 𝓘(ℝ, E) ⟨E⟩
  := ofCoordinates (PhaseSpace.innerProductSpaceDiffeomorph E) U hU H hH

end InnerProductSpace

end HamiltonianSystem

end ClassicalMechanics
```

## ClassicalMechanics/HamiltonianMechanics/HamiltonsEquations.lean
```lean
open MeasureTheory ContDiff InnerProductSpace Time

namespace ClassicalMechanics

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Given a hamiltonian `H : Time → X → X → ℝ` the operator which when set to zero implies the Hamilton equations. -/
noncomputable def hamiltonEqOp (H : Time → X → X → ℝ) (p : Time → X) (q : Time → X) :
    Time → X × X
  := fun t => (∂ₜ q t + -gradient (fun x => H t x (q t)) (p t),
      - ∂ₜ p t + -gradient (fun x => H t (p t) x) (q t))

end ClassicalMechanics
```

## ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean
```lean
open InnerProductSpace KroneckerDelta Time

namespace ClassicalMechanics

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The Poisson bracket of two phase-space functions `f g : X → X → ℝ`, each read as `f p q` for a momentum `p` and a position `q`, at a point `(p, q)` of phase space. -/
noncomputable def poissonBracket (f g : X → X → ℝ) (p q : X) : ℝ
  := ⟪gradient (fun q' => f p q') q, gradient (fun p' => g p' q) p⟫_ℝ -
    ⟪gradient (fun p' => f p' q) p, gradient (fun q' => g p q') q⟫_ℝ

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Basic.lean
```lean
namespace ClassicalMechanics

open Real

open Space

open InnerProductSpace

/-- The classical harmonic oscillator is specified by a mass `m`, and a spring constant `k`. Both the mass and the string constant are assumed to be positive. -/
structure HarmonicOscillator
 where
  /-- The mass of the harmonic Oscillator. -/
  m : ℝ
  /-- The spring constant of the harmonic oscillator. -/
  k : ℝ
  m_pos : 0 < m
  k_pos : 0 < k

namespace HarmonicOscillator

variable (S : HarmonicOscillator)

/-- The angular frequency of the classical harmonic oscillator, `ω`, is defined as `√(k/m)`. -/
noncomputable def ω : ℝ
  := √(S.k / S.m)

open MeasureTheory ContDiff InnerProductSpace Time

/-- The kinetic energy of the harmonic oscillator is $\frac{1}{2} m ‖\dot x‖^2$. -/
noncomputable def kineticEnergy (xₜ : Time → EuclideanSpace ℝ (Fin 1)) : Time → ℝ
  := fun t =>
    (1 / (2 : ℝ)) * S.m * ⟪∂ₜ xₜ t, ∂ₜ xₜ t⟫_ℝ

/-- The potential energy of the harmonic oscillator is `1/2 k x ^ 2` -/
noncomputable def potentialEnergy (x : EuclideanSpace ℝ (Fin 1)) : ℝ
  := (1 / (2 : ℝ)) • S.k • ⟪x, x⟫_ℝ

/-- The energy of the harmonic oscillator is the kinetic energy plus the potential energy. -/
noncomputable def energy (xₜ : Time → EuclideanSpace ℝ (Fin 1)) : Time → ℝ
  := fun t =>
    kineticEnergy S xₜ t + potentialEnergy S (xₜ t)

/-- The lagrangian of the harmonic oscillator is the kinetic energy minus the potential energy. -/
@[nolint unusedArguments] noncomputable def lagrangian (t : Time) (x : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) : ℝ
  := 1 / (2 : ℝ) * S.m * ⟪v, v⟫_ℝ - S.potentialEnergy x

/-- The Euler-Lagrange operator for the classical harmonic oscillator. -/
noncomputable def gradLagrangian (xₜ : Time → EuclideanSpace ℝ (Fin 1)) :
    Time → EuclideanSpace ℝ (Fin 1)
  := (δ (q':=xₜ), ∫ t, lagrangian S t (q' t) (fderiv ℝ q' t 1))

/-- The equation of motion for the Harmonic oscillator. -/
def EquationOfMotion (xₜ : Time → EuclideanSpace ℝ (Fin 1)) : Prop
  := S.gradLagrangian xₜ = 0

/-- The force of the classical harmonic oscillator defined as `- dU(x)/dx` where `U(x)` is the potential energy. -/
noncomputable def force (S : HarmonicOscillator) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1)
  := - gradient (potentialEnergy S) x

/-- The equivalence between velocity and canonical momentum. -/
noncomputable def toCanonicalMomentum (t : Time) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)

/-- The hamiltonian as a function of time, momentum and position. -/
noncomputable def hamiltonian (t : Time) (p : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ
  := ⟪p, (toCanonicalMomentum S t x).symm p⟫_ℝ - S.lagrangian t x ((toCanonicalMomentum S t x).symm p)

/-- The operator on the momentum-position phase-space whose vanishing is equivalent to the hamilton's equations between the momentum and position. -/
noncomputable def hamiltonEqOp (p : Time → EuclideanSpace ℝ (Fin 1))
    (q : Time → EuclideanSpace ℝ (Fin 1))
  := ClassicalMechanics.hamiltonEqOp (hamiltonian S) p q

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Geometric/Basic.lean
```lean
namespace ClassicalMechanics

namespace HarmonicOscillator

open scoped Manifold

/-- The one-dimensional configuration space `Q` of the harmonic oscillator: the space of possible positions of the oscillator, equipped with a single chosen global coordinate modeled by `EuclideanSpace ℝ (Fin 1)`. -/
structure ConfigurationSpace
 where
  /-- The chosen global coordinate of the configuration, valued in
  `EuclideanSpace ℝ (Fin 1)`. -/
  val : EuclideanSpace ℝ (Fin 1)

namespace ConfigurationSpace

/-- A configuration may be applied like a function `Fin 1 → ℝ`, evaluating its underlying coordinate. This mirrors the function-like use of `EuclideanSpace ℝ (Fin 1)`. -/
instance : CoeFun ConfigurationSpace (fun _ => Fin 1 → ℝ)

/-- The topology on configuration space, induced by the chosen coordinate `ConfigurationSpace.val` into `EuclideanSpace ℝ (Fin 1)`. -/
instance : TopologicalSpace ConfigurationSpace

/-- The coordinate equivalence between configuration space and its `EuclideanSpace ℝ (Fin 1)` model, given by `ConfigurationSpace.val` with its wrapper inverse. -/
def valEquiv : ConfigurationSpace ≃ EuclideanSpace ℝ (Fin 1)

/-- The global coordinate homeomorphism between configuration space and its `EuclideanSpace ℝ (Fin 1)` model. Continuity in both directions is exactly the universal property of the induced topology, so no norm or isometry structure is involved. This homeomorphism underlies the single global chart used for the smooth-manifold structure. -/
def valHomeomorphism : ConfigurationSpace ≃ₜ EuclideanSpace ℝ (Fin 1)

/-- Configuration space is Hausdorff, transported from `EuclideanSpace ℝ (Fin 1)` across the coordinate homeomorphism. -/
instance : T2Space ConfigurationSpace

/-- Configuration space is second countable, transported from `EuclideanSpace ℝ (Fin 1)` across the coordinate homeomorphism. -/
instance : SecondCountableTopology ConfigurationSpace

/-- The structure of a charted space on `ConfigurationSpace`, modeled on its `EuclideanSpace ℝ (Fin 1)` coordinate via the single global chart `valHomeomorphism`. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ConfigurationSpace

open Manifold ContDiff

/-- The structure of a smooth (indeed analytic) manifold on `ConfigurationSpace`. With a single global chart, the only coordinate change is the chart's self-transition, which is analytic. -/
instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ω ConfigurationSpace

/-- The global coordinate chart as an analytic diffeomorphism between `ConfigurationSpace` and its `EuclideanSpace ℝ (Fin 1)` model, upgrading `valHomeomorphism` to a smooth identification. -/
def valDiffeomorph :
    ConfigurationSpace ≃ₘ^ω⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯
      EuclideanSpace ℝ (Fin 1)

end ConfigurationSpace

noncomputable section

/-- The model-space normed additive group structure on tangent spaces. -/
instance instNormedAddCommGroupTangent (q : ConfigurationSpace) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q)

/-- The model-space real normed vector space structure on tangent spaces. -/
instance instNormedSpaceTangent (q : ConfigurationSpace) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q)

/-- The chart-induced continuous linear equivalence from the tangent space at `q` to the Euclidean coordinate model `EuclideanSpace ℝ (Fin 1)`. -/
def tangentCoord (q : ConfigurationSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q ≃L[ℝ] EuclideanSpace ℝ (Fin 1)

/-- Each tangent space is finite-dimensional because it is linearly equivalent to `EuclideanSpace ℝ (Fin 1)` through `tangentCoord`. -/
instance instFiniteDimensionalTangent (q : ConfigurationSpace) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q)

end

namespace ConfigurationSpace

/-- The position in one-dimensional space associated to the configuration. -/
def toSpace (q : ConfigurationSpace) : Space 1
  := ⟨fun i => q.val i⟩

end ConfigurationSpace

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Geometric/KineticEnergy.lean
```lean
namespace ClassicalMechanics

namespace HarmonicOscillator

open scoped Manifold

open Bundle Bornology

open Manifold ContDiff

open InnerProductSpace

noncomputable section

/-- The value of the oscillator mass metric at `q`. It is the mass-scaled pullback of the Euclidean inner product along `tangentCoord q`, so `massMetricVal S q v w = S.m * ⟪tangentCoord q v, tangentCoord q w⟫_ℝ`. -/
noncomputable def massMetricVal (S : HarmonicOscillator) (q : ConfigurationSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q →L[ℝ] ℝ
  := S.m • (innerSL ℝ :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

/-- The mass-scaled Euclidean inner product as a Riemannian metric on the oscillator configuration space. -/
noncomputable def massRiemannianMetric (S : HarmonicOscillator) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ω
      (EuclideanSpace ℝ (Fin 1))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) : ConfigurationSpace → Type _)

/-- The defining formula for the oscillator geometric kinetic energy. -/
noncomputable def geometricKineticEnergy
    (S : HarmonicOscillator) (q : ConfigurationSpace)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q) : ℝ
  := (1 / 2 : ℝ) * S.massRiemannianMetric.inner q v v

end

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Geometric/Trajectory.lean
```lean
namespace ClassicalMechanics

namespace HarmonicOscillator

open scoped Manifold

open Time

/-- A trajectory of the oscillator: a curve in the configuration manifold `Q`. -/
abbrev Trajectory
  := Time → ConfigurationSpace

namespace Trajectory

/-- The coordinate curve of a trajectory: its reading in the global Euclidean coordinate. -/
def coord (γ : Trajectory) : Time → EuclideanSpace ℝ (Fin 1)
  := fun t => chartAt (EuclideanSpace ℝ (Fin 1)) (γ t) (γ t)

/-- The physical position of the oscillator along a trajectory, over time. -/
def toSpace (γ : Trajectory) : Time → Space 1
  := fun t => (γ t).toSpace

/-- The geometric velocity of a trajectory at time `t`: a tangent vector at `γ t`. -/
noncomputable def velocity (γ : Trajectory) (t : Time) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (γ t)
  := mfderiv 𝓘(ℝ, Time) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) γ t
      ((1 : Time) : TangentSpace 𝓘(ℝ, Time) t)

end Trajectory

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Solution/AmplitudePhase.lean
```lean
namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

/-- Initial conditions for the harmonic oscillator specified by an amplitude `A` and a phase offset `φ`, describing the solution `x(t) = A cos (ω t - φ)`. The conditions can be converted to the standard `InitialConditions` format using the `toInitialConditions` function. -/
@[ext] structure AmplitudePhase
 where
  /-- The amplitude of the oscillation. -/
  A : ℝ
  /-- The phase offset of the oscillation. -/
  φ : ℝ

namespace AmplitudePhase

/-- Convert amplitude–phase initial conditions to standard initial conditions at `t = 0`, via `x₀ = A cos φ` and `v₀ = A ω sin φ`. See `toInitialConditions_trajectory_eq_cos` and `toInitialConditions_velocity_eq_sin` in section E.3 for the correctness proofs. -/
noncomputable def toInitialConditions (S : HarmonicOscillator) (IC : AmplitudePhase) :
    InitialConditions

/-- Recover amplitude–phase data from standard initial conditions, as the polar coordinates of the phase vector `(x₀, v₀ / ω)` embedded as `z = x₀ + (v₀ / ω) i`: the amplitude is `‖z‖` and the phase is `Complex.arg z`. See `toInitialConditions_fromInitialConditions` for the right-inverse identity. -/
noncomputable def fromInitialConditions (S : HarmonicOscillator) (IC : InitialConditions) :
    AmplitudePhase

end AmplitudePhase

end HarmonicOscillator

end ClassicalMechanics
```

## ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean
```lean
noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

namespace InitialConditions

/-- Given initial conditions, the solution to the classical harmonic oscillator. -/
noncomputable def trajectory (IC : InitialConditions) : Time → EuclideanSpace ℝ (Fin 1)
  := fun t =>
    cos (S.ω * t) • IC.x₀ + (sin (S.ω * t)/S.ω) • IC.v₀

end InitialConditions

end ClassicalMechanics.HarmonicOscillator
```

## ClassicalMechanics/HarmonicOscillator/Solution/InitialData.lean
```lean
noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real

/-- The initial conditions for the harmonic oscillator specified by an initial position, and an initial velocity. The `@[ext]` attribute provides an extensionality lemma for `InitialConditions`. That is, a lemma which states that two initial conditions are equal if their initial positions and initial velocities are equal. -/
@[ext] structure InitialConditions
 where
  /-- The initial position of the harmonic oscillator. -/
  x₀ : EuclideanSpace ℝ (Fin 1)
  /-- The initial velocity of the harmonic oscillator. -/
  v₀ : EuclideanSpace ℝ (Fin 1)

/-- Initial conditions for the harmonic oscillator specified at an arbitrary time `t₀`. This structure allows specifying the position and velocity at any time `t₀`, not necessarily at `t=0`. This is useful for problems where the natural reference time is not zero. The conditions can be converted to the standard `InitialConditions` format (at `t=0`) using the `toInitialConditions` function. -/
@[ext] structure InitialConditionsAtTime
 where
  /-- The time at which the initial conditions are specified. -/
  t₀ : Time
  /-- The position at time t₀. -/
  xT₀ : EuclideanSpace ℝ (Fin 1)
  /-- The velocity at time t₀. -/
  vT₀ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsAtTime

/-- Convert initial conditions at time `t₀` to standard initial conditions at `t=0`. This conversion uses the harmonic oscillator solution formula with time-reversal. The resulting `InitialConditions` will produce a trajectory that passes through `xT₀` with velocity `vT₀` at time `t₀`. See `toInitialConditions_trajectory_at_t₀` and `toInitialConditions_velocity_at_t₀` for the correctness proofs. -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsAtTime) : InitialConditions

end InitialConditionsAtTime

/-- Initial conditions for the harmonic oscillator specified by two positions `xT₁` and `xT₂` measured at two times `t₁` and `t₂` respectively. The conditions can be converted to the standard `InitialConditions` format using the `toInitialConditions` function. -/
@[ext] structure InitialConditionsFromTwoPositions
 where
  /-- The first measurement time. -/
  t₁ : Time
  /-- The position at time `t₁`. -/
  xT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The second measurement time. -/
  t₂ : Time
  /-- The position at time `t₂`. -/
  xT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoPositions

/-- Convert two-position initial conditions to standard initial conditions at `t = 0`. Obtained by solving the 2×2 linear system from the trajectory formula at `t₁` and `t₂`. See `toInitialConditions_trajectory_at_t₁` and `toInitialConditions_trajectory_at_t₂` in section D.2 for the correctness proofs (valid under `sin (S.ω * (t₂ - t₁)) ≠ 0`). -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsFromTwoPositions) : InitialConditions

end InitialConditionsFromTwoPositions

/-- Initial conditions for the harmonic oscillator specified by two velocities `vT₁` and `vT₂` measured at two times `t₁` and `t₂` respectively. The conditions can be converted to the standard `InitialConditions` format using the `toInitialConditions` function. -/
@[ext] structure InitialConditionsFromTwoVelocities
 where
  /-- The first measurement time. -/
  t₁ : Time
  /-- The velocity at time `t₁`. -/
  vT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The second measurement time. -/
  t₂ : Time
  /-- The velocity at time `t₂`. -/
  vT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoVelocities

/-- Convert two-velocity initial conditions to standard initial conditions at `t = 0`. Obtained by solving the 2×2 linear system from the velocity formula at `t₁` and `t₂`. See `toInitialConditions_velocity_at_t₁` and `toInitialConditions_velocity_at_t₂` in section D.3 for the correctness proofs (valid under `sin (S.ω * (t₂ - t₁)) ≠ 0`). -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsFromTwoVelocities) : InitialConditions

end InitialConditionsFromTwoVelocities

namespace InitialConditions

/-- The zero initial condition. -/
instance : Zero InitialConditions

end InitialConditions

end ClassicalMechanics.HarmonicOscillator
```

## ClassicalMechanics/HarmonicOscillator/Solution/Periodicity.lean
```lean
noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

/-- The period of a harmonic oscillator is `2 * π / ω`. -/
noncomputable def period (S : HarmonicOscillator) : ℝ
  := 2 * π / S.ω

scoped notation "T" => HarmonicOscillator.period

end ClassicalMechanics.HarmonicOscillator
```

## ClassicalMechanics/HarmonicOscillator/WithDim.lean
```lean
namespace ClassicalMechanics

open Dimension InnerProductSpace

/-- A harmonic oscillator whose physical parameters carry their dimensions. The spring constant has dimension `M T⁻²`, so multiplying it by a squared length produces the energy dimension `M L² T⁻²`. -/
structure HarmonicOscillatorWithDim
 where
  /-- The oscillator mass. -/
  m : WithDim M𝓭 ℝ
  /-- The spring constant, with dimension `M T⁻²`. -/
  k : WithDim (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ
  /-- The mass is positive. -/
  m_pos : 0 < m
  /-- The spring constant is positive. -/
  k_pos : 0 < k

namespace HarmonicOscillatorWithDim

/-- Forget the dimension tags on the parameters to recover the existing numerical model. -/
def toHarmonicOscillator (S : HarmonicOscillatorWithDim) : HarmonicOscillator

/-- The squared norm of a length-tagged position, carrying dimension `L²`. -/
noncomputable def positionNormSq
    (x : WithDim L𝓭 (EuclideanSpace ℝ (Fin 1))) : WithDim (L𝓭 * L𝓭) ℝ
  := ⟨⟪x.val, x.val⟫_ℝ⟩

/-- The potential energy `1/2 k x²`, with its energy dimension checked by the tagged expression. -/
noncomputable def potentialEnergy (S : HarmonicOscillatorWithDim) :
    WithDim L𝓭 (EuclideanSpace ℝ (Fin 1)) →
      WithDim (M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ℝ
  := fun x =>
    (1 / (2 : ℝ)) • WithDim.cast (S.k * positionNormSq x)

end HarmonicOscillatorWithDim

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/Basic.lean
```lean
namespace ClassicalMechanics

open MeasureTheory

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth time-dependent Lagrangian on `TM`, depending on first-order derivatives only. -/
@[ext] structure LagrangianSystem
 where
  /-- `L(t, q, q̇)`. -/
  toFun : Time × TangentBundle I M → ℝ
  /-- `L` is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞ toFun

namespace LagrangianSystem

instance : FunLike (LagrangianSystem I M) (Time × TangentBundle I M) ℝ

/-- The Lagrangian system on a normed space `E` given by a smooth `L(t, q, q̇)`. -/
def ofNormedSpace (L : Time × E × E → ℝ)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, ℝ) ∞ L) :
    LagrangianSystem 𝓘(ℝ, E) ⟨E⟩
  := ⟨fun p ↦ L (p.1, p.2.1, p.2.2), hL.comp (contMDiff_fst.prodMk
      (contMDiff_tangentBundleModelSpaceHomeomorph.comp contMDiff_snd))⟩

/-- `L` in the time coordinate `τ ↦ τ +ᵥ t₀`. -/
noncomputable def coord (S : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩) (t₀ : Time) (p : ℝ × E × E) : ℝ
  := S (p.1 +ᵥ t₀, (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm p.2)

variable {I M} (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}

/-- The action `∫ L(t, γ, γ̇) dt` over `[t₀, t₁]`. -/
noncomputable def action (γ : Time → M) (t₀ t₁ : Time) : ℝ
  := ∫ s in Set.Icc 0 (t₁ -ᵥ t₀), S (s +ᵥ t₀, tangentMap 𝓘(ℝ, ℝ) I γ ⟨s +ᵥ t₀, (1 : ℝ)⟩)

end LagrangianSystem

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/Chart.lean
```lean
open Topology

open scoped Manifold ContDiff

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

namespace LagrangianSystem

/-- The Lagrangian in the chart `φ = extChartAt I x`, with time coordinate based at `t₀`: `L (t, q, q̇) = S (t +ᵥ t₀, d(φ.symm) (q, q̇))`, with generalised coordinates `q` and velocities `q̇`. It is meaningful only for `q` in the target of `φ`. -/
noncomputable def chartLagrangian (S : LagrangianSystem I M) (x : M) (t₀ : Time) :
    ℝ × E × E → ℝ
  := fun p ↦ S (p.1 +ᵥ t₀, tangentMap 𝓘(ℝ, E) I (extChartAt I x).symm
      (⟨p.2.1, p.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))

end LagrangianSystem

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/CriticalPoint.lean
```lean
namespace ClassicalMechanics

open Set intervalIntegral

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

namespace LagrangianSystem

section Definition

variable (S : LagrangianSystem I M) {γ : Time → M} {t₀ t₁ : Time}

/-- `γ` is smooth and every variation of `γ` fixing the endpoints has zero first variation of the action, i.e. `d/ds S[γ_s]` vanishes at `s = 0` (Hamilton's principle). -/
def IsCriticalPoint (γ : Time → M) (t₀ t₁ : Time) : Prop
  := ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ h : Variation I γ t₀ t₁,
      HasDerivAt (fun s ↦ S.action (fun t ↦ h.toFun (s, t)) t₀ t₁) 0 0

end Definition

variable (S : LagrangianSystem 𝓘(ℝ, E) ⟨E⟩) {γ : Time → E} {t₀ t₁ : Time}

end LagrangianSystem

end ClassicalMechanics
```

## ClassicalMechanics/Lagrangian/TotalDerivativeEquivalence.lean
```lean
variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

namespace ClassicalMechanics

open InnerProductSpace ContDiff Time ContinuousMultilinearMap

namespace Lagrangian

/-- A function δL(t, q, dₜ q) is a total time derivative if it can be written as d/dt F(r, t) for some function F that depends on position and time but not velocity, δL(t, q, dₜ q) = (d/dt) F(t, q) This is the most general form of Lagrangian equivalence under total derivatives. The key point is that F must be independent of velocity. -/
def IsTotalTimeDerivative
    (δL : Time → X → X → ℝ) : Prop
  := ∃ (F : Time → X → ℝ) (_ : ContDiff ℝ ∞ ↿F),
      ∀ t (q : Time → X), (ContDiff ℝ ∞ q) → δL t (q t) (∂ₜ q t) = ∂ₜ (fun t' => F t' (q t')) t

end Lagrangian

end ClassicalMechanics
```

## ClassicalMechanics/PhaseSpace/Basic.lean
```lean
namespace ClassicalMechanics

noncomputable section

open Bundle

open scoped Manifold ContDiff Bundle

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The canonical phase space `T*Q`, whose states pair a configuration with a momentum covector. -/
abbrev PhaseSpace
  := Bundle.TotalSpace (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] Bundle.Trivial Q ℝ q)

end NormedSpace

namespace PhaseSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The configuration of a phase-space state. -/
abbrev position (s : PhaseSpace I Q) : Q
  := s.proj

/-- The momentum covector of a state, acting on tangent vectors at its configuration. -/
abbrev momentum (s : PhaseSpace I Q) : TangentSpace I s.position →L[ℝ] ℝ
  := s.2

/-- Construct a state from a configuration and its momentum covector. -/
def mk (q : Q) (p : TangentSpace I q →L[ℝ] ℝ) : PhaseSpace I Q
  := ⟨q, p⟩

/-- The state with zero momentum at a given configuration. -/
def zeroMomentum (q : Q) : PhaseSpace I Q
  := mk q 0

variable (E)

/-- Global covector-position coordinates on the phase space of a real normed space. -/
noncomputable def normedSpaceDiffeomorph :
    PhaseSpace 𝓘(ℝ, E) ⟨E⟩ ≃ₘ^∞ ⟮(𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ),
      𝓘(ℝ, (E →L[ℝ] ℝ) × E)⟯ (E →L[ℝ] ℝ) × E

variable {E}

/-- The phase-space state on a normed space with momentum covector `p` and position `q`. The argument order agrees with the momentum-position coordinates of Hamilton's equations. -/
def ofNormedSpace (p : E →L[ℝ] ℝ) (q : E) : PhaseSpace 𝓘(ℝ, E) ⟨E⟩
  := (normedSpaceDiffeomorph E).symm (p, q)

end NormedSpace

section InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global momentum-vector-position coordinates, using the real Hilbert-space Riesz map. -/
noncomputable def innerProductSpaceDiffeomorph :
    PhaseSpace 𝓘(ℝ, E) ⟨E⟩ ≃ₘ^∞ ⟮(𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ),
      𝓘(ℝ, E × E)⟯ E × E
  := (normedSpaceDiffeomorph E).trans
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.refl ℝ E)).toDiffeomorph)

variable {E}

/-- The phase-space state on a real Hilbert space with momentum vector `p` and position `q`. The Riesz map turns `p` into a momentum covector, with the same argument order as Hamilton's equations. -/
def ofInnerProductSpace (p q : E) : PhaseSpace 𝓘(ℝ, E) ⟨E⟩
  := (innerProductSpaceDiffeomorph E).symm (p, q)

end InnerProductSpace

end PhaseSpace

end

end ClassicalMechanics
```

## Mathematics/VariationalCalculus/HasVarAdjDeriv.lean
```lean
open MeasureTheory ContDiff InnerProductSpace

variable

/-- This is analogue of saying `F' = (fderiv ℝ F u).adjoint`. This definition is useful as we can prove composition theorem for it and `HasVarGradient F grad u` can be computed by `grad := F' (fun _ => 1)`. -/
structure HasVarAdjDerivAt (F : (X → U) → (Y → V)) (F' : (Y → V) → (X → U)) (u : X → U) : Prop
 where
  smooth_at : ContDiff ℝ ∞ u
  diff : ∀ (φ : ℝ → X → U), ContDiff ℝ ∞ ↿φ →
    ContDiff ℝ ∞ (fun sx : ℝ×Y => F (φ sx.1) sx.2)
  linearize :
    ∀ (φ : ℝ → X → U), ContDiff ℝ ∞ ↿φ →
      ∀ x,
        deriv (fun s' : ℝ => F (φ s') x) 0
        =
        deriv (fun s' : ℝ => F (fun x => φ 0 x + s' • deriv (φ · x) 0) x) 0
  adjoint : HasVarAdjoint (fun δu x => deriv (fun s : ℝ => F (fun x' => u x' + s • δu x') x) 0) F'

namespace HasVarAdjDerivAt

variable {μ : Measure X}

section OnFiniteMeasures

variable [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (@volume X _)]
```

## Mathematics/VariationalCalculus/HasVarAdjoint.lean
```lean
open Module InnerProductSpace MeasureTheory ContDiff

variable

/-- Map `F` from `(X → U)` to `(X → V)` has a variational adjoint `F'` if it preserves test functions and satisfies the adjoint relation `⟪F φ, ψ⟫ = ⟪φ, F' ψ⟫`for all test functions `φ` and `ψ` for `⟪φ, ψ⟫ = ∫ x, ⟪φ x, ψ x⟫_ℝ ∂μ`. The canonical example is the function `F = deriv` that has adjoint `F' = - deriv`. This notion of adjoint allows us to do formally variational calculus as often encountered in physics textbooks. In mathematical literature, the adjoint is often defined for unbounded operators, but such formal treatment is unnecessarily complicated for physics applications. -/
structure HasVarAdjoint
    (F : (X → U) → (Y → V)) (F' : (Y → V) → (X → U))
 where
  test_fun_preserving : ∀ φ, IsTestFunction φ → IsTestFunction (F φ)
  test_fun_preserving' : ∀ φ, IsTestFunction φ → IsTestFunction (F' φ)
  adjoint : ∀ φ ψ, IsTestFunction φ → IsTestFunction ψ →
    ∫ y, ⟪F φ y, ψ y⟫_ℝ = ∫ x, ⟪φ x, F' ψ x⟫_ℝ
  ext' : IsLocalizedFunctionTransform F'

namespace HasVarAdjoint

section OnFiniteMeasures

variable

end OnFiniteMeasures

open InnerProductSpace' in
```

## Mathematics/VariationalCalculus/HasVarGradient.lean
```lean
open MeasureTheory ContDiff InnerProductSpace

variable

open Classical in

/-- The variational gradient of a function `F : (X → U) → (X → ℝ)` evaluated at a function `u : X → U`. This not defined defined for a functional `S : (X → U) → ℝ` but rather for the function `F : (X → U) → (X → ℝ)` which is the integrand of the functional `S u = ∫ x, F (u x) x ∂μ`. For example for action integral, `S u = ∫ t, L (u t) (deriv u t)` we have `S' u t = L (u t) (deriv u t)`. On functions `F : (X → U) → (X → ℝ)` which do not have a variational gradient, this function is defined to give `0`. -/
noncomputable def varGradient (F : (X → U) → (X → ℝ)) (u : X → U) : X → U
  := if h : ∃ grad, HasVarGradientAt F grad u then
      choose h
    else
      0

namespace HasVarGradientAt

variable

open Classical in
```

## Mathematics/VariationalCalculus/IsLocalizedfunctionTransform.lean
```lean
open InnerProductSpace MeasureTheory ContDiff

section

variable

/-- Function transformation `F` is localizable if the values of the transformed function `F φ` on some compact set `K` can depend only on the values of `φ` on some another compact set `L`. -/
def IsLocalizedFunctionTransform (F : (X → U) → (Y → V)) : Prop
  := ∀ (K : Set Y) (_ : IsCompact K), ∃ L : Set X,
      IsCompact L ∧ ∀ (φ φ' : X → U), (∀ x ∈ L, φ x = φ' x) → ∀ x ∈ K, F φ x = F φ' x

end

namespace IsLocalizedFunctionTransform

section

variable

end

section

variable

end

end IsLocalizedFunctionTransform
```

## Mathematics/VariationalCalculus/IsTestFunction.lean
```lean
open Module

section IsTestFunction

variable

open ContDiff InnerProductSpace MeasureTheory

/-- A test function is a smooth function with compact support. -/
@[fun_prop] structure IsTestFunction (f : X → U)
 where
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

/-- A compactly supported continuous map from a test function. -/
def IsTestFunction.toCompactlySupportedContinuousMap {f : X → U}
    (hf : IsTestFunction f) : CompactlySupportedContinuousMap X U

open InnerProductSpace' in

end IsTestFunction
```

<!--LASPACK-NAMES-->
N	ClassicalMechanics.ConfigurationSpace	ConfigurationSpace	structure
N	ClassicalMechanics.Variation	Variation	structure
N	ClassicalMechanics.eulerLagrangeOp	eulerLagrangeOp	def
N	ClassicalMechanics.canonicalMomentum	canonicalMomentum	def
N	ClassicalMechanics.eulerLagrange	eulerLagrange	def
N	ClassicalMechanics.ReferenceFrame.Force	Force	structure
N	ClassicalMechanics.ReferenceFrame.InternalForce	InternalForce	structure
N	ClassicalMechanics.ReferenceFrame.InternalForce.reverse	InternalForce.reverse	def
N	ClassicalMechanics.ReferenceFrame.netForce	netForce	def
N	ClassicalMechanics.FreeParticle	FreeParticle	structure
N	ClassicalMechanics.FreeParticle.Trajectory	Trajectory	abbrev
N	ClassicalMechanics.FreeParticle.velocity	velocity	def
N	ClassicalMechanics.FreeParticle.linearMomentum	linearMomentum	def
N	ClassicalMechanics.FreeParticle.kineticEnergy	kineticEnergy	def
N	ClassicalMechanics.FreeParticle.NewtonsSecondLaw	NewtonsSecondLaw	def
N	ClassicalMechanics.HamiltonianSystem	HamiltonianSystem	structure
N	HamiltonianSystem.ofCoordinates	ofCoordinates	def
N	HamiltonianSystem.ofNormedSpace	ofNormedSpace	def
N	HamiltonianSystem.ofInnerProductSpace	ofInnerProductSpace	def
N	ClassicalMechanics.hamiltonEqOp	hamiltonEqOp	def
N	ClassicalMechanics.poissonBracket	poissonBracket	def
N	ClassicalMechanics.HarmonicOscillator	HarmonicOscillator	structure
N	ClassicalMechanics.HarmonicOscillator.ω	ω	def
N	ClassicalMechanics.HarmonicOscillator.kineticEnergy	kineticEnergy	def
N	ClassicalMechanics.HarmonicOscillator.potentialEnergy	potentialEnergy	def
N	ClassicalMechanics.HarmonicOscillator.energy	energy	def
N	ClassicalMechanics.HarmonicOscillator.lagrangian	lagrangian	def
N	ClassicalMechanics.HarmonicOscillator.gradLagrangian	gradLagrangian	def
N	ClassicalMechanics.HarmonicOscillator.EquationOfMotion	EquationOfMotion	def
N	ClassicalMechanics.HarmonicOscillator.force	force	def
N	ClassicalMechanics.HarmonicOscillator.toCanonicalMomentum	toCanonicalMomentum	def
N	ClassicalMechanics.HarmonicOscillator.hamiltonian	hamiltonian	def
N	ClassicalMechanics.HarmonicOscillator.hamiltonEqOp	hamiltonEqOp	def
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace	ConfigurationSpace	structure
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace.valEquiv	valEquiv	def
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace.valHomeomorphism	valHomeomorphism	def
N	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace.valDiffeomorph	valDiffeomorph	def
N	ClassicalMechanics.HarmonicOscillator.tangentCoord	tangentCoord	def
N	ClassicalMechanics.ConfigurationSpace.toSpace	toSpace	def
N	ClassicalMechanics.HarmonicOscillator.massMetricVal	massMetricVal	def
N	ClassicalMechanics.HarmonicOscillator.massRiemannianMetric	massRiemannianMetric	def
N	ClassicalMechanics.HarmonicOscillator.geometricKineticEnergy	geometricKineticEnergy	def
N	ClassicalMechanics.HarmonicOscillator.Trajectory	Trajectory	abbrev
N	ClassicalMechanics.HarmonicOscillator.Trajectory.coord	coord	def
N	ClassicalMechanics.HarmonicOscillator.Trajectory.toSpace	toSpace	def
N	ClassicalMechanics.HarmonicOscillator.Trajectory.velocity	velocity	def
N	ClassicalMechanics.HarmonicOscillator.AmplitudePhase	AmplitudePhase	structure
N	ClassicalMechanics.HarmonicOscillator.AmplitudePhase.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.AmplitudePhase.fromInitialConditions	fromInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory	trajectory	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditions	InitialConditions	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	InitialConditionsAtTime	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	InitialConditionsFromTwoPositions	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	InitialConditionsFromTwoVelocities	structure
N	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities.toInitialConditions	toInitialConditions	def
N	ClassicalMechanics.HarmonicOscillator.period	period	def
N	ClassicalMechanics.HarmonicOscillator.T	T	notation
N	ClassicalMechanics.HarmonicOscillatorWithDim	HarmonicOscillatorWithDim	structure
N	ClassicalMechanics.HarmonicOscillatorWithDim.toHarmonicOscillator	toHarmonicOscillator	def
N	ClassicalMechanics.HarmonicOscillatorWithDim.positionNormSq	positionNormSq	def
N	ClassicalMechanics.HarmonicOscillatorWithDim.potentialEnergy	potentialEnergy	def
N	ClassicalMechanics.LagrangianSystem	LagrangianSystem	structure
N	ClassicalMechanics.LagrangianSystem.ofNormedSpace	ofNormedSpace	def
N	ClassicalMechanics.LagrangianSystem.coord	coord	def
N	ClassicalMechanics.LagrangianSystem.action	action	def
N	ClassicalMechanics.LagrangianSystem.chartLagrangian	chartLagrangian	def
N	ClassicalMechanics.LagrangianSystem.IsCriticalPoint	IsCriticalPoint	def
N	ClassicalMechanics.Lagrangian.IsTotalTimeDerivative	IsTotalTimeDerivative	def
N	ClassicalMechanics.PhaseSpace	PhaseSpace	abbrev
N	ClassicalMechanics.PhaseSpace.position	position	abbrev
N	ClassicalMechanics.PhaseSpace.momentum	momentum	abbrev
N	ClassicalMechanics.PhaseSpace.mk	mk	def
N	ClassicalMechanics.PhaseSpace.zeroMomentum	zeroMomentum	def
N	ClassicalMechanics.PhaseSpace.normedSpaceDiffeomorph	normedSpaceDiffeomorph	def
N	ClassicalMechanics.PhaseSpace.ofNormedSpace	ofNormedSpace	def
N	ClassicalMechanics.PhaseSpace.innerProductSpaceDiffeomorph	innerProductSpaceDiffeomorph	def
N	ClassicalMechanics.PhaseSpace.ofInnerProductSpace	ofInnerProductSpace	def
N	HasVarAdjDerivAt	HasVarAdjDerivAt	structure
N	HasVarAdjoint	HasVarAdjoint	structure
N	varGradient	varGradient	def
N	IsLocalizedFunctionTransform	IsLocalizedFunctionTransform	def
N	IsTestFunction	IsTestFunction	structure
N	IsTestFunction.toCompactlySupportedContinuousMap	IsTestFunction.toCompactlySupportedContinuousMap	def
F	ClassicalMechanics.ConfigurationSpace	carrier
F	ClassicalMechanics.Variation	toFun
F	ClassicalMechanics.Variation	apply_zero
F	ClassicalMechanics.Variation	apply_left
F	ClassicalMechanics.Variation	apply_right
F	ClassicalMechanics.ReferenceFrame.Force	value
F	ClassicalMechanics.ReferenceFrame.Force	target
F	ClassicalMechanics.ReferenceFrame.InternalForce	source
F	ClassicalMechanics.ReferenceFrame.InternalForce	source_ne_target
F	ClassicalMechanics.FreeParticle	mass
F	ClassicalMechanics.FreeParticle	mass_pos
F	ClassicalMechanics.HamiltonianSystem	domain
F	ClassicalMechanics.HamiltonianSystem	isOpen_domain
F	ClassicalMechanics.HamiltonianSystem	hamiltonian
F	ClassicalMechanics.HamiltonianSystem	contMDiffOn_hamiltonian
F	ClassicalMechanics.HarmonicOscillator	m
F	ClassicalMechanics.HarmonicOscillator	k
F	ClassicalMechanics.HarmonicOscillator	m_pos
F	ClassicalMechanics.HarmonicOscillator	k_pos
F	ClassicalMechanics.HarmonicOscillator.ConfigurationSpace	val
F	ClassicalMechanics.HarmonicOscillator.AmplitudePhase	A
F	ClassicalMechanics.HarmonicOscillator.AmplitudePhase	φ
F	ClassicalMechanics.HarmonicOscillator.InitialConditions	x₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditions	v₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	t₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	xT₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsAtTime	vT₀
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	t₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	xT₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	t₂
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoPositions	xT₂
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	t₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	vT₁
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	t₂
F	ClassicalMechanics.HarmonicOscillator.InitialConditionsFromTwoVelocities	vT₂
F	ClassicalMechanics.HarmonicOscillatorWithDim	m
F	ClassicalMechanics.HarmonicOscillatorWithDim	k
F	ClassicalMechanics.HarmonicOscillatorWithDim	m_pos
F	ClassicalMechanics.HarmonicOscillatorWithDim	k_pos
F	ClassicalMechanics.LagrangianSystem	toFun
F	ClassicalMechanics.LagrangianSystem	contMDiff
F	HasVarAdjDerivAt	smooth_at
F	HasVarAdjDerivAt	diff
F	HasVarAdjDerivAt	adjoint
F	HasVarAdjoint	test_fun_preserving
F	HasVarAdjoint	test_fun_preserving'
F	HasVarAdjoint	adjoint
F	HasVarAdjoint	ext'
F	IsTestFunction	smooth
F	IsTestFunction	supp
<!--/LASPACK-NAMES-->
