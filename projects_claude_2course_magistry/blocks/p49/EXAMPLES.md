# P49 — примеры отбора

## Приняты правилами

### ClassicalMechanics.LagrangianSystem.isCriticalPoint_of_vsub_nonpos

Every smooth curve is critical over an empty or one-point interval.

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {H : Type u_2} [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : ClassicalMechanics.ConfigurationSpace I}
  (S : ClassicalMechanics.LagrangianSystem I M) {γ : Time → M.carrier} {t₀ t₁ : Time}, ContMDiff (modelWithCornersSelf ℝ ℝ) I (↑⊤) γ → t₁ -ᵥ t₀ ≤ 0 → S.IsCriticalPoint γ t₀ t₁
```

### ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate

The circular speed equals the orbital radius times the positive circular angular rate.

```lean
∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg = cfg.r * √(sys.G * sys.M / cfg.r ^ 3)
```

### ClassicalMechanics.VisViva.speedCircular_sq

Lemma: the square of the circular orbit speed equals G M / r.

```lean
∀ (sys : ClassicalMechanics.VisViva) (cfg : ClassicalMechanics.VisViva.ConfigurationSpace), 0 < cfg.r → 0 < sys.G → 0 < sys.M → sys.speedCircular cfg ^ 2 = sys.G * sys.M / cfg.r
```

### RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const

A rigid body whose centre of mass is stationary has zero centre-of-mass velocity.

```lean
∀ {d : ℕ} (M : RigidBodyMotion d) (c : Space d), (M.comTrajectory = fun x => c) → M.centerOfMassVelocity = 0
```

### RigidBodyMotion.contDiff_velocityClosedForm_inner

The squared speed of a body point, in closed form, is a smooth function of the point.

```lean
∀ {d : ℕ} (M : RigidBodyMotion d) (t : Time), ContDiff ℝ ⊤ fun y => inner ℝ (M.velocityClosedForm t y) (M.velocityClosedForm t y)
```

## Отброшены

### FluidDynamics.navier_stokes_iff_convective_navier_stokes

The conservative and convective Navier-Stokes forms are equivalent when the fields are differentiable enough for the product rules.

Причина — Тип длиннее 600 символов.

### Cosmology.FLRW.not_bddBelow_deSitter_I

The de Sitter model, which solves the Friedmann equations with `0 < Λ` (`FLRW.friedmannSolution_deSitter`), is defined at all times: its interval is not bounded below.

Причина — Составное Lean-имя в обратных кавычках.

### RigidBodyMotion.displacement_apply

The `k`-th coordinate of the rigid displacement applied to `y`.

Причина — Отсутствует распознаваемый глагол-утверждение или отношение.

### RigidBodyMotion.orientation_mul_transpose

The orientation matrix is special orthogonal, so `R Rᵀ = 1`.

Причина — Меньше восьми слов прозы.

### ClassicalMechanics.hamiltons_equations_varGradient

The variational derivative of `⟪(pq' t).1, ∂ₜ (Prod.snd ∘ pq') t⟫_ℝ - H t (pq' t).1 (pq' t).2` for a hamiltonian `H` is equal to the Hamilton equations operator.

Причина — Упоминание другого объявления по имени.
