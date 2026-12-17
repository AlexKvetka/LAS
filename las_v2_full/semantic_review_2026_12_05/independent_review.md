# Independent semantic review: Euler/vorticity bridge

Date: 2026-12-05. Scope: `VorticityBridge.lean` against de Valeriola and Van Schaftingen, [arXiv:1209.3988v1](https://arxiv.org/pdf/1209.3988v1), especially printed pp. 2–3 (PDF pp. 2–3). This review was made from the article and Lean/PhysLib definitions without reading the earlier `source_alignment.md`.

## Source target

On printed p. 2, §1.1, the article displays the incompressible Euler system
\(\operatorname{div}v=0\), \(\partial_t v+(v\cdot\nabla)v=-\nabla p\), defines \(\omega=\operatorname{curl}v\), and rewrites momentum as \(\partial_t v+\omega\times v=-\nabla(p+|v|^2/2)\). These introductory equations are **unnumbered**; the paper's numbered equation (1) is a vortex-ring speed formula, not the Euler equation. Printed pp. 2–3 subsequently introduce cylindrical stream-function formulas and the numbered elliptic equation (2), which are separate claims.

## Mapping and verdict

| Source claim | Lean statement / mechanism | Assessment |
|---|---|---|
| \(\omega=\operatorname{curl}v\), p. 2 | `vorticity` is exactly `Space.curl (flow.velocity t)`; `vorticity_component` expands it via Levi-Civita. | **Faithful** in Cartesian \(\mathbb R^3\), subject to PhysLib's coordinate and curl convention. The component theorem is an expansion, not an additional article theorem. |
| \((v\cdot\nabla)v=\omega\times v+\nabla(|v|^2/2)\), implicit in the p. 2 rewrite | `convective_vorticity_identity` proves the identity with `euclideanCross (vorticity ...) (velocity ...)` under spatial `ContDiff ℝ 1`. | **Faithful.** The explicit cross-product coordinates have the standard right-handed sign and the same operand order as the paper. `kinetic_gradient_component` supplies the kinetic-energy derivative. |
| \(\partial_t v+(v\cdot\nabla)v=-\nabla p\), p. 2 | `ArticleEulerMomentum` states the same pointwise equation. `article_momentum_of_convectiveEuler` derives it from PhysLib's `ConvectiveEuler` assuming \(\rho\equiv1\) and zero specific body force. | **Faithful conditional specialization.** PhysLib's generic inviscid Cauchy model permits nonunit density and body force, so these assumptions are essential, not paper conclusions. |
| \(\partial_t v+\omega\times v=-\nabla(p+|v|^2/2)\), p. 2 | `article_euler_momentum_rewrite` derives this from `ArticleEulerMomentum` with spatial `C¹` velocity and differentiable pressure; `article_rewrite_of_convectiveEuler` composes the specialization. | **Faithful as a one-way, pointwise rewrite.** It does not independently establish a flow satisfying Euler. |
| \(\operatorname{div}v=0\), p. 2 | `incompressible_of_unit_density_convectiveEuler` reduces PhysLib's mass continuity equation using \(\rho\equiv1\) and spatial differentiability of velocity; `article_euler_system_of_convectiveEuler` combines both displayed equations. | **Faithful conditional derivation.** PhysLib continuity is implication guarded by differentiability; the bridge supplies the needed guards. |
| Solenoidal vorticity \(\operatorname{div}\omega=0\) | `div_vorticity_eq_zero` invokes PhysLib's divergence-of-curl theorem under spatial `C²` velocity. | **Mathematically sound auxiliary fact**, but this equation is not among the article's displayed introductory Euler/vorticity equations on p. 2. Do not describe it as a quoted article result. |

## Assumptions and limits

- `ConvectiveEuler` in PhysLib means mass continuity, convective Cauchy momentum, and stress \(\sigma=-pI\). Its `IsInviscid` predicate does **not** itself remove body forces. The bridge correctly assumes zero force and unit density before obtaining the article's momentum equation. The article simply starts with an inviscid incompressible, unforced velocity/pressure system on p. 2; it does not derive it from a Cauchy-flow model.
- The bridge assumes spatial `C¹` velocity and differentiable pressure for the rewrite, spatial differentiability for continuity, and spatial `C²` velocity for `div_vorticity_eq_zero`. These are sufficient mathematical hypotheses, although they are not stated alongside the article's introductory display. PhysLib's `ClassicalContinuityEquation` is conditional at differentiability points; the bridge discharges that condition.
- The Lean statements use `∂ₜ` but do not separately require time differentiability of velocity. Hence they assert equalities involving PhysLib's derivative expression even for a flow where a classical time derivative may fail to exist. To claim equivalence with the **classical** Euler PDE for arbitrary flows, add a time differentiability assumption or state the restriction in prose. This does not invalidate the proved algebraic implication.
- The bridge works on PhysLib's full Cartesian three-dimensional `Space` and all times. It does not formalize stationary or axisymmetric flows, cylindrical coordinates, a Stokes stream function, the vorticity ansatz \(\omega=rf(\psi)e_\theta\), Bernoulli/irrotational consequences, the numbered elliptic equations (2)–(3), vortex-core geometry, circulation, existence, or asymptotics from printed pp. 2–4 onward. In particular it is **not** a formalization of Theorem 1 or the full article.

## Evidence and uncertainty

Inspected `VorticityBridge.lean`, PhysLib `Euler/Basic.lean`, `FluidFlow/{Continuity,Momentum}.lean`, `CauchyFlow/{Momentum,Inviscid}.lean`, and `Space/Derivatives/Curl.lean`. The existing `compile_report.json` reports exit code 0 for `VorticityBridge`; existing `bridge.stdout` lists only `propext`, `Classical.choice`, and `Quot.sound` in `#print axioms` output. I did not rerun Lean or audit every transitive Mathlib/PhysLib proof. The semantic conclusion rests on the inspected theorem statements and definitions; the build report supports compilation but is not an independent rebuild.

**Overall:** The bridge soundly captures the article's first displayed incompressible Euler system and its vorticity/total-pressure rewrite, **provided its explicit specialization and regularity hypotheses are carried with the claim**. Its extra divergence-of-vorticity lemma is valid context rather than a direct transcription, and the construction results remain outside scope.
