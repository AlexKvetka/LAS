---
tags: [thesis, las, article-holdout, independent-source-audit]
date: 2026-12-06
status: source-only independent audit
---

# Independent source audit: six frozen cards, 19 roles

## Provenance and limits

I read only the frozen `source_cards.json` and `articles.json`, the three pinned paper PDFs, and static Lean source. I did not inspect relevance judgments, retrieval ranks, or model output. This is an independent source inspection, not human expert review or a Lean proof check.

| Paper PDF | Verified SHA-256 | Cited PDF pages |
|---|---|---|
| [1209.3988v1](https://arxiv.org/pdf/1209.3988v1) | `edac157f3553ed7a32eb30c2951c5385f1f82528209c48c642a2a794b4c084eb` | 2–3 |
| [1710.05145v2](https://arxiv.org/pdf/1710.05145v2) | `88c1e2639173ff2d7dac2cbfa910ed4f7001337d3149ceedf802541f0c8cc03f` | 2–3 |
| [1512.08033v1](https://arxiv.org/pdf/1512.08033v1) | `dfe883e27404c69fcd797b818bfc1fd1ac2dbc1a9f352dcb5906a24c4070a995` | 2–3 |

`articles.json` names corpus commit `89365c8`, now resolved to `89365c87643c000fa95262a07a9cf8498afef719`. The checked PhysLib files are in `external/physkg_v3/physlib` at local HEAD `b1102f22ba9a5111dac8aedd055334b6533b6b68`. A subsequent `git ls-tree` comparison established that all 14 source files cited below have **identical Git blob IDs** at the pinned commit and in that local checkout; key definitions were also read directly with `git show` at the pinned commit. Paths below are relative to its `Physlib/` root. For negative findings I searched all pinned `Physlib/**/*.lean` for `vorticity`, `streamFunction`, `evanescent`, and `lorenz` (case-insensitive), then inspected the indicated fluid and electromagnetic modules. “Absent” means no role-specific declaration found in that scope; differently named equivalents remain possible. “Unknown” means a necessary equivalence or assumption was not established. “Partial” includes genuine nearby formal structure that needs specialization or bridging. “Exact” means the stated role has a directly matching typed definition in the inspected source, subject to the stated assumptions.

## `vortex_euler` — paper PDF p. 2, Introduction §1.1

The paper writes `div v = 0`, `∂ₜv + (v·∇)v = −∇p`, defines `ω = curl v`, then writes `∂ₜv + ω×v = −∇(p + |v|²/2)`.

| Required role | Candidate and checked type/source | Finding and assumption gap |
|---|---|---|
| `incompressibility_condition` | `FluidDynamics.FluidFlow.ClassicalIncompressible` and `SmoothIncompressible`, **Prop**, `FluidDynamics/FluidFlow/Incompressible.lean:52–65`; `incompressibilityResidual` is `(∇ ⬝ velocity)` | **Exact semantic condition**, after choosing `d=3` and a differentiable/smooth velocity. The paper states divergence zero without a separate smoothness premise. |
| `euler_momentum_equation` | `FluidDynamics.ConvectiveEuler`, **Prop**, `FluidDynamics/Euler/Basic.lean:48–57`; `CauchyFlow.ConvectiveCauchyMomentumEquation`, **Prop**, `FluidDynamics/CauchyFlow/Momentum.lean:76–82`; `FluidFlow.convectiveTerm`, **VectorField**, `FluidDynamics/FluidFlow/Momentum.lean:65–70` | **Partial.** These express `ρ(∂ₜu+(u·∇)u)=div σ+ρf` with inviscid stress `−pI` (`CauchyFlow/Inviscid.lean:54–55`). The paper's unit-density, zero-body-force equation requires `ρ=1`, `f=0`, compatible pressure, and continuity/smoothness; no role-specific specialization was found. |
| `vorticity_definition` | No `vorticity` declaration found by static search; `curl` exists as an operator, e.g. `Electromagnetism/ThreeDimension/MaxwellEquations.lean:77–88` | **Absent role-specific declaration** in checked PhysLib. A new `ω := curl v` definition would be needed; existence of a generic curl operator is only a building block. |
| `convective_vorticity_identity` | `FluidFlow.convectiveTerm`, **VectorField**, `FluidDynamics/FluidFlow/Momentum.lean:65–70`; `FluidFlow.specificKineticEnergy`, **ScalarField**, `FluidDynamics/FluidFlow/Kinematics.lean:55` | **Absent identity.** No checked theorem connects `(v·∇)v` to `(curl v)×v + ∇(|v|²/2)`; a 3D vector-calculus identity, smoothness, sign convention, and pressure normalization are required. |

## `vortex_stream` — paper PDF pp. 2–3, before and at Eq. (2)

On p. 2 the paper sets the axisymmetric vector potential `ψ(r,z)eθ/r`, obtains `v = (−∂zψ eᵣ + ∂rψ e_z)/r`, and derives azimuthal vorticity. On p. 3 it assumes `ω=rf(ψ)eθ` and writes Eq. (2), `−[∂r(r⁻¹∂rψ)+∂z(r⁻¹∂zψ)] = r f(ψ)`.

| Required role | Candidate and checked type/source | Finding and assumption gap |
|---|---|---|
| `stokes_stream_velocity_representation` | No `streamFunction` declaration found in `Physlib/**/*.lean`; generic `FluidFlow.velocity` is a field, e.g. `FluidDynamics/FluidFlow/Incompressible.lean:52–65` | **Absent.** Requires cylindrical coordinates, `r>0`, axisymmetry, no swirl, and the stream-function-to-velocity construction. |
| `azimuthal_vorticity_from_stream_function` | No vorticity or stream-function declaration found in static search; generic curl is used elsewhere in `Electromagnetism/ThreeDimension/MaxwellEquations.lean:77–88` | **Absent.** The cylindrical curl component and sign/orientation convention would need formalization. |
| `semilinear_stream_function_equation` | No stream-function declaration or matching elliptic operator found in checked fluid modules | **Absent.** Eq. (2) additionally assumes the constitutive law `ω=rf(ψ)eθ`, a function `f`, and `r>0`; no typed PDE for these data was located. |

## `optics_maxwell_plane` — paper PDF p. 2, §2.1, Eq. (2.1)

The paper uses complex monochromatic fields and natural Gaussian units `c=1`: `k·E=k·H=0`, `k×E=ωH`, `k×H=−ωE`.

| Required role | Candidate and checked type/source | Finding and assumption gap |
|---|---|---|
| `source_free_maxwell_equations` | `ThreeDimension.gaussLawElectric`, `gaussLawMagnetic`, `ampereLaw`, `faradayLaw`, **theorems**, `Electromagnetism/ThreeDimension/MaxwellEquations.lean:66–88`; `harmonicWaveX_isExtrema`, **theorem** with current `0`, `Electromagnetism/Vacuum/HarmonicWave.lean:444–448` | **Partial.** The four 3D equations use `ε₀, μ₀` and potentials with `IsExtrema`, smoothness, charge/current; set current to zero and convert `B` to paper `H` with unit normalization. The cited `harmonicWaveX` result is a source-free specialization, not the paper's complex general wave. |
| `plane_wave_transversality` | `harmonicWaveX_electricField_zero`, **lemma** for longitudinal component, `Electromagnetism/Vacuum/HarmonicWave.lean:244`; `harmonicWaveX_isPlaneWave`, **lemma**, ibid. `:486–489`; `IsPlaneWave`, **Prop**, `Electromagnetism/Vacuum/IsPlaneWave.lean:75–78` | **Partial.** This covers a real wave along the first basis axis. `IsPlaneWave` itself does not assert `k·E=k·H=0`. General complex-vector transversality requires extra proof and `k≠0`/frequency assumptions. |
| `plane_wave_curl_relations` | `IsPlaneWave.magneticFieldMatrix_eq_propogator_cross_electricField`, **lemma**, `Electromagnetism/Vacuum/IsPlaneWave.lean:370–377`; `electricField_eq_propogator_cross_magneticFieldMatrix`, **lemma**, ibid. `:507–513` | **Partial.** These use a real unit propagation direction, matrix magnetic field, `c`, smoothness, and an integration constant (`∃ C`), rather than the exact complex Fourier equations. Need zero-background-field condition, `B↔H`, and `ω=c|k|` mapping. |

## `optics_evanescent` — paper PDF pp. 2–3, §2.2 and Eq. (2.5)

The paper states on p. 2 `k=k_z ẑ+iκ x̂` and `k²=k_z²−κ²=ω²<k_z²`; Eq. (2.5) on p. 3 gives E and H multiplied by `exp(i k_z z−κx−iωt)` in the half-space `x>0`.

| Required role | Candidate and checked type/source | Finding and assumption gap |
|---|---|---|
| `complex_evanescent_wavevector` | No `evanescent` declaration found; `ClassicalMechanics/WaveEquation/HarmonicWave.lean:36–53` takes a **real** `WaveVector` in its wave definitions | **Absent** complex half-space wavevector representation in checked source. A complex vector and `x>0` domain are needed. |
| `evanescent_dispersion_relation` | `transverseHarmonicPlaneWave` has a real-axis constraint `k = single 2 (ω/c)`, **definition**, `ClassicalMechanics/WaveEquation/HarmonicWave.lean:49–53` | **Absent** `k_z²−κ²=ω²` theorem/constraint. The real plane-wave relation is a different specialization. |
| `decaying_electromagnetic_field` | `harmonicWaveX` uses `Real.sin` and real `k`, **potential definition**, `Electromagnetism/Vacuum/HarmonicWave.lean:78–85` | **Absent** complex exponential `exp(−κx)` field on `x>0`; the checked harmonic wave is oscillatory along a real axis. |

## `em_homogeneous_plane` — paper PDF p. 3, §II.1, Eq. (2)

The paper's real Gaussian-unit wave has `E=ε̂ E₀ cos(k·r−ωt+θ)`, `B=k̂×ε̂ E₀ cos(...)`, `ε̂·k=0`, and `ω=c|k|`.

| Required role | Candidate and checked type/source | Finding and assumption gap |
|---|---|---|
| `homogeneous_maxwell_equations` | `harmonicWaveX_isExtrema`, **theorem**, `Electromagnetism/Vacuum/HarmonicWave.lean:444–448`; four Maxwell **theorems**, `Electromagnetism/ThreeDimension/MaxwellEquations.lean:66–88` | **Partial.** A specific real harmonic potential is source-free, but the paper's general homogeneous Maxwell system and Gaussian `4π`/`c` convention are not one direct declaration. Requires `J₄=0` and unit conversion. |
| `transverse_plane_wave_fields` | `harmonicWaveX`, **potential definition**, `Electromagnetism/Vacuum/HarmonicWave.lean:78–85`; `harmonicWaveX_isPlaneWave`, **theorem**, ibid. `:486–489`; `IsPlaneWave.magneticFieldMatrix_eq_propogator_cross_electricField`, **lemma**, `Electromagnetism/Vacuum/IsPlaneWave.lean:370–377` | **Partial.** A real transverse harmonic wave along one chosen axis is available, but the paper's arbitrary `k`, fixed linear polarization, `B=k̂×E`, and zero additive field require rotation, specialization, and matrix-to-vector identification. |
| `light_dispersion_relation` | `transverseHarmonicPlaneWave` accepts `k = single 2 (ω/c)` and `transverseHarmonicPlaneWave_eq_planeWave` derives `‖k‖=ω/c` for positive `ω,c`, **definition/lemma**, `ClassicalMechanics/WaveEquation/HarmonicWave.lean:49–62` | **Partial.** `ω=c|k|` is encoded for the real single-axis wave under positivity; no general electromagnetic dispersion theorem for arbitrary wavevector was checked. |

## `em_plane_potentials` — paper PDF p. 3, §II.2, Eqs. (3)–(4)

Eq. (3) is the Lorenz-gauge wave equation for `Φ` and `A`; Eq. (4) sets `Φ=0`, `A=(c/ω) ε̂ E₀ sin(k·r−ωt+θ)`. The fields are `E=−∇Φ−c⁻¹∂ₜA`, `B=∇×A`.

| Required role | Candidate and checked type/source | Finding and assumption gap |
|---|---|---|
| `lorenz_gauge_potential_wave_equations` | `ElectromagneticPotential` is a **structure**, `Electromagnetism/Kinematics/EMPotential.lean:72`; general scalar `planeWave_waveEquation` is a **theorem**, `ClassicalMechanics/WaveEquation/Basic.lean:277`; no `Lorenz`/`lorenz` hit in checked `Physlib/**/*.lean` | **Absent role-specific gauge/PDE.** A scalar wave theorem alone does not give the coupled gauge condition or source-dependent wave equations for both potentials. |
| `field_from_scalar_vector_potentials` | `ElectromagneticPotential.electricField`, **definition** `−∇φ−∂ₜA`, `Electromagnetism/Kinematics/ElectricField.lean:64–66`; `magneticField`, **definition** `curl A`, `Electromagnetism/Kinematics/MagneticField.lean:79–85` | **Partial due to convention.** The field reconstruction is typed, but PhysLib's vector potential is scaled so that its `E` definition lacks the paper's explicit `1/c`; check `A_physlib=A_paper/c` plus coordinate conventions before claiming exact equation equivalence. |
| `plane_wave_potential_solution` | `harmonicWaveX`, **definition** with zero scalar/longitudinal components and sinusoidal transverse vector potential, `Electromagnetism/Vacuum/HarmonicWave.lean:78–85`; `harmonicWaveX_scalarPotential_eq_zero`, **lemma**, ibid. `:145`; `harmonicWaveX_isExtrema`, **theorem**, ibid. `:444–448` | **Partial.** This is a source-free potential wave along one axis; Eq. (4) has arbitrary `k`, one linear polarization and an explicit `c/ω` normalization. Rotation, amplitude/sign mapping, and `A_physlib=A_paper/c` must be checked. No Lorenz-gauge theorem for this constructor was found. |

## Cross-card assumption gaps

1. **Pinned source revision:** the 14 cited source files and exported declaration types are verified against the pinned commit. The remaining revision risk is limited to uncited files or differently named constructs elsewhere in the pinned tree.
2. **Units and field conventions:** paper 1710 uses natural Gaussian `E,H,c=1`; paper 1512 uses Gaussian `E,B,c`; checked PhysLib uses free-space `ε₀,μ₀` and scaled potential. An explicit bridge is needed before treating Maxwell or potential formulas as exact.
3. **Geometry and regularity:** the vortex cards need 3D cylindrical calculus on `r>0`, axisymmetry and no swirl; the plane cards need nonzero wavevector, positivity where used, smoothness, and an arbitrary-direction rotation; the evanescent card needs complex vectors and a half-space domain.
4. **Equations versus examples:** `harmonicWaveX` proves properties of one family. It does not by itself establish all general solutions or the exact paper instances.

No Lean build or retrieval run was performed; verification here consists of PDF hash checks and source declaration/type inspection.

## Frozen declaration archive cross-check

I separately checked `dataset/decls_physlib_89365c8.jsonl.gz` by streaming its 12,936 JSONL records. Its SHA-256 is `0ca5ad18cadcdefc7e56b091da623b12ab0878984d579bc7c4c0241678010efc`. This is the archive identified as the frozen `89365c8` corpus; the hash is reported here without comparison to another manifest. Every positive candidate cited above appears under the full name below, with the indicated exported kind and type shape. The type shapes abbreviate arguments but preserve the codomain and material hypotheses; the JSONL `type` fields contain the full expressions.

| Full declaration name in frozen archive | Kind and verified type shape |
|---|---|
| `FluidDynamics.FluidFlow.incompressibilityResidual` | `def`: `(d : ℕ) → FluidFlow d → Time → Space d → ℝ` |
| `FluidDynamics.FluidFlow.ClassicalIncompressible`; `FluidDynamics.FluidFlow.SmoothIncompressible` | each `def`: `(d : ℕ) → FluidFlow d → Prop` |
| `FluidDynamics.ConvectiveEuler` | `def`: `(d : ℕ) → CauchyFlow d → ScalarField d → Prop` |
| `FluidDynamics.CauchyFlow.ConvectiveCauchyMomentumEquation` | `def`: `(d : ℕ) → CauchyFlow d → Prop` |
| `FluidDynamics.FluidFlow.convectiveTerm` | `def`: `(d : ℕ) → FluidFlow d → VectorField d` |
| `FluidDynamics.FluidFlow.specificKineticEnergy` | `def`: `(d : ℕ) → FluidFlow d → ScalarField d` |
| `Electromagnetism.ThreeDimension.gaussLawElectric` | `theorem`: `IsExtrema 𝓕 V J₄`, smooth `V,J₄` imply `div E = chargeDensity/𝓕.ε₀` |
| `Electromagnetism.ThreeDimension.gaussLawMagnetic` | `theorem`: smooth `V` implies `div B = 0` |
| `Electromagnetism.ThreeDimension.ampereLaw` | `theorem`: `IsExtrema 𝓕 V J₄`, smooth `V,J₄` imply `curl B = 𝓕.μ₀ • currentDensity + 𝓕.μ₀ • 𝓕.ε₀ • ∂ₜE` |
| `Electromagnetism.ThreeDimension.faradayLaw` | `theorem`: smooth `V` implies `curl E = −∂ₜB` |
| `Electromagnetism.ElectromagneticPotential.harmonicWaveX` | `def`: `FreeSpace → ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ElectromagneticPotential d.succ` |
| `Electromagnetism.ElectromagneticPotential.harmonicWaveX_isExtrema` | `theorem`: `k ≠ 0` implies `IsExtrema 𝓕 (harmonicWaveX 𝓕 k E₀ φ) 0` |
| `Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_zero` | `theorem`: the `0` component of the constructor's electric field is zero |
| `Electromagnetism.ElectromagneticPotential.harmonicWaveX_isPlaneWave` | `theorem`: `k ≠ 0` implies `IsPlaneWave` for direction `Space.basis 0` |
| `Electromagnetism.ElectromagneticPotential.IsPlaneWave` | `def`: `FreeSpace → ElectromagneticPotential d → Space.Direction d → Prop` |
| `Electromagnetism.ElectromagneticPotential.IsPlaneWave.magneticFieldMatrix_eq_propogator_cross_electricField` | `theorem`: `IsPlaneWave`, `ContDiff ℝ 2 A.val` imply componentwise `∃ C`, with `1/𝓕.c.val` factor |
| `Electromagnetism.ElectromagneticPotential.IsPlaneWave.electricField_eq_propogator_cross_magneticFieldMatrix` | `theorem`: `IsPlaneWave`, smooth `A`, `IsExtrema 𝓕 A 0` imply componentwise `∃ C`, with `𝓕.c.val` factor |
| `ClassicalMechanics.transverseHarmonicPlaneWave` | `def`: takes real `k,ω,c` and proof `k = EuclideanSpace.single 2 (ω/c)`, returns `Time → Space → EuclideanSpace ℝ (Fin 3)` |
| `ClassicalMechanics.transverseHarmonicPlaneWave_eq_planeWave` | `theorem`: `0<c`, `0<ω`, and the single-axis `k` equality imply equality to a `planeWave` |
| `Electromagnetism.ElectromagneticPotential` | `structure`: `optParam ℕ 3 → Type` |
| `Electromagnetism.ElectromagneticPotential.electricField` | `def`: optional `SpeedOfLight` and `ElectromagneticPotential d` give `ElectricField d` |
| `Electromagnetism.ElectromagneticPotential.magneticField` | `def`: optional `SpeedOfLight` and 3D `ElectromagneticPotential` give `MagneticField` |
| `Electromagnetism.ElectromagneticPotential.harmonicWaveX_scalarPotential_eq_zero` | `theorem`: scalar potential of `harmonicWaveX` equals zero |
| `ClassicalMechanics.planeWave_waveEquation` | `theorem`: `ContDiff ℝ 2 f₀` implies `WaveEquation (planeWave f₀ c s) t x c` |

The archive has no declaration **name** containing `vorticity`, `streamfunction`, `evanescent`, or `lorenz` (case-insensitive). This supports the negative name search at the pinned corpus revision, but cannot rule out equivalent declarations named differently. The archive confirms declaration existence, full names, exported types, and its own recorded paths/lines. It does **not** contain definition bodies or proofs; the following pinned-source comparison supplies that separate check for the cited files.

### Pinned source addendum (2026-12-06)

Using `git ls-tree` at `89365c87643c000fa95262a07a9cf8498afef719`, I compared blob IDs for all 14 `Physlib/` files cited in this audit against the inspected local files: all 14 matched byte-for-byte. Direct `git show` inspection of the pinned blobs confirmed `ClassicalIncompressible` and `SmoothIncompressible` use the divergence residual, `ConvectiveEuler` conjoins continuity/convective momentum/inviscid stress, `electricField` is `−∇φ−∂ₜA`, `harmonicWaveX` uses a real sinusoid along one axis, and `transverseHarmonicPlaneWave` fixes `k` to a real single-axis vector with magnitude `ω/c` under positivity. The other cited source-body readings are now tied to the same pinned blobs by identity. A case-insensitive `git grep` across pinned `Physlib/**/*.lean` found no source text containing `vorticity`, `streamFunction`, `evanescent`, or `lorenz`.

This removes the earlier source-revision limitation for the **cited files**. The remaining limits are semantic: differently named declarations could exist outside the searched concepts, the paper-to-PhysLib unit and geometry bridges have not been proved, and no Lean build or retrieval run was performed.
