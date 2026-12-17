# Пакет для независимой предметной разметки

Статус: подготовлено; метки gold не назначены; ранги BM25/graph не открывались.

Source lock: `source_cards.json` SHA-256 `b7b491f72e6d8bafb0542c50aaa360562ba463d3cea8e1ec3bdc49b11c36fb22`; корпус PhysLib `89365c8`.

Для каждой роли сравните фразу статьи и **полный тип** объявления в замороженном дампе. Отметьте `exact`, `partial`, `absent` или `unknown`; укажите полное Lean-имя, предпосылки, перевод единиц и доказательство эквивалентности. `absent` требует независимого поиска по всему корпусу; при сомнении оставьте `unknown`. Не используйте ранги тестируемых систем для выбора метки.

## vortex_euler — 1209.3988v1

Место: Introduction §1.1, PDF p.2, Euler equations and following vorticity rewrite

Нормализованный запрос: An inviscid incompressible flow has divergence-free velocity and satisfies the Euler momentum equation; rewriting the convective term using vorticity curl v gives the pressure-plus-kinetic-energy form.

| Роль | Предварительная наводка (не gold) | Решение эксперта | Основание / Lean-имя |
|---|---|---|---|
| `incompressibility_condition` | Physlib/FluidDynamics/FluidFlow/Incompressible.lean: FluidFlow.ClassicalIncompressible, incompressibilityResidual. Definition encodes divergence-free velocity under differentiability; check exact article assumptions. | `unknown` |  |
| `euler_momentum_equation` | Physlib/FluidDynamics/Euler/Basic.lean: FluidDynamics.Euler, FluidDynamics.ConvectiveEuler. These use a CauchyFlow, continuity and inviscid stress; article writes constant-density incompressible Euler. Need specialization proof before exact. | `unknown` |  |
| `vorticity_definition` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `convective_vorticity_identity` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |

Проверка исходной фразы/единиц/условий: _____

ФИО или идентификатор оценщика, дата, источник версии PDF: _____

## vortex_stream — 1209.3988v1

Место: Introduction §1.1, PDF pp.2–3, equations before and at (2)

Нормализованный запрос: For an axisymmetric vortex ring, a Stokes stream function determines radial and axial velocity components, and the azimuthal vorticity leads to a semilinear elliptic equation for the stream function.

| Роль | Предварительная наводка (не gold) | Решение эксперта | Основание / Lean-имя |
|---|---|---|---|
| `stokes_stream_velocity_representation` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `azimuthal_vorticity_from_stream_function` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `semilinear_stream_function_equation` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |

Проверка исходной фразы/единиц/условий: _____

ФИО или идентификатор оценщика, дата, источник версии PDF: _____

## optics_maxwell_plane — 1710.05145v2

Место: §2.1, PDF p.2, equation (2.1)

Нормализованный запрос: For a monochromatic source-free electromagnetic plane wave in natural Gaussian units, electric and magnetic fields are transverse to the wavevector and their curl relations give k cross E = omega H and k cross H = -omega E.

| Роль | Предварительная наводка (не gold) | Решение эксперта | Основание / Lean-имя |
|---|---|---|---|
| `source_free_maxwell_equations` | Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean: gaussLawElectric, gaussLawMagnetic, ampereLaw, faradayLaw. PhysLib uses free-space ε₀ and μ₀; article uses natural Gaussian units c=1. Check normalization and source-free premises. | `unknown` |  |
| `plane_wave_transversality` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `plane_wave_curl_relations` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |

Проверка исходной фразы/единиц/условий: _____

ФИО или идентификатор оценщика, дата, источник версии PDF: _____

## optics_evanescent — 1710.05145v2

Место: §2.2, PDF pp.2–3, equation (2.5) and preceding paragraph

Нормализованный запрос: An evanescent wave on the x-positive half-space has complex wavevector kz z-hat + i kappa x-hat with kz squared minus kappa squared equal to omega squared and an electromagnetic field decaying as exp(-kappa x).

| Роль | Предварительная наводка (не gold) | Решение эксперта | Основание / Lean-имя |
|---|---|---|---|
| `complex_evanescent_wavevector` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `evanescent_dispersion_relation` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `decaying_electromagnetic_field` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |

Проверка исходной фразы/единиц/условий: _____

ФИО или идентификатор оценщика, дата, источник версии PDF: _____

## em_homogeneous_plane — 1512.08033v1

Место: §II.1, PDF p.3, equation (2)

Нормализованный запрос: A linearly polarized plane electromagnetic wave with electric field proportional to cos(k dot r - omega t + phase), magnetic field given by the wavevector cross polarization, and omega = c times wave number solves source-free Maxwell equations.

| Роль | Предварительная наводка (не gold) | Решение эксперта | Основание / Lean-имя |
|---|---|---|---|
| `homogeneous_maxwell_equations` | Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean: gaussLawMagnetic, faradayLaw, gaussLawElectric, ampereLaw. The four equations exist, but zero charge/current requires specialization; article uses Gaussian units. | `unknown` |  |
| `transverse_plane_wave_fields` | Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean: ElectromagneticPotential.IsPlaneWave and field orthogonality results; Physlib/Electromagnetism/Vacuum/HarmonicWave.lean: harmonicWaveX_isPlaneWave. Lean wave is one fixed propagation direction and potential-based; compare exact polarization and magnetic-field formula. | `unknown` |  |
| `light_dispersion_relation` | Physlib/Electromagnetism/Vacuum/HarmonicWave.lean: harmonicWaveX construction. Inspect k and free-space speed relation; no exact claim yet. | `unknown` |  |

Проверка исходной фразы/единиц/условий: _____

ФИО или идентификатор оценщика, дата, источник версии PDF: _____

## em_plane_potentials — 1512.08033v1

Место: §II.2, PDF p.3, equations (3)–(4)

Нормализованный запрос: The Lorenz-gauge scalar and vector potentials satisfy wave equations; choosing zero scalar potential and a sinusoidal vector potential yields the plane-wave electric and magnetic fields as a homogeneous solution.

| Роль | Предварительная наводка (не gold) | Решение эксперта | Основание / Lean-имя |
|---|---|---|---|
| `lorenz_gauge_potential_wave_equations` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `field_from_scalar_vector_potentials` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |
| `plane_wave_potential_solution` | В предварительном аудите подтверждённой опоры нет | `unknown` |  |

Проверка исходной фразы/единиц/условий: _____

ФИО или идентификатор оценщика, дата, источник версии PDF: _____

## После разметки

Перенести подтверждённые метки и все точные альтернативы в новую версию `gold.json`; сохранить независимые разногласия отдельно. До `gold.sha256` не запускать `evaluate.py` на реальных рангах. Если проверка показывает, что текущие шесть карточек не покрываются корпусом, зафиксировать это как результат покрытия, не изменяя карточки постфактум.
