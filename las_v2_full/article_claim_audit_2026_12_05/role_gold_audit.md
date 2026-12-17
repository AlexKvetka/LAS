# Предварительный аудит ролей для frozen article holdout

Дата: 2026-12-05. Это **source-only** разбор, не gold lock и не результат retrieval. Шесть карточек и 19 ролей заданы в `../article_holdout_2026_12_05/source_cards.json`. Ранги BM25/graph по этим карточкам не открывались. Все метки в `gold_working.json` остаются `unknown` до семантической экспертизы.

## Корпус и метод

- Фиксированный корпус оценки: `../dataset/decls_physlib_89365c8.jsonl.gz` (PhysLib `89365c8`; 12 936 строк дампа, из которых протокол использует 12 693 объявления без конструкторов). Имена и типы приведённых ниже кандидатов проверены в этом дампе по полю `name`/`type`, независимо от ранга.
- Локальная исходная копия `external/physkg_v3/physlib/Physlib` имеет commit `b1102f2`; commit `89365c8` в её неглубокой истории отсутствует. Исходники использованы для чтения смысловых формул, а не как доказательство идентичности замороженному корпусу. Перед присвоением `exact` нужно сверить полный тип из дампа и по возможности исходник именно `89365c8`.
- Поиск по именам во **всём дампе** выполнен для `vortic`, `streamFunction`, `evanesc`, `lorenz`, `lorentzGauge`, `Incompressib`, `ConvectiveEuler`, `ThreeDimension.*Law`, `IsPlaneWave`, `harmonicWaveX`, `transverseHarmonicPlaneWave`. Дополнительно просмотрены исходники `FluidFlow/Incompressible.lean`, `Euler/Basic.lean`, `ThreeDimension/{Basic,MaxwellEquations}.lean`, `Vacuum/{IsPlaneWave,HarmonicWave}.lean`, `ClassicalMechanics/WaveEquation/HarmonicWave.lean`, `Kinematics/{EMPotential,ScalarPotential,VectorPotential}.lean`. Отрицательный лексический поиск сам по себе **не устанавливает `absent`**.

## Роли

| Карточка | Роль | Кандидат в замороженном дампе / наблюдение | Что ещё проверить |
|---|---|---|---|
| vortex_euler | incompressibility_condition | `FluidDynamics.FluidFlow.ClassicalIncompressible`, `SmoothIncompressible` | Сопоставить регулярность и `div u=0` статьи. |
| vortex_euler | euler_momentum_equation | `FluidDynamics.ConvectiveEuler`, `euler_iff_convectiveEuler` | Вывести форму при постоянной плотности, несжимаемости и напряжении; сам `ConvectiveEuler` шире. |
| vortex_euler | vorticity_definition | В поиске имён `vortic` совпадений нет. | Проверить эквиваленты через `curl` и определения в дампе; второе независимое чтение. |
| vortex_euler | convective_vorticity_identity | Явного имени нет. | Проверить теоремы о `curl`, конвективной производной и предпосылки. |
| vortex_stream | stokes_stream_velocity_representation | Имена `streamFunction`/`stokes.stream` не найдены. | Проверить определения осесимметричного потока под другими именами. |
| vortex_stream | azimuthal_vorticity_from_stream_function | Явного имени нет. | Проверить цилиндрические координаты и `curl` композиции. |
| vortex_stream | semilinear_stream_function_equation | Явного имени нет. | Проверить PDE/stream-function модули вторым проходом. |
| optics_maxwell_plane | source_free_maxwell_equations | `Electromagnetism.ThreeDimension.{gaussLawElectric,gaussLawMagnetic,ampereLaw,faradayLaw}` | Обнуление заряда/тока и переход SI ↔ гауссовы единицы. |
| optics_maxwell_plane | plane_wave_transversality | `Electromagnetism.ElectromagneticPotential.IsPlaneWave`, `ClassicalMechanics.transverseHarmonicPlaneWave_eq_planeWave` | Проверить, доказана ли нужная ортогональность, а не задана через форму волны; различить оптическое поле и вещественное EM. |
| optics_maxwell_plane | plane_wave_curl_relations | `IsPlaneWave` имеет пространственно-временные производные и relation B/E с добавочной константой. | Проверить частотную комплексную форму `k×E=ωH`; её нельзя приравнять без нормировки и ограничения константы. |
| optics_evanescent | complex_evanescent_wavevector | В поиске `evanesc` совпадений нет; тип `WaveVector` в просмотренном модуле вещественный. | Искать другие комплексные EM конструкции во всём дампе. |
| optics_evanescent | evanescent_dispersion_relation | Явного имени нет. | Проверить комплексные дисперсионные теоремы и граничные условия. |
| optics_evanescent | decaying_electromagnetic_field | Явного имени нет. | Проверить затухающие решения под другой терминологией. |
| em_homogeneous_plane | homogeneous_maxwell_equations | Те же четыре `ThreeDimension.*Law`. | Специализация `ρ=J=0`, коэффициенты и модель поля. |
| em_homogeneous_plane | transverse_plane_wave_fields | `IsPlaneWave`, `harmonicWaveX_isPlaneWave`, `transverseHarmonicPlaneWave_eq_planeWave`. | `harmonicWaveX` фиксирует направление, `IsPlaneWave` выражает B через E **с константой**; проверить E⊥k, B⊥k как отдельные следствия. |
| em_homogeneous_plane | light_dispersion_relation | В `harmonicWaveX` фаза `k(c t−x)`; у `transverseHarmonicPlaneWave` предпосылка `k=single 2 (ω/c)`. | Это параметризация/предпосылка, не доказательство произвольного `ω=c‖k‖`. |
| em_plane_potentials | lorenz_gauge_potential_wave_equations | В поиске имён `lorenz`/`lorentzGauge` совпадений нет. | Искать форму `div A + (1/c²)∂ₜφ=0` и волновые уравнения через типы. |
| em_plane_potentials | field_from_scalar_vector_potentials | `Electromagnetism.ThreeDimension.electricField_eq_3D`, `magneticField_eq_3D`. | Формулы `E=−∇φ−∂ₜA`, `B=curl A` в локальном исходнике; в статье гауссов коэффициент `1/c` требует перевода единиц. |
| em_plane_potentials | plane_wave_potential_solution | `Electromagnetism.ElectromagneticPotential.harmonicWaveX`, `harmonicWaveX_vectorPotential_succ`. | Решение только вдоль x, вещественное, с нулевым scalar potential; сверить коэффициент и фазу статьи. |

## Следующее действие до первого test look

### Второй проход по всему дампу

Проверены также **типы**, а не только имена всех 12 936 строк: регулярные выражения для `vortic`, `curl.*velocity`, `velocity.*curl`, `stream.?function`, `Stokes.*stream`, `axisymmetr`, `evanesc`, `Complex.*WaveVector`, `Lorenz`, `div.*vectorPotential`, `waveEquation`. Первые две группы дали 0 совпадений. Шаблон для evanescent дал два нерелевантных совпадения (`lorentzAlgebra.exp_transpose_of_mem_algebra`, `CondensedMatter.TightBindingChain.quantaWaveNumber_exp_sub_one`). Поиск `gauge` дал 264 совпадения в разных областях; просмотрены кандидаты в пространствах имён `Electromagnetism` и `FluidDynamics`. Обнаружены общие `gaugeTransform` и `planeWave_waveEquation`, но не формулировка Lorenz gauge с потенциалами. Это усиливает гипотезу о пробеле корпуса, но структурно эквивалентный вывод из нескольких теорем ещё не исключён, поэтому метки остаются `unknown`.

Из полных типов дампа: `ThreeDimension.gaussLawElectric` требует `IsExtrema`, гладкости потенциала и тока и даёт `div E = ρ/ε₀`; `ampereLaw` даёт `curl B = μ₀ J + μ₀ ε₀ ∂ₜE`. `harmonicWaveX_isExtrema` и `harmonicWaveX_scalarPotential_eq_zero` существуют для специальной волны. `ClassicalMechanics.transverseHarmonicPlaneWave_eq_planeWave` явно принимает `hk : k = single 2 (ω/c)`, так что дисперсия не является выводом этой теоремы. `ThreeDimension.electricField_eq_3D` и `magneticField_eq_3D` дают точные SI-формулы полей через потенциалы; для статьи с гауссовыми единицами ещё требуется перевод нормировки. `FluidDynamics.euler_iff_convectiveEuler` — эквивалентность двух форм Euler при условиях дифференцируемости, а не готовый переход к постоянной плотности.

1. Сверить **полные** типы кандидатов с дампом `89365c8`, выделить формально доказуемые специализации единиц/плотности и альтернативные объявления.
2. Провести предметное независимое чтение структурных эквивалентов не найденных ролей и фиксированного исходного commit. `absent` ставить только после него; при сомнении оставить `unknown`.
3. Зафиксировать `gold.json` и хэш оценщика по правилам `../article_holdout_2026_12_05/README.md`. Только после этого запускать retrieval по шести карточкам.
