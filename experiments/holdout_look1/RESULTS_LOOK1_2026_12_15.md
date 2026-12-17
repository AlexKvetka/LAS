---
tags: [thesis, physlib, retrieval, gold-lock, test-look]
date: 2026-12-15
status: gold-sealed; look-1-complete; research-only (no human expert adjudication)
---

# Holdout PhysLib: заморозка gold и равнобюджетный Look 1 (BM25 vs graph)

Связано: [[README]], [[kimi_gold_audit_2026_12_10]], [[independent_source_audit_2026_12_06]], [[../../../collab/tickets/PHYSLIB-SEARCH|тикет PHYSLIB-SEARCH]].

## 1. Заморозка gold (до открытия рангов)

- Скрипт [[build_gold.py]] свёл разметки Codex (`gold_codex_review.json`) и Kimi (`kimi_gold_review.json`), проверил спорные `absent` вторым проходом по всем 12 693 объявлениям дампа `89365c8` и дочитал тела определений в **точном** git-блобе `89365c8` (локальный checkout в `external/physkg_v3`).
- Итог по 19 ролям (6 карточек): **1 `exact`, 9 `partial`, 9 `absent`, 0 `unknown`**.
- Проверка тел на `89365c8` подтвердила, почему `partial` нельзя повышать до `exact`:
  - `Electromagnetism.ElectromagneticPotential.IsPlaneWave` (`Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean:73–78`) — только кинематический вид полей `E = E₀(⟨x,s⟩ − ct)`, `B = B₀(⟨x,s⟩ − ct)`; ни поперечность `E ⊥ k`, ни калибровка Лоренца в предикат не входят.
  - `ofVectorPotential` (`EMPotential.lean:193–201`) и `harmonicWaveX` (`HarmonicWave.lean:76–85`) действительно задают нулевой скалярный потенциал (`ofVectorPotential_scalarPotential`, `harmonicWaveX_scalarPotential_eq_zero`), а `harmonicWaveX_isPlaneWave` доказывает `IsPlaneWave`. Однако волновое уравнение в калибровке Лоренца как отдельная опора отсутствует, а константы — `FreeSpace`, не гауссовы.
- Печати зафиксированы в `gold.sha256`: `gold.json` `89f565c1b497c43a4b99acc179c94570f0496c78bad8af810b4b9a20b8f99f5e`, `evaluate.py` `473547e0ddd57e64351bbd64fcf12a65bc9eee7d375f33e2c30de0b4e0301cbd`. Схема `validate_gold` прошла без замечаний.

## 2. Протокол Look 1

- Сравнение при равном полном бюджете (перестановка всех 12 693 объявлений): `RichBM25` против `BM25 top-20` + 2 прямых шага `value_deps`, где достижимые объявления вставляются из хвоста в исходном BM25-порядке, а остальной хвост сохраняется ([[run_test_look.py]]).
- Карточка `1209.3988v1` (`vortex_euler`, `vortex_stream`) учтена отдельно как `dev-exposed`; тестовый знаменатель — 4 карточки статей `1710.05145v2` и `1512.08033v1`.
- Результаты и сырые ранги: `results_look1.json`, `runs_look1_{bm25,graph}.json`, журнал `test_looks.jsonl` (Look 1 из максимум 3).

## 3. Результаты

- **Corpus availability:** `0/6` по всем карточкам; на тестовом сплите **`0/4`**. Ни одна карточка не имеет `exact`-опоры для всех обязательных ролей.
- **All-required@B (B = 20, 100, 1000, 12693):** `0/0` — пустой знаменатель; процент не вычислялся.
- **Exact-роли:** всего одна (`vortex_euler.incompressibility_condition`, dev-exposed). В тестовом сплите `exact`-ролей **0** (`role_recall` на тесте: `0/0`).
  - `FluidDynamics.FluidFlow.ClassicalIncompressible`: BM25 ранг **3**, graph ранг **3** (без изменений); `incompressibilityResidual` — ранг **15** у обоих. Role recall@20/100 на этой единственной опоре = 1/1 для обоих методов.
- **Пулы графового расширения** (размеры после 2 шагов): 90–275 объявлений на карточку.

### Вторичная диагностика `partial`-опор (не является успехом exact)

| Карточка / роль | BM25 ранг лучшей partial-опоры | Graph ранг |
|---|---:|---:|
| `optics_maxwell_plane/source_free_maxwell_equations` (`faradayLaw`) | 52 | 176 |
| `optics_maxwell_plane/plane_wave_transversality` (`transverseHarmonicPlaneWave`) | 3 | 3 |
| `optics_maxwell_plane/plane_wave_curl_relations` (`...space_deriv_electricField_eq_magneticFieldMatrix`) | 4 | 4 |
| `em_homogeneous_plane/homogeneous_maxwell_equations` (`faradayLaw`) | 18 | 18 |
| `em_homogeneous_plane/transverse_plane_wave_fields` (`IsPlaneWave`) | 48 | **26** |
| `em_homogeneous_plane/light_dispersion_relation` (`harmonicWaveX`) | 50 | **27** |
| `em_plane_potentials/field_from_scalar_vector_potentials` (`ofElectromagneticField_electricField`) | 37 | 161 |
| `em_plane_potentials/plane_wave_potential_solution` (`harmonicWaveX_isPlaneWave`) | 68 | 189 |

## 4. Вывод

Графовое вставление неоднозначно: часть близких опор поднимает (48→26, 50→27), но тематически важные законы Фарадая и теоремы плоской волны отодвигает вниз (52→176, 68→189, 37→161). Главный же барьер на этом challenge-наборе — **не ранжирование top-k, а отсутствие в корпусе `89365c8` полных формализаций** (эванесцентные волны, уравнения Лоренца для потенциалов, вихрь/функция тока, мосты гауссовых единиц и постоянной плотности). Повторные test-взгляды без изменения покрытия корпуса или нового набора статей не требуются; оставшиеся 2 взгляда из лимита не использованы. Все выводы исследовательские: человеческой экспертной сверки gold не было.
