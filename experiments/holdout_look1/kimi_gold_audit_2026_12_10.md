---
type: audit
date: 2026-12-10
reviewer: Kimi (сессия claude_vpn, K2.8 thinking: low)
artifact: kimi_gold_review.json
related: [kimi_gold_search.py, kimi_gold_candidates.json, gold_codex_review.json, independent_source_audit_2026_12_06.md]
status: независимый первый проход; не gold lock; ранги тестируемых систем не открывались
---

# Kimi: первичная разметка 19 ролей holdout (2026-12-10)

## Метод

- Корпус: дамп `decls_physlib_89365c8.jsonl.gz`, 12 936 объявлений (все поля: name/docstring/type/module).
- Поиск: corpus-wide keyword-аудит по группам синонимов на роль (`kimi_gold_search.py`), плюс **полное перечисление** модулей FluidDynamics (63 объявления) и Electromagnetism (471) — независимо от ключевых слов.
- Исходники PhysLib локально не развёрнуты: тела определений не читались, только типы и docstring из дампа. Это ограничение exact-вердиктов.
- Ранги BM25/graph тестируемых систем **не открывались** — это gold-side аудит.

## Итог

| label | count |
|---|---|
| exact | 1 |
| partial | 9 |
| absent | 9 |
| unknown | 0 |

- **exact**: `vortex_euler.incompressibility_condition` = `FluidFlow.ClassicalIncompressible` (совпадает с exact Codex, ранее сверен с исходником Incompressible.lean:58–60).
- **partial** (9): четыре закона Максвелла есть, но статьи в гауссовых единицах, PhysLib — FreeSpace-константы (SI-подобные); `ConvectiveEuler` есть, но через CauchyFlow/напряжения, а статья через постоянную плотность; кёрл-соотношения плоской волны сформулированы через производные E/B-матрицы; `harmonicWaveX_isPlaneWave` почти закрывает `plane_wave_potential_solution`, но нуль-скаляр-потенциал как явное условие не проверен.
- **absent** (9): разрешены из `unknown` Codex на основании corpus-wide аудита. Ключевые следы:
  - `vorticity|vortex`: 0 hits во всём корпусе + модуль FluidDynamics перечислен целиком (63/63). Косвенное подтверждение: 2026-12-05 в `physlib_vorticity_bridge` определение вихря вводили сами вне frozen corpus.
  - `stream function|streamfunction`: 0 релевантных; `axisymmetric|axially`: 0 corpus-wide.
  - `semilinear`: 4 hits, все в Lorentz-алгебре, к гидродинамике не относятся.
  - `evanescent`: 0; `dispersion`: 0; `complex wavevector`: 0 (WaveVector вещественный).
  - `lorenz`: 0; волнового уравнения на ЭМ-потенциалы нет (wave equation есть только у `ClassicalMechanics.WaveEquation`).
  - `decay|attenuat|damp`: 105 hits, все — DampedHarmonicOscillator; затухающего ЭМ-поля нет.

## Согласие с предыдущими проходами

- С Codex (`gold_codex_review.json`): 10/19 совпадений. Все 9 расхождений — Codex `unknown` → Kimi `absent`; ни одного конфликта exact↔absent. Это ожидаемо: правило набора «сомнительное отсутствие остаётся unknown», а corpus-wide keyword-аудит с полным перечислением модулей как раз и даёт обоснование для absent.
- С `independent_source_audit_2026_12_06`: несовпадение единиц (FreeSpace vs гауссовы) использовано как основание partial, не exact.

## Ограничения и открытые вопросы

1. Тела определений не читались (нет checkout PhysLib) — для `IsPlaneWave` не ясно, включена ли трансверсальность в сам предикат. Если удастся поднять исходники, 3–4 partial можно повысить/понизить.
2. Формализация под несвязанным именем теоретически возможна вне перечисленных модулей — для vorticity/stream это маловероятно (вся гидродинамика = 63 объявления), для ЭМ-понятий (471 объявление) уверенность чуть ниже.
3. Ни одна карточка не имеет exact-покрытия всех ролей → `all-required` на этом наборе по-прежнему не считать.

## Следующее

- При наличии checkout PhysLib — дочитать тела 3–4 спорных partial (IsPlaneWave, ofVectorPotential_scalarPotential, harmonicWaveX).
- Решение об аджудикации Codex `unknown` vs Kimi `absent` — за владельцем тикета (Codex) и/или вторым независимым экспертом; этот файл не переименовывать в `gold.json`.
