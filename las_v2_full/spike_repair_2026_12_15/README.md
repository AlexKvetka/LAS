# SPIKE proof-repair (LAS-063, День 1 плана 16–29.12)

Связано: [[../../../collab/tickets/LAS-063|тикет LAS-063]], `../RESEARCH_PLAN_2WEEKS_2026_12_15.md`,
`../refute_cert_2026_12_15/` (LAS-062, идомы proof отсюда проверены 2/2).

## Что здесь

- `gen_spike.py` — детерминированный генератор (seed 20261215): 4 семейства × 16
  экземпляров; у каждого эталонный proof (`{fam}{nn}_OK`) и повреждённый
  (`{fam}{nn}_BAD`) с идентичным неизменным statement. Плюс `T012_REFUTE`.
- `translations.json` — 129 задач (96 prove + 33 neg) для `tools/las_run.py`.
- `families.json` — метаданные семейств и сплита.
- `header.lean` — копия проверенного header из `refute_cert_2026_12_15`.
- `run1/` — собранный Kaggle-пакет (`--expect 129`).

## Семейства и сплит (зафиксирован до повреждений)

| Семейство | Идея | Split |
|---|---|---|
| `quad_pos` (A) | kᵀEk > 0 для положительной диаг E и k≠0 | train |
| `stat_point` (B) | Ek + η = 0 в точке k = −E⁻¹η (диаг E) | train |
| `boundary_kkt` (C) | ‖k‖=1 и 2(η+Ek−uk)=0 на границе (u=0, η=−Ek, ‖k‖=1) | eval |
| `kkt_refute` (D) | отрицание ложной KKT-эквиваленции (свидетели E=diag(p,p,q), η=(a,b,0), a²+b²=p) | eval |

Типы повреждений (цикл nn % 4): `drop_line` (unsolved goals), `dup_line`
(unknown identifier / rw pattern not found), `unknown_id` (несуществующая
simp-лемма), `wrong_tactic` (norm_num → omega, не поддерживает ℝ). Все
детерминированно дают реальную ошибку Lean.

## Критерии приёмки прогона (run1)

- `run1/out/results.json`: 64/64 `*_OK` с `ok=true` и аксиомами ⊆ {propext,
  Classical.choice, Quot.sound}; 64/64 `*_BAD` с `ok=false` и непустыми
  диагностиками; `T012_REFUTE` `ok=true`.

## Воспроизведение

```bash
python3 gen_spike.py
python3 ../../../../tools/las_run.py build \
  --translations translations.json --header header.lean --out run1 --expect 129
python3 ../../../../tools/las_run.py push run1 --detach
python3 ../../../../tools/las_run.py fetch run1 --wait 600
```

Локального Lean в проекте нет; проверка — одним приватным CPU-kernel
`[kaggle-user-3]/las-runner` ( Lean-cache через kernel_sources, как в LAS-062).

## История прогонов

- **run1 (0/129)** — все задачи упали. Причины: (1) в этом ядре Mathlib
  `Matrix.dotProduct` — unknown constant (зелёный LAS-062 run2 его тоже не
  использует: только скалярные матрицы `c • 1` и пары `Matrix.smul_mulVec` /
  `Matrix.one_mulVec`); (2) T012: `rw [Fin.sum_univ_three]` сам закрывает цель
  hsum (хвост `ring` давал "No goals"), а `mul_neg` — это равенство про neg,
  для `< 0` нужен `mul_neg_of_pos_of_neg`. Исправлено в генераторе.
- **run3 (65/129 ok — GREEN по всем критериям приёмки)** — исправлены hmv
  (simp раскрывает let-`B`) и hk (синтаксический `rw [hmv]` вместо simp).
  64/64 `_OK` `ok=true` (аксиомы стандартные), 64/64 `_BAD` `ok=false` с
  реальными диагностиками, `T012_REFUTE` `ok=true`. Итог LAS-063 День 1: SPIKE-гейт
  по synthetic-части закрыт; реальный цикл ремонта — `las_repair_loop.py` +
  `oracle.py` (оба с тестами).

## T012_REFUTE — упрощения формы (задокументированы)

От исходного statement T012 (`critic_input.json`) отброшены: `η00`
(константа, не влияет на минимум), квадратичный член `kᵀEk` (доказательство
инстанцирует E=0 — легально, т.к. ∀-утверждение квантифицирует E) и `IsMinOn`
(заменён точным ∀-определением минимума на открытом шаре). Семантическое ядро:
утверждение «минимум линейного функционала на открытом шаре достигается»
ложно при η=(1,0,0): inf = −1 не достигается. Свидетельство: k' = (c,0,0),
c = (k0 0 − 1)/2 — любой предполагаемый минимизатор k0 улучшается.
