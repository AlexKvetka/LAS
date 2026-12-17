---
type: experiment-report
experiment: B3-0 (поиск лемм по дампу, tools/las_search.py)
date: 2026-11-19
status: n=5, один кейс; корпус содержит эталонные леммы автора формализации (утечка по построению) ⚠️
---

# B3-0: поиск лемм по типу формулировки

**Метод:** BM25 по токенам имени (вес 3), docstring и типа; корпус — декларации PhysLib из дампа LAS-013 (13 107). Запрос = Lean-формулировка шага (перевод Claude с пакетом определений). Оценка: попала ли эталонная лемма PhysLib в top-5.

| Шаг | Эталонная лемма | Ранг |
|---|---|---|
| S02_reduce | `potentialIsStable_iff_exists_forall_forall_reduced` | 1 |
| S06a_nec_J4 | `quarticTermReduced_nonneg_of_potentialIsStable` | 1 |
| S06b_nec_J2 | `massTermReduced_pos_of_quarticTermReduced_zero_potentialIsStable` | 1 |
| S13_strong | `potentialIsStable_of_strong` | 5 |
| S08_suf (ложное направление) | `forall_reduced_exists_not_potentialIsStable` (отрицание) | 5 |

recall@5 = 5/5, ранг 1 у 3 из 5. Запрос по словам статьи («Higgs doublet potential bounded from below stable») по определениям вернул `PotentialIsStable`, `potential`, `PotentialParameters` на верхних местах.

**Оговорки:** (1) корпус включает эталонные леммы того же автора, поэтому для оценки **генерации** доказательств декларацию-ответ надо исключать (`--exclude`); результат здесь — именно «lookup»; (2) docstring `stabilityCounterExample` содержит слова-маркеры ответа (в запросах надо исключать); (3) пять шагов — мало; (4) связь «формулировка → лемма» работает потому, что в формулировке уже есть имена из пакета определений.
