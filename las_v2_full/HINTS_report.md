---
title: LAS-049 - единый блок подсказок переводчику (hints_v=1), детерминированный, без модели
date: 2026-11-20
status: измерение на dev; один оценщик; эталон «нужный объект» тот же, что в SYMBOLS_report
related: [SYMBOLS_report.md, IDIOMS_report.md, ABSTAIN_CAUSES.md, ../../../collab/tickets/LAS-046.md]
---

# LAS-049: блок подсказок B2

Код: `tools/las_pipeline.py` (`build_hints`, `hints_sha`, `cache_key`, `b2_payload(..., with_hints=True, link=False)`), тесты `tools/test_las_pipeline.py` (+5; вместе с `test_las_verdict.py` 36 passed). Измерение: `las_v2/hints_eval.py`, результат `las_v2/hints_eval_result.json`. Модель не вызывается. Тестовые статьи, SEALED_*, ~/.las_private не читались; таблицы построены по dev-статьям теми же командами, что в SYMBOLS_report (Maniatis, Lohitsiri-Tong, Allanach).

## Что собрано (тезис -> доказательство)
1. **Один JSON-блок, версия схемы в поле `hints_v`=1.** Поля: `step_id`, `items[]`, `dropped{тип:n}`. Элемент: `t` тип, `p` приоритет (1 важнее), `x` текст, `by` кто (symbols/idioms/conventions/link), `at` где (строка статьи `L<n>`, шаг, диапазон символов в тексте шага), `m` чем совпало. Схема B2 принимает `hints` (тест `test_hints_in_cache_key_and_payload`).
2. **Источники:** (а) `las_symbols.context_for_step`: метки уравнений, определения/символы, термины, унаследованные гипотезы; (б) `las_idioms.detect`: шаблон Lean, обязательные явные гипотезы, риск; (в) `las_conventions`: знак из словаря (голоса), при знаке `-` подсказка про адаптер `def a := -b` с пометкой «LAS-046, не реализовано», ничья голосов помечена «неоднозначно», `known_pair_notes`; (г) `las_symbols.link_concepts` по записям контекста + `link_step` по тексту шага, текст «кандидат по BM25, не гарантия», приоритет 4.
3. **Длина <= 1500 символов** (compact JSON): обрезка с конца по приоритету (идиомы/конвенции p1 -> адаптеры/унаследованные p2 -> уравнения/определения p3 -> кандидаты p4 -> термины p5), число отброшенных по типам записано в `dropped`. Тест на 40 записях.
4. **Хэш входа:** `cache_key(stage, step_text, hints, ...)` = `las_cache.make_key` от текста шага + `hints_v` + канонический JSON блока; меняется при любом изменении подсказки (тест). Побочная правка: в `tools/las_cache.py` `main()` вызывался при импорте, добавлен `if __name__ == "__main__"`.
5. **Детерминизм:** два вызова дают равный блок (проверено на 181 шаге, `deterministic: true`).

## Измерение на dev (без модели)
Материал: 181 шаговых экземпляров из 4 dev-наборов (rehearsal 39, textsynth2 48, e2e1 48, e2e2 46); шаги из разных наборов по одной статье частично пересекаются, поэтому это «экземпляры», а не уникальные шаги. Предыдущие шаги = до 5 предшествующих того же набора и статьи; словарь конвенций строится по шагам статьи.

| Показатель | Без кандидатов (link=False) | С кандидатами (link=True) |
|---|---|---|
| Доля шагов с непустым блоком | 157/181 = 87 % | 172/181 = 95 % |
| Средняя / медианная / макс. длина, симв. | 655 / 623 / 1479 | 1055 / - / 1496 |
| Блоков > 1500 | 0 (до обрезки: 22) | 0 |
| Шагов с обрезкой | 22/181 (отброшено definition 77, equation 10) | кандидаты отброшены в 75/181 |
| Шагов с кандидатами | - | 128/181, в среднем 2.0 на шаг |

Шагов с подсказкой по типам (без link; из 181): definition 112, equation 94, inherited 62, idiom 55, convention 12, adapter 8, norm_note 0, term 0. Элементов: {'equation': 184, 'definition': 282, 'idiom': 61, 'convention': 33, 'adapter': 8, 'inherited': 111}.
По наборам непустых: {'rehearsal': {'N': 39, 'nonempty': 34}, 'textsynth2': {'N': 48, 'nonempty': 47}, 'e2e1': {'N': 48, 'nonempty': 48}, 'e2e2': {'N': 46, 'nonempty': 28}}. Пустые блоки концентрируются в e2e2 (18 из 46 пусты): таблица Allanach мала (37 записей), её определения короткие.

### Попал ли нужный объект в блок (28 шагов причины (a) из ABSTAIN_CAUSES)
- Все объекты шага в блоке: **10/28 = 36 %**; хотя бы один: **12/28**; по объектам 23/52. Без обрезки то же (10/28): 1500 символов объекты не отнимают.
- Сравнение с SYMBOLS_report: в таблице 17/28, строго через `context_for_step` 10/28. Блок даёт ровно 10/28: он берёт записи из `context_for_step`, поэтому потолок определяется не упаковкой, а тем, что извлечение символов/меток шаблонами не находит ν, A/B, R_i, f, I и метки, не упомянутые в тексте шага. Новизна блока по объектам (а) нулевая; польза в единой форме, приоритете и источниках.
- Оговорка: в задаче названы 20 шагов (a)/(d); конкретный список не задан, поэтому взяты все 28 шагов (a) и 7 шагов (d) из SYMBOLS_report - те же знаменатели для сравнения.

### Причина (d): кандидат в блоке (7 шагов, link=True)
Нужный объект среди кандидатов блока: **2/7** (P07 `Irrational`, P37 `BL`); это равно маршруту «по тексту шага» из SYMBOLS_report (2/7), маршрут «по таблице» там 0/7. Промахи: GaugeGroup, SMCharges, SMRHN, LineInCubicPerm (x2). Кандидаты BM25 шумные (confidence low/medium у большинства), поэтому они помечены «не гарантия» и стоят последними.

### 10 шагов с идиомами (блок целиком не приведён, показаны элементы-идиомы и типы)
Всего шагов с идиомой в блоке: 55/181. Точность детектора идиом ~53 % (IDIOMS_report), т.е. часть подсказок ложная.

**rehearsal P02** (1353 симв.): «One generation of fermions qL:(2,3)_q, lL:(2,1)_l, uR:(1,3)_u, dR:(1,3)_d, eR:(1,1)_x with arbitrary real hype»
- [idiom, p1, idioms@chars 91-100] «arbitrary» [for_all_implicit,rigorous] шаблон ∀ x : X, P x -- область X из таблицы символов (ℚ или ℝ или ℤ) | явно: тип и область X; граничные случаи (x = 0, x ≠ 0) | ри
- [definition, p3, symbols@L99] l: −3q
- [definition, p3, symbols@L105] q: 1 and look
- [definition, p3, symbols@L43] q: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…
- [definition, p3, symbols@L43] l: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…
- [definition, p3, symbols@L43] u: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…

**rehearsal P09** (1444 симв.): «Well known [7-10]: solutions of (1),(2),(3) are exactly (4) q=l=x=0,u=-d and (5) x=2l=-3(u+d)=-6q, u-d=±6q»
- [idiom, p1, idioms@chars 11-17] «[7-10]» [eq_reference,needs_assumption] шаблон (h_ref : Statement_ref) -- imported_premise или зависимость depends_on; с точной формулировкой (eq-id из таблицы символов)
- [equation, p3, symbols@L47] (1): 2q − u − d = 0 and 3q + l = 0
- [equation, p3, symbols@L50] (2): 6q 3 + 2l3 − 3u3 − 3d3 − x3 = 0
- [equation, p3, symbols@L59] (3): 6q + 2l − 3(u + d) − x = 0
- [equation, p3, symbols@L63] (4): q = l = x = 0 and u = −d
- [equation, p3, symbols@L67] (5): x = 2l = −3(u + d) = −6q and u − d = ±6q
- [definition, p3, symbols@L99] l: −3q
- [definition, p3, symbols@L105] q: 1 and look
- [definition, p3, symbols@L43] q: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…

**rehearsal P13** (731 симв.): «Hence every integer solution of (1),(2) satisfies the gravitational condition (3): U(1) (integer charges) is s»
- [idiom, p1, idioms@chars 0-5] «Hence» [it_follows,rigorous] шаблон theorem step (h₁ : Pᵢ) (h₂ : Pⱼ) : Q -- явные зависимости depends_on как гипотезы | явно: полный список предыдущих утверждений; из ко
- [equation, p3, symbols@L47] (1): 2q − u − d = 0 and 3q + l = 0
- [equation, p3, symbols@L50] (2): 6q 3 + 2l3 − 3u3 − 3d3 − x3 = 0
- [equation, p3, symbols@L59] (3): 6q + 2l − 3(u + d) − x = 0

**rehearsal P14** (651 симв.): «Ramanujan constructed the first consistent 4d chiral gauge theory from his hospital bed in Putney, with a mixe»
- [idiom, p1, idioms@chars 140-144] «[18]» [eq_reference,needs_assumption] шаблон (h_ref : Statement_ref) -- imported_premise или зависимость depends_on; с точной формулировкой (eq-id из таблицы символов) |
- [definition, p3, symbols@L43] d: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…

**rehearsal P15** (393 симв.): «Footnote [18]: 1729 = 1^3+12^3 = 9^3+10^3»
- [idiom, p1, idioms@chars 9-13] «[18]» [eq_reference,needs_assumption] шаблон (h_ref : Statement_ref) -- imported_premise или зависимость depends_on; с точной формулировкой (eq-id из таблицы символов) |

**rehearsal P17** (900 симв.): «Therefore u - d is even and we can write u - d = 2y»
- [idiom, p1, idioms@chars 0-9] «Therefore» [it_follows,rigorous] шаблон theorem step (h₁ : Pᵢ) (h₂ : Pⱼ) : Q -- явные зависимости depends_on как гипотезы | явно: полный список предыдущих утверждений; и
- [definition, p3, symbols@L43] u: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…
- [definition, p3, symbols@L43] d: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…

**rehearsal P23** (1564 симв.): «Since (6) is homogeneous, w.l.o.g. rescale q = 1 and look for rational solutions of (7): x^3 + 18y^2 + 54 = 0»
- [idiom, p1, idioms@chars 26-33] «w.l.o.g» [wlog,needs_assumption] шаблон (h_red : ∀ x, ∃ g ∈ G, P x ↔ P (g • x) ∧ Q (g • x)) -- редукция явной гипотезой; затем доказать для Q-случая | явно: группа/преоб
- [equation, p3, symbols@L101] (6): x3 + 18qy 2 + 54q 3 = 0
- [equation, p3, symbols@L108] (7): x3 + 18y 2 + 54 = 0 x, y ∈ Q
- [definition, p3, symbols@L99] l: −3q
- [definition, p3, symbols@L105] q: 1 and look
- [definition, p3, symbols@L43] q: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…
- [definition, p3, symbols@L43] l: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…
- [definition, p3, symbols@L43] x: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…

**rehearsal P26** (761 симв.): «(implicit) every rational solution (x,y) of (7) is of the form above for some rational v,w with v+w != 0»
- [idiom, p1, idioms@chars 69-77] «for some» [exists_wlo,rigorous] шаблон ∃ x : X, P x -- ∃! для единственности; область X явно | явно: область X; единственность (если подразумевается); ограничения на x (
- [equation, p3, symbols@L108] (7): x3 + 18y 2 + 54 = 0 x, y ∈ Q
- [definition, p3, symbols@L43] x: The resulting quantum field theory is consistent only if the hypercharges {q, l, u, d, x}, each of which is a real number, are constrained to obey three anomaly condi…

**rehearsal P27** (501 симв.): «A non-trivial rational solution of (8) would imply a non-trivial integer solution of v^3 + w^3 = z^3»
- [idiom, p1, idioms@chars 2-13] «non-trivial» [cases_trivial_excluded,rigorous] шаблон (h_nt : x ≠ 0) -- или ∃ i, x i ≠ 0; в ∃-утверждениях добавить ∧ x ≠ 0 | явно: явное условие нетривиальности; опреде
- [equation, p3, symbols@L117] (8): v 3 + w3 = 1

**rehearsal P28** (755 симв.): «There are no non-trivial integer solutions of v^3 + w^3 = z^3 (Euler [19], Fermat n=3)»
- [idiom, p1, idioms@chars 13-24] «non-trivial» [cases_trivial_excluded,rigorous] шаблон (h_nt : x ≠ 0) -- или ∃ i, x i ≠ 0; в ∃-утверждениях добавить ∧ x ≠ 0 | явно: явное условие нетривиальности; опреде
- [idiom, p1, idioms@chars 69-73] «[19]» [eq_reference,needs_assumption] шаблон (h_ref : Statement_ref) -- imported_premise или зависимость depends_on; с точной формулировкой (eq-id из таблицы символов) |

## Оговорки
- Эффекта на качество перевода не измерено: модель не вызывалась. Измерено только покрытие и размер блока. Гипотеза «подсказки снижают долю ошибок» остаётся непроверенной (нужен перевод с блоком и без, на Kaggle/модели).
- Эталон «нужный объект» назначен вручную одним оценщиком; пересечение с набором, на котором строились шаблоны таблицы, возможно (dev).
- Блок не проверяет подсказки на корректность: таблица построена из pdftotext (двухколоночный текст ломает тела формул), словарь знаков берётся по большинству голосов.
- Блок из definition-записей шумный: 282 элемента definition на 112 шагов, именно они первыми обрезаются; приоритет внутри p3 пока по порядку сборки (совпадение по символу), не по релевантности.
- Адаптеры (LAS-046) не реализованы: только текстовая подсказка при знаке `-`. Подсказка сработала в 8 из 181 шагов, то есть конвенции знаков редки на dev.
- Кандидаты Lean требуют дамп деклараций (DEFAULT_DUMP во временной папке; иначе `lean_cache/sample_decls.jsonl`), поэтому в `b2_payload` по умолчанию `link=False`.
- Запуск измерения: `python3 hints_eval.py WORKDIR` (без `-I`: sympy в пользовательском site-packages).
