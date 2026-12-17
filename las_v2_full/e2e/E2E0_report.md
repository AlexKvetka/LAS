# E2E-0: первый сквозной прогон B1 -> B2 -> B0 (кейс 20years)

Вход B1: `e1_splitter/blind_steps.yaml` (48 шагов). B2: одна модель (claude-sonnet) + пакет определений `definitions_pack.md` (только def/structure PhysLib TwoHDM, commit 6231fbb). B0: Kaggle [kaggle-user-3], `run_e2.py`, один запуск, `out/out/results.json`. Кандидаты: `candidates_e2e0.json` (генератор `gen_candidates.py`). Эталон (inputs.yaml, v2_steps, alignment и т.д.) не читался.
Доказательств нет (B4 не реализован): статуса `proved` нет; `translated_ok` = формулировка прошла тайпчек, `uses_sorry:true` для всех.

## Таблица по шагам
| id | kind | статус | примечание / первая строка ошибки |
|---|---|---|---|
| S01 | imported_premise | not_formalized | imported_premise (принимается как посылка) |
| S02 | imported_premise | not_formalized | imported_premise (принимается как посылка) |
| S03 | definition | translated_ok |  |
| S04 | definition | translated_ok |  |
| S05 | definition | translated_ok |  |
| S06 | reduction | translated_ok |  |
| S07 | necessity | translated_ok |  |
| S08 | sufficiency | translated_ok |  |
| S09 | sufficiency | translated_ok |  |
| S10 | compactness | translated_ok |  |
| S11 | case | translated_ok |  |
| S12 | case | translated_ok |  |
| S13 | case | translated_ok |  |
| S14 | case | translated_ok |  |
| S15 | definition | translated_ok |  |
| S16 | lemma | translated_ok |  |
| S17 | lemma | translated_ok |  |
| S18 | definition | translated_ok |  |
| S19 | lemma | translated_ok |  |
| S20 | case | translated_ok |  |
| S21 | case | translated_ok |  |
| S22 | case | assumed_obvious | 'Clearly these arguments work similarly' (R6) - принято как истинное, MVP1 |
| S23 | case | translated_ok |  |
| S24 | reduction | translated_ok |  |
| S25 | sufficiency | not_formalized | Theorem 1 (итоговая теорема): вне покрытия по условию прогона |
| S26 | necessity | not_formalized | Theorem 1 (итоговая теорема): вне покрытия по условию прогона |
| S27 | case | translated_ok |  |
| S28 | definition | translated_ok |  |
| S29 | lemma | translated_ok |  |
| S30 | lemma | translated_ok |  |
| S31 | sufficiency | translated_ok |  |
| S32 | sufficiency | not_formalized | Theorem 1 (итоговая теорема): вне покрытия по условию прогона |
| S33 | case | not_formalized | Theorem 1 (итоговая теорема): вне покрытия по условию прогона |
| S34 | necessity | not_formalized | Theorem 1 (итоговая теорема): вне покрытия по условию прогона |
| S35 | lemma | not_formalized | Theorem 1 (итоговая теорема): вне покрытия по условию прогона |
| S36 | definition | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S37 | reduction | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S38 | reduction | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S39 | definition | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S40 | necessity | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S41 | sufficiency | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S42 | reduction | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S43 | sufficiency | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S44 | reduction | not_formalized | вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете |
| S45 | imported_premise | not_formalized | imported_premise (сверка с [9], внешний источник) |
| S46 | lemma | translated_ok |  |
| S47 | lemma | not_formalized | нужна новая математика: действие SO(3) на PotentialParameters в PhysLib не определено |
| S48 | lemma | translated_ok |  |

- not_formalized: 19/48 = 40%
- translated_ok: 28/48 = 58%
- assumed_obvious: 1/48 = 2%

## Честная интерпретация
- 28 из 28 отправленных формулировок прошли тайпчек с первой попытки; ошибок нет, поэтому раздела «5 самых показательных ошибок» в прямом смысле нет. Это НЕ означает 58% верных переводов: тайпчек проверяет только синтаксис/типы, не верность. Ниже 5 показательных проблем верности (самооценка, не проверено вторым источником).
- Доля `not_formalized` (40%) в основном задана решением по охвату: 6 шагов Theorem 1 (S25,S26,S32-S35) и 9 шагов Gunion-приложения (S36-S44) исключены по условию, 3 imported_premise, 1 (S47) по существу (нет действия SO(3)).

## 5 показательных проблем (верность, а не тайпчек)
1. S26, S34 (и S25, S32 в not_formalized): импликация «∃ u_i: f(u_i)<0 ⇒ ∃k: J4(k)<0» требует, что каждый u_i реализуется стационарной точкой; в пакете нет ни множества I, ни f, ни g, поэтому пришлось встраивать их в формулировки явными формулами для диагонального E (теряется общность на недиагональное E; basis change S47 не формализован).
2. S24/S48: включение {J4|stat} ⊆ f(I) формализовано через `∃ I : Finset ℝ`, это тривиально истинно при I = образ (конечность стационарных значений не гарантируется): формулировка слишком слабая и фактически не несёт смысла «|I|≤10». Нужна I как явно заданное множество.
3. S04/S06/S09: «V = K0·J2 + K0²·J4» формализовано через гипотезу `k a = gramVector (inr a)/K0`; реализуемость (S01, imported) подразумевается, но для S06 эквивалентность верна лишь при допущении S46. Зависимость между шагами теряется.
4. S05, S28: «определения» превращены в тавтологии/равенства (S05: `PotentialIsStable ↔ ∃c...` это rfl; Strong/Weak/Marginal (4.4)-(4.6) в виде определений не оформлены). Определение-шаг не имеет естественного вида «теоремы».
5. S10 и стационарность: градиент J4 записан явно как 2η+2Ek (и множитель Лагранжа u), а не через `fderiv`; верность градиента не проверяется системой.

## Что менять в блоках
B1 (разбиватель): (a) явно помечать, какие шаги определения (def) а не утверждения, и давать им отдельный вид (подстановка в пакет, а не `theorem`); (b) добавить в схему поле `needs_defs` (какие объекты f,g,I,E,η нужны), чтобы B2 заранее знал, чего нет в пакете; (c) шаги «Theorem 1» разбивать на импликации по пунктам (i)-(iii) отдельно, а не как «sufficiency/necessity» с общим текстом; (d) поле `obvious: true` для «Clearly/similarly» (S22) вместо чтения из risk.
B2 (формулировки): (a) расширить пакет определений вспомогательными def (матрица E, вектор η, f, g, I, Strong/Weak/Marginal) и `abbrev`, иначе формулировки раздуваются (см. генератор, 6-8 КБ на шаг); (b) требовать вместе с формулировкой контроль нетривиальности (отрицание/контрпример, проверка что тип не пуст/не вакуумен); (c) для def-шагов поддержать вид `def`/`abbrev` вместо `theorem`.
B0 (тайпчек): (a) ядро не кеширует сборку: весь прогон занял ~14 мин, из них основная часть накладные расходы сборки; сделать кеш oleans (датасет); (b) добавить второй уровень проверки: `example : ¬ stmt` и `decide`/`simp` на вырожденных P (0), чтобы ловить вакуумные и тривиальные формулировки; (c) отдавать в results.json warnings (unused variables, linter), сейчас они не видны.
