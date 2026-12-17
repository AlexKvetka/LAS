# Входы и выходы блоков LAS

Пути в отчёте и JSONL заданы относительно LAS, `/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2`. Восемь строк JSONL соответствуют восьми блокам. `n` указывает объём конкретного набора. «нет» означает отсутствие подтверждённого артефакта или числа в просмотренных источниках. Результаты E2, E3, E2E0, Faithfulness, LAS-06 и P-test приведены с собственными знаменателями.

Библиотека даёт независимые определения, леммы и контрпримеры. Статус Lean относится к формальному утверждению. Сопоставление формулы с текстом статьи требует самостоятельной смысловой проверки. Метрики E1 считают согласие со сравнительным разбиением Claude.

## Разбиение на шаги

**Вход** — PDF фиксированной версии или извлечённый текст, диапазон и правила R1–R8.

**Выход** — YAML steps[]: id, kind, text_span, claim, depends_on, implicit, risk. Отдельно записаны обязательства покрытия.

**Пример `S08`**. Направление достаточности (4.4) сопоставлено с S08_suf в сравнительной разметке. `e1_splitter/blind_steps.yaml`, `e1_splitter/alignment.csv`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | нет | нет | нет |
| Claude Sonnet | E1, §4–4.1 20years, 48 шагов, 84 строки сравнения | 77/84 при full+partial, precision 47/48, при отдельном строгом выравнивании 71/84 и 48/48. Строгое выравнивание выполнено Sonnet. Шапка blind_steps не содержит точной версии разбивателя, класс модели указан в ALIGN_INDEPENDENT. | `e1_splitter/blind_steps.yaml`, `e1_splitter/E1_alignment_report.md`, `e1_splitter/ALIGN_INDEPENDENT.md` |
| Codex | нет | нет | нет |
| ATF-8B | нет | нет | нет |
| StepFun-7B | нет | нет | нет |
| Qwen | нет | нет | нет |
| Haiku | нет | нет | нет |
| Инструменты и прочие источники | Сравнительное разбиение 20years, 84 шага | разметка шагов по R1–R13, метрика её качества: нет. Файл прямо указывает авторство Claude, конкретная версия: нет. | `../20years/v2_steps.yaml` |
| Инструменты и прочие источники | E2E1, Lohitsiri–Tong, 28 шагов | разбиение по R1–R15, независимая метрика: нет. Точная модель для B1 в отчёте прямо не указана. | `e2e1/E2E1_report.md`, `e2e1/harness2_case2/tasks.json` |

## Таблица обозначений и контекст

**Вход** — Шаг с формулами, локальный фрагмент статьи, версия PhysLib и выбранные модули.

**Выход** — Имена и типы Lean, соответствия символам статьи, сигнатуры и docstring, import/open, ссылки на пакеты в contexts.

**Пример `ctx_reduced / D03_J`**. J2/J4 сопоставлены с massTermReduced/quarticTermReduced, k имеет тип EuclideanSpace ℝ (Fin 3). `e2/inputs.yaml`, `e2e/definitions_pack.md`, `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | Библиотечный словарь 2HDM, 2 имени в примере | библиотечные определения, точность сопоставления с символами: нет | `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean` |
| Claude Sonnet | нет | нет | нет |
| Codex | LAS-06, сверка входов v0 → v1, 23 входа: 19 Allanach и 4 20years | построчная сверка, для S06_nec_C убран контекст, раскрывавший вывод, точность словаря: нет | `las06_article_packet/stepfun_source_review.md`, `las06_article_packet/stepfun_inputs_v1.jsonl` |
| ATF-8B | нет | нет | нет |
| StepFun-7B | нет | нет | нет |
| Qwen | нет | нет | нет |
| Haiku | нет | нет | нет |
| Инструменты и прочие источники | E2E0 2HDM, 1 пакет, 3 модуля | состав пакета, аудит качества: нет. Docstring stabilityCounterExample содержит подсказку о контрпримере. Автор пакета в файле явно не указан. | `e2e/definitions_pack.md` |
| Инструменты и прочие источники | Автосборка 2HDM, 15 объявлений из 3 файлов | 15 извлечено, 85 пропущено при разборе, 1 исключено по маркеру имени | `e2e/pack_2HDM_auto.md` |
| Инструменты и прочие источники | E3, проверка использования контекста, 8 шагов на модель и условие | имена PhysLib с пакетом: Sonnet 8/8, Haiku 8/8, без пакета Haiku 0/8. Измерено использование словаря в переводе. | `e2e/pack_usage_check.md`, `e2/E3_report.md` |
| Инструменты и прочие источники | E2E1, автопакет аномалий, 61 объявление из 5 файлов | сигнатуры, 43 теоремы пропущены. В пакете есть параметризация из шага статьи, поэтому слепота этого шага нарушена. | `e2e1/pack_anomaly_auto.md`, `e2e1/E2E1_report.md` |

## Перевод в Lean

**Вход** — YAML steps[] с paper_quote/claim и contexts, meta.prelude, для StepFun v1 входная запись JSONL с prompt.

**Выход** — JSON[] с step_id, model и lean_statement (тип Prop, возможно с биндами), пустая строка фиксирует сбой извлечения.

**Пример `S08_suf`**. Тест перевода направления C(P) → PotentialIsStable P. StepFun записал ↔. `e2/inputs_blind.yaml`, `e2/candidates_sonnet.json`, `e2/candidates_run2.json`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | PhysLib: определение стабильности, 1 привязка | раскрытие PotentialIsStable, доля эталонных переводов: нет. Кандидатная таблица ref_lean содержит 8 целей. У неё смешанное происхождение: библиотечные определения/леммы, реконструкция S02, диагностика D03 и буквальный перевод ложного S08. | `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`, `e2/inputs.yaml` |
| Claude Sonnet | E2 с пакетом, 8 шагов | непустых 8/8, верных по архивному сравнению 7/8 | `e2/candidates_sonnet.json`, `e2/E2_run2_report.md` |
| Claude Sonnet | E3 без пакета, 8 шагов | верных по архивному сравнению 0/8 | `e2/candidates_nopack_sonnet.json`, `e2/E3_report.md` |
| Claude Sonnet | E2E0, 20years, 48 шагов на входе, 28 Lean-записей | 28 translated_ok, 19 not_formalized, 1 assumed_obvious | `e2e/candidates_e2e0.json`, `e2e/E2E0_report.md` |
| Claude Sonnet | E2E1, Lohitsiri–Tong, 28 шагов | 25 translated_ok, 2 imported_premise, 1 assumed_obvious | `e2e1/E2E1_report.md`, `e2e1/harness2_case2/tasks.json` |
| Codex | LAS-06, входы v1, 23 записи | проверены по первоисточникам, целевые Lean-типы взяты из архива, слепых переводов Codex: нет | `las06_article_packet/stepfun_inputs_v1.jsonl`, `las06_article_packet/stepfun_source_review.md` |
| ATF-8B | E2 с пакетом, 8 шагов | непустых 7/8, верных по архивному сравнению 6/8 | `e2/candidates_atf.json`, `e2/E2_run2_report.md` |
| StepFun-7B | E2 с пакетом, 8 шагов | непустых 8/8, верных по архивному сравнению 4/8 | `e2/candidates_stepfun.json`, `e2/E2_run2_report.md` |
| Qwen | нет | нет | нет |
| Haiku | E2 с пакетом, 8 шагов | непустых 8/8, верных по архивному сравнению 7/8 | `e2/candidates_haiku.json`, `e2/E2_run2_report.md` |
| Haiku | E3 без пакета, 8 шагов | верных по архивному сравнению 0/8 | `e2/candidates_nopack_haiku.json`, `e2/E3_report.md` |
| Инструменты и прочие источники | LAS-06, архивные цели, 39 Allanach | 19 целей отобраны после смысловой сверки | `las06_article_packet/allanach_train_seed.jsonl`, `las06_article_packet/training_seed.md` |
| Инструменты и прочие источники | LAS-06, аудит E2, 8 строк 20years | сохранены оригиналы, исправления и свидетельства | `las06_article_packet/20years_audit.json` |

## Проверка типов

**Вход** — Prelude + тип кандидата в сгенерированном .lean, версия Lean/PhysLib, заглушка sorry для цели.

**Выход** — JSON[]: step_id, model, elaborates, errors[], uses_sorry и rc (если записан). Исполнитель проверки — Lean.

**Пример `S03`**. elaborates=true, rc=0, uses_sorry=true. `e2e/candidates_e2e0.json`, `e2e/out/out/results.json`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | E2, библиотечный контроль, 1 цель определения | библиотечное объявление, архивный Lean подтвердил раскрытие D01_stable | `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`, `lean_cache/harness2_out/out/results.json` |
| Claude Sonnet | E2 с пакетом, 8 шагов | typecheck 8/8 | `e2/run1_out/out/results.json` |
| Claude Sonnet | E3 без пакета, 8 шагов | typecheck 0/8 | `e2/run3_out/out/results.json` |
| Claude Sonnet | E2E0, 28 отправленных формулировок | typecheck 28/28, uses_sorry=true у всех | `e2e/out/out/results.json`, `e2e/E2E0_report.md` |
| Claude Sonnet | E2E1, первый проход, 27 переводимых шагов | 22/27 typecheck до правок | `e2e1/E2E1_report.md`, `e2e1/out1/out/results.json` |
| Codex | нет | нет | нет |
| ATF-8B | E2 с пакетом, 8 шагов | typecheck 6/8 | `e2/run2_out/out/results.json` |
| StepFun-7B | E2 с пакетом, 8 шагов | typecheck 6/8 | `e2/run2_out/out/results.json` |
| Qwen | нет | нет | нет |
| Haiku | E2 с пакетом, 8 шагов | typecheck 8/8 | `e2/run1_out/out/results.json` |
| Haiku | E3 без пакета, 8 шагов | typecheck 8/8 | `e2/run3_out/out/results.json` |
| Инструменты и прочие источники | Faithfulness case 1, 28 оригиналов и 8 искажений | 28/28 и 8/8 | `faithfulness_case1/lean_out/out/results.json`, `faithfulness_case1/REPORT.md` |
| Инструменты и прочие источники | P, round-trip, 1392 декларации | 1092/1392 | `article_plan_2026_12/data/roundtrip.json` |
| Инструменты и прочие источники | P, порчи, 2243 порчи | 1660/2243 прошли typecheck | `article_plan_2026_12/data/results.json.gz`, `article_plan_2026_12/out/INDEPENDENT_AUDIT.md` |
| Инструменты и прочие источники | LAS-06, маятник, 1 цель + 1 контроль знака с тем же доказательством | проверка цель+доказательство: rc=0 для цели, rc=1 для контроля | `las06_article_packet/pendulum/report.json`, `las06_article_packet/pendulum/logs/ArticleEnergy.exit`, `las06_article_packet/pendulum/logs/NegativeControl.exit` |

## Проверка смысла

**Вход** — Текстовый якорь и claim, Lean-тип, связанные определения, опционально ref_lean или внешний ключ.

**Выход** — Вердикт faithful/иной с reason/confidence либо результат доказательства ↔, решения судьи P-test yes/no/unsure.

**Пример `I01 → S08`**. Sonnet вынес faithful для буквального перевода достаточности (4.4). Истинность формального утверждения проверяется на стадии доказательства. `faithfulness_case1/items.json`, `faithfulness_case1/KEY.json`, `faithfulness_case1/review_B.json`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | ProofNetVerif, 20 dev, 200 test (100+100) | архивные метки, запуск test: нет. Внешний набор для проверки судьи. Независимая предметная разметка физических шагов 20years: нет. | `article_plan_2026_12/data/pnv_dev_key.json`, `article_plan_2026_12/data/pnv_test_key.json` |
| Claude Sonnet | E2 с пакетом, проверка ↔, 8 типизированных из 8 | доказано 7/8. Сравнение с ref_lean E2. Неудача тактики сама по себе не доказывает различие. | `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md` |
| Claude Sonnet | E3 без пакета, 8 шагов | архивная смысловая оценка 0/8 | `e2/E3_report.md`, `e2/candidates_nopack_sonnet.json` |
| Claude Sonnet | Faithfulness case 1, 28 оригиналов и 8 искажений | Sonnet принял 21/28, заметил 8/8. Оригинал и искажение видны вместе. | `faithfulness_case1/review_B.json`, `faithfulness_case1/REPORT.md` |
| Claude Sonnet | P-test, PhysLib, 100 оригиналов и 100 порч | принято порч / отвергнуто оригиналов / unsure порчи и оригиналы: B0 7/1/1 и 1, обвинитель 8/1/0 и 0. Метки порч шумные, часть преобразований может сохранять смысл. | `article_plan_2026_12/runs/p_test_b0.jsonl`, `article_plan_2026_12/runs/p_test_prosecutor.jsonl`, `article_plan_2026_12/out/RESULTS_P.md` |
| Claude Sonnet | ProofNetVerif dev, 20 | 19/20 | `article_plan_2026_12/runs/pnv_dev_b0.jsonl`, `article_plan_2026_12/STATUS.md` |
| Codex | LAS-06, StepFun v1, 23 входа | построчная сверка смысла, области и направления, внешняя экспертная метрика: нет | `las06_article_packet/stepfun_source_review.md` |
| Codex | P-test, независимый пересчёт, 200 ответов на режим | B0 и обвинитель по 91 полной паре, M1 89/100, McNemar B0–M1 p=0,5. Пересчёт существующих ответов Sonnet. | `article_plan_2026_12/out/INDEPENDENT_AUDIT.md`, `article_plan_2026_12/audit_p.py` |
| ATF-8B | E2 с пакетом, проверка ↔, 6 типизированных из 8 | доказано 6/6. Сравнение с ref_lean E2. Неудача тактики сама по себе не доказывает различие. | `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md` |
| StepFun-7B | E2 с пакетом, проверка ↔, 6 типизированных из 8 | доказано 4/6. Сравнение с ref_lean E2. Неудача тактики сама по себе не доказывает различие. | `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md` |
| Qwen | нет | нет | нет |
| Haiku | E2 с пакетом, проверка ↔, 8 типизированных из 8 | доказано 7/8. Сравнение с ref_lean E2. Неудача тактики сама по себе не доказывает различие. | `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md` |
| Haiku | E3 без пакета, 8 шагов | архивная смысловая оценка 0/8 | `e2/E3_report.md`, `e2/candidates_nopack_haiku.json` |
| Инструменты и прочие источники | Faithfulness case 1, 28 оригиналов и 8 искажений | Opus 22/28, оба приняли 20/28, оба заметили 8/8, согласие 89%, κ=0,70 | `faithfulness_case1/review_A.json`, `faithfulness_case1/review_B.json`, `faithfulness_case1/REPORT.md` |
| Инструменты и прочие источники | D2, детерминированные проверки, 20 исходных утверждений, 55 порч | 0/55 порч пойманы, las_exec неприменим | `article_plan_2026_12/out/D2.json`, `article_plan_2026_12/out/D2.md` |
| Инструменты и прочие источники | LAS-06, Euler, 1 переход | модельная сверка ранней версии, независимая экспертная метрика: нет. После сверки добавлена гипотеза о временной регулярности. | `las06_article_packet/euler_report.json`, `semantic_review_2026_12_05/independent_review.md` |

## Поиск посылок

**Вход** — Текст шага или имя + Lean-тип теоремы, роли искомых посылок, корпус деклараций и опционально граф/ограничение видимости.

**Выход** — JSON с запросом, хешем корпуса и ранжированным top-k (rank, name, module), для оценки — показатели по набору.

**Пример `released_from_rest_energy`**. Лемма energy_conservation_of_equationOfMotion на ранге 14 среди 12 693 деклараций. Запрос и нужная лемма были известны заранее. `las06_article_packet/pendulum/b3.json`, `las06_article_packet/pendulum/report.json`, `../../../external/physkg_v3/physlib/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | Маятник, 1 лемма | библиотечная посылка проверена применением в Lean | `../../../external/physkg_v3/physlib/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean`, `las06_article_packet/pendulum/ArticleEnergy.lean` |
| Независимый эталон | PhysLib 89365c8, 8666 запросов v2/v3, отдельно 1061 held Walk | списки элаборированных ссылок для вычисления recall | `dataset/decls_physlib_89365c8.jsonl.gz` |
| Claude Sonnet | нет | нет | нет |
| Codex | нет | нет | нет |
| ATF-8B | нет | нет | нет |
| StepFun-7B | нет | нет | нет |
| Qwen | нет | нет | нет |
| Haiku | нет | нет | нет |
| Инструменты и прочие источники | Маятник, лексический поиск, 1 запрос | ранг 14 | `las06_article_packet/pendulum/b3.json` |
| Инструменты и прочие источники | PhysLib v2, 8666 теорем | recall@10: BM25 0,215, лексический граф 0,315, частота 0,352 | `benchmark_protocol/graph_v2_results.json` |
| Инструменты и прочие источники | PhysLib v3, 8666 теорем | recall@10: BM25 0,215, лексический граф 0,318, частота 0,352, лексический + частота 0,392 | `benchmark_protocol/graph_v3_results.json` |
| Инструменты и прочие источники | Walk held, 1061 теорема | recall@50: BM25 0,751, BM25 + обход вверх/вниз 0,868 | `benchmark_protocol/graph_walk_held.json`, `benchmark_protocol/GRAPH_WALK_RESULTS.md` |

## Доказательство

**Вход** — Элаборируемая цель или её отрицание, import/open, выбранные леммы и предыдущие проверенные шаги.

**Выход** — Lean proof term или тактики, архив машинной проверки с ok/errors/axioms, состояние proved_generated, closed_by_library, refuted или unproven.

**Пример `REFUTE_S08`**. Sonnet+lookup применил библиотечный контрпример. Lean принял отрицание буквальной достаточности (4.4), только стандартные аксиомы. `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md`, `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | E2, библиотечные свидетельства, 8 задач применения | 5 положительных целей закрыты, 1 отрицание доказано, 2 не закрыты. Sonnet+lookup подготовил задания для Lean. Библиотека даёт независимое свидетельство формальной цели. | `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`, `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md` |
| Независимый эталон | Маятник, 1 библиотечный результат | энергия с заданными начальными условиями | `../../../external/physkg_v3/physlib/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean`, `las06_article_packet/pendulum/ArticleEnergy.lean` |
| Claude Sonnet | E2 Sonnet+lookup, 8 задач | 5 закрытий, 1 опровержение, 2 незакрытых | `lean_cache/harness2_out/out/results.json`, `e2/E2_equiv_prove_report.md` |
| Claude Sonnet | B4-2, 20years, 8 шагов, 9 строк с альтернативой для S07 | 5 generated + 1 с библиотечным конъюнктом, 1 библиотечная альтернатива к S07, 1 refuted, 1 unproven | `e2/b42_proofs.json`, `e2/B4_2_report.md`, `lean_cache/b42_r1/out/results.json`, `lean_cache/b42_r2/out/results.json` |
| Codex | нет | нет | нет |
| ATF-8B | нет | нет | нет |
| StepFun-7B | нет | нет | нет |
| Qwen | нет | нет | нет |
| Haiku | нет | нет | нет |
| Инструменты и прочие источники | B4-1, портфель тактик, 28 шагов | 1/28 автоматически, S02 — отдельный ремонт | `e2/B4_1_report.md` |
| Инструменты и прочие источники | LAS-06, маятник, 1 цель + 1 контроль знака | доказательство принято, контроль дал незакрытую цель | `las06_article_packet/pendulum/ArticleEnergy.lean`, `las06_article_packet/pendulum/NegativeControl.lean`, `las06_article_packet/pendulum/logs/ArticleEnergy.stdout`, `las06_article_packet/pendulum/logs/NegativeControl.stderr` |
| Инструменты и прочие источники | LAS-06, Allanach, 39 архивных успехов Lean, 19 экспортированных целей | в JSONL сохранены proof, axioms и formal_evidence, доля успехов среди всех попыток: нет | `las06_article_packet/allanach_train_seed.jsonl`, `las06_article_packet/training_seed.md` |
| Инструменты и прочие источники | E2E1, Lohitsiri–Tong, 28 шагов | 22/28 проверены в ядре, из них 2 закрыты библиотекой. Доказательства готовились с участием сильной модели. | `e2e1/E2E1_report.md`, `e2e1/out1/out/results.json`, `e2e1/out2/out/results.json`, `e2e1/out3/out/results.json` |
| Инструменты и прочие источники | LAS-06, Euler, 1 формальный переход | архивное Lean-свидетельство с явными гипотезами | `las06_article_packet/euler_report.json`, `physlib_vorticity_bridge_2026_12_05/bridge.stdout` |

## Итоговый вердикт

**Вход** — ID и якорь статьи, статус покрытия, смысловая проверка, библиотечное свидетельство или Lean-лог для цели/отрицания.

**Выход** — Статус по шагу и основание, в сравнительном YAML verdict/basis/why, в LAS-06 classification/verification/evidence. Политика отказа отдельно нужна для целой статьи.

**Пример `S08_suf / REFUTE_S08`**. В архиве refuted, формальное основание — машинно принятое отрицание. Для маятника при независимой оценке unknown в README указан abstain. `las06_article_packet/20years_audit.json`, `lean_cache/harness2_out/out/results.json`, `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`.

| Исполнитель | Набор и n | Результат или метрика | Файлы |
|---|---|---|---|
| Независимый эталон | PhysLib, 20years (4.4), 1 формальное опровержение | библиотечный контрпример, Lean подтверждает отрицание, экспертного итогового вердикта по всей статье: нет | `../../../external/physkg_v3/physlib/Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean`, `lean_cache/harness2_out/out/results.json` |
| Claude Sonnet | B4-2, вердикты формальных задач, 8 шагов | S27 refuted, S10 unproven, закрытые цели в доказательственном отчёте. Полный итог по статьям отсутствует. В E2E0 статусы фиксируют покрытие и typecheck. | `e2/b42_proofs.json`, `e2/B4_2_report.md`, `lean_cache/b42_r1/out/results.json`, `lean_cache/b42_r2/out/results.json` |
| Claude Sonnet | E2 Sonnet+lookup, 1 опровержение | REFUTE_S08 ok=true | `lean_cache/harness2_out/out/results.json` |
| Codex | LAS-06, сверка области 20years, 8 строк аудита, проверка источника в v1 только для 4 целей 20years | сохранён статус refuted для S08_suf, итоговый автоматический вердикт Codex: нет. Историческое опровержение подтверждено Lean, файл фиксирует источник и свидетельства. | `las06_article_packet/20years_audit.json`, `las06_article_packet/stepfun_source_review.md` |
| ATF-8B | нет | нет | нет |
| StepFun-7B | нет | нет | нет |
| Qwen | нет | нет | нет |
| Haiku | нет | нет | нет |
| Инструменты и прочие источники | Маятник, development, 1 шаг | abstain из-за independent_review=unknown | `las06_article_packet/pendulum/README.md`, `las06_article_packet/pendulum/report.json` |
| Инструменты и прочие источники | Сравнительный разбор 20years Claude, 84 шага | пошаговые verdict/basis/why, экспертная метрика: нет. Точный вариант Claude: нет. | `../20years/v2_steps.yaml` |
| Инструменты и прочие источники | P-test, составное решение M1, 100 оригиналов и 100 порч | 5 принятых порч, 1 отвергнутый оригинал, unsure 5 среди порч и 1 среди оригиналов. Два ответа Sonnet агрегированы правилом M1. Это вердикт о соответствии пары, без вывода по статье. | `article_plan_2026_12/out/results_P.json`, `article_plan_2026_12/m1.py` |

## Пустые клетки и что нужно для заполнения

Достаточно архивных ответов или прогона базовых моделей при наличии разрешения, локальных детерминированных проверок и экспертной разметки. Обучение для перечисленных проверок не требуется.

### Разбиение на шаги

- **Независимый эталон** — Физику независимо разбить тот же фрагмент, согласовать правила гранулярности и выровнять шаги.
- **Codex, ATF-8B, StepFun-7B, Qwen, Haiku** — Сохранить слепое разбиение того же фрагмента и метрики по экспертной разметке.

### Таблица обозначений и контекст

- **Claude Sonnet, ATF-8B, StepFun-7B, Qwen, Haiku** — Попросить модель подготовить собственную таблицу символов для тех же шагов. Сопоставить с экспертной таблицей по именам, типам и области условий.
- Для независимого эталона нужна экспертная сверка всей связи статья ↔ PhysLib. Для Codex нужна метрика по этой разметке.

### Перевод в Lean

- **Qwen** — Сохранить ответы базового Qwen на те же 8 слепых входов с указанием версии и оценить на тех же правилах.
- Нужен самостоятельный слепой прогон Codex. Для независимого эталона нужны проверенные экспертами типы на фиксированной выборке. Входы StepFun v1 не подтверждают запуск модели.

### Проверка типов

- **Codex** — Сохранить независимые переводы Codex и прогнать тот же Lean-харнесс.
- **Qwen** — Сохранить переводы базового Qwen и прогнать тот же Lean-харнесс.
- Для оценки самой проверки типов нужна контрольная батарея известных принимаемых и отвергаемых формулировок.

### Проверка смысла

- **Qwen** — Оценить ответы базового Qwen на том же наборе смысловых пар по зафиксированному протоколу.
- Для 28 физических переводов требуется независимая предметная оценка. Для Codex, ATF, StepFun и Haiku нет отдельной оценки этих моделей в роли судьи. Их переводы E2 проверялись Lean.

### Поиск посылок

- **Claude Sonnet, Codex, ATF-8B, StepFun-7B, Qwen, Haiku** — Зафиксировать корпус и доступные импорты, сохранить top-k исполнителя на одних и тех же запросах, сверить recall с ключом посылок.
- Для шагов статей нужен экспертный набор допустимых посылок по каждому ID. Ручной выбор из top-20 маятника не атрибутирован конкретной модели.

### Доказательство

- **Codex, ATF-8B, StepFun-7B, Qwen, Haiku** — На фиксированных целях и одном доступном списке лемм сохранить proof каждого исполнителя и прогнать Lean с аудитом аксиом.

### Итоговый вердикт

- **ATF-8B, StepFun-7B, Qwen, Haiku** — Связать переводы, смысл, proof/refutation и отказы по одним ID, применить общую политику вердикта и сверить с экспертными решениями.
- Для всех исполнителей нужен протокол итогового решения по статье с условиями proved/refuted/abstain и независимая разметка для проверки.
