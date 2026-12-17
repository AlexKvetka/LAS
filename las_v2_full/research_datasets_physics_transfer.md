---
type: research-survey
date: 2026-11-19
snapshot: 2026-11-19 (страницы открыты в этот день; звёзды, версии, статусы — на эту дату)
topic: открытые датасеты и бенчмарки (текст↔Lean, доказательства, ошибки, физика) и перенос математика→физика
related: [research_math_autoformalizers, autoformalizers.csv, study/README, LAS_v2_goal_and_design]
catalog: datasets.csv (та же таблица в машиночитаемом виде)
status: черновик; всё, что не стояло на открытой странице, помечено «not stated» или ⚠️
---

# Датасеты и перенос математика → физика (дополнение к обзору автоформализаторов)

Связано с: [[research_math_autoformalizers]] (57 систем, §7 — первичный список бенчмарков), [[LAS_v2_goal_and_design]]. Здесь **не повторяется** то, что уже есть в §7 того обзора; добавлено: карточки HF/GitHub с размерами и лицензиями «как написано», новые наборы, числа по переносу на физику.

**Как читать пометки.** Цифры и цитаты лицензий взяты с открытой страницы (карточка HF, README GitHub, страница arXiv) в день снимка. «Дословно» = текст из README/карточки. `ABS` = только страница arXiv (абстракт), PDF/HTML-текст полностью не читал. ⚠️ = не подтверждено страницей или два источника расходятся. Лицензия **статьи** (CC BY) ≠ лицензия **данных**: везде, где у данных лицензии на странице не было, так и написано.

## 0. Короткий вывод

1. **Пар «текст ↔ Lean» для математики очень много и они открыты** (Herald 580K, FineLeanCorpus 509K, NuminaMath-LEAN 104K, StepFun-Formalizer-Training 188K, Lean Workbook): лицензии Apache-2.0, всё лежит на HF. **Пар для физики практически нет**: FormalPhysics (215 строк, CC-BY-4.0) — единственный открытый набор «текст физики ↔ Lean» с нормальной лицензией, и сами авторы пишут, что он для *оценки*, а не для дообучения.
2. **Доказательства из статей → Lean**: открытого обучающего набора «статья → шаги → Lean» нет. Ближайшее: Herald_proofs (44.6K пар «НЯ-доказательство ↔ Lean» из Mathlib), RLMEval (613 теорем из 6 blueprint-проектов, лучшая модель 10.3%), LiveLeanTriathlon (blueprint + Lean, доказательства убраны).
3. **Ошибочные доказательства**: для физики готового бенчмарка нет. Ближайшие: Skepthical-benchmark (15 астрофизических статей, 177 внедрённых ошибок, данные CC-BY-4.0), SPOT (91 реальная ошибка, 10 областей, метаданные CC-BY-4.0), ArxivMathGradingBench (100 мат. статей; лицензия не указана). Все — на естественном языке, не в Lean.
4. **LeanPhysBench (200 задач) для нас закрыт**: README дословно запрещает обучать, дообучать и *оценивать* ИИ. Не берём. Берём вместо него **FormalPhysics** (215, CC-BY-4.0) и **AxQM** (1019 задач КМ, Apache-2.0, решения скрыты, репозиторий заархивирован 07.11.2026).
5. **Лучший найденный приём переноса — определения в контексте**: в Lean4PHYS добавление PhysLib в промпт подняло Claude-Sonnet-4 с 2.0% до 34.5%, Gemini-2.5-pro с 7.5% до 39.5% (pass@16). Это дёшево и делается за дни.
6. **Второй приём — компилятор + поиск + проверка в цикле**: Ax-Prover (Sonnet 4 + lean-lsp-mcp) получил 96% на 134 задачах КМ против 40% у чистого Sonnet 4. В FormalScience агентный цикл поднял GPT-OSS-20B с 4.5% до 31% компилируемости, а простая «самопочинка по ошибке» ничего не дала.
7. **Дообучение на физике даёт мало и пока слабо проверено**: PhysProver (5541 пример) — +2.4 п.п. на тесте PhysLean (34.0%→36.4%); набор данных не выложен ⚠️.
8. **Компилируется ≠ верно**: Kimina-7B даёт 51.5% компилируемости на FormalPhysics, но FormalScience описывает «схлопывание обозначений» (>75% доказательств по КМ) и подмену объектов скалярами.
9. **Главный пробел**: нет ни одного открытого набора «физическая статья → ошибочное/верное доказательство → Lean». Его придётся собирать самим (внедрение ошибок по каталогу Skepthical + перевод в Lean на Physlib).
10. **В MVP за дни**: (а) определения Physlib в контексте + поиск по докстрингам; (б) цикл компиляции с категоризацией ошибок; (в) оценка на FormalPhysics + AxQM-подмножестве; (г) 20–50 своих физических шагов с внедрёнными ошибками. Дообучение — после, если (а)–(в) покажут потолок.

## 1. Вопрос 1 — данные

### 1.1 Пары «формулировка ↔ Lean» (математика)

| Набор | Размер | Формат / поля | Лицензия (как на странице) | Версия Lean | Физика | Годность |
|---|---|---|---|---|---|---|
| [Herald_statements](https://huggingface.co/datasets/FrenzyMath/Herald_statements) | 579 883 строки, 133 МБ | parquet: `id`, `informal_statement`, `formal_statement` | «apache-2.0» | Lean v4.11.0 (по карточке) | нет | обучение/дообучение: да, но версия старая |
| [FineLeanCorpus](https://huggingface.co/datasets/m-a-p/FineLeanCorpus) | ≈509K строк, 8.26 ГБ | parquet: `statement`, `lean_code`, `compile_result`, `eval_reasons`, `difficulty`, `domain`, `source` | «Apache-2.0 license»; «users should follow the licenses of referenced source datasets» | not stated | нет | да; ручная выборка 79.19% точности (по карточке) |
| [NuminaMath-LEAN](https://huggingface.co/datasets/AI-MO/NuminaMath-LEAN) | 104 155 строк, 78.4 МБ | parquet: `problem`, `formal_statement`, `formal_ground_truth`, `formal_proof`, `author`, `rl_data` | «The dataset is available under the Apache License, Version 2.0.» | mathlib v4.15.0 | нет | да; «some formal statements may be inaccurate» |
| [StepFun-Formalizer-Training](https://huggingface.co/datasets/stepfun-ai/StepFun-Formalizer-Training) | 188 411 строк, 43.7 МБ | parquet: `messages` (чат: system/user/assistant) | «The datasets are released under the Apache License (Version 2.0).» | 4.15.0 по поиску ⚠️ | нет | да, формат уже под SFT |
| [Numina-ATF](https://huggingface.co/datasets/Buchilaguo/Numina-ATF) | «750K synthetic formal statements» (README GitHub) | карточку HF открыть не удалось (HTTP 401) ⚠️ | код и модели: «This project is licensed under the MIT License.»; лицензия данных на карточке не проверена ⚠️ | 4.15 в статье | нет | кандидат; проверить карточку в Kaggle-ноутбуке |
| [Lean-Workbook](https://huggingface.co/datasets/InternLM/Lean-Workbook) | в README 57 231 (Workbook) и 82 893 (Plus); вьюер 25.2K строк, 99 МБ | parquet: `natural_language_statement`, `formal_statement`, `status`, `tactic`… | «apache-2.0» на карточке (⚠️ в прошлом обзоре стояло CC BY-NC-ND 4.0 со страницы статьи: лицензии статьи и данных расходятся, перечитать перед использованием) | not stated | нет | да, математика |
| [ProofNet#](https://huggingface.co/datasets/PAug/ProofNetSharp) | 371 (valid 185, test 186) | parquet: `nl_statement`, `nl_proof`, `lean4_formalization` | тег `mit` (текст не приведён) | not stated | нет | оценка математического перевода (контроль) |
| [mathlib_informal_v4.16.0](https://huggingface.co/datasets/FrenzyMath/mathlib_informal_v4.16.0/tree/main) | один файл data.jsonl ≈204 МБ | JSONL; Mathlib-объявления с НЯ-описанием | не открывал ⚠️ | 4.16.0 | нет | образец «докстринг ↔ объявление» для нашей физической версии |

### 1.2 Доказательства: НЯ ↔ Lean, шаги, blueprint

| Набор | Размер | Формат | Лицензия | Годность |
|---|---|---|---|---|
| [Herald_proofs](https://huggingface.co/datasets/FrenzyMath/Herald_proofs) | 44.6K строк | parquet: `formal_theorem`, `informal_theorem`, `formal_proof`, `informal_proof`, `commented_proof`, `header` | «apache-2.0» | единственное найденное с НЯ-доказательствами Mathlib и комментированным Lean-доказательством; для обучения шага «НЯ → Lean-доказательство»; ⚠️ в образце многие `formal_proof` = `by sorry` |
| [RLMEval](https://github.com/augustepoiroux/RLMEval) (arXiv [2510.25427](https://arxiv.org/abs/2510.25427)) | 613 теорем, 6 blueprint-проектов | собирается скриптом `extract_benchmark.py` (нужны GITHUB_ACCESS_TOKEN, OPENAI_API_KEY) | репозиторий: «Apache-2.0 license»; текст не показан | оценка «исследовательской» математики; лучшая модель 10.3% (абстракт) |
| [LiveLeanTriathlon](https://github.com/project-numina/LeanTriathlon) | число теорем на странице не указано (110 по стороннему описанию ⚠️) | Lean 4 + LaTeX blueprint | «All software is licensed under the Apache License, Version 2.0 (Apache-2.0).»; внешний контент: CC BY-SA 4.0 (Wikipedia, MathOverflow), GFDL (Stacks), «arXiv material follows each paper's license» | формат «текст блока + Lean-формулировка»; доказательства убраны «to avoid data leakage» |
| CoSProver (Chain of States, arXiv [2512.10317](https://arxiv.org/abs/2512.10317)) | not stated | — | статья CC BY 4.0; ссылок на данные нет | `ABS`; идея «цепочка состояний следует НЯ-аргументу» полезна для нашего B1→B4, данных нет |
| [D_3k](https://huggingface.co/datasets/LukeBailey181Pub/D_3k) (автор PF+BV) | 3 323 строки, 491 КБ | parquet: `header`, `theorem` | не указана (README пуст) | только формулировки Lean, смысла для обучения мало |

### 1.3 Ошибочные доказательства и поиск ошибок

| Набор | Область | Размер | Лицензия | Что в нём | Годность |
|---|---|---|---|---|---|
| [ArxivMathGradingBench](https://huggingface.co/datasets/LukeBailey181Pub/ArxivMathGradingBench) | математика arXiv | 100 строк (45.6 КБ) | на карточке **не указана** | `arxiv_id`, `category`, `comments`, `Location of Error` (например «Theorem 19»); PDF не включены, `download_arxiv_pdfs.py` качает с arXiv | оценка поиска ошибок; лицензию уточнить у авторов; в репозитории PF файла LICENSE нет |
| [FirstProofGradingBench](https://huggingface.co/datasets/LukeBailey181Pub/FirstProofGradingBench) | математика (First Proof) | 16 пар, 24 ошибки (README) | не открывал карточку ⚠️ | эталонные причины ошибок из отчётов рецензентов | как выше |
| [skepthical-benchmark](https://github.com/inigozubeldia/skepthical-benchmark) (arXiv [2611.17052](https://arxiv.org/abs/2611.17052)) | **астрофизика** (15 статей astro-ph, 22.04.2026) и ML (15 статей) | 357 внедрённых ошибок (177 астро), на статью 1 чистая + 3 испорченные копии | данные «CC-BY-4.0», код MIT (README); «papers remain under their authors' arXiv licences» | JSON-каталог внедрений по версиям, логи судей, скрипты; **тексты статей не включены** | **самое близкое к нашей задаче**: физика + внедрённые ошибки + 4 типа (общие, математика, численные, цитаты) × 3 тяжести; тексты скачать самим с arXiv |
| [SPOT-MetaData](https://huggingface.co/datasets/amphora/SPOT-MetaData) (arXiv [2505.11855](https://arxiv.org/abs/2505.11855)) | 10 научных областей, реальные ошибки | 91 строка (83 статьи), 26.8 КБ | «cc-by-4.0»; README: «released under the CC-BY-4.0 license» | только метаданные и аннотации; «no paper PDFs or parsed content are included here»; парсинг в отдельном `amphora/SPOT` | реальные ошибки (equation/proof — 37 из 91 по статье); доля физики не указана ⚠️ |
| [FLAWS](https://github.com/xasayi/FLAWS) (arXiv [2511.21843](https://arxiv.org/abs/2511.21843)) | ML (ICML 2025) | 713 пар (448 Gemini-2.5-Pro, 265 GPT-5) | GitHub: ссылка на MIT, текст не показан; для данных на HF не указано | LaTeX-статьи с внедрённой ошибкой; скачать с `xasayi/FLAWS` | метод внедрения полезен; домен не физика |
| [ProofBench](https://huggingface.co/datasets/wenjiema02/ProofBench) | олимпиады | 435 решений, 145 задач | «This dataset is released under the MIT License.» | `expert_rating` 0–7, `marking_scheme`, `model_solution` | калибровка судьи; не физика, не статьи |
| [Hard2Verify](https://huggingface.co/datasets/Salesforce/Hard2Verify) | олимпиады | 200 строк | `cc-by-nc-4.0`; «should not be used to develop competing products»; «for research purposes only» | пошаговые метки + индекс первой ошибки; данные зашифрованы, `decrypt_sample` | только для оценки в учёбе, не коммерция; PF просит не выкладывать расшифрованную версию публично |
| PRISM-Physics (arXiv [2510.03185](https://arxiv.org/abs/2510.03185)) | физика, процесс решения как DAG формул | число задач на странице не указано `ABS` | CC BY-NC-SA 4.0 (страница статьи) | проверка эквивалентности формул без LLM | идея DAG формул полезна; данные не проверял ⚠️ |

**Вывод по (в).** Бенчмарка «физическая статья с ошибкой в доказательстве + шаги + Lean» нет. Skepthical — лучший старт для собственного набора: можно взять каталог внедрённых ошибок и их типы, но числа по физике из статьи таковы: лучшая структурированная система находит 70.6% внедрённых ошибок в астрофизике, а часть ошибок «математики» ловится лучше всего (GPT-5.5 structured 75.6%), при этом флаги «математика» дают много ложных срабатываний (в 30% случаев судья сочёл флаг ложным на астрофизике, 67% на ML). Эти цифры из частично прочитанной страницы ⚠️ (прочитано 100 000 из 164 525 символов).

### 1.4 Физика

| Набор | Что именно | Размер | Формат | Лицензия (дословно) | Для нас |
|---|---|---|---|---|---|
| **Physlib** ([leanprover-community/physlib](https://github.com/leanprover-community/physlib)) | библиотека; ядро Physlib + PhyslibAlpha + QuantumInfo | число файлов/теорем на странице не указано; 3 892 коммита, 841★, 230 форков | Lean 4, значок Lean v4.35.0 | «Apache-2.0 license» (текст не показан) | **база**; требования к докстрингам: «each definition and each module should carry physics-based documentation», выдержанность не подтверждена. Страница physlib.io/Stats вернула 404 |
| [Physlib cuVS](https://huggingface.co/datasets/DongyangChen/physlib-cuvs) | готовый векторный индекс по ≈12K «информализованным» объявлениям Physlib | ≈230 МБ | `cuvs_index.bin`, `metadata.pkl`, `texts.pkl` | Apache-2.0 | индекс эмбеддингов Qwen3-Embedding-8B (4096 измерений); исходников Physlib и сырых текстов нет; чем информализовали — не указано; пригоден как ориентир или готовый поиск, нужен GPU под эмбеддер |
| **Lean4PHYS: LeanPhysBench + PhysLib(L4P)** ([GitHub](https://github.com/ShirleyLIYuxin/Lean4PHYS), arXiv [2510.26094](https://arxiv.org/abs/2510.26094)) | 200 формулировок: 104 университетских + 96 олимпиадных (62 лёгких, 34 тяжёлых) | 200 | папка `LeanPhysBench`, `eval/` | PhysLib: «Apache-2.0»; LeanPhysBench: «CC BY-NC 4.0»; **«the dataset may not be used to train, fine-tune, or evaluate any machine learning or AI models, regardless of whether the use is commercial or non-commercial.»** | **нельзя** ни обучать, ни оценивать. Использовать можно только числа из статьи как справку. Библиотека PhysLib(L4P) под Apache-2.0 охватывает 7 базовых единиц и 6 разделов, детально реализована только механика (по тексту статьи) |
| [FormalPhysics (HF)](https://huggingface.co/datasets/jmeadows17/FormalPhysics) / [formal-science](https://github.com/jmeadows17/formal-science) | вопрос-ответ по физике (в основном КМ и ЭМ) с Lean-ответами | 215 строк (v2; 200 в статье), 760 КБ | json/parquet: `question`, `answer` (LaTeX), `formal_answer` (Lean 4) | HF: «cc-by-4.0». GitHub: файла LICENSE нет, лицензия кода не указана | **берём для оценки**. Lean toolchain `leanprover/lean4:v4.24.0-rc1` (у нас v4.35 — нужна проверка совместимости ⚠️) |
| [AxQM](https://github.com/Axiomatic-AI/AxQM) (arXiv [2609.05157](https://arxiv.org/abs/2609.05157)) | задачи по Nielsen&Chuang (конечномерная КМ) | 1 019 задач из 479 пунктов; сложность: 158 очень малых, 324 малых, 280 средних, 190 больших, 67 очень больших | Lean-утверждения с `sorry`; `bench/manifest.json`, `task-difficulty.csv`, `task-dependencies.csv`; ветки `independent`, `dependency-order` | «Apache License, Version 2.0», `NOTICE` обязателен при распространении; решения закрыты: «We hold private a reference solution library» | **оценка прувера**, не формализатора: утверждения уже в Lean. Свой форк Mathlib (commit `e560e3ad`), версия Lean не указана; репозиторий заархивирован 07.11.2026 |
| QuantumTheorems (из Ax-Prover, arXiv [2510.12787](https://arxiv.org/abs/2510.12787)) | 134 задачи по КМ | 134 | Lean, `sorry` | ссылок на данные и лицензии на странице не нашёл ⚠️ | оценочный контекст; скачать, видимо, нельзя |
| PHYX-AF (MMFormalizer, arXiv [2601.03017](https://arxiv.org/abs/2601.03017)) `ABS` | мультимодальные физические сцены + геометрия | 115 примеров | not stated | страница: CC BY-NC-SA 4.0 для статьи; для данных не указана | мультимодальность, нам не подходит |
| PhysLeanData (PhysProver, arXiv [2601.15737](https://arxiv.org/abs/2601.15737)) | 2 933 лемм из PhysLean + 2 608 синтетических гипотез = 5 541; тест 250 | 5 541 | JSON с промптами | **не опубликован**: страница GitHub даёт только модель [HanningZhang/PhysProver-7B](https://huggingface.co/HanningZhang/PhysProver-7B) и скрипты, лицензия не указана ⚠️ | рецепт воспроизводим сами (§2.3) |

**Расхождение имён.** `PhysLib` (Lean4PHYS) и `Physlib` (leanprover-community, бывш. PhysLean/HepLean) — разные проекты; в таблице разделены.

### 1.5 Как получить на Kaggle без локального диска

Все HF-наборы — parquet, десятки–сотни МБ (кроме FineLeanCorpus 8.26 ГБ и mathlib_informal ≈204 МБ). Готовых Kaggle-копий не нашёл (поиск `kaggle.com/datasets` ничего не вернул). Путь, который у нас уже используется (скилл `kaggle-remote-worker`): скрипт-ядро с включённым интернетом; внутри `huggingface_hub.snapshot_download(repo_id, repo_type="dataset", local_dir="/kaggle/working/ds")` или `git clone --single-branch --branch independent https://github.com/Axiomatic-AI/AxQM`. ⚠️ Требования Kaggle к интернету в ядре на этой странице не проверялись. Для FineLeanCorpus брать нужные файлы выборочно (`allow_patterns`), а не весь набор. Токен HF, если потребуется, класть в Kaggle Secrets, не в скрипт.

## 2. Вопрос 2 — перенос математика → физика

### 2.1 Что показали работы (числа)

| Работа | Что сделали | Числа | Статус чтения |
|---|---|---|---|
| Lean4PHYS ([2510.26094](https://arxiv.org/abs/2510.26094)) | 200 задач; модели с PhysLib в контексте и без | лучший математический прувер DeepSeek-Prover-V2-7B 16% (абстракт); Claude-Sonnet-4 с PhysLib 34.5%, без 2.0%; Gemini-2.5-pro 39.5% и 7.5%; Goedel-Prover-V2-8B 13.0% и 10.0% (pass@16, таблица 1); PhysLib даёт в среднем +11.75% (абстракт) | таблица прочитана; в тексте 40.50% против 39.50% в таблице: ⚠️ расхождение; строка Qwen3-8B в таблице выглядит перепутанной ⚠️ |
| FormalScience ([2604.23002](https://arxiv.org/abs/2604.23002), ACL 2026) | 200 (215) задач физики; нулевой выстрел, самопочинка по ошибке, агентный цикл, человек в петле | нулевой выстрел, компилируемость: Kimina-7B 51.5%, DeepSeek-Prover-7B 13.0%, GPT-5.1 14.5%, GPT-OSS-20B 4.5%; самопочинка: Kimina 23.0%, GPT-OSS-20B 7.5%; агентный: GPT-OSS-20B 31.0% (судья верности FQ/LP/MC ≈73%), Qwen3-Sonnet-14B 52.0% но FQ 1.0%; человек + GPT-5.1/Claude-4.5: 100% и ≈72–73% | HTML открыт, но разделы прочитаны через сводку страницы ⚠️ |
| Ax-Prover ([2510.12787](https://arxiv.org/abs/2510.12787)) | мультиагент Orchestrator/Prover/Verifier + lean-lsp-mcp; QuantumTheorems | pass@1 Ax-Prover 96% (100% лёгкие, 92% средние), DS-Prover 61%, Kimina 57%, Sonnet 4 один 40% | прочитано 100K из 120K символов |
| PhysProver ([2601.15737](https://arxiv.org/abs/2601.15737)) | RLVR (GRPO) от DeepSeek-Prover-V2-7B на 5 541 примере PhysLean | pass@16 на тесте PhysLean 34.0%→36.4% (+2.4); классика 54.9%→58.8%, частицы/струны 23.9%→26.9%, относительность 37.7%→39.3%, КТП 25.4%→26.8%; miniF2F 68.4%→69.7% (167→170 из 244); 8×H200, ≈8 часов | прочитано 100K из 102K символов |
| AxQM ([2609.05157](https://arxiv.org/abs/2609.05157)) `ABS` | 1 019 задач КМ | результатов моделей на странице нет | — |
| Lean for Science (Chojecki, [PDF](https://www.ulam.ai/research/lean-science.pdf)) | **позиционная статья**: «сначала математика, потом перенос», предлагает бенчмарк SciAF | экспериментов и чисел нет (текст прочитан pdftotext, ≈7.5K слов; поиск по тексту) | без измерений переноса |
| Bobbin и др. ([2210.12150](https://arxiv.org/abs/2210.12150)) `ABS` | ручная формализация химической физики (Ленгмюр, BET, газовые законы) в Lean | без LLM; в процессе пришлось добавить математические ограничения, которых не было в оригинале | отдельно: проверка опубликованного вывода выявляет скрытые допущения |

Для химии, инженерии и теоретической CS я **не нашёл** работ, где математический автоформализатор измерили или дообучили на этих доменах (один поисковый запрос; ограниченный поиск ⚠️). Ближайшее — Bobbin (химфизика, без ИИ) и позиционный текст.

### 2.2 Типы ошибок на физике (что именно ломается)

| Тип | Источник и число | Что делать |
|---|---|---|
| Нет определений в Mathlib (единицы, bra/ket, наблюдаемые, плотности) | Lean4PHYS: «struggle to transfer ... new definitions such as the unit system»; Ax-Prover: определения QT отсутствуют в Mathlib, это вредит DS-Prover и Kimina; FormalScience: в Mathlib нет векторного анализа и нотации Дирака | подавать определения Physlib в контекст; расширить Physlib недостающим |
| «Схлопывание обозначений» (notational collapse) | FormalScience: больше 75% доказательств КМ | явный словарь обозначений шага (B1) и проверка, что в Lean остались те же объекты, а не скаляры |
| Подъём абстракции | ≈25% FormalPhysics | сверка типов объектов с исходным текстом |
| Подмена стратегии доказательства | ≈33% | сравнение зависимостей шагов (граф) с НЯ |
| Неявные посылки | ≈25% (лишь ≈2% без других дрейфов) | выписывать посылки шага (формат PF) |
| Придуманные несуществующие леммы | PhysProver: базовая модель «hallucinated non-existent lemmas» (один пример) | поиск лемм (loogle/LeanSearch), запрет имён вне индекса |
| Контекст длиннее (КТП на ≈1/3) | PhysProver | обрезка и приоритизация контекста |
| Формально верно, физически другое | FormalScience: «perfect formal validity» у человеческой версии, но семантика отдельно; у Qwen3-Sonnet-14B компилируемость 52% при FQ 1.0% | не считать компиляцию успехом; нужен критик верности (в LAS уже есть) |

Системного разбора с частотами у Lean4PHYS и PhysProver нет (одиночные примеры).

### 2.3 Что помогло (и что нет)

| Приём | Эффект (число) | Источник | Усилие в MVP |
|---|---|---|---|
| Определения/библиотека в контексте | Sonnet-4 2.0%→34.5%, Gemini-2.5-pro 7.5%→39.5%; у математических 7–8B провера +2…+3 п.п. | Lean4PHYS | часы–1 день (скрипт сборки контекста из Physlib) |
| Инструменты Lean (диагностика, цели, loogle, leansearch) вокруг сильной LLM | Sonnet 4: 40%→96% (Ax-Prover) | Ax-Prover | 1–2 дня; готовый lean-lsp-mcp |
| Агентный цикл: категоризация ошибок, перегенерация структурных, «патч-агент» для семантики | GPT-OSS-20B 4.5%→31.0% | FormalScience | 2–3 дня |
| Простая самопочинка по тексту ошибки | без выигрыша, расход токенов ≈2× | FormalScience | не делать в одиночку |
| RL-дообучение на докстринг-леммах Physlib + синтетические гипотезы | +2.4 п.п. pass@16 в домене, +1.3 п.п. miniF2F; 8×H200, ≈8 ч | PhysProver | недели и GPU, на Kaggle T4/P100 не помещается ⚠️ |
| Обратный перевод Lean→текст как синтетика | на мате: качество данных важнее объёма; число — eval loss GPT-2 124M на ProofNet (полный Mathlib4-набор GPT-4: 3.12 при 75.18 у базовой), разных моделей и не физики | Lean-ing on Quality ([2502.15795](https://arxiv.org/abs/2502.15795)); Herald, Lean Workbook | прямого эффекта на физике нет ⚠️ |
| Человек в петле | компилируемость 100% | FormalScience | для эталона 20–50 шагов |

### 2.4 Практические выводы для MVP «за дни»

1. **День 1–2.** Сборщик контекста: по обозначениям шага достать из Physlib определения и сигнатуры (grep/loogle по `lake exe`), положить в промпт B2. Проверка: A/B на 20 задачах FormalPhysics (без/с определениями), метрика — компиляция и BEq/оценка судьи. Ожидаемый порядок эффекта по Lean4PHYS: десятки п.п., но на других задачах и другой библиотеке ⚠️.
2. **День 2–3.** Цикл «компиляция → категория ошибки (синтаксис / нет имени / тип / семантика) → перегенерация или патч»; готовый образец — FormalScience (`github.com/jmeadows17/formal-science`, лицензия кода не указана ⚠️, поэтому брать идею, не код).
3. **День 3–4.** Поиск: либо готовый индекс physlib-cuVS (Apache-2.0, нужен Qwen3-Embedding-8B), либо свой BM25/эмбеддинг по докстрингам Physlib (дешевле, без GPU-эмбеддера на 8B).
4. **День 4–5.** Оценочный набор: FormalPhysics (215) + подмножество AxQM (формулировки уже в Lean, это тест пруверов шагов B4, не переводчиков) + 20–50 своих шагов с внедрёнными ошибками по каталогу Skepthical. LeanPhysBench не запускать (запрет).
5. **Потом.** Собственные пары «докстринг ↔ объявление» из Physlib (по образцу mathlib_informal и PhysLeanData): SFT на LoRA 7–8B возможен на Kaggle, но выигрыш на физике ни одной работой не показан ⚠️ — делать только после пунктов 1–4, как эксперимент.
6. **Не делать в MVP.** Полноценное RL (GRPO), сбор нового бенчмарка физических доказательств целиком, мультимодальный вход.

## 3. Что я не смог подтвердить ⚠️

- Лицензия данных: ArxivMathGradingBench, FirstProofGradingBench, D_3k, Numina-ATF (карточка недоступна по HTTP 401), mathlib_informal, QuantumTheorems, PHYX-AF, PhysLeanData, PhysLib-L4P — не показана или данных нет. Для магистерской (нетоварное использование) CC BY/Apache/MIT без ограничений проблем нет; CC-NC (Hard2Verify, LeanPhysBench, PRISM) — отдельное решение, LeanPhysBench запрещён однозначно.
- Лицензия **текста** Lean4PHYS, Physlib, AxQM, RLMEval показана только названием (Apache-2.0), сам LICENSE не открывал.
- Версия Lean: ни у AxQM, ни у Lean4PHYS не указана; FormalPhysics — v4.24.0-rc1; NuminaMath-LEAN — mathlib v4.15.0; Herald — v4.11.0; наша — v4.35. Совместимость всех физических наборов с нашим тулчейном не проверена.
- Skepthical: страница прочитана на 100K из 164.5K символов; лицензия кода и данных — со слов README, файлы LICENSE-CODE/LICENSE-DATA не открывал.
- FormalScience, Lean4PHYS и Ax-Prover: числа взяты из сводки страницы HTML, а не из собственного чтения таблиц; расхождения отмечены.
- Не искал: данные по «физике в SPOT» (какая доля из 91 ошибки в физике), PRL-Bench (число 17.24% ошибок вывода у GPT-5.4 в HEP — из поисковой выдачи, страницу не открывал), Kaggle-документацию про интернет в ядре.
- Ничего из этого не скачивалось и не запускалось (только карточки и README). Единственный скачанный файл — PDF Lean for Science, прочитан `pdftotext` в каталоге scratchpad.

## 4. Источники (открытые страницы)

HF: [Herald_statements](https://huggingface.co/datasets/FrenzyMath/Herald_statements), [Herald_proofs](https://huggingface.co/datasets/FrenzyMath/Herald_proofs), [FineLeanCorpus](https://huggingface.co/datasets/m-a-p/FineLeanCorpus), [NuminaMath-LEAN](https://huggingface.co/datasets/AI-MO/NuminaMath-LEAN), [StepFun-Formalizer-Training](https://huggingface.co/datasets/stepfun-ai/StepFun-Formalizer-Training), [Lean-Workbook](https://huggingface.co/datasets/InternLM/Lean-Workbook), [ProofNetSharp](https://huggingface.co/datasets/PAug/ProofNetSharp), [FormalPhysics](https://huggingface.co/datasets/jmeadows17/FormalPhysics), [physlib-cuvs](https://huggingface.co/datasets/DongyangChen/physlib-cuvs), [ArxivMathGradingBench](https://huggingface.co/datasets/LukeBailey181Pub/ArxivMathGradingBench), [D_3k](https://huggingface.co/datasets/LukeBailey181Pub/D_3k), [profile LukeBailey181Pub](https://huggingface.co/LukeBailey181Pub/datasets), [ProofBench](https://huggingface.co/datasets/wenjiema02/ProofBench), [SPOT-MetaData](https://huggingface.co/datasets/amphora/SPOT-MetaData), [Hard2Verify](https://huggingface.co/datasets/Salesforce/Hard2Verify).
GitHub: [Lean4PHYS](https://github.com/ShirleyLIYuxin/Lean4PHYS), [physlib](https://github.com/leanprover-community/physlib), [AxQM](https://github.com/Axiomatic-AI/AxQM), [formal-science](https://github.com/jmeadows17/formal-science), [PhysProver](https://github.com/hanningzhang/PhysProver), [pseudo-formalization](https://github.com/Slim205/pseudo-formalization), [skepthical-benchmark](https://github.com/inigozubeldia/skepthical-benchmark), [FLAWS](https://github.com/xasayi/FLAWS), [RLMEval](https://github.com/augustepoiroux/RLMEval), [LeanTriathlon](https://github.com/project-numina/LeanTriathlon), [Autoformalizer-with-Tool-Feedback](https://github.com/qguo-create/Autoformalizer-with-Tool-Feedback).
arXiv: [2510.26094](https://arxiv.org/abs/2510.26094), [2604.23002](https://arxiv.org/abs/2604.23002), [2609.05157](https://arxiv.org/abs/2609.05157), [2510.12787](https://arxiv.org/abs/2510.12787), [2601.15737](https://arxiv.org/abs/2601.15737), [2601.03017](https://arxiv.org/abs/2601.03017), [2611.17052](https://arxiv.org/abs/2611.17052), [2511.21843](https://arxiv.org/abs/2511.21843), [2505.11855](https://arxiv.org/abs/2505.11855), [2510.13888](https://arxiv.org/abs/2510.13888), [2510.25427](https://arxiv.org/abs/2510.25427), [2512.10317](https://arxiv.org/abs/2512.10317), [2502.15795](https://arxiv.org/abs/2502.15795), [2510.03185](https://arxiv.org/abs/2510.03185), [2210.12150](https://arxiv.org/abs/2210.12150), [Lean for Science](https://www.ulam.ai/research/lean-science.pdf).

## Оговорка координатора (2026-11-19)
- Статья **Ax-Prover (arXiv 2510.12787) отозвана arXiv 29.10.2026** (см. `research_math_autoformalizers.md` §4): цифру «40% → 96%» использовать нельзя без перепроверки.
- Результат «определения библиотеки в контексте: 2,0% → 34,5% (pass@16) у Claude-Sonnet-4 на Lean4PHYS» взят из сводки воркера; сам бенчмарк LeanPhysBench запрещает использование для оценки ИИ, поэтому **на нём мы не оцениваем**, а ссылаемся только на опубликованное в статье число ⚠️ (проверить по тексту статьи).
