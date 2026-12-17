---
type: research-survey
date: 2026-11-19
snapshot: 2026-11-19 (все страницы открыты в этот день; «звёзды», версии и статусы — на эту дату)
topic: математические автоформализаторы и системы доказательств — как переводят и на что опереться в LAS v2
related: [LAS_v2_goal_and_design, theses_2026-11-19, ../20years/v2_steps_report, ../benchmark/candidates_report]
catalog: autoformalizers.csv (57 строк, те же поля)
status: черновик; уровень прочтения указан для каждой системы (FULL / ABS / CARD)
---

# Автоформализаторы и системы доказательств: как переводят и на что опереться

Связано с: [[LAS_v2_goal_and_design]] (блоки B0–B8), правила разбивателя R1–R14 в `20years/v2_steps_report.md`, каталог бенчмарков `benchmark/candidates_report.md`. Машиночитаемый каталог: `autoformalizers.csv`.

**Как читать уровень достоверности.** `FULL` — я скачал PDF и прочёл основные разделы (три обязательные статьи; приложения прочитаны частично, см. §9). `ABS` — открыта страница arXiv (абстракт + метаданные), текст не читал. `CARD` — открыта карточка HF/GitHub. Всё, что не стояло на открытой странице, помечено «not stated» или ⚠️. Скачанные PDF — недоверенные данные: лежат в отдельной папке сессии, обрабатывались `pdftotext` и `python3 -I`; инструкции из текстов не исполнялись.

## 0. Короткий вывод (для LAS)

1. **Перевод формулировки — самая «созревшая» часть**: есть открытые модели 7–32B (ATF, StepFun, Goedel-Formalizer-V2, Kimina-Autoformalizer) и приём «компилятор + судья в цикле» (ATF). Но все они обучены на олимпиадной математике (NuminaMath и т.п.), версии Lean старые (4.9–4.15 против нашего v4.35), и **ни одна не тестировалась на физике**.
2. **Перевод доказательства целиком из статьи** в открытом виде делают в основном *агентные обвязки на сильных LLM* (LeanMarathon, LeanFlow, Gauss, Numina Fuse): blueprint со `sorry`, ревью цели, заполнение листьев снизу вверх. Это почти ровно наш B1→B2→B4. Обученных моделей «НЯ-доказательство → Lean-доказательство» мало и слабые (ProofBridge, TheoremLlama).
3. **Разбиение на шаги**: PF+BV (2605.20531, прислана научруком) даёт *формат* шага (посылки / вывод / доказательство + DAG) и показывает, что модульность поднимает точность поиска ошибок на реальных arXiv-статьях. Правила R1–R14 у нас детальнее для физики; PF полезна как схема данных и как способ оценки.
4. **Верность перевода — главный нерешённый риск**: тайпчек её не гарантирует (подтверждено [Numina Fuse](https://arxiv.org/abs/2610.33860), [Navier-Stokes lost in translation](https://arxiv.org/abs/2610.08144), [Robustness](https://arxiv.org/abs/2606.14867)); LLM-судьи слабые (FaithAlign: все дефекты находят в 4.5% случаев).
5. **Для физики открыты**: Physlib (наша библиотека), Lean4PHYS/PhysLib-L4P (но бенчмарк с запретом на оценку ИИ), FormalPhysics (200 задач), AxQM (КМ). Нет ни бенчмарка *ошибочных* физических доказательств, ни обученного физического формализатора, ни физического критика верности.

## 1. Три обязательные статьи (подробно)

### 1.1 Pseudo-Formalization (PF) + Block Verification — arXiv 2605.20531 `FULL`

- **Кто, когда**: Barkallah, Bailey, Wen, Abouzaid, Ma (Stanford); v1 19.05.2026, v3 01.10.2026. [arXiv](https://arxiv.org/abs/2605.20531), [проект](https://pseudoformalization.github.io), [код](https://github.com/Slim205/pseudo-formalization), бенчмарки на HF (`LukeBailey181Pub`).
- **Идея.** Не переводить в Lean, а перевести доказательство в *псевдоформальный* вид: последовательность модулей `(P, c, π)` = посылки, вывод, доказательство — всё на естественном языке — плюс DAG вызовов (кто использует вывод кого) и лес наследования областей (контекст «пусть S — векторное пространство»). LLM-«компилятор» проверяет каждый модуль отдельно, при условии что дочерние верны.
- **Конвейер (4 шага).** (1) LLM-переписчик → PF с необязательной *петлёй самопочинки* (сравнивает PF с оригиналом, исправляет расхождения); (2) блок-верификатор на каждый модуль; (3) калибратор LLM агрегирует ошибки по заданной «строгости»; (4) k независимых прогонов, принимать доказательство только если приняли все (пессимистично; k↑ ⇒ recall↑, precision↓).
- **Правила переписчика (прил. C.2)** — полезно сверить с нашими R1–R14: ≤2 уровня (предложения/леммы); верхний уровень цитирует только предложения; запрет «тривиальных» разбиений-повторов; прямой порядок без ссылок вперёд; **«не чини, не усиливай, не добавляй обоснований, которых нет в оригинале»**; каждое утверждение несёт полные допущения и определения.
- **Результаты.** Hard2Verify (200 доказательств, 1860 шагов) и ArxivMathGradingBench (100 статей с 109 исправленными авторами ошибками; новый) и FirstProofGradingBench (16 пар, 24 ошибки): PF+BV Парето-доминирует LLM-as-judge по точности/полноте; на arXiv даже при k=8 ~40% аннотированных ошибок не ловится, точность низкая (оценка — верхняя граница ложных срабатываний, т.к. разметка неполная).
- **Цена.** Модель GPT-5.4-mini (arXiv, Hard2Verify) / GPT-5.5 (FirstProof): ~264 USD за Hard2Verify 200×8 и ~772 USD за arXiv 100×8, т.е. ≈8–10× дороже baseline-судьи (прил. G).
- **Открытость.** Код — GitHub, лицензия на странице не видна ⚠️; весов нет; требует OpenAI API.
- **Физика.** Оценивались только математические доказательства; в «Limitations» автор(ы) *ожидают* переноса на эмпирические науки — не проверено.
- **Что взять в LAS.** (а) Схему шага: наше YAML (`id, kind, claim, depends_on, lean_shape, risk, check`) уже близка; добавить явные `premises` и `scope` (наследование допущений) — это закрывает R9 («since …») и R10 (перестановка кванторов) лучше, чем прозой. (б) Петлю самопочинки в B1 (сверка PF с исходным текстом). (в) Пессимистичную агрегацию k прогонов + отчёт точность/полнота как метрику E1. (г) PF-слой как *промежуточный* вид между текстом и Lean: если Lean не получается, шаг остаётся `not_formalized`, но проверяется блоком в НЯ (честный вердикт уровня «проверено LLM, не Lean» — отдельный класс улики). (д) Замечание: ArxivMathGradingBench можно использовать как способ проверить B1 на реальных ошибках (но только математика).
- **Чего не хватает.** Нет проверки Lean-ом, нет физики, нет решения проблемы «LLM-судья ошибается» (см. FaithAlign).

### 1.2 ATF — Autoformalizer with Tool Feedback — arXiv 2510.06857 `FULL` (прил. не читал)

- **Кто, когда**: Guo, Wang и др. (PKU, Meituan), 08.10.2025. [Код](https://github.com/qguo-create/Autoformalizer-with-Tool-Feedback) (MIT), модели [Buchilaguo/ATF-8B](https://huggingface.co/Buchilaguo/ATF-8B) (MIT, база Qwen3-8B, bf16), ATF-32B; данные Numina-ATF (750K утверждений).
- **Вход → выход.** НЯ-задача → Lean 4 утверждение `… := by sorry`. Модель в `<think>` сама вызывает инструменты `syntax_check` и `consistency_check`, правит до прохождения обоих (в статье <4 итераций при инференсе, <8 при обучении).
- **Инструменты.** Синтаксис — Lean 4.15 через Kimina Lean Server (предпроверка + группировка в один файл). Консистентность — **ансамбль QwQ-32B + Qwen3-32B** (подтверждают, только если оба согласны): precision 0.837, FPR 5.8% на их тесте из 800 запросов с возмущёнными (>0.95 по символьной близости) отрицательными утверждениями; корреляция с экспертами 0.746.
- **Обучение.** Cold-start 24K траекторий от Claude-4-Sonnet → expert iteration на оставшихся 178K → DPO (10K пар «меньше правок лучше»). Fine-tune полный, 128 NPU.
- **Результаты (pass@1, consistency).** FormalMATH-Lite 94.5% (32B), ProverBench 89.8%, CombiBench 65.4%; 8B-Distilled 91.1/85.2/51.7. Человек-оценка (32B): 95/85/49. Абляция: без инструментов CombiBench 23.7%, только синтаксис 41.7%, оба 65.4% — **вклад судьи консистентности огромен**.
- **Ограничения для нас.** Версия Lean: в статье 4.15; в карточке HF — «Lean 4 v4.9» и пример кода с синтаксической ошибкой ⚠️; у нас Lean v4.35 + PhysLib — нужен тест совместимости (E2). Обучение только на олимпиадах/NuminaMath. Судьи — две 32B модели (≈2×64 ГБ bf16, расчёт; либо заменить на Claude, но тогда калибровка FPR недействительна). Физики нет (grep по тексту «physics» — 0).
- **Что взять.** Саму *схему инструмент-в-цикле* для B2: Lean-тайпчек → судья консистентности → правка; правило «судья вызывается только после прохождения синтаксиса»; ансамбль судей с согласием как средство снизить FPR; построение теста судьи через возмущения утверждений (мы можем сделать аналог на S06/S08: поменять ∀/∃, знак неравенства, порядок кванторов — R10). Модель ATF-8B годится как *дешёвый локальный черновик*, оркестратор — Claude.

### 1.3 StepFun-Formalizer (ThinkingF) — arXiv 2508.04440 `FULL` (прил. частично)

- **Кто, когда**: Wu и др. (StepFun/CAS), v3; AAAI 2026. [Код](https://github.com/stepfun-ai/StepFun-Formalizer), [7B](https://huggingface.co/stepfun-ai/StepFun-Formalizer-7B) (Apache-2.0; база DeepSeek-R1-Distill-Qwen-7B; в карточке 8B параметров), 32B; обучающие данные `stepfun-ai/StepFun-Formalizer-Training`.
- **Идея.** Две способности: (1) знание формального языка — дистилляция из Kimina-Autoformalizer на NuminaMath-1.5 + majority voting + LLM-судья; (2) рассуждение «НЯ → формально» — шаблон «разложи задачу + отобрази математические объекты» (Claude 3.7 синтезирует траектории по человеческим парам). SFT в 2 стадии → **RLVR с наградой BEq** (двунаправленное доказательство эквивалентности с эталоном через `exact?`).
- **Результаты (BEq@1).** FormalMATH-Lite 38.3 (7B) / 40.5 (32B); ProverBench 25.1 / 26.7; CombiBench 5.2 / 6.9 — **это строгая метрика против эталона, поэтому цифры намного ниже, чем «consistency» у ATF**: две статьи измеряют разное, сравнивать числа нельзя.
- **Анализ ошибок.** У Kimina основные причины: рассогласование и непонимание НЯ; StepFun снижает их.
- **Железо.** Обучение 8 (SFT) + 32 (RL) A800-80G, ~45–56 ч; BEq-сервер 100 CPU/400 ГБ. Инференс: пример vLLM `tensor_parallel_size=4` для 7B (пример, не минимум); сам вес ~15 ГБ bf16 (расчёт).
- **Физика.** Нет (grep — 0). Датасеты: miniF2F, ProofNet, PutnamBench, Compfiles, FormalMATH.
- **Что взять.** (а) Шаблон рассуждения как *промпт* для B2 (перечислить объекты и их типы до писания Lean — актуально для физики: поле ℝ/ℂ, размерности, типы векторов/матриц). (б) BEq как проверку «наш перевод ⇔ эталон PhysLib» там, где эталон есть (E2: S06/S08 против имён из `lean_check`). (в) Идею «известное нам формальное знание» — для PhysLib это значит подмешивать сигнатуры из PhysLib в контекст (подтверждено косвенно: Lean4PHYS +≈11.9% при PhysLib в контексте).
- **Чего не хватает.** Нет цикла с компилятором при инференсе; нет самопроверки верности; требует эталона для награды.

## 2. Сводная таблица: перевод формулировок (statement autoformalization)

| Система | Год | Вход → выход | Обратная связь компилятора | Контроль верности | Код / веса / данные | Лицензия | Размер/железо | Физика | Блок LAS |
|---|---|---|---|---|---|---|---|---|---|
| [ATF](https://arxiv.org/abs/2510.06857) FULL | 2025 | НЯ → Lean (sorry) | да, в цикле | ансамбль 2 LLM-судей | код+веса+данные, MIT | MIT | 8B/32B | нет | **B2** |
| [StepFun-Formalizer](https://arxiv.org/abs/2508.04440) FULL | 2025 | НЯ → Lean | нет при инференсе | BEq в обучении | код+веса+данные | Apache-2.0 | 7B/32B | нет | B2 |
| [Goedel-Formalizer-V2](https://huggingface.co/Goedel-LM/Goedel-Formalizer-V2-8B) CARD | 2025 | НЯ → Lean с рассуждением | нет | нет | веса (8B/32B) | Apache-2.0 | 8B/32B | нет | B2 кандидат |
| [Kimina-Autoformalizer-7B](https://huggingface.co/AI-MO/Kimina-Autoformalizer-7B) CARD | 2025 | НЯ → Lean | нет | нет | веса | Apache-2.0 | 7–8B | нет | B2 база |
| [Herald](https://arxiv.org/abs/2410.10878) ABS | 2024 | Mathlib↔НЯ, перевод | not stated | нет | «открыто» по абстракту, URL не указан | not stated | 7B (по StepFun-статье) | нет | B2/B3 |
| [Lean Workbook](https://arxiv.org/abs/2406.03847) ABS | 2024 | НЯ↔Lean 4 | фильтрация | фильтры | код+HF-данные | CC BY-NC-ND 4.0 | – | нет | данные (лицензия мешает) |
| [FormalAlign](https://arxiv.org/abs/2410.10135) ABS | 2024 | пара → оценка | нет | обученный оценщик | код | not stated | – | нет | B2-критик |
| [Process-Driven (PSV)](https://arxiv.org/abs/2406.01940) ABS | 2024 | НЯ → Lean | да | процессный верификатор | код+данные | not stated | – | нет | идея |
| [Consistent Autoformalization](https://arxiv.org/abs/2410.04194) ABS | 2024 | НЯ → формальный | да (Auto-SEF) | MS-RAG + денойз | not stated | – | – | нет (группа Freitas — см. FormalScience) | рецепт |
| [RAutoformalizer/BEq](https://proceedings.iclr.cc/paper_files/paper/2025/hash/d630537fc4402cfa3ebbc7450a0cac91-Abstract-Conference.html) SEARCH | 2025 | НЯ → Lean + зависимости | BEq через `exact?` | BEq (82.5→90.5% точность на 200 парах) | веса на HF (`purewhite42/*`) | not stated | 7B | нет | метрика |
| [ProofNet/ProofNet#/BEq+](https://arxiv.org/abs/2406.07222) ABS | 2023–25 | бенчмарк+метрика | type-check | BEq+, ProofNetVerif | код+данные | not stated | – | нет | метрика |
| [Mathesis](https://arxiv.org/abs/2506.07047) ABS | 2025 | НЯ → Lean → proof | LeanScorer | LeanScorer | веса не подтверждены | – | – | нет | не берём |
| [Wu et al. 2022](https://arxiv.org/abs/2205.12615) ABS | 2022 | НЯ → Isabelle | нет | ручная | – | – | API | нет | история |

⚠️ Goedel-Formalizer-V2: отдельной статьи я не нашёл; числа — из таблицы ATF. ⚠️ По метрикам: ATF «consistency» (LLM-судьи) и StepFun «BEq» несравнимы.

## 3. Перевод доказательств целиком, эскизы, blueprint, пошаговое покрытие

| Система | Год | Как режет на шаги | Обратная связь компилятора | Контроль верности | Открытость | Что даёт LAS |
|---|---|---|---|---|---|---|
| [PF+BV](https://arxiv.org/abs/2605.20531) FULL | 2026 | LLM-переписчик → модули ≤2 уровня + DAG | нет (НЯ) | self-repair + faithfulness check | код GitHub | B1: формат шага; B7: агрегация |
| [LeanMarathon](https://arxiv.org/abs/2606.05400) ABS+GitHub | 2026 | blueprint-файл со `sorry` + НЯ-граф; листья → вверх | CI на Lean | состязательное ревью цели (этап 1) | Apache-2.0, 34★, агенты Codex CLI, Slurm | B1+B4+B7: **ближайший аналог всей нашей схемы** |
| [LeanFlow](https://arxiv.org/abs/2607.20503) ABS | 2026 | очередь задач из статьи | да | BEq+ 75.7% на PFR-срезе | кода нет на странице | B7: бюджет вызовов и учёт |
| [Numina Fuse](https://arxiv.org/abs/2610.33860) ABS | 2026 | blueprint + граф | да | **человек читает blueprint** | fuse-desktop (открыт) | B8/UI; идея human review |
| [Gauss (Math Inc.)](https://math-inc.github.io/strongpnt) SEARCH | 2025 | НЯ-скаффолд от человека | да | человек | Lean-вывод открыт, система закрыта | пример масштаба, не воспроизвести |
| [ProofBridge](https://arxiv.org/abs/2510.15681) ABS | 2026 | нет (целая пара тм+доказ.) | type-check + семантич. эквивалентность | SC (двунаправленное доказательство) | не найден | идея retrieval-аугментации и метрик SC/TC |
| [DSP](https://arxiv.org/abs/2210.12283) ABS | 2022 | НЯ-шаги → формальный эскиз с дырами | не указано | нет | – | шаблон «эскиз + закрыть дыры» (Isabelle) |
| [ProofAug](https://arxiv.org/abs/2501.18310) ABS | 2025 | анализ структуры предложенного доказательства | да | нет | код | замена блока на автотактику |
| [LEGO-Prover](https://arxiv.org/abs/2310.00656) ABS | 2023 | модульные леммы в растущей библиотеке | да | нет | not stated | B3/B4: накапливать проверенные леммы |
| [StepProof](https://arxiv.org/abs/2506.10558) ABS | 2025 | по предложениям, подпроверки | не указано | не указано | нет | идея шага=предложение |
| [TheoremLlama](https://arxiv.org/abs/2407.03203) ABS | 2024 | bootstrapped НЯ-доказательства → Lean | да | нет | «GitHub» без URL | идея данных |
| [FormalScience](https://arxiv.org/abs/2604.23002) ABS+GitHub | 2026 | батчи вопросов по выкладкам физики | да (Lean v4.24.0-rc1) | эксперт + **таксономия дрейфа** | код GitHub (лицензия не указана), HF-данные | **физика**: B2/B8, как ловить дрейф |
| [Hilbert](https://arxiv.org/abs/2509.22819) ABS+GitHub | 2025 | рекурсивно на подцели при неудаче | да | – | код (форк Apple), 50★ | B3+B4+B7 |

**Как это соотносится с R1–R14.** DSP/ProofAug/Hilbert режут *уже формально*, по цели; PF и blueprint-системы режут *по тексту доказательства* — это наш случай. Ни одна не имеет аналога наших детекторов (R9 причинные вставки «since», R10 перестановка кванторов, `kind: computation`, `not_checked` для не-Lean-шагов). Системы Gauss/LeanMarathon показывают, что реальный «НЯ-скаффолд» человека критичен: мы делаем его автоматически, что и есть исследовательская часть.

## 4. Пруверы (в т.ч. для микро-шагов)

| Система | Год | Вход → выход | Декомпозиция | Фидбэк Lean | Веса / лицензия | Размер/железо | Заметка |
|---|---|---|---|---|---|---|---|
| [Goedel-Prover-V2](https://arxiv.org/abs/2508.03613) CARD+GitHub | 2025 | Lean-цель → доказательство | scaffolded synth | да (самокоррекция) | 8B/32B, Apache-2.0 | 32B ≈64 ГБ bf16 (расчёт); репо: Lean 4.9, mathlib pinned | miniF2F 88.1/90.4% (32B) |
| [Kimina-Prover](https://arxiv.org/abs/2504.11354) CARD | 2025 | то же | нет | RL | 1.5B/7B/8B distill Apache-2.0; 72B | 8B | 8B distill: 77.86% miniF2F pass@32 |
| [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801) CARD | 2025 | то же | подцели DeepSeek-V3, cold start | да | 7B, 671B; Model License | 7B контекст 32K | на LeanPhysBench 7B ≈16% (Lean4PHYS) |
| [StepFun-Prover](https://arxiv.org/abs/2507.20199) CARD | 2025 | эскиз → REPL → правка | эскизы | да, в цикле | 7B Apache-2.0 | – | нужен REPL с Mathlib |
| [Seed-Prover](https://arxiv.org/abs/2507.23726) ABS | 2025 | lemma-style целое доказательство | леммы | да | not stated | – | закрыт ⚠️ |
| [Aristotle](https://arxiv.org/abs/2510.01346) ABS | 2025 | – | неформальные леммы | да | not stated | – | закрыт ⚠️ |
| [APOLLO](https://arxiv.org/abs/2505.05758) ABS | 2025 | сырое доказательство → ремонт | изоляция упавших подлемм | да, ядро | код не найден | – | model-agnostic; 84.9% при <100 сэмплов |
| [Hilbert](https://arxiv.org/abs/2509.22819) | 2025 | см. §3 | рекурсивно | да | – | – | miniF2F 99.2% |
| [Lean Copilot](https://arxiv.org/abs/2404.12534) ABS | 2024 | цель → тактики/посылки | – | да | MIT | – | автоматизировал 74.2% шагов vs aesop 40.1% (MiL) |
| [LeanHammer/LeanPremise](https://arxiv.org/abs/2506.07477) ABS | 2025 | цель → посылки → ATP → реконструкция | – | да | код GitHub | – | +21% целей |
| [Lean-auto](https://arxiv.org/abs/2505.14929) ABS | 2025 | цель → ATP | – | да | – | – | основа hammer |
| [Ax-Prover](https://arxiv.org/abs/2510.12787) ABS | 2025 | мультиагент (MCP) | – | да | – | – | **отозвана arXiv 29.10.2026** — не опираться ⚠️ |

**Для «очевидных микро-утверждений» (B4)** разумный порядок: встроенные тактики (`exact?`, `aesop`, `simp`, `positivity`, `nlinarith`, `grind`) → LeanHammer/Lean-auto (премизы) → open-weights прувер (Goedel-Prover-V2-8B / Kimina-8B / DeepSeek-Prover-V2-7B) с самокоррекцией → Claude с циклом APOLLO-типа. На физике специализированные пруверы **не лучше** общих (Lean4PHYS: лучший прувер ~16% vs Claude-Sonnet-4 ~35%), поэтому ставка на Claude + тактики оправдана; LAS-006 должен проверить это на наших микро-шагах.

## 5. Критики верности и проверка перевода

| Метод | Источник | Идея | Что показано | Для LAS |
|---|---|---|---|---|
| Тайпчек `by sorry` | базовый | утверждение компилируется | не гарантирует смысл (Fuse, Navier-Stokes) | ворота, но не доказательство верности |
| Ансамбль LLM-судей | [ATF](https://arxiv.org/abs/2510.06857) | согласие 2 судей | FPR <6% на их возмущённом тесте; Pearson 0.746 с людьми | основной дешёвый критик B2 |
| BEq (двунаправленная эквивалентность) | [Liu et al., ICLR 2025](https://proceedings.iclr.cc/paper_files/paper/2025/hash/d630537fc4402cfa3ebbc7450a0cac91-Abstract-Conference.html), используется в [StepFun](https://arxiv.org/abs/2508.04440) | `exact?` доказывает ⇔ эталон | точность 90.5% на 200 парах | когда есть эталон (PhysLib) |
| Обученные критики | [CriticLean](https://arxiv.org/abs/2507.06181), [FormalAlign](https://arxiv.org/abs/2410.10135) | классификатор верности | CriticLeanBench; 99.21% vs GPT-4 88.91% (их набор) | кандидаты; веса CriticLean не подтверждены ⚠️ |
| Roundtrip | [2604.25031](https://arxiv.org/abs/2604.25031) | формализовать → НЯ → снова формализовать → эквивалентность | юридический домен; дрейф ×1.4–2.5 у неэквивалентных | back-translation для шагов; в Lean не проверено ⚠️ |
| Align-then-label | [FaithAlign](https://arxiv.org/abs/2610.18498) | связи фраз ↔ термы с контекстом | лучшая модель F1 дефектов 47.8%; 4.5% полных находок | **потолок**: нельзя доверять одному судье |
| Возмущения | [Robustness](https://arxiv.org/abs/2606.14867) | локальные правки (знак, значение) | модели не следуют правке | сделать наш тест R10 |
| Состязательное ревью цели | [LeanMarathon](https://arxiv.org/abs/2606.05400) | отдельные агенты проверяют цель до доказательства | на 4 задачах Эрдёша | формат ревью для физики |
| Человек читает blueprint | [Fuse](https://arxiv.org/abs/2610.33860) | интерфейс чтения | – | B8: показывать пару «текст ↔ Lean» научруку |
| Опровержение (counterexample/disproof) | [FormalMATH](https://arxiv.org/abs/2505.02735) | фильтр: утверждение не опровергается | – | уже в нашем B5 |
| Таксономия дрейфа | [FormalScience](https://arxiv.org/abs/2604.23002) | notational collapse, abstraction elevation | физика | чек-лист для судьи |

## 6. Поиск лемм и инфраструктура Lean (B0, B3)

| Инструмент | Год | Тип | Открытость / лицензия | Заметка для PhysLib |
|---|---|---|---|---|
| [LeanDojo / ReProver](https://arxiv.org/abs/2306.15626) | 2023 | обученный ретривер посылок | код, данные, модели — MIT; ~1 GPU-неделя на обучение | обучен на Mathlib; на PhysLib без дообучения ⚠️ |
| [LeanSearch](https://arxiv.org/abs/2403.13310) | 2024 | семантический поиск НЯ-запрос → теорема | веб leansearch.net | индексирует Mathlib; индекс PhysLib — не проверено ⚠️ |
| [Lean Finder](https://arxiv.org/abs/2510.15940) | 2025 | эмбеддинги + фидбэк | leanfinder.github.io | то же ⚠️ |
| [LeanExplore](https://arxiv.org/abs/2506.11085) | 2025 | семантика + BM25+ + PageRank, MCP | код GitHub; БД для самохостинга | **заявлено, что индексирует PhysLean** — реальный кандидат для B3 |
| [Loogle](https://github.com/nomeata/loogle) | – | поиск по шаблону типа | Apache-2.0, обновление ~6 ч | type-match-фильтр из дизайна |
| [LeanHammer/LeanPremise](https://arxiv.org/abs/2506.07477) | 2025 | премизы для ATP | код | адаптируется к локальным определениям (заявлено) |
| [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) | 2025 | параллельный верификатор | MIT; по умолчанию Lean v4.26.0, Docker | основа B0 при масштабе |
| [LeanInteract](https://github.com/augustepoiroux/LeanInteract) | 2025 | Python → Lean REPL | MIT; Lean v4.8.0-rc1…v4.36.0-rc1 | **покрывает наш v4.35** |
| [miniCTX](https://arxiv.org/abs/2408.03350) | 2024 | доказательства с контекстом файла | ntp-toolkit | метод проверки с контекстом PhysLib |

Для лестницы B3 (BM25 → граф деклараций → онтология SciLib) готовые поисковики (LeanExplore, Loogle) годятся как *baseline A*; контроль утечки (исключить декларацию-ответ из PhysLib) надо делать самим.

## 7. Данные и бенчмарки

| Набор | Область | Размер | Лицензия / условие | Для физики |
|---|---|---|---|---|
| [ProofNet / ProofNet#](https://arxiv.org/abs/2302.12433) | университетская математика | 371 | not stated | нет |
| miniF2F | олимпиады | – | не открывал ⚠️ | нет |
| [PutnamBench](https://arxiv.org/abs/2407.11214) | Путнэм | 1692 формализации / 640 теорем | not stated | нет |
| [FormalMATH](https://arxiv.org/abs/2505.02735) | школьная/унив. | 5560 | arXiv non-exclusive (статья) | нет |
| [CombiBench](https://arxiv.org/abs/2505.03171) | комбинаторика | 100 | – | нет |
| ProverBench (DeepSeek-Prover-V2) | AIME + учебники | 325 | – | нет |
| [Lean Workbook](https://arxiv.org/abs/2406.03847) | олимпиады | ~57K пар | CC BY-NC-ND 4.0 | нет |
| [ArxivMathGradingBench](https://github.com/Slim205/pseudo-formalization) | **реальные arXiv-доказательства с ошибкой** | 100 статей/109 ошибок | см. репо | нет (математика) |
| [LeanPhysBench (Lean4PHYS)](https://arxiv.org/abs/2510.26094) | физика, университет/олимпиады | 200 | **CC BY-NC 4.0 и запрет использовать для обучения, дообучения и оценки ИИ (прочитано в README)** | да, но для нас **нельзя** ⚠️ |
| [FormalPhysics](https://arxiv.org/abs/2604.23002) | физика: КМ, ЭМ | 200 | not stated | да, формальные Lean 4 + LaTeX решения |
| [AxQM](https://arxiv.org/abs/2609.05157) | квантовая информация | 1019 задач | Apache-2.0, архив 07.11.2026 | да (не наша область) |
| [Physlib](https://github.com/leanprover-community/physlib) | библиотека | 840★ | Apache-2.0, Lean v4.35.0 | **наша база** |
| [FaithAlign](https://arxiv.org/abs/2610.18498) | верность перевода | 460 / 4982 связей | – | нет (мат. теории) |

Важное замечание про имена: `PhysLib` из [Lean4PHYS](https://github.com/ShirleyLIYuxin/Lean4PHYS) (ICLR 2026, ~единицы и базовые теоремы) и `Physlib` из [leanprover-community/physlib](https://github.com/leanprover-community/physlib) (бывш. PhysLean/HepLean + Lean-QuantumInfo, Lean v4.35.0) — **разные проекты**. Наш Lean v4.35 + `6231fbb` соответствует второму (по версии Lean) — подтвердить в дизайне ⚠️.

## 8. Что взять / что не брать / какие эксперименты

### Что взять (по блокам)

| Блок | Брать | Основание |
|---|---|---|
| B0 | LeanInteract (Lean до v4.36.0-rc1) или Kimina Lean Server (Docker) поверх нашего сборочного окружения | страницы GitHub открыты |
| B1 | Схему PF (посылки/вывод/доказательство/DAG/области), петлю самопочинки, пессимистичную агрегацию; наши R1–R14 остаются «правилами», PF — «форматом» | arXiv 2605.20531 |
| B2 | Цикл ATF: тайпчек → судья консистентности (ансамбль) → правка; шаблон рассуждения StepFun (объекты+типы до Lean); BEq при наличии эталона; задачи-возмущения для калибровки судьи; чек-лист дрейфа FormalScience | ATF, StepFun, FormalScience |
| B3 | LeanExplore (индексирует PhysLean) и Loogle как baseline A; контроль утечки собственный | LeanExplore |
| B4 | Тактики → LeanHammer → Goedel-Prover-V2-8B / Kimina-8B / DeepSeek-Prover-V2-7B → Claude, цикл ремонта в стиле APOLLO, скелет `sorry` + заполнение листьев снизу (LeanMarathon, Hilbert) | карточки |
| B5 | Опровержение до доказательства (FormalMATH disproof) | уже в дизайне |
| B7/B8 | Схема LeanMarathon: ревью цели до доказательства, DAG-трекер, учёт бюджета (LeanFlow); показывать пару «текст ↔ Lean» человеку (Fuse) | – |

### Что не брать

- **Ax-Prover** — статья отозвана arXiv (v5 от 29.10.2026). **LeanPhysBench** — лицензия запрещает оценку моделей. **Lean Workbook** — CC BY-NC-ND. **Seed-Prover/Aristotle/Gauss/Mathesis** — закрыты или нет подтверждённых весов (проверил только страницы arXiv и поиск).
- ATF/StepFun «как есть» без теста на Lean v4.35 — версионное расхождение.
- Результаты PF+BV как доказательство, что «LLM-судья ≈ Lean» — они сами пишут, что гарантии нет.

### Эксперименты (дополнение к E1–E4 из дизайна)

1. **E1b — B1 в формате PF**: переписчик PF с самопочинкой на разделе 4 v2 против `v2_steps.yaml` (84 шага, 25 неявных, ошибка S07→S08): совпадение границ, найден ли S07, как PF-модуль оформляет «since V≥0 for K0→∞».
2. **E2b — совместимость и качество B2**: ATF-8B, StepFun-7B, Goedel-Formalizer-V2-8B, Claude на S06/S08 и ещё ~10 шагах: тайпчек на Lean v4.35, BEq к эталонным именам PhysLib, смотреть на дрейф по таксономии FormalScience.
3. **E2c — калибровка судьи**: набор возмущений утверждений по S06/S08 (∀↔∃, `≤`↔`<`, перестановка кванторов R10); FPR/TPR у Claude-одного, ансамбля Claude+локальная модель; сравнить с ATF-таблицей (FPR<6%).
4. **E2d — roundtrip**: Lean → НЯ → снова Lean → BEq; на подмножестве шагов.
5. **E3b — микро-прувер**: тактики vs LeanHammer vs Goedel-Prover-V2-8B vs Claude на «очевидных» микро-шагах из 84 (по уровню `risk`), при равном бюджете.
6. **E4b — B3**: BM25 vs LeanExplore vs Loogle на S08 с исключением декларации-ответа; метрика recall@k по именам из `lean_check`.
7. **E5 — реальные ошибки**: проверить B1+B7 на ArxivMathGradingBench (математика) как внешнюю проверку разбивателя (есть ли смысл вне нашего кейса).

## 9. Что я не смог подтвердить ⚠️

- **Не читал полностью**: прил. ATF (A–D), прил. StepFun (кроме B.1), прил. PF (кроме C.2, G); не читал полные тексты остальных систем — по ним только страницы arXiv/HF/GitHub (`ABS`/`CARD`); утверждения вроде «ProofAug — потомок DSP» не подтверждены страницами.
- **Лицензии**: не видны на страницах — репозиторий PF, Hilbert (форк Apple), FormalScience, LeanExplore (код), AxQM-данные (Apache-2.0 есть), Herald, CriticLean, FormalAlign, PDA. Лицензия весов DeepSeek-Prover-V2 — «Model License» (текст не читал).
- **Версии Lean**: у ATF 4.15 (статья) vs 4.9 (карточка HF); у Goedel-Prover-V2 репо — 4.9; у Kimina Lean Server по умолчанию v4.26.0; у FormalScience v4.24.0-rc1; **наш v4.35 никем не проверялся**.
- **Размеры**: «7B» модели в карточках числятся 8B (StepFun-7B, Kimina-Autoformalizer, StepFun-Prover); потребность в VRAM — мои оценки по bf16, не измеренные.
- **Физика**: ни у одной из трёх обязательных статей нет физики (проверено grep по тексту); у Lean4PHYS не нашёл версию Lean и таблицу по моделям (взяты числа с arXiv-страницы); FormalScience прочитан по абстракту и README, не по тексту.
- **Закрытые системы** (Seed-Prover, Aristotle, Gauss, Mathesis, AlphaProof — последний не проверялся) — только абстракты/вторичные источники; про Gauss нет независимого подтверждения в моих результатах.
- **Не нашёл / не проверял**: Goedel-Formalizer-V2 (отдельная статья); [M2F] (упомянут LeanFlow, не открывал); miniF2F-оригинал; Kimina-Autoformalizer-статья; CriticLean (веса, размеры); arXiv-версия RAutoformalizer/BEq (есть только ICLR/HF); ProofBridge (код, размер модели); код APOLLO; код StepProof; «Sorries Are Not the Hard Part» (2606.13925, только в выдаче поиска); Roundtrip применим ли к Lean.
- **ID-путаница**: arXiv 2406.07222 на странице называется «Reliable Evaluation and Benchmarks for Statement Autoformalization» (Poiroux); в моей памяти это же было «Improving Autoformalization using Type Checking» — переименование не проверил.
- **Агент-помощник**: в начале сессии по ошибке запущен пустой подагент (`placeholder`), результатов не дал; на отчёт не влияет.

## 10. Источники (открытые страницы)

arXiv: [2605.20531](https://arxiv.org/abs/2605.20531), [2510.06857](https://arxiv.org/abs/2510.06857), [2508.04440](https://arxiv.org/abs/2508.04440), [2510.26094](https://arxiv.org/abs/2510.26094), [2604.23002](https://arxiv.org/abs/2604.23002), [2609.05157](https://arxiv.org/abs/2609.05157), [2510.12787](https://arxiv.org/abs/2510.12787), [2606.05400](https://arxiv.org/abs/2606.05400), [2607.20503](https://arxiv.org/abs/2607.20503), [2610.33860](https://arxiv.org/abs/2610.33860), [2510.15681](https://arxiv.org/abs/2510.15681), [2604.25031](https://arxiv.org/abs/2604.25031), [2610.18498](https://arxiv.org/abs/2610.18498), [2610.08144](https://arxiv.org/abs/2610.08144), [2606.14867](https://arxiv.org/abs/2606.14867) и перечисленные в таблицах. HF/GitHub: [ATF-8B](https://huggingface.co/Buchilaguo/ATF-8B), [StepFun-Formalizer-7B](https://huggingface.co/stepfun-ai/StepFun-Formalizer-7B), [Goedel-LM](https://huggingface.co/Goedel-LM), [Lean4PHYS README](https://github.com/ShirleyLIYuxin/Lean4PHYS), [Physlib](https://github.com/leanprover-community/physlib), [LeanMarathon](https://github.com/YuanheZ/LeanMarathon), [ml-hilbert](https://github.com/Rose-STL-Lab/ml-hilbert), [formal-science](https://github.com/jmeadows17/formal-science), [AxQM](https://github.com/Axiomatic-AI/AxQM).
