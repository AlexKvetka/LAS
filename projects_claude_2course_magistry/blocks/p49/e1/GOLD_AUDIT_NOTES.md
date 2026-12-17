# E1 GOLD arm: Lean audit на Kaggle — заметки

Дата: 2026-12-15. Цель: получить evidence для `publish_gold()` без локального Mathlib
(локально есть только `blocks/p50/work/oleans` = Physlib+QuantumInfo, 114M, без Mathlib).

## Механизм офлайн-библиотек (что найдено)

- Все Lean-kernels проекта (p11/p15/p28/p31/p45/p49-refs) — CPU/`enable_internet=false`,
  в `kernel-metadata.json` пустые `dataset_sources`/`competition_sources`, а в
  `kernel_sources: ["[kaggle-user-3]/lean-cache-build"]`.
- Базовое ядро `lean-cache-build` кладёт в свой output архив `lean_cache.tar.gz`
  (см. лог распаковки `blocks/p11/corpus/lean-cache-dump.log`), который потребители
  ищут как `/kaggle/input/**/lean_cache.tar.*` и распаковывают в `/`
  (`restore_kaggle_cache()` в `blocks/p11/lean_batch.py:151`, то же в
  `blocks/p49/kaggle/kernel_script.py:151`). Архив содержит elan toolchain
  (`~/.elan/toolchains/leanprover--lean4---v4.35.0`), checkout Physlib@6231fbba
  в `/tmp/work/physlib` с собранными oleans Mathlib и зависимостей
  (`.lake/build/lib/lean`, `.lake/packages/*/.lake/build/lib/lean` — пути как в
  `blocks/p50/offline.py:14`).
- Большие входные данные раньше встраивали base64-пейлоадом прямо в `kernel_script.py`
  (p11/p15). Наш dump — 100 MB (`blocks/p11/corpus/out/decls.jsonl.gz`), в скрипт не
  влезает → входы идут через приватный датасет (см. ниже), что задачей прямо разрешено.

## Что реализовано

1. `blocks/p49/gold_e1.py`:
   - новая `load_evidence(evidence_dir)` — читает `evidence.json` + `version.txt`,
     проверяет `version 4.35.0,` и набор ключей `E1_OBJECT/E1_ALIAS/E1_TARGET`;
   - `publish_gold(..., evidence_dir=None)`: при заданном флаге локальный запуск lean
     заменяется чтением готового evidence, остальная логика (frozen_index, select,
     controls, manifest, gold.jsonl) без изменений;
   - CLI: `--evidence <dir>` опционален; `--lean` обязателен только без него.
2. `blocks/p49/e1/build_gold_kernel.py` — сборщик пакета:
   - `blocks/p49/e1/kaggle/kernel_script.py` — самодостаточный CPU-kernel
     (`[kaggle-user-3]/e1-gold-audit`, private, internet off): восстанавливает кеш из
     `lean-cache-build`, находит входы под `/kaggle/input/**`, пишет в `/tmp/e1pkg`
     встроенные копии `gold_e1.py`/`rules.py`/`AuditGold.lean`, перенаправляет
     `gold_e1.INPUTS` на найденные файлы (sha256-проверки `frozen_index()` срабатывают
     как обычно), сверяет `git rev-parse HEAD` в `/tmp/work/physlib` с REV,
     воспроизводит `frozen_index()`+`select()`, находит lean 4.35.0 в elan и olean-директории
     под `.lake`, вызывает штатный `gold_e1.lean_audit()` (тот же `Run.lean` и парсинг
     `E1_*` строк), пишет в output: `evidence.json`, `version.txt`, `summary.json`
     (при ошибке — `error.txt`);
   - `blocks/p49/e1/kaggle/kernel-metadata.json` — `kernel_sources=[lean-cache-build]`,
     `dataset_sources=[[kaggle-user-3]/e1-gold-inputs]`;
   - `blocks/p49/e1/dataset/` — `tasks_v2_main.jsonl`, `decls.jsonl.gz`, `splits.json`
     (точные копии с контрольными sha256 из `gold_e1.INPUTS`) +
     `dataset-metadata.json` (private, `[kaggle-user-3]/e1-gold-inputs`).

## Проверки (локально)

- `python3 -m py_compile` — `gold_e1.py`, `build_gold_kernel.py`, собранный
  `kernel_script.py` — OK.
- Сквозной тест plumbing'а на синтетическом структурно-валидном evidence
  (`/tmp/e1_fake_evidence`, все объекты 'ok') в scratch-выходе `/tmp/e1_scratch`:
  `python3 blocks/p49/gold_e1.py /tmp/e1_scratch --evidence /tmp/e1_fake_evidence` →
  «84 manifest rows, 84 gold requests, 72 with context, 242 inclusions»;
  `gold.jsonl` содержит те же 84 id, что и `e1/model/empty.jsonl`, формат rows
  `{id, messages}` совпадает, empty-template drift не возник. Это синтетический прогон
  вне `blocks/p49/e1` — реальный `e1/model/gold.jsonl` не создан намеренно.
- Формат evaluator-ключа: `publish_gold` берёт `key.json` из `prepare()` и сшивает
  gold-строки через `request_id`; дополнительной адаптации не потребовалось.

## Команды воспроизведения (после согласования запуска)

```bash
# 1. датасет с входами (один раз)
kaggle datasets create -p blocks/p49/e1/dataset   # профиль [kaggle-user-3] (private)
# 2. kernel (после правок — пересобрать)
python3 blocks/p49/e1/build_gold_kernel.py
kaggle kernels push -p blocks/p49/e1/kaggle
# 3. скачать output kernel'а → <out>, затем локально опубликовать gold-арм
python3 blocks/p49/gold_e1.py blocks/p49/e1 \
  --lean ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  --evidence <out>
```

Для push от имени [kaggle-user-3]: `KAGGLE_USERNAME=[kaggle-user-3]`,
`KAGGLE_KEY=<api_token_[kaggle-user-1]_kaggle из ~/.env>`.

## Статус

- Kernel/датасет подготовлены, НЕ запушены и НЕ запущены — ждут ревизии кода пакета
  и согласования (по задаче). Правило «один kernel на аккаунт» и `kaggle kernels status`
  проверить перед запуском.
- Открытые вопросы: (1) жив ли ещё output `[kaggle-user-3]/lean-cache-build` и доступен ли
  он как kernel_source (проверится первым же запуском); (2) фактическая длительность
  lean-аудита на CPU (по аналогии с p11-батчами — до ~3 ч, timeout в kernel 10800 с);
  (3) если датасет не подцепится, fallback — `enable_internet=true` + `lake exe cache get`
  (вариант Б), но он по времени хуже и, судя по механизму p49-refs, не нужен.

## Дополнение (15.12, главная сессия k3)
- v2 упал: датасет `e1-gold-inputs` (dir-mode zip) отдал decls РАСПАКОВАННЫМ (decls.jsonl, 569М), kernel ждал decls.jsonl.gz.
- v3: find_inputs принимает decls.jsonl(.gz); при распакованном входе пережимается в /tmp/decls.jsonl.gz,
  digest сверяется с sha256 фактического файла (не gzip-обёртки) — оговорка о смене семантики digest.
- Запушен v3 ([kaggle-user-3]/e1-gold-audit).
