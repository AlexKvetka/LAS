---
type: experiment-report
experiment: E2 GPU (ATF-8B, StepFun-7B)
date: 2026-11-19
status: сырые выводы моделей, тайпчек — run2
---

# E2 GPU run report (ATF-8B, StepFun-Formalizer-7B)

- Аккаунт: alias `roskcover` (Kaggle-логин coverrosk; токен не приводится). Квота GPU на старте 30.00/30 ч, чужих запусков нет. [kaggle-user-3] не использовался.
- Ядро: `coverrosk/e2-formalizers-gpu` v2 (приватное, script, internet on), акселератор Tesla T4 x2 (sm_75, 15 ГБ каждая; P100 не выбирался). Код: `gpu_kernel/`.
- Версии: transformers 5.20.2, torch 2.11.0+cu130 (CUDA 13.0), Python 3.13.
- Время всего ядра: 1400 с (~23 мин): ATF 239 с (скачивание HF ~80 с, загрузка ~50 с, 8 генераций ~80 с); StepFun скачивание ~62 с, загрузка ~30 с, генерация ~1070 с (1.6-2.1 тыс. токенов на шаг, ~125-160 с/шаг).
- Память: fp16, device_map=auto, по ~7.6 ГБ на каждую T4 после загрузки ATF, ~7.1 ГБ StepFun; пик по ATF 7.75 ГБ/GPU (mem_stepfun-7b.json пик не сброшен между моделями, отражает max по процессу).
- Ревизии: ATF-8B f2c0e32190550e9ce947a25374536e188fb829f8; StepFun-7B fb0dc612761fecd64ebbc489c2a3417e9ea01968.
- Результат: ATF 8/8 записей, но lean_statement пуст у D01_stable (модель выдала только `def PotentialIsStable`, без `theorem my_favorite_theorem`); StepFun 8/8 непустых. Жадное декодирование (do_sample=False), seed не нужен.
- Промпты: user-промпт и системные промпты дословно из карточек HF; ATF: `enable_thinking=False`, инструментов нет (syntax_check/consistency_check недоступны, модель получила системный промпт про них); StepFun: заголовок = prelude из inputs_blind.yaml + суффикс `<think>`. max_new_tokens: ATF 1536, StepFun 6144 (в карточках 32768/16384, температура 0.6 — отклонение: temperature 0 по заданию). Полный текст промпта в каждой записи (`prompt_text`).
- Замечания по формату: `lean_statement` = всё между именем теоремы и `:= by/sorry`; у многих записей это бинды `(P : ...) ... : тип` (с ведущим `:` снятым только если он был первым). Харнессу нужно собрать `theorem name <lean_statement>` либо разобрать биндеры. Это не типчекалось.
- Проблемы: (1) ATF у D01 отдал только def (EMPTY); (2) D03_J у ATF содержит `sorry`-определения внутри типа; (3) StepFun D03_J подменил тип P на ℝ; (4) `kernels logs` во время RUNNING пуст, логи доступны после завершения; (5) первая версия ядра (v1) остановлена и перепушена как v2 ради полей кэша.
- Сырые выводы: в `candidates_atf.json`, `candidates_stepfun.json`, `generations_cache.jsonl` как есть.

## Кэш генераций
- `generations_cache.jsonl` (16 строк), ключ = sha256(model_id+revision+input_hash+json(generation_params, sort_keys)); input_hash = sha256(prompt_text). Поля по запросу координатора (model_id, model_revision, prompt_template_version, prompt_text, input_hash, generation_params, library_versions, accelerator, timestamp, raw_output).
- Приватный датасет `coverrosk/las-generations-cache` (создан `--dir-mode zip`, isPrivate=true, статус ready; README с форматом ключа внутри). Подключение: в kernel-metadata `"dataset_sources": ["coverrosk/las-generations-cache"]`; скрипт ядра читает `/kaggle/input/las-generations-cache/generations_cache.jsonl` и пропускает ключи, уже присутствующие (реализовано в `gpu_kernel/kernel_template.py`; в запуске v2 датасета ещё не было, cache entries loaded: 0). Обновление: `kaggle datasets version`.

## Веса на Kaggle
- CPU-ядра `coverrosk/las-weights-atf` (16 395 761 245 Б, скачивание 162 с) и `coverrosk/las-weights-stepfun` (15 238 333 919 Б, 95 с) выполнены успешно; вывод 16.4 ГБ принят Kaggle (лимит не сработал). Внутри `<name>/` safetensors+конфиги+токенайзер и `MANIFEST.json` (repo_id, revision, файлы, размеры, sha256). Локально не скачивались.
- Подключение: `"kernel_sources": ["coverrosk/las-weights-atf","coverrosk/las-weights-stepfun"]`, путь `/kaggle/input/las-weights-atf/atf/` (точный путь проверить `ls /kaggle/input`; путь зависит от версии Kaggle). Не сделано: переключение GPU-ядра на mount и замер выигрыша. Ориентир по HF-скачиванию из ядра v2: ATF ~80 с, StepFun ~62 с (скачивание с HF быстрое, выигрыш mount вероятно небольшой; реально замерить следующим GPU-запуском).
