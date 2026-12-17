# RUNNER: надёжный раннер Lean-проверки на Kaggle

Код: `tools/las_run.py`, ядро `tools/las_run_kernel/body.py` (обобщённое, без привязки к TwoHDM), тесты `tools/test_las_run.py` (`pytest`, без сети).

## Использование
```
# 1. сборка (детерминированно; режимы typecheck / prove / neg выводятся из translations)
python3 tools/las_run.py build --translations T.json --header H.lean --out DIR --expect N \
    [--module-file LinearParameterization.lean --path-hint NoGrav/One] [--build-target @@MOD@@ ...] [--input-hash PREFIX]
# 2. запуск (не блокирует при --detach)
python3 tools/las_run.py push DIR --detach        # --dry-run: локальная имитация ядра
# 3. результат
python3 tools/las_run.py fetch DIR [--wait SEC]   # exit 3 = ещё идёт
python3 tools/las_run.py status DIR
```
Формат translations: список; запись с непустым `statement` становится задачей (`step_id`), `proof` => `prove`, `mode: neg` => доказательство `¬ (∀ binders, body)`, иначе `typecheck`. Записи без statement пропускаются. Header может содержать `@@MOD@@` (модуль находится в чекауте после restore по `--module-file`).

## Что гарантирует
- `build`: число задач == `--expect`, иначе `REASON:` и ничего не пишется; хэш входа (переводы+header+параметры) в `manifest.json`; запрещённые токены отлавливаются до запуска; повторный build с теми же входами даёт тот же байт-в-байт результат.
- `push`: без валидного manifest запуска нет (хэш tasks.json и body.py, версия шаблона ядра, n); один запуск за раз (нет живого push.py ни в одном проекте, ни одно ядро аккаунта не RUNNING/QUEUED); повторный push того же tasks.json идемпотентен (no-op, либо отказ если уже выполнен, `--force` для перезапуска); `state.json` (pid, время, kernel id, хэш).
- `fetch`: не принимает вывод от другого tasks.json (хэш в state и stats), ids результатов == manifest; полный текст ошибок (до 20000 символов) в `DIR/errors/<task>.txt`, `summary.json`; повторный fetch безопасен.
- Исключение в одной задаче в ядре не роняет остальные.

## Чего не гарантирует
- Что Lean-статусы верны по существу (раннер лишь доставляет результаты ядра; нужна независимая перепроверка).
- Реального Kaggle-пути: он не прогонялся при написании, протестирована только цепочка `--dry-run` и логика проверок. `push.py` по-прежнему блокирующий внутри (до 3 ч), `--detach` лишь выносит его в фон.
- Защиты от запуска вне этого раннера (другой аккаунт/ручной `kaggle push`) и от гонки двух одновременных `push` в один и тот же момент (нет файловой блокировки).
- Лимита квоты Kaggle и числа запусков на ремонт.
- ID ядра по умолчанию `[kaggle-user-3]/las-runner` (общий для всех DIR): запуски из разных DIR идут по очереди.
