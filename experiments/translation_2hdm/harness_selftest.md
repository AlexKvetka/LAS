# E2 harness selftest (2026-11-19)

Запуск: `lean_typecheck_kernel/run_e2.py selftest_candidates.json selftest_out` -> Kaggle CPU, аккаунт [kaggle-user-3]
(токен `api_token_[kaggle-user-1]_kaggle` из ~/.env; каталог `~/.kaggle_[kaggle-user-1]` НЕ использовать: он авторизует [kaggle-user-2]).
PhysLib commit 6231fbb, Lean v4.35.0, `lake exe cache get` + `lake build ...TwoHDM.Potential`, затем `lake env lean` на кандидата.
Результат: `selftest_results.json` (8/10 elaborate, как и ожидалось).

| step | model | ожидание | факт |
|---|---|---|---|
| D01_stable, D03_J, S02_reduce, S06_nec_C, S08_suf, S06a_nec_J4, S06b_nec_J2, S13_strong | reference | пройдёт | elaborates=true, uses_sorry=true (все 8) |
| D01_stable | bad_name (`PotentialIsStableXYZ`) | упадёт | elaborates=false: "Function expected at PotentialIsStableXYZ" |
| S06a_nec_J4 | bad_type (`k : ℝ` вместо EuclideanSpace) | упадёт | elaborates=false (см. selftest_results.json) |

Вывод: харнесс различает корректные и некорректные формулировки. Эталоны подтверждают сигнатуры §3.2 (включая S08: тайпчек проходит, хотя утверждение статьи ложно).

## Кэш сборки
Не сохраняется: oleans PhysLib+Mathlib на порядки больше разумного output (многие ГБ); каждый запуск заново делает clone + `lake exe cache get` (скачивание готовых oleans) + build Potential (минуты). Один запуск обрабатывает все кандидаты пачкой (параллельно по 4), так что цена сборки платится раз на батч.

## Заметки
- Багфикс: Kaggle кладёт output в `<out>/out/results.json`; `run_e2.py` ищет `rglob`.
- Лог ядра - JSON-массив {stream_name,time,data}; `run_e2.py` вытаскивает строку `REASON:` из него при отсутствии results.json.
- `pkill -f run_e2` из той же оболочки убивает саму оболочку; не использовать.
