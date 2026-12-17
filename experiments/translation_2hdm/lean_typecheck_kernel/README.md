# lean_typecheck_kernel (LAS E2)
Kaggle CPU-ядро, аккаунт [kaggle-user-3] (токен `api_token_[kaggle-user-1]_kaggle` из `~/.env` (каталог `~/.kaggle_[kaggle-user-1]` авторизует [kaggle-user-2] — НЕ использовать), через `KAGGLE_API_TOKEN`; не печатать).
Вход: список `{step_id, model, lean_statement}`. Для каждого: `import Physlib...TwoHDM.Potential; open TwoHiggsDoublet; theorem cand_<id> : <stmt> := by sorry` -> `lake env lean`.
Выход `out/out/results.json`: `{step_id, model, elaborates, errors[<=5], uses_sorry:true}`; фатальное: `error.txt` + строка `REASON:`.

Использование: `python3 make_candidates.py [--selftest]` (кладёт candidates.json и ВШИВАЕТ его в kernel_script.py из kernel_template.py:
script-ядро получает только code_file) -> `./run.sh` (один блокирующий запуск; не параллельно на аккаунте).
Для моделей: собрать candidates.json вручную в том же формате и запустить `make_candidates.py`-подобную подстановку (заменить `__CANDS__` в шаблоне).

Защита: кандидаты с `sorry/axiom/import/#eval/...` отвергаются до Lean (elaborates=false), таймаут 600 с на кандидата.

## Ограничение: кэша сборки между запусками НЕТ
Каждый запуск: elan + clone physlib + `lake exe cache get` (сначала целевой, по Potential.lean; иначе полный) + `lake build ...Potential` + N * `lake env lean`.
Реюз oleans (output -> dataset_source) не делался: `.lake` PhysLib+Mathlib это ГБ, ввод через dataset требует отдельного создания/версионирования датасета и не проверен; поэтому
батчить ВСЕ кандидаты (всех моделей) в один запуск. Время запуска см. harness_selftest.md.
