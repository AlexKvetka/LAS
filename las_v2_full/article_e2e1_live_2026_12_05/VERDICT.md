# ARTICLE-MANAGER-001 — E2E1, один фиксированный фрагмент

## Объект

Фиксированный шаг S06: `∀ u d : ℤ, Even (u + d) → Even (u - d)` из `../core_slice/fixture.json`; это формальная интерпретация перехода от чётности суммы к чётности разности в пакете E2E1. Сверка точной цитаты с первичным источником — в `../article_claim_audit_2026_12_05/e2e1_source_alignment.md`. Парный отрицательный контроль — `Even (u + d) → Even (u - d + 1)`; при `u=d=0` посылка истинна, вывод ложен. Контроль заранее зафиксирован в `negative_control_input.json`. Старый D01 сохранён как `historical_D01_lit_irrelevant.lean` и не относится к S06.

## B3 → B4

- Запрос B3: `even sub`, Mathlib, top 20; полный raw-ответ: `b3_raw.json`, вход и точная команда: `b3_input.json`.
- Дамп `decls.jsonl.gz`, SHA-256: `fbccef6ffb1e3eea61e24c9767522b4b129f90a99a6c7ec38447cadbf5aa6e59`.
- `Even.sub` на ранге 3, тип: `Even a → Even b → Even (a - b)`. Ранг 1 `Nat.even_sub` не подходит к `ℤ`.
- B4: `b4_candidate.lean`. Это явно ручной фиксированный шаблон, использующий найденный `Even.sub`; модель не вызывалась. Вход/провенанс: `b4_input.json`.

## Живая проверка

Из этой папки выполнена команда `lake env lean b4_candidate.lean`. Raw: `lean_attempt.stdout`, `lean_attempt.stderr`, `lean_attempt.exit`; код 127, `lake: command not found`. `command -v lean`, `command -v lake`, `~/.elan/bin/lean`, `~/.elan/bin/lake` не дали исполняемого Lean; raw preflight сохранён.

Для существующего тёплого окружения Kaggle команда `timeout 30 kaggle kernels status [kaggle-user-3]/lean-cache-build` вернула HTTP 403 Forbidden; raw stdout/stderr/exit сохранены как `kaggle_preflight.*`. Текущий Kaggle CLI привязан к `[kaggle-user-2]`, тогда как архив кэша находится в приватном kernel `[kaggle-user-3]`. Новые Kaggle kernels и платные вызовы не запускались.

5 декабря 2026 открыт [Lean4Web](https://live.lean-lang.org/) с `project=mathlib-stable` и точным текстом `b4_candidate.lean`. Сервер показал два предупреждения линтера и вывод `#print axioms`: `[propext, Classical.choice, Quot.sound]`; сообщений об ошибках нет. Полный видимый вывод сохранён в `lean4web_positive_messages.txt`. Для `negative_control.lean` тот же сервер показал `unsolved goals`, невыполнимое равенство `1 + u - d = u - d` и `sorryAx` в выводе аксиом; вывод сохранён в `lean4web_negative_messages.txt`. Код загружался через URL-параметр `code`, сообщения читались из панели All Messages; локальный Lean не запускался.

**Ограничение среды:** доступный `mathlib-stable` использует Lean v4.36.0, исходный PhysLib закреплён на v4.35.0 (`external/physkg_v3/physlib/lean-toolchain`). Это доказательство работоспособности микрошага и контроля в близкой версии Mathlib, а не подтверждение совместимости со средой PhysLib или семантической верности формализации тексту статьи.

Затем создана изолированная локальная среда `cache/article_lean_v435`: Lean **v4.35.0**, Mathlib4 **v4.35.0** (git `56a005855ea17e0b0958f73ec801ae140b0a1679`, кэш 9031 файлов). Из корня этого Mathlib выполнено `lake env lean` для обоих неизменённых файлов. Raw stdout/stderr/exit: `b4_candidate.v435.*`, `negative_control.v435.*`. У кандидата exit **0**, только два предупреждения линтера, `#print axioms` = `[propext, Quot.sound]` — без `sorryAx`. У контроля exit **1**, `unsolved goals`, требуемое ложное равенство `1 + u - d = u - d`, `#print axioms` содержит `sorryAx`. Это локальная проверка под версией Lean, закреплённой в PhysLib; сам PhysLib здесь не импортирован.

Повторяемый запуск оформлен в `run_live.py`. Он требует точные SHA-256 обоих Lean-файлов, `lean-toolchain` и git-коммит Mathlib, сохраняет отдельные raw stdout/stderr/exit и `report.json`; ранее полученные файлы не перезаписывает. Прогон 05.12: `live_run_2026_12_05/`, `formal_status=passed_pair`, `semantic_review=unknown`, `article_claim=abstain`. Команда из корня репозитория:

```bash
python3 thesis/agent_formalized_tasks/las_v2/article_e2e1_live_2026_12_05/run_live.py \
  --mathlib-dir cache/article_lean_v435/mathlib4 \
  --elan-home cache/article_lean_v435/elan \
  --out thesis/agent_formalized_tasks/las_v2/article_e2e1_live_2026_12_05/live_run_NEXT
```

Для способа запуска использована [официальная инструкция Mathlib по зависимости и кэшу](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency). Существующий `tools/las_e2e.py` оставлен replay-only: его журнал содержит другие задачи и прошлые результаты, поэтому замена режима в нём изменила бы смысл уже опубликованных артефактов. Отдельный минимальный runner повторно использует `lake env lean`, не вводя новый фреймворк или пакетную зависимость.

## Вердикт

**B3 retrieval: наблюдался. B4 proof: принят локальным Lean/Mathlib v4.35.0 без `sorryAx`. Paired negative control: отвергнут, exit 1 и `sorryAx`.** Точная текстовая связь S06 с переходом статьи сверена отдельно; экспертная валидация полной физической интерпретации и полное E2E-качество отсутствуют. Предыдущие replay-результаты не засчитываются как живой прогон.
