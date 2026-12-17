# RUN_report (репетиция LAS, блок B1-B4)
Шагов: 39 (P01-P37). Решения: accept 24, reject 0, abstain 15.
Статусы: not_formalized 13 (33%), closed_by_library 6 (15%), translated_ok 1 (3%), imported_premise 1 (3%), proved_generated 18 (46%).
Договорённость: closed_by_library = закрыто одной библиотечной леммой или портфелем simp/linarith/norm_num; proved_generated = написанное мной доказательство. Отрицания: 0 доказано (пробный портфель, run 1).
Kaggle: 4 запуска из 4 (run1 основной, run2 потерян: ушёл со старым tasks.json из-за ошибки cwd при генерации; run3 исправления; run4 P04/P05). Каждый ~5 мин работы ядра; всего ~32 мин стенки (лимит 90).
Не доведено: P04 (translated_ok): последняя проба упала на `constructor` после того как `rw [Fin.sum_univ_one]` уже закрыл цель; без последней строки должно проходить, но запуск не делался.
Главная теорема (P11a/P11b/P31, шаги 4-5 о решениях через FLT n=3 по Mathlib) доказана для целых q,l,u,d,x, не на типах пакета; пакет связан только шагами P03-P05, P08 (ACC-определения), знаки u=-U, d=-D подтверждены G6.
Guards: G2 error (индекс `0` -> `(0 : Fin 1)`), 1 ремонт; G4 warn на P26; G8: 0 задач.
Изоляцию не нарушал (вне las_rehearsal ничего не открывал; ~/.env читал только push.py).
## Что менял в харнессе (body.py -> work/K/body.py)
1. Убрал жёсткую привязку MOD=...TwoHDM.Potential и `open TwoHiggsDoublet`; модуль ищется через find LinearParameterization.lean ПОСЛЕ restore(), HEADER=import MOD + open SMCharges SMACCs.
2. Заголовок задачи берётся из t["header"] с подстановкой @@MOD@@ (в шаблоне уже был t.get("header"), но MOD был фиксирован).
3. `lake build` теперь собирает ещё Mathlib.NumberTheory.FLT.Three.
4. Путь tasks.json: @@FILE:../work/K/tasks.json@@ вместо harness2_kernel/tasks.json (push.py читает файл относительно каталога harness).
## Затруднения процесса
- Список ядер в push.py захардкожен (проверка занятости), push.py блокирует до 3 ч, вывод идёт в фон; нужен явный сигнал завершения.
- tasks.json не пересоздаётся автоматически; моя генерация из неверного cwd молча оставила старый файл (потерян запуск).
- Выход harness даёт только 8 первых строк ошибок; для ремонта не хватало полного вывода (приходилось читать run_log.txt).
- Пакет pack.md без тел определений (`-- …`); поведение simp на Fin (SMSpecies 1).numberCharges узнано только эмпирически (нужен `show` с Fin 1).
- 4 запуска мало для итераций: ремонт P04/P05 потребовал двух.
