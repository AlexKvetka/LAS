StepFun использует память обеих GPU и отклоняет CPU/disk offload. На одной GPU до 16 ГБ при нехватке памяти для FP16 переключается на 8-bit и записывает режим в `meta.json`.
Батчи по 4 с левым паддингом уменьшаются при OOM. Seed каждого батча сохраняется, ответы пишутся по ходу, после батча печатаются скорость и прогноз остатка.
Заглушка и 5 тестов прошли. Реальный запуск на GPU не проверял.
В [runs/probe](/home/[user]/claude_vibecode/projects/claude_2course_magistry/blocks/p11/runs/probe) собран пакет с первыми 6 запросами и ID `[kaggle-user-3]/p11-stepfun-probe`.