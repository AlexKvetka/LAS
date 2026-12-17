`--parts N` делит запросы по задачам, а `--screen` оставляет 20 первых попыток на вариант. Сборщик восстанавливает порядок и отклоняет пропуски и дубли.  
`--batch K` использует порционный prefill и при OOM повторяет запросы с уменьшенной вдвое пачкой. Sampling сохраняет seeds, но побитового совпадения между размерами пачки не будет.  
Все 5 тестов прошли. Тройки `(id, prompt, seed)` совпали побайтно, жадный вывод Qwen2 при batch=4 совпал с одиночным.  
[Пакет OWNER/p47-probe](/home/[user]/claude_vibecode/projects/claude_2course_magistry/blocks/p47/shards/p47-probe/kernel-metadata.json) собран локально. Замеры GPU не запускались.  
[README с командами](/home/[user]/claude_vibecode/projects/claude_2course_magistry/blocks/p47/README.md) — 10 строк.