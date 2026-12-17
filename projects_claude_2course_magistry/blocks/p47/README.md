# P47 — локальная упаковка опытов P45

- `python -B build.py --variant gold_all --out runs/full` — 80 запросов, batch=1. Без `--variant` собираются все пять вариантов.
- `python -B build.py --variant gold_all --parts 3 --batch 4 --out runs/split` — три кернела `OWNER/gold_all-{1,2,3}of3`.
- `python -B build.py --variant gold_all --screen --batch 4 --out runs/screen` — 20 первых попыток с исходными seeds.
- `python -B collect.py runs/split/manifest.json results merged` — читает `results/<slug>/answers.jsonl` и восстанавливает порядок P45.
- `python -B build.py --probe` — пересобирает `shards/p47-probe` с ID `OWNER/p47-probe`.
- Проба сравнивает batch=1 и batch=4 на четырёх разных самых длинных подсказках по токенам. В `probe.json` записывает с/запрос, пик памяти GPU и ускорение.
- При OOM пачка уменьшается вдвое, повтор виден в логе. Sampling сохраняет seeds запросов. Побитового совпадения между размерами пачки не будет.
- `python -B -m unittest -v test_p47` — проверка упаковки, сборки, OOM и жадной генерации случайной Qwen2 на CPU.
