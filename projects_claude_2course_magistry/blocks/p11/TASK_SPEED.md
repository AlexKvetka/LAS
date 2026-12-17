Ускорь stepfun/kernel_template.py и make.py (пиши только в этой папке, без сети и push, не трогай runs/stepfun/round-1/stepfun).
- Никакого offload на CPU: если 2 GPU — разрешить обе почти целиком; если 1 GPU 16 ГБ и модель не помещается в fp16 — 8-bit через bitsandbytes (pip install в начале скрипта), записать режим в meta. Если что-то ушло на CPU — упасть с понятной ошибкой.
- Батчи (left padding), размер 4, при OOM уменьшать. Seed на батч записывать в meta.
- После каждого батча печатать: готово N/всего, секунд на запрос, прогноз остатка; писать answers.jsonl по ходу.
- make.py: опции --limit N (первые N запросов), --kernel-id, --out DIR.
Проверь на заглушке. Затем: python3 -B stepfun/make.py runs/stepfun/round-1 --limit 6 --kernel-id [kaggle-user-3]/p11-stepfun-probe --out runs/probe. Ответ <= 5 строк.
