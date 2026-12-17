Проба на Kaggle упала: AttributeError: 'Qwen2ForCausalLM' object has no attribute '_get_no_split_modules' (лог runs/probe-out/p11-stepfun-probe.log, Python 3.13, новая transformers).
Почини stepfun/kernel_template.py без приватных методов: загрузка через from_pretrained(device_map="auto", max_memory=...), после загрузки проверь model.hf_device_map — если там cpu/disk, понятная ошибка. 8-bit запасной путь сохрани.
Не полагайся на другие приватные API. Печатай число GPU, режим и секунды загрузки. Тесты на заглушке. Пересобери: python3 -B stepfun/make.py runs/stepfun/round-1 --limit 6 --kernel-id [kaggle-user-3]/p11-stepfun-probe --out runs/probe
Пиши только в этой папке, без сети и push. Ответ <= 4 строк.
