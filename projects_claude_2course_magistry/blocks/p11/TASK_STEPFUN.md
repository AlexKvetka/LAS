# P11: переводчик StepFun на Kaggle GPU (без отправки)
Пиши только в эту папку. Без сети, push, git commit. Формат запросов и ответов — как в README.md; пример runs/stepfun/round-1/prompts.jsonl.
Сделай stepfun/ : make.py <run>/round-N -> самодостаточный kernel (prompts внутри или приватным датасетом — выбери проще) + kernel-metadata.json
(id coverrosk/p11-stepfun-translate, private, GPU, internet true). Модель stepfun-ai/StepFun-Formalizer-7B, ревизия fb0dc612761fecd64ebbc489c2a3417e9ea01968,
fp16 на T4 (16 ГБ), системный и пользовательский шаблон — из карточки модели, как в LAS/e2/gpu_kernel (LAS = /home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2).
A: 3 независимые попытки — сэмплирование с разными seed (температура и seed в meta); B и C те же параметры генерации. max_new_tokens 1024 (рассуждение модели), из ответа извлечь ТОЛЬКО тип.
Пустое извлечение — пустой lean_type, сырой вывод сохранить. Выход answers.jsonl с id, prompt_id, lean_type, input_tokens, output_tokens.
Тест извлечения на реальных raw_output из LAS/e2/candidates_stepfun.json. Если p11.py требует одно выражение типа, а модель выдаёт theorem с биндерами — корректно преобразуй в ∀. Ответ <= 6 строк.
