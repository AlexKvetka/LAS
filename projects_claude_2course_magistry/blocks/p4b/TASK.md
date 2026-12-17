# P4b: подготовить (НЕ запускать) прогон эмбеддингов на Kaggle GPU
Пиши только в эту папку. Проект /home/[user]/claude_2course_magistry только читать. Без сети, без push, без git commit.
Образец: <LAS>/b3_rank_2026_12_03/{prep.py,kernel/}, где LAS = /home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2
Модели: Qwen/Qwen3-Embedding-0.6B; stepfun-ai/StepFun-Formalizer-7B; Buchilaguo/ATF-8B (ревизии зафиксировать; ATF f2c0e32190550e9ce947a25374536e188fb829f8).
Корпус: 12 693 объявления PhysLib из LAS/dataset/decls_physlib_89365c8.jsonl.gz (имя и тип, без docstring и тел).
Запросы, два набора: (T) имя+тип тех же 1061 held-теорем, что в ../graph_recheck; (N) 300 docstring -> объявление PhysLib (seed 36, docstring цели не в корпусе).
Вектор: скрытое состояние последнего непустого токена, L2-норма, один слой — последний; дополнительно mean pooling.
СОХРАНИТЬ все векторы корпуса и запросов (float16 .npy), ids.json, meta.json (модель, ревизия, pooling, sha256 входа). Повторный запуск пропускает готовое.
Для StepFun дополнительно: перевод запросов набора N в Lean (жадно, ограничить длину), сохранить тексты и их векторы Qwen.
Память: 16 ГБ GPU, fp16, по одной модели, выгружать между ними; ошибка одной модели не теряет остальные; режим --smoke (50 объектов).
Отдельно eval.py (CPU): по сохранённым векторам recall@10/50/200 для каждого метода, RRF с BM25, метод+обход графа для набора T.
Файлы: prep.py, kernel/kernel_script.py, kernel/kernel-metadata.json (приватный, id как у las-b3-rank, новое имя), eval.py, README.md с командами. Проверь prep.py локально. Ответ <= 8 строк.
