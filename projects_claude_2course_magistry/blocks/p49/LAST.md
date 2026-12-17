P49: получено 796 теорем из validation, предварительно принято 131, отброшено 665. Train не понадобился, 20 dev-задач исключены.
Пять принятых и пять отброшенных примеров — в [EXAMPLES.md](EXAMPLES.md). Набор — в [tasks_v2.jsonl](tasks_v2.jsonl), причины и распределение — в [rejected.jsonl](rejected.jsonl) и [REPORT.md](REPORT.md).
CPU-пакет [[kaggle-user-3]/p49-refs](kaggle/kernel-metadata.json) собран. Элаборация ещё не проверена. [apply_refs.py](apply_refs.py) применяет `results.json`.
[review.py](review.py) и [review_prompt.md](review_prompt.md) готовы. Модель не вызывал.
Все 11 тестов прошли.