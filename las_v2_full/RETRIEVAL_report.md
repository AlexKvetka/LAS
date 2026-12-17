---
tags: [thesis, las, retrieval, LAS-036, LAS-050]
date: 2026-12-15
status: complete (research-only, leak-free docstring queries)
---

# LAS-036 / LAS-050: честный замер поиска теорем по docstring

Связано: [[../../../collab/tickets/LAS-036|LAS-036]], [[../../../collab/tickets/LAS-050|LAS-050]], [[IMPROVE_ROADMAP]].

## Протокол

- Команда: `python3 tools/las_search2.py evaluate --backend tfidf --n-per-library 1000` → `retrieval_eval_2026_12_15.json`.
- Корпус: 33 756 теорем (`pairs_docstring.jsonl.gz`), из них 31 424 Mathlib и 2 332 PhysLib. Модули разработочных кейсов (`twohdm`, `anomaly`, `quantuminfo`, `resourcetheory`, `elliptic`, `hohmann`, `standardmodel`) отфильтрованы до индексации; `sealed_` исключены.
- Запрос: естественно-языковое описание (`nl`) целевой теоремы. Индекс кандидатов содержит только имя (вес ×3) и Lean-тип, **без docstring цели**. 2000 запросов (по 1000 на библиотеку, seed = 36).
- Методы: базовый `BM25` и `hybrid` — слияние BM25 и TF-IDF по типам/именам через reciprocal rank fusion (RRF, k = 60).

## Результаты

| Выборка | Метод | recall@1 | recall@5 | recall@20 | MRR@20 |
|---|---|---:|---:|---:|---:|
| Mathlib (n=1000) | BM25 | 0,281 | 0,525 | 0,644 | 0,3893 |
| Mathlib (n=1000) | Hybrid (RRF + TF-IDF) | 0,284 | 0,536 | **0,659** | 0,3962 |
| PhysLib (n=1000) | BM25 | **0,325** | **0,566** | **0,714** | **0,4333** |
| PhysLib (n=1000) | Hybrid (RRF + TF-IDF) | 0,322 | 0,560 | 0,701 | 0,4285 |
| Все (n=2000) | BM25 | 0,303 | 0,5455 | 0,679 | 0,4113 |
| Все (n=2000) | Hybrid (RRF + TF-IDF) | 0,303 | 0,548 | 0,680 | 0,4124 |

## Интерпретация и ограничения

- На всей выборке гибрид даёт лишь **+0,1 п.п.** recall@20 (и +0,0011 MRR). Прирост на Mathlib (+1,5 п.п.) компенсируется ухудшением на PhysLib (−1,3 п.п.).
- Парный бутстрэп/тест значимости в этом прогоне не считался, поэтому различия нельзя объявлять статистически доказанными; практический эффект TF-IDF-гибрида мал.
- Запросы — это docstring библиотечных теорем, а не связный текст физической статьи. Вместе с результатом [[article_holdout_2026_12_05/RESULTS_LOOK1_2026_12_15]] (0/4 полного покрытия корпусом) это указывает, что улучшение лексического/гибридного ранжирования — не главный рычаг LAS на текущем этапе.
- Нейросетевая модель `paraphrase-multilingual-MiniLM-L12-v2` закэширована локально, но в этом прогоне не запускалась (во избежание повторной нагрузки на CPU после проблемы LAS-049).

## Исправления и валидация

- Исправлен вызов `fuse` в CLI-подкоманде `search` (`args.k` передавался позиционно в `*rankings` вместо `k=args.k`) и в `tools/test_las_search2.py`.
- `python3 -m pytest tools/test_las_search2.py tools/test_las_seglint.py -q` — **7 passed**.
