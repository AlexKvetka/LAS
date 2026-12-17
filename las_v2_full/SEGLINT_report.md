---
tags: [thesis, las, segmentation, LAS-037, LAS-051]
date: 2026-12-15
status: complete (deterministic lint; candidates for manual review)
---

# LAS-037 / LAS-051: проверка разбиений B1 линтером `las_seglint.py`

Связано: [[../../../collab/tickets/LAS-037|LAS-037]], [[../../../collab/tickets/LAS-051|LAS-051]].

## Что проверяет линтер

Схему списка шагов, уникальность ID, существование ссылок `depends_on` и отсутствие циклов, дубли нормализованных утверждений, а также маркеры рисков по правилам `splitter_rules_v2.md`. Линтер не оценивает математическую истинность. Полный машинный вывод сохранён в `seglint_raw_2026_12_15.json`.

## Результаты на открытых dev-наборах

| Набор | Всего шагов | Ошибки схемы/циклов | Находки | Коды |
|---|---:|---:|---:|---|
| `rehearsal/pred_steps.json` (val, Lohitsiri–Tong) | 39 | 0 | 3 | `R9_transfer` ×3 (P13, P17, P23) |
| `e1_splitter/blind_steps.yaml` (кейс 1, слепое разбиение) | 48 | 0 | 31 | `R15_risk_only` ×17, `R3_direction` ×9, `R10_quantifiers` ×5 |
| `e2e2/steps.json` | 46 | 0 | 5 | `R3_direction` ×4, `duplicate_claim` ×1 (`S16o, S17o, S27`) |

Проверка цитат по полному тексту статьи в этом прогоне не запускалась: `--source` требует отдельного допустимого текста статьи, а локальные сверки опирались на структурные правила и поля `text_span`.

## Интерпретация

- Структурных ошибок (циклы, висячие ссылки, невалидная схема) не найдено.
- На кейсе 1 треть шагов (17/48) имеет маркер неявного обязательства (`R15`), а 9 шагов помечены как смешивающие необходимость и достаточность (`R3`) — это совпадает с ранее найденной моделью тенденцией делать формулировку сильнее или объединять два направления.
- Дубль `S16o, S17o, S27` — кандидат на объединение шагов с несколькими цитатами по R14, а не обязательно лишний шаг.

## Воспроизведение

```bash
python3 tools/las_seglint.py thesis/agent_formalized_tasks/las_v2/rehearsal/pred_steps.json --json
python3 tools/las_seglint.py thesis/agent_formalized_tasks/las_v2/e1_splitter/blind_steps.yaml --json
python3 tools/las_seglint.py thesis/agent_formalized_tasks/las_v2/e2e2/steps.json --json
```
Тесты: `python3 -m pytest tools/test_las_seglint.py -q` — зелёные (в составе 7 passed вместе с `test_las_search2`).
