# Карта проекта для Claude и Codex

Общий вход для навигации. Это ручная карта назначения разделов; точные файлы и строки ищутся через `atlas.py`. Карта отражает состояние на 2026-11-20 и не заменяет актуальные tickets и STATUS.

## Куда смотреть

| Вопрос | Начать здесь |
| --- | --- |
| Общая цель и правила работы | [[../README]], [[../AGENTS]], [[../CLAUDE]], [[../CODEX]] |
| Текущая работа и передача между агентами | [[../collab/active/agent-context]], [[../collab/active/next-actions]], `collab/tickets/`, `collab/handoffs/` |
| Магистерская постановка | [[../thesis/agent_formalized_tasks/README]], `thesis/requirements/` |
| LAS: принципы, состояние, архитектура | [[../thesis/agent_formalized_tasks/las_v2/PRINCIPLES]], [[../thesis/agent_formalized_tasks/las_v2/STATUS]], [[../thesis/agent_formalized_tasks/las_v2/PANEL]], [[../thesis/agent_formalized_tasks/las_v2/CONCEPT_MAP]] |
| LAS: эксперименты и результаты | `thesis/agent_formalized_tasks/las_v2/`, `thesis/agent_formalized_tasks/benchmark/` |
| LAS: исполняемые инструменты | `tools/las_*.py`, `tools/las_run_kernel/`, `tools/test_las_*.py` |
| Семинары и обзоры | `seminars/ai4science-literature-review/`, `seminars/physlib-math-physics-agents/`, `seminars/physlib-repeat-seminar-2026-10/` |
| Сквозные документы и проверки | `docs/`, включая `docs/claim-verification-system/` |
| Память о ходе работы | `memory/current-session.md`, `memory/status-journal.md` |

## Границы и источник истины

- `collab/tickets/` — задачи и исполнители; рабочее состояние сверять с `collab/active/` и результатами, поскольку заметки могут устареть.
- `thesis/agent_formalized_tasks/las_v2/` — документы и артефакты LAS; `STATUS.md` описывает текущую готовность, `PRINCIPLES.md` — обязательные ограничения, `PANEL.md` — краткую панель блоков.
- `tools/` — код; утверждение о поведении проверять по коду и при необходимости узкой проверкой, а не только по заметкам.
- `cache/`, `out/`, `outputs/` — производные данные. Индекс поиска тоже производный и лежит в `cache/intermediate/`.
- Запечатанные наборы `SEALED_*`, ключи и приватные ответы исключены из общего индекса. Их нельзя открывать через навигационный поиск.

## Как пользоваться

```bash
python3 project_atlas/atlas.py map
python3 project_atlas/atlas.py search 'почему LAS воздерживается'
python3 project_atlas/atlas.py search 'las_run.py'
python3 project_atlas/atlas.py file tools/las_run.py
```

`search` автоматически обновляет локальный индекс и возвращает `путь:строка` с фрагментом. Для смыслового поиска по научным материалам есть отдельный `tools/thesis_search.py`; он не заменяет эту карту. Ответ агент формулирует после чтения найденных источников и проверки их актуальности. Индекс не знает назначение каждого файла безошибочно: описание берётся из заголовка или начала файла, а папки выше описаны вручную.

## Почему так

Для этого репозитория выбран локальный SQLite FTS5: не требует сервера, ключей и новой модели, даёт быстрый полнотекстовый поиск и ранжирование. Изучен [code-atlas](https://github.com/mikeschlottig/code-atlas): близкая архитектура, но лицензия обозначена как Private, поэтому его код не использован; отдельный сервис здесь также избыточен. Техническая основа: [SQLite FTS5](https://www.sqlite.org/fts5.html), [правила фильтрации ripgrep](https://github.com/BurntSushi/ripgrep/blob/master/GUIDE.md). Решение пересмотреть, если реальные вопросы регулярно не находят нужный файл.
