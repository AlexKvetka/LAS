"""Rank pre-theorem binders and evaluate the fixed rules on P50."""
import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
import json
import math
import re

import measure


IDENT = re.compile(r"[^\W\d][\w'′]*", re.UNICODE)
CODE = re.compile(r'`([^`]+)`|\$([^$]+)\$')
CASE_BOUNDARY = re.compile(r'(?<=[a-z])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])')
STOP = set('a an and as at be by for from has in is it of on or that the to was with'.split())
GENERIC_TYPES = {'type', 'sort', 'fin', 'real', 'nat', 'complex', 'int'}


@dataclass(frozen=True)
class Candidate:
    name: str | None
    kind: str
    distance: int
    scoped: bool = False

    @property
    def pair(self):
        return self.name, self.kind


def candidates_from_scan(found):
    """Keep the same winners and ordering as measure.ARMS['variable+соседи']."""
    table = {}
    for key, lines in (('earlier', 'earlier_lines'), ('variables', 'variable_lines')):
        for (name, kind), line in zip(found[key], found[lines], strict=True):
            table[name or '[' + measure.normal(kind)] = Candidate(
                name, kind, found['target_line'] - line, scoped=key == 'variables')
    return list(table.values())


def words(text):
    return {
        word.lower().removesuffix('s') if len(word) > 4 and word.lower().endswith('s')
        else word.lower()
        for word in IDENT.findall(CASE_BOUNDARY.sub(' ', text.replace('_', ' ')))
        if len(word) > 1 and word.lower() not in STOP
    }


def referenced_names(kind, names):
    # A qualified projection can depend on its head, as in x.domain.
    # The final component in A.B is not a local reference to B.
    return {m[0] for m in IDENT.finditer(kind)
            if m[0] in names and (not m.start() or kind[m.start() - 1] != '.')}


def choose(candidates, docstring):
    """The only inputs are pre-theorem binders and the natural-language description."""
    if len(candidates) <= 1:
        return list(candidates)
    names = {c.name for c in candidates if c.name}
    prose = CODE.sub(' ', docstring)
    tokens = set(IDENT.findall(docstring))
    code_names = {name for match in CODE.finditer(docstring)
                  for name in IDENT.findall(match[1] or match[2])}
    terms = words(prose)
    dependencies = {c: referenced_names(c.kind, names) - {c.name} for c in candidates}

    def rank(candidate):
        name, kind = candidate.pair
        type_terms = words(kind) - GENERIC_TYPES
        type_terms -= words(' '.join(dependencies[candidate]))
        lexical = min(2, len(type_terms & terms)) * 2.0
        if '→' in kind and {'function', 'map', 'operator'} & terms:
            lexical += 1.5
        if name in code_names:
            lexical += 5
        elif name in tokens and name.lower() not in STOP:
            lexical += 3
        is_hypothesis = (name and name.startswith('h')
                         and (len(name) > 1 or dependencies[candidate]))
        proximity = 3 / (1 + math.log1p(candidate.distance) / 3)
        return proximity + 1.5 * candidate.scoped + lexical - 3 * bool(is_hypothesis)

    ordered = sorted(candidates, key=rank, reverse=True)
    # For small pools keep up to three seeds, then grow sublinearly.
    limit = min(len(candidates) - 1, max(3, math.isqrt(len(candidates))))
    selected = set(ordered[:limit])
    # Add named dependencies transitively, plus instances whose local arguments
    # are all available. Constants such as ℝ do not trigger unrelated instances.
    while True:
        needed = {dep for c in selected for dep in dependencies[c]}
        available = {c.name for c in selected if c.name} | needed
        extra = {c for c in candidates if c.name in needed or
                 (c.name is None and dependencies[c] and dependencies[c] <= available)}
        if extra <= selected:
            break
        selected.update(extra)
    return [c for c in candidates if c in selected]


def nearest(candidates, count):
    return sorted(candidates, key=lambda c: c.distance)[:count]


def inject_gold(candidates, gold):
    """Multiset union by the evaluator's key, keeping ordinary false positives."""
    key = measure.KEYS['имя+тип']
    missing = Counter(map(key, gold)) - Counter(map(key, candidates))
    augmented = list(candidates)
    for pair in gold:
        if missing[key(pair)]:
            augmented.append(pair)
            missing[key(pair)] -= 1
    return augmented


def aggregate(tasks, gold, load_source):
    arms = ('до отбора', 'после отбора', 'столько же ближайших',
            'контроль− (чужое описание)', 'контроль+ (подмешан эталон)')
    rows = {arm: [] for arm in arms}
    losses = Counter()
    for i, task in enumerate(tasks):
        document = load_source(task['file'])
        found = None if document is None else measure.scan(
            document, task['name'], locations=True)
        if found is None:
            losses['нет файла' if document is None else 'цель не найдена'] += 1
            expected = gold[task['name']]
            for arm in arms:
                # Positive control tests the evaluator even for an unparsed task.
                prediction = inject_gold([], expected) if arm == arms[-1] else []
                rows[arm].append((expected, prediction, False))
            continue
        pool = candidates_from_scan(found)
        selected = choose(pool, task['docstring'])
        foreign = next(
            tasks[j]['docstring'] for j in list(range(i + 1, len(tasks))) + list(range(i))
            if tasks[j]['file'] != task['file'] and tasks[j]['docstring'] != task['docstring']
        )
        original = [c.pair for c in pool]
        expected = gold[task['name']]
        predictions = (original, [c.pair for c in selected],
                       [c.pair for c in nearest(pool, len(selected))],
                       [c.pair for c in choose(pool, foreign)], inject_gold(original, expected))
        for arm, predicted in zip(arms, predictions, strict=True):
            rows[arm].append((expected, predicted, True))
    return {
        arm: (measure.score([(g, p) for g, p, parsed in cases if parsed]),
              measure.score([(g, p) for g, p, _ in cases]))
        for arm, cases in rows.items()
    }, losses


def metrics(score):
    hits, predicted, gold = (score[key] for key in ('имя+тип', 'predicted', 'gold'))
    return (hits / predicted if predicted else 0, hits / gold if gold else 0,
            2 * hits / (predicted + gold) if predicted + gold else 0)


def report(splits):
    lines = ['# Блок 2. Отбор кандидатов по описанию', '',
             'Сопоставление использует имя и нормализованный тип из measure.py. '
             'Точность, полнота и F1 рассчитаны по сумме переменных. '
             '«Целиком» означает покрытие всех эталонных переменных среди задач '
             'с непустым эталоном, как в measure.py.', '']
    for split, _, losses, size in splits:
        lines.append(f'- {split} — получено {size}, разобрано {size - sum(losses.values())}, '
                     f'потери разбора {dict(losses)}.')
    for coverage, title in enumerate(('Только разобранные задачи',
                                      'Все задачи, включая потери разбора')):
        lines.extend(['', f'## {title}', '',
                      '| Выборка | Способ | Кандидаты | Совпало / эталон | Точность | Полнота | F1 | Целиком |',
                      '|---|---|---:|---:|---:|---:|---:|---:|'])
        for split, scores, _, _ in splits:
            for arm, tables in scores.items():
                score = tables[coverage]
                precision, recall, f1 = metrics(score)
                lines.append(
                    f"| {split} | {arm} | {score['predicted']} | "
                    f"{score['имя+тип']}/{score['gold']} | {precision:.1%} | {recall:.1%} | "
                    f"{f1:.1%} | {score['задачи целиком']}/{score['задач']} |")
    lines.extend(['', 'Положительный контроль пропускает через оценку объединение кандидатов '
                  'и эталона с учётом кратности. В нём проверяется 100% полнота. '
                  'Для отсутствующего разбора в этой строке оценке передаётся подмешанный эталон.',
                  'Для отрицательного контроля описание берётся у следующей по порядку задачи '
                  'из другого файла с отличающимся описанием, с циклическим переходом. '
                  'В сравнении по близости сохраняется размер списка после замыкания зависимостей.',
                  'Остальные строки считают отсутствующий разбор пустым предсказанием.',
                  '', '## Правила отбора', '',
                  'Кандидатов ранжируем по упоминаниям имён и лексике типов в описании, '
                  'расстоянию в строках и области видимости. Имена, похожие на имена гипотез, '
                  'получают штраф. Из ранжированного списка берём ограниченное число кандидатов '
                  'и добавляем транзитивные зависимости типов и связанные экземпляры. '
                  'Имя цели используется только для поиска границы в исходном файле. '
                  'Отбор получает кандидатов, расстояния и описание.'])
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--holdout', action='store_true',
                        help='evaluate the frozen rules on both splits and write out/choose_report.md')
    args = parser.parse_args()
    tasks = json.loads((measure.P50 / 'tasks.json').read_text(encoding='utf-8'))
    parts = [('dev', tasks[:20])]
    if args.holdout:
        parts.append(('отложенные', tasks[20:]))
    gold = measure.gold_vars({task['name'] for _, part in parts for task in part})
    load_source = lru_cache(maxsize=None)(measure.source)
    summary = report([(label, *aggregate(part, gold, load_source), len(part))
                      for label, part in parts])
    if args.holdout:
        (measure.HERE / 'out' / 'choose_report.md').write_text(summary, encoding='utf-8')
    print(summary, end='')


if __name__ == '__main__':
    main()
