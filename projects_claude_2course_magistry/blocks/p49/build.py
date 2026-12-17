import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import re
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory

from rules import (compound_lean_name, fewer_than_eight_words, long_type, near_duplicate,
                   no_assertion, refers_to_declaration, type_key, uninformative)


HERE = Path(__file__).resolve().parent
P11 = HERE.parent / 'p11'
P31 = HERE.parent / 'p31'
CORPUS = P11 / 'corpus/out/decls.jsonl.gz'
SPLITS = HERE.parent / 'p30/splits.json'
MODULE = re.compile(rb',"module":"(Physlib\.[^"]+)"')
REASONS = {
    'dev_task': 'Задача или точная копия из dev P31',
    'uninformative': 'Пустое или неинформативное описание',
    'declaration_reference': 'Упоминание другого объявления по имени',
    'compound_lean_name': 'Составное Lean-имя в обратных кавычках',
    'short_description': 'Меньше восьми слов прозы',
    'no_assertion': 'Отсутствует распознаваемый глагол-утверждение или отношение',
    'long_type': 'Тип длиннее 600 символов',
    'near_duplicate': 'Почти дубликат принятого типа',
    'reference_not_elaborated': 'Эталон не прошёл проверку Lean',
}


def split_modules(path, split):
    # Select one array from the pretty-printed P30 file without decoding other arrays.
    if split not in ('validation', 'train'):
        raise ValueError(f'Split {split} is outside P49')
    with path.open('rb') as source:
        for line in source:
            if line.strip() == f'"{split}": ['.encode():
                modules = set()
                for line in source:
                    if line.strip() in (b']', b'],'):
                        return modules
                    modules.add(json.loads(line.strip().removesuffix(b',')))
    raise ValueError(f'Missing or truncated {split} array')


def corpus_rows(path, modules):
    allowed = {module.encode() for module in modules}
    with gzip.open(path, 'rb') as source:
        for line in source:
            if (match := MODULE.search(line)) and match[1] in allowed:
                yield json.loads(line)


def read_dev():
    batch = read_json(P31 / 'out/lean_batch.json')
    context = read_json(P31 / 'context.json')
    refs = {(r['id'].split('-')[1], r['name'], r['original']) for r in batch['rows']}
    if len(refs) != 20 or {key for key, _, _ in refs} != set(context):
        raise ValueError('Expected the 20 archived P31 dev tasks')
    return batch['physlib_commit'], (
        {name for _, name, _ in refs}, {type_key(typ) for _, _, typ in refs},
        {normalize(entry['gold']['docstring']).casefold() for entry in context.values()}
    )


def normalize(doc):
    return ' '.join((doc or '').split())


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def read_rows(path):
    with path.open(encoding='utf-8') as source:
        return [json.loads(line) for line in source]


def write_text(path, text):
    with NamedTemporaryFile('w', encoding='utf-8', dir=path.parent, delete=False) as output:
        temp = Path(output.name)
        try:
            output.write(text)
            output.close()
            temp.replace(path)
        finally:
            temp.unlink(missing_ok=True)


def write_rows(path, rows):
    write_text(path, ''.join(json.dumps(row, ensure_ascii=False) + '\n' for row in rows))


def reason(row, dev, declarations):
    doc, typ, name = row['docstring'], row['lean_type'], row['name']
    names, types, docs = dev
    if name in names or (doc and doc.casefold() in docs) or type_key(typ) in types:
        return 'dev_task'
    checks = (
        ('uninformative', lambda: uninformative(doc)),
        ('declaration_reference', lambda: refers_to_declaration(doc, name, declarations)),
        ('compound_lean_name', lambda: compound_lean_name(doc)),
        ('short_description', lambda: fewer_than_eight_words(doc)),
        ('no_assertion', lambda: no_assertion(doc)),
        ('long_type', lambda: long_type(typ)),
    )
    return next((label for label, test in checks if test()), None)


def select(rows, split, dev, declarations, seen, accepted, rejected):
    for source in rows:
        for name in (source['name'], *source.get('type_deps', ()), *source.get('value_deps', ())):
            for key in (name, name.rsplit('.', 1)[-1]):
                declarations[key].add(name)
    for source in sorted(rows, key=lambda r: (r['module'], r['name'])):
        if split == 'train' and len(accepted) >= 100:
            break
        if not source['is_theorem']:
            continue
        name, module = source['name'], source['module']
        row = {'id': f'p49:{name}', 'name': name, 'module': module, 'file': source['file'],
               'docstring_original': source['docstring'], 'docstring': normalize(source['docstring']),
               'lean_type': source['type'], 'area': module.split('.')[1],
               'flags': {'split': split, 'lean_reference': 'pending', 'self_containment': 'unreviewed'}}
        if label := reason(row, dev, declarations):
            rejected.append({**row, 'reason': label})
        elif previous := near_duplicate(row['lean_type'], seen):
            rejected.append({**row, 'reason': 'near_duplicate', 'duplicate_of': previous})
        else:
            seen[type_key(row['lean_type'])] = row['id']
            accepted.append(row)


def write_examples(accepted, rejected):
    diverse = list({row['reason']: row for row in reversed(rejected)}.values())[::-1]
    lines = ['# P49 — примеры отбора', '', '## Приняты правилами', '']
    for row in accepted[:5]:
        lines += [f'### {row["name"]}', '', row['docstring'], '', '```lean', row['lean_type'], '```', '']
    lines += ['## Отброшены', '']
    for row in diverse[:5]:
        lines += [f'### {row["name"]}', '', row['docstring'] or 'Описание отсутствует.', '',
                  f'Причина — {REASONS[row["reason"]]}.', '']
    write_text(HERE / 'EXAMPLES.md', '\n'.join(lines))


def write_report(accepted, rejected, directory=HERE):
    lines = ['# P49 — оценочный набор переводчика', '',
             'Приём по правилам предварительный до проверки Lean и самодостаточности.', '',
             '| Источник | Получено | Принято | Отброшено |', '|---|---:|---:|---:|']
    for split in ('validation', 'train', 'Всего'):
        good, bad = (sum(split in ('Всего', r['flags']['split']) for r in rows)
                     for rows in (accepted, rejected))
        lines.append(f'| {split} | {good + bad} | {good} | {bad} |')
    lines += ['', '| Причина | Отброшено |', '|---|---:|']
    reasons = Counter(r['reason'] for r in rejected)
    lines += [f'| {description} | {reasons[key]} |' for key, description in REASONS.items()]
    lines += ['', '| Раздел Physlib | Получено | Принято | Отброшено |', '|---|---:|---:|---:|']
    good, bad = (Counter(r['area'] for r in rows) for rows in (accepted, rejected))
    lines += [f'| {area} | {good[area] + bad[area]} | {good[area]} | {bad[area]} |'
              for area in sorted(good.keys() | bad.keys())]
    statuses = Counter(r['flags']['lean_reference'] for r in accepted)
    lines += ['', f'Эталонов подтверждено Lean — {statuses["verified"]}. '
              f'Ожидают проверки — {statuses["pending"]}.', '',
              'Данные — P11 и validation P30. Train используется только для добора до 100. '
              'Архив P31 задаёт 20 исключений dev по имени, типу и описанию. '
              'Порядок проверки фиксирован. У каждой отброшенной строки указана первая причина. '
              'Слова считаются в прозе вне обратных кавычек. Почти дубликаты сравниваются '
              'по токенам с нормализацией имён связанных переменных и номеров вселенных.', '',
              '`python3 apply_refs.py results.json` применяет результаты CPU-пакета. '
              '`review.py --command ...` сохраняет оценку модели отдельно.']
    write_text(directory / 'REPORT.md', '\n'.join(lines) + '\n')


def reference_batch(rows, commit):
    sys.dont_write_bytecode = True
    if str(P11) not in sys.path:
        sys.path.insert(0, str(P11))
    from p11 import digest

    refs = [{**{k: row[k] for k in ('id', 'name', 'file', 'lean_type')}, 'original': row['lean_type']}
            for row in rows]
    batch = {'physlib_commit': commit, 'rows': sorted(refs, key=lambda r: r['id'])}
    return {**batch, 'batch_id': digest(batch)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--examples-only', action='store_true')
    args = parser.parse_args()
    commit, dev = read_dev()
    accepted, rejected, seen = [], [], {}
    declarations = defaultdict(set)
    validation = split_modules(SPLITS, 'validation')
    select(list(corpus_rows(CORPUS, validation)), 'validation', dev, declarations, seen, accepted, rejected)
    if len(accepted) < 100:
        train = split_modules(SPLITS, 'train')
        if validation & train:
            raise ValueError('P30 train and validation overlap')
        select(list(corpus_rows(CORPUS, train)), 'train', dev, declarations, seen, accepted, rejected)
    write_examples(accepted, rejected)
    if args.examples_only:
        return
    batch = reference_batch(accepted, commit)
    from p11 import write_checker_package

    package = HERE / 'kaggle'
    package.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='.package-', dir=HERE) as temp:
        write_checker_package(batch, Path(temp), '[kaggle-user-3]/p49-refs', 'p49-refs')
        for path in Path(temp).iterdir():
            path.replace(package / path.name)
    write_rows(HERE / 'tasks_v2.jsonl', accepted)
    write_rows(HERE / 'rejected.jsonl', rejected)
    write_report(accepted, rejected)


if __name__ == '__main__':
    main()
