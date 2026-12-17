"""Базовая линия блока 2: переменные теоремы по тексту модуля ДО неё (правила, без модели).

python3 measure.py  ->  out/report.md, out/predictions.jsonl
"""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
P50 = HERE.parent / 'p50' / 'out'
REPO = '/home/arapus/claude_2course_magistry/external/physkg_v3'
COMMIT = '89365c8'
OPEN, CLOSE = '([{⦃', ')]}⦄'
COMMAND = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|scoped|local|public|nonrec|unsafe)\s+)*'
    r'(namespace|section|end|variable|theorem|lemma|def|abbrev|instance|structure|class|inductive|'
    r'open|universe|set_option|example|macro|syntax|notation|attribute|import|mutual)\b[ \t]*(.*)', re.S)
DECLS = ('theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive', 'example')


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == '/-':
            depth, i = depth + 1, i + 2
        elif depth and two == '-/':
            depth, i = depth - 1, i + 2
        elif depth:
            out.append('\n' if text[i] == '\n' else '')
            i += 1
        elif two == '--':
            while i < len(text) and text[i] != '\n':
                i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def located_commands(text):
    """Команды верхнего уровня: строка с ключевым словом в начале и всё до следующей такой."""
    blocks = []
    for lineno, line in enumerate(strip_comments(text).split('\n'), 1):
        if COMMAND.match(line) or line.startswith('@['):
            if blocks and re.fullmatch(r'\s*@\[[^\]]*\]\s*', blocks[-1][1]):
                start, block = blocks[-1]
                blocks[-1] = start, block + '\n' + line
            else:
                blocks.append((lineno, line))
        elif blocks:
            start, block = blocks[-1]
            blocks[-1] = start, block + '\n' + line
    for lineno, block in blocks:
        match = COMMAND.match(block)
        if match:
            yield lineno, match.group(1), match.group(2).strip()


def commands(text):
    for _, command, rest in located_commands(text):
        yield command, rest


def groups(text, signature=False):
    """Скобочные группы верхнего уровня; в сигнатуре останавливаемся на первом ':' вне скобок."""
    depth, start, found = 0, 0, []
    for i, char in enumerate(text):
        if char in OPEN:
            if not depth:
                start = i
            depth += 1
        elif char in CLOSE:
            depth -= 1
            if not depth:
                found.append(text[start:i + 1])
        elif signature and not depth and char == ':':
            break
    return found


def split_group(group):
    """'(a b : T)' -> [('a','T'), ('b','T')]; '[T]' -> [(None,'T')]."""
    instance = group[0] == '['
    body = ' '.join(group[1:-1].split())
    depth, colon = 0, None
    for i, char in enumerate(body):
        if char in OPEN:
            depth += 1
        elif char in CLOSE:
            depth -= 1
        elif char == ':' and not depth and body[i:i + 2] != ':=':
            colon = i
            break
    if colon is None:
        return [(None, body)] if instance else []
    names, kind = body[:colon].split(), body[colon + 1:].split(':=')[0].strip()
    return [(None if instance else name, kind) for name in names]


def scan(text, target, *, locations=False):
    """Объявления в области видимости перед target. Возвращает None, если target не найден."""
    scopes = [{'name': None, 'namespace': False, 'vars': []}]
    earlier, once = [], []
    for lineno, command, rest in located_commands(text):
        if command in ('namespace', 'section'):
            name = rest.split()[0] if rest else None
            for part in (name.split('.') if name else [None]):
                scopes.append({'name': part, 'namespace': command == 'namespace', 'vars': []})
        elif command == 'end':
            for _ in (rest.split()[0].split('.') if rest else [None]):
                if len(scopes) > 1:
                    scopes.pop()
        elif command == 'variable':
            local = bool(re.search(r'\bin\s*$', rest))
            found = [(pair, lineno) for g in groups(rest) for pair in split_group(g)]
            (once if local else scopes[-1]['vars']).extend(found)
        elif command in DECLS:
            head = re.match(r"([^\s({\[⦃:]+)", rest)
            name = head.group(1).split('.{')[0] if head else ''
            prefix = [s['name'] for s in scopes if s['namespace']]
            full = name.removeprefix('_root_.') if name.startswith('_root_.') else '.'.join(prefix + [name])
            visible = [v for s in scopes for v in s['vars']] + once
            if command in ('theorem', 'lemma', 'def', 'abbrev') and full == target:
                result = {'variables': [pair for pair, _ in visible],
                          'earlier': [pair for pair, _ in earlier]}
                if locations:
                    result.update(target_line=lineno, variable_lines=[line for _, line in visible],
                                  earlier_lines=[line for _, line in earlier])
                return result
            signature = rest[head.end():] if head else rest
            earlier.extend((pair, lineno) for g in groups(signature, signature=True)
                           for pair in split_group(g))
            once = []
    return None


def normal(kind):
    kind = re.sub(r'\b(?:Type|Sort)(?:\s*\*|\s+_|\s+u\w*|\s+[vw]\b)', 'Type', kind)
    # ppExpr печатает полные имена, в исходнике они короткие: сравниваем последние компоненты (мягко).
    kind = re.sub(r"(?<![\w'.])(?:[^\W\d][\w']*\.)+(?=[^\W\d])", '', kind)
    return re.sub(r'\s+', '', kind)


def latest(pairs):
    """Одно объявление на имя (последнее выигрывает), анонимные экземпляры по типу."""
    table = {}
    for name, kind in pairs:
        table[name or '[' + normal(kind)] = (name, kind)
    return list(table.values())


def hits(gold, predicted, key):
    return sum((Counter(map(key, gold)) & Counter(map(key, predicted))).values())


KEYS = {'имя+тип': lambda p: (p[0], normal(p[1])), 'только тип': lambda p: normal(p[1]),
        'только имя': lambda p: p[0] or normal(p[1])}


def score(rows):
    total = sum(len(g) for g, _ in rows)
    result = {'gold': total, 'predicted': sum(len(p) for _, p in rows)}
    for label, key in KEYS.items():
        result[label] = sum(hits(g, p, key) for g, p in rows)
    with_vars = [(g, p) for g, p in rows if g]
    result['задачи целиком'] = sum(hits(g, p, KEYS['имя+тип']) == len(g) for g, p in with_vars)
    result['задач'] = len(with_vars)
    return result


def gold_vars(names=None):
    gold = {}
    for line in (P50 / 'binders.log').read_text().splitlines():
        data = json.loads(line)['data']
        if data.startswith('P50_BINDERS '):
            record = json.loads(data.removeprefix('P50_BINDERS '))
            if names is not None and record['name'] not in names:
                continue
            pairs = []
            for text in record['vars']:
                for name, kind in split_group(text):
                    if text[0] == '[' or (name and ('✝' in name or name == '_')):
                        name = None
                    pairs.append((name, kind))
            gold[record['name']] = pairs
    return gold


def source(path):
    proc = subprocess.run(['git', '-C', REPO, 'show', f'{COMMIT}:{path}'], capture_output=True, text=True)
    return None if proc.returncode else proc.stdout


ARMS = {'variable': lambda s: latest(s['variables']),
        'variable+соседи': lambda s: latest(s['earlier'] + s['variables'])}


def positive_control(gold):
    """Эталон, записанный как variable и пропущенный через тот же разбор."""
    rows = []
    for name, pairs in gold.items():
        lines = [f'variable {{{n} : {t}}}' if n else f'variable [{t}]' for n, t in pairs]
        found = scan('\n'.join(lines + [f'theorem _root_.{name} : True']), name)
        rows.append((pairs, found['variables']))
    return score(rows)


def main():
    tasks = json.loads((P50 / 'tasks.json').read_text())
    gold = gold_vars()
    found, losses = {}, Counter()
    for task in tasks:
        text = source(task['file'])
        result = None if text is None else scan(text, task['name'])
        if result is None:
            losses['нет файла' if text is None else 'теорема не найдена разбором'] += 1
        else:
            found[task['name']] = result
    lines = ['# Блок 2: базовая линия на правилах', '',
             f'Получено задач {len(tasks)}, принято {len(found)}, отброшено {sum(losses.values())}: {dict(losses)}.',
             'dev: первые 20 задач порядка P50, отложенные: остальные 20.', '',
             '| набор | способ | эталон | предсказано | имя+тип | только тип | только имя | теоремы целиком |',
             '|---|---|---|---|---|---|---|---|']

    def row(split, arm, s):
        share = lambda k: f"{s[k]}/{s['gold']} ({100 * s[k] / max(s['gold'], 1):.0f}%)"
        lines.append(f"| {split} | {arm} | {s['gold']} | {s['predicted']} | {share('имя+тип')} | "
                     f"{share('только тип')} | {share('только имя')} | {s['задачи целиком']}/{s['задач']} |")

    row('все 40', 'контроль+ (эталон)', positive_control(gold))
    for split, part in (('dev', tasks[:20]), ('отложенные', tasks[20:])):
        names = [t['name'] for t in part if t['name'] in found]
        files = {t['name']: t['file'] for t in part}
        for arm, build in ARMS.items():
            predicted = {n: build(found[n]) for n in names}
            row(split, arm, score([(gold[n], predicted[n]) for n in names]))
            foreign = []
            for i, n in enumerate(names):
                other = next(o for o in names[i + 1:] + names[:i] if files[o] != files[n])
                foreign.append((gold[n], predicted[other]))
            row(split, arm + ', контроль− (чужой модуль)', score(foreign))
    out = HERE / 'out'
    out.mkdir(exist_ok=True)
    (out / 'report.md').write_text('\n'.join(lines) + '\n')
    with (out / 'predictions.jsonl').open('w') as handle:
        for task in tasks:
            name = task['name']
            record = {'name': name, 'gold': gold[name],
                      'predicted': {a: b(found[name]) for a, b in ARMS.items()} if name in found else None}
            handle.write(json.dumps(record, ensure_ascii=False) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
