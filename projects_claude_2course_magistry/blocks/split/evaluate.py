"""Мера блока 1 против разметки: границы начала шагов (±TOL) и тип на совпавших шагах.

python3 evaluate.py gold LABEL_DIR            # *.marked -> data/gold_<кто>.jsonl
python3 evaluate.py score GOLD.jsonl PRED.jsonl
"""
import json, re, sys
from pathlib import Path

H = Path(__file__).resolve().parent
MARK = re.compile(r'⟦(definition|assumption|claim|derivation|skip)⟧')
TOL = 15


def parse(marked, original):
    """Сегменты из размеченной копии; ошибка, если текст изменён."""
    parts = MARK.split(marked)
    if ''.join(parts[::2]) != original or parts[0].strip():
        raise ValueError('размеченный текст отличается от исходного или начало без метки')
    pos, out = len(parts[0]), []
    for label, body in zip(parts[1::2], parts[2::2]):
        a, b = pos + len(body) - len(body.lstrip()), pos + len(body.rstrip())
        if label != 'skip' and a < b:
            out.append((a, b, label))
        pos += len(body)
    return out


def match(gold, pred, text, tol=TOL):
    """Пары (gold, pred) по началу шага, каждое не более одного раза; команды-заголовки перед началом не считаются."""
    from split import trim
    start = lambda s: trim(text, s[0], s[1])[0]
    free, pairs = list(pred), []
    for g in gold:
        near = [p for p in free if abs(start(p) - start(g)) <= tol]
        if near:
            best = min(near, key=lambda p: abs(start(p) - start(g)))
            free.remove(best)
            pairs.append((g, best))
    return pairs


def score(gold, pred, texts):
    ng = np = nm = right = 0
    rows = {}
    for doc, text in texts.items():
        g, p = gold.get(doc, []), pred.get(doc, [])
        pairs = match(g, p, text)
        ok = sum(a[2] == b[2] for a, b in pairs)
        rows[doc] = dict(gold=len(g), pred=len(p), matched=len(pairs), kind_right=ok)
        ng, np, nm, right = ng + len(g), np + len(p), nm + len(pairs), right + ok
    precision, recall = nm / np if np else 0, nm / ng if ng else 0
    total = dict(gold=ng, pred=np, matched=nm, precision=round(precision, 3), recall=round(recall, 3),
                 f1=round(2 * precision * recall / (precision + recall), 3) if nm else 0,
                 kind_accuracy=round(right / nm, 3) if nm else 0)
    return {'total': total, 'docs': rows}


def load(path):
    out = {}
    for line in open(path, encoding='utf-8'):
        r = json.loads(line)
        if 'span' in r:
            out.setdefault(r['doc_id'], []).append((*r['span'], r['kind']))
    return {k: sorted(v) for k, v in out.items()}


def main(argv):
    docs = [json.loads(x) for x in open(H / 'data/docs.jsonl', encoding='utf-8')]
    texts = {d['doc_id']: d['text'] for d in docs}
    if argv[0] == 'gold':
        for d in docs:
            marked = (Path(argv[1]) / f"{d['name']}.marked").read_text(encoding='utf-8')
            for n, (a, b, k) in enumerate(parse(marked, d['text']), 1):
                print(json.dumps({'step_id': f"{d['doc_id']}/g{n:03d}", 'doc_id': d['doc_id'], 'span': [a, b],
                                  'text': d['text'][a:b], 'kind': k, 'labeler': argv[2]}, ensure_ascii=False))
    else:
        print(json.dumps(score(load(argv[1]), load(argv[2]), texts), ensure_ascii=False, indent=1))


if __name__ == '__main__':
    main(sys.argv[1:])
