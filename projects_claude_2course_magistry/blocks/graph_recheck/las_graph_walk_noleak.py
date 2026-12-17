#!/usr/bin/env python3
"""Сравнение исходного Walk и двух вариантов со статистикой вне held."""

import collections
import hashlib
import json
import math
from pathlib import Path
import re

from las_graph_v2 import boot, lean_deps, load_decls, resolver
from las_search2 import BM25, ROOT

D = ROOT / 'thesis/agent_formalized_tasks/las_v2'
rows, _ = load_decls(D / 'dataset/decls_physlib_89365c8.jsonl.gz')
idx = {r['name']: i for i, r in enumerate(rows)}
lt, lv = lean_deps(rows, resolver(idx))
inst = {i for i, r in enumerate(rows) if r['kind'] == 'instance'}
mods = [r['module'] for r in rows]
held_modules = {
    m for m in set(mods)
    if int(hashlib.md5(m.encode()).hexdigest(), 16) % 5 == 0
}

SRC = ROOT / 'external/physkg_v3/physlib'  # .lean того же коммита, только читается
imports = {}
for f in SRC.rglob('*.lean'):
    m = '.'.join(f.relative_to(SRC).with_suffix('').parts)
    imports[m] = re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Physlib[\w.]*)', f.read_text(errors='replace'), re.M)
_cl = {}


def closure(m):
    if m not in _cl:
        seen, stack = set(), [m]
        while stack:
            for x in imports.get(stack.pop(), ()):
                if x not in seen:
                    seen.add(x)
                    stack.append(x)
        _cl[m] = seen
    return _cl[m]


def visible(t, i):
    """только то, что реально доступно из файла теоремы: выше в том же файле или в импортах."""
    if i == t or i in inst:
        return False
    if mods[i] == mods[t]:
        return (rows[i]['line'] or 0) < (rows[t]['line'] or 0)
    return mods[i] in closure(mods[t])


def dependency_weights(source_ids):
    """Счётчики по исходящим рёбрам деклараций из заданного корпуса."""
    type_counts = collections.Counter(d for i in source_ids for d in lt[i])
    pv = collections.Counter(d for i in source_ids for d in lv[i])
    n = len(source_ids)
    idf = {d: math.log(n / (1 + count)) for d, count in type_counts.items()}
    idf2 = {d: math.log(n / (1 + count)) for d, count in pv.items()}
    return idf, idf2


def sidedown(t, users, weights, can_use_body, n=50):
    """Вверх по связям формулировок, вниз по разрешённым телам."""
    idf, idf2 = weights
    scores = collections.defaultdict(float)
    for d in lt[t] - inst:
        for candidate in users.get(d, ()):
            if candidate != t and rows[candidate]['kind'] == 'theorem':
                scores[candidate] += idf.get(d, 0)
    for candidate in scores:
        scores[candidate] /= math.sqrt(1 + sum(idf.get(d, 0) for d in lt[candidate] - inst))

    neighbors = [
        c for c in sorted(scores, key=lambda i: (-scores[i], i))
        if visible(t, c) and can_use_body(t, c) and t not in lv[c]
    ]
    down_scores = collections.defaultdict(float)
    for c in neighbors[:n]:
        for d in lv[c]:
            down_scores[d] += scores[c] * idf2.get(d, 0)
    return [
        c for c in sorted(down_scores, key=lambda i: (-down_scores[i], i))
        if visible(t, c)
    ]


def all_visible_bodies(t, c):
    return True


def imported_held_bodies(t, c):
    return mods[c] not in held_modules or mods[c] in closure(mods[t])


def nonheld_bodies(t, c):
    return mods[c] not in held_modules


def rrf(*ls, k=10):
    sc = collections.defaultdict(float)
    for l in ls:
        for r, i in enumerate(l[:200], 1):
            sc[i] += 1 / (k + r)
    return sorted(sc, key=lambda i: (-sc[i], i))



def main():
    all_ids = range(len(rows))
    train_ids = [i for i in all_ids if mods[i] not in held_modules]
    eval_ids = [
        t for t, r in enumerate(rows)
        if r['kind'] == 'theorem' and mods[t] in held_modules and (lv[t] - lt[t] - inst)
    ]
    old_weights = dependency_weights(all_ids)
    train_weights = dependency_weights(train_ids)
    variants = {
        'old_walk': (old_weights, all_visible_bodies),
        'held_imported_bodies': (train_weights, imported_held_bodies),
        'nonheld_bodies_only': (train_weights, nonheld_bodies),
    }

    # Индекс хранит рёбра кандидатов. Для IDF используются отдельные счётчики.
    users = collections.defaultdict(set)
    for i in all_ids:
        for d in lt[i]:
            users[d].add(i)
    bm = BM25([{'name': r['name'], 'lean_type': r['type']} for r in rows])

    cutoffs = (10, 50, 200)
    recalls = {
        name: {f'recall@{k}': [] for k in cutoffs}
        for name in ('bm25', *variants)
    }
    for t in eval_ids:
        query = rows[t]['name'] + ' ' + rows[t]['type']
        baseline = [i for i in bm.rank(query, len(rows)) if visible(t, i)][:400]
        ranks = {'bm25': baseline}
        for name, (weights, can_use_body) in variants.items():
            ranks[name] = rrf(baseline, sidedown(t, users, weights, can_use_body))

        gold = lv[t] - lt[t] - inst
        for name, ranking in ranks.items():
            for k in cutoffs:
                recalls[name][f'recall@{k}'].append(len(gold & set(ranking[:k])) / len(gold))

    query_modules = [mods[t] for t in eval_ids]
    metrics = {}
    for name, measures in recalls.items():
        metrics[name] = {}
        for metric, values in measures.items():
            deltas = [x - y for x, y in zip(values, recalls['bm25'][metric])]
            metrics[name][metric] = {
                'recall': sum(values) / len(values),
                **boot(deltas, query_modules),
            }

    out = {
        'n_queries': len(eval_ids),
        'n_query_modules': len(set(query_modules)),
        'n_held_modules': len(held_modules),
        'n_nonheld_modules': len(set(mods) - held_modules),
        'n_held_declarations': len(rows) - len(train_ids),
        'n_nonheld_declarations': len(train_ids),
        'metrics': metrics,
    }
    result = json.dumps(out, indent=2) + '\n'
    Path(__file__).with_name('graph_walk_noleak_held.json').write_text(result)
    print(result, end='')


if __name__ == '__main__':
    main()
