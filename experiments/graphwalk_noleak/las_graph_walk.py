#!/usr/bin/env python3
"""Обход графа от объектов формулировки (известны Lean) к леммам доказательства. Только dev, фолд 0."""
import collections, hashlib, json, math, sys
from las_search2 import BM25, ROOT
from las_graph_v2 import load_decls, resolver, lean_deps

D = ROOT / 'thesis/agent_formalized_tasks/las_v2'
rows, _ = load_decls(D / 'dataset/decls_physlib_89365c8.jsonl.gz')
idx = {r['name']: i for i, r in enumerate(rows)}
lt, lv = lean_deps(rows, resolver(idx))
inst = {i for i, r in enumerate(rows) if r['kind'] == 'instance'}
mods = [r['module'] for r in rows]
h = {m: int(hashlib.md5(m.encode()).hexdigest(), 16) for m in set(mods)}
HELD = '--held' in sys.argv
ev = [t for t, r in enumerate(rows) if r['kind'] == 'theorem' and ((h[mods[t]] % 5 == 0) if HELD else (h[mods[t]] % 5 and (h[mods[t]] // 5) % 5 == 0))
      and (lv[t] - lt[t] - inst)]
users = collections.defaultdict(set)
for i in range(len(rows)):
    for d in lt[i]:
        users[d].add(i)  # кто упоминает d в своей формулировке
N = len(rows)
idf = {d: math.log(N / (1 + len(u))) for d, u in users.items()}
bm = BM25([{'name': r['name'], 'lean_type': r['type']} for r in rows])


import re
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


def walk(t):
    seeds = lt[t] - inst
    sc = collections.defaultdict(float)
    for d in seeds:
        for c in users.get(d, ()):
            if rows[c]['kind'] == 'theorem':
                sc[c] += idf[d]
    # нормировка на размер формулировки кандидата
    for c in sc:
        sc[c] /= math.sqrt(1 + sum(idf.get(d, 0) for d in lt[c] - inst))
    return [c for c in sorted(sc, key=lambda i: (-sc[i], i)) if visible(t, c)]


def rrf(*ls, k=10):
    sc = collections.defaultdict(float)
    for l in ls:
        for r, i in enumerate(l[:200], 1):
            sc[i] += 1 / (k + r)
    return sorted(sc, key=lambda i: (-sc[i], i))


def sidedown(t, n=50):
    """вверх от объектов формулировки к похожим теоремам, затем вниз в их доказательства."""
    w = [c for c in walk_scored(t)]
    sc = collections.defaultdict(float)
    for c, s in w[:n]:
        if t in lv[c]:  # доказательство соседа использует саму цель: он написан позже
            continue
        for d in lv[c]:
            sc[d] += s * idf2.get(d, 0)
    return [c for c in sorted(sc, key=lambda i: (-sc[i], i)) if visible(t, c)]


def walk_scored(t):
    sc = collections.defaultdict(float)
    for d in lt[t] - inst:
        for c in users.get(d, ()):
            if rows[c]['kind'] == 'theorem':
                sc[c] += idf[d]
    for c in sc:
        sc[c] /= math.sqrt(1 + sum(idf.get(d, 0) for d in lt[c] - inst))
    return [(c, sc[c]) for c in sorted(sc, key=lambda i: (-sc[i], i)) if visible(t, c) and t not in lv[c]]


pv = collections.Counter(d for i in range(N) for d in lv[i])
idf2 = {d: math.log(N / (1 + c)) for d, c in pv.items()}

# обход вширь вниз: сколько объявлений достижимо и сколько нужного среди них
reach = collections.defaultdict(list)
for t in ev:
    gold = lv[t] - lt[t] - inst
    front = set(lt[t])
    seen = set(front)
    for depth in range(1, 6):
        front = {d for x in front for d in (lt[x] | (lv[x] if rows[x]['kind'] != 'theorem' else set()))} - seen - {t}
        seen |= front
        reach[f'size@{depth}'].append(len(seen))
        reach[f'gold_inside@{depth}'].append(len(gold & seen) / len(gold))
print({k: round(sum(v) / len(v), 3) for k, v in reach.items()})

res = collections.defaultdict(lambda: collections.defaultdict(list))
for t in ev:
    gold = lv[t] - lt[t] - inst
    b = [i for i in bm.rank(rows[t]['name'] + ' ' + rows[t]['type'], len(rows)) if visible(t, i)][:400]
    w = walk(t)
    sd = sidedown(t)
    lists = {'bm25': b, 'up': w, 'up_down': sd, 'bm25+up': rrf(b, w), 'bm25+up_down': rrf(b, sd),
             'all3': rrf(b, w, sd)}
    g2 = {i for i in gold if rows[i]['kind'] == 'theorem'}
    for name, l in lists.items():
        for k in (10, 20, 50, 100, 200):
            top = set(l[:k])
            res[name][f'recall@{k}'].append(len(gold & top) / len(gold))
            res[name][f'all@{k}'].append(float(gold <= top))
            if g2:
                res[name][f'lemmas_recall@{k}'].append(len(g2 & top) / len(g2))
out = {n: {k: round(sum(v) / len(v), 3) for k, v in m.items()} for n, m in res.items()}
out['n'] = len(ev)
out['gold_visible'] = round(sum(sum(visible(t, i) for i in lv[t] - lt[t] - inst) / len(lv[t] - lt[t] - inst) for t in ev) / len(ev), 4)
out['bfs_down'] = {k: round(sum(v) / len(v), 3) for k, v in reach.items()}
(__import__('pathlib').Path(__file__).resolve().parent / ('graph_walk_' + ('held' if HELD else 'imports_dev') + '.json')).write_text(json.dumps(out, indent=1))
for n, m in out.items():
    if n not in ('n', 'bfs_down', 'gold_visible'):
        print(n, {k: m[k] for k in ('recall@10', 'recall@50', 'recall@200', 'all@50', 'all@200', 'lemmas_recall@50')})
print('gold_visible', out['gold_visible'], 'imports parsed', len(imports))

from las_graph_v2 import boot
qm = [mods[t] for t in ev]
print('n', len(ev), 'modules', len(set(qm)))
for k in ('recall@50', 'recall@200', 'all@50', 'all@200'):
    for a, b in (('bm25+up_down', 'bm25'), ('bm25+up_down', 'bm25+up')):
        d = boot([x - y for x, y in zip(res[a][k], res[b][k])], qm)
        print(k, a, '-', b, round(d['diff'] * 100, 1), [round(x * 100, 1) for x in d['ci95']])
