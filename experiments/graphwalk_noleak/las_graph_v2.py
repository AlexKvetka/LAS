#!/usr/bin/env python3
"""Эксперимент GRAPH_PREREG_V2.  python3 tools/las_graph_v2.py <decls.jsonl[.gz]> <out.json>"""
import collections, gzip, json, math, random, sys
from pathlib import Path
import numpy as np
from scipy import sparse
from las_search2 import BM25, ROOT

LEX = ROOT / 'external/physkg_v3/data/source/graph.json'
TOP = 200


def load_decls(path):
    op = gzip.open if str(path).endswith('.gz') else open
    with op(path, 'rt', encoding='utf-8') as f:
        rows = [json.loads(l) for l in f]
    return [r for r in rows if r['module'].split('.')[0] == 'Physlib' and r['kind'] != 'constructor'], rows


def resolver(idx):
    def res(name):  # служебные (_proof_, match_, проекции, конструкторы) -> родитель
        while name:
            if name in idx:
                return idx[name]
            name = name.rpartition('.')[0]
        return None
    return res


def lean_deps(rows, res):
    t, v = [], []
    for i, r in enumerate(rows):
        t.append({j for n in r['type_deps'] if (j := res(n)) is not None} - {i})
        v.append({j for n in r['value_deps'] if (j := res(n)) is not None} - {i})
    return t, v


def lex_deps(idx, n_rows):
    g = json.load(open(LEX))
    key = {n['id']: idx.get((n['namespace'] + '.' if n['namespace'] else '') + n['name'])
           for n in g['nodes'] if n['library'] == 'Physlib'}
    t, v = [set() for _ in range(n_rows)], [set() for _ in range(n_rows)]
    for e in g['edges']:
        a, b = key.get(e['src']), key.get(e['dst'])
        if a is not None and b is not None and a != b:
            (t if e['role'] == 'usesInType' else v)[a].add(b)
    matched = {x for x in key.values() if x is not None}
    return t, v, matched, sum(x is not None for x in key.values()) / len(key)


def shuffle(out, seed=0):
    """Перестановка концов рёбер: исходящие и (до дублей) входящие степени сохраняются."""
    dst = [d for s in out for d in sorted(s)]
    random.Random(seed).shuffle(dst)
    it = iter(dst)
    return [{next(it) for _ in sorted(s)} - {i} for i, s in enumerate(out)]


class Graph:
    def __init__(self, out):
        n = self.n = len(out)
        self.out = out
        self.nb = [set(s) for s in out]
        for a, s in enumerate(out):
            for b in s:
                self.nb[b].add(a)
        r = [a for a, s in enumerate(self.nb) for _ in s]
        c = [b for s in self.nb for b in s]
        self.A = sparse.csr_matrix((np.ones(len(r)), (c, r)), shape=(n, n))
        self.deg = np.array([len(s) for s in self.nb], float)

    def cut(self, t):  # соседи, связанные с t только исходящим ребром t
        return {d for d in self.out[t] if t not in self.out[d]}

    def one_step(self, t, seeds):
        cut, sc = self.cut(t), collections.defaultdict(float)
        for rank, x in enumerate(seeds, 1):
            for c in self.nb[x]:
                if c == t or (x == t and c in cut) or (c == t and x in cut):
                    continue
                sc[c] += 1 / rank
        return sorted(sc, key=lambda i: (-sc[i], i))[:TOP]

    def ppr(self, t, seeds, alpha, iters=15):
        cut = self.cut(t)
        deg = self.deg.copy()
        deg[t] -= len(cut)
        for d in cut:
            deg[d] -= 1
        deg[deg <= 0] = 1
        p = np.zeros(self.n)
        for rank, x in enumerate(seeds, 1):
            p[x] += 1 / rank
        if not p.sum():
            return []
        p /= p.sum()
        x = p.copy()
        cl = np.fromiter(cut, int, len(cut))
        for _ in range(iters):
            y = x / deg
            z = self.A @ y
            if len(cl):
                z[cl] -= y[t]
                z[t] -= y[cl].sum()
            x = (1 - alpha) * p + alpha * z
        k = min(TOP, self.n - 1)
        top = np.argpartition(-x, k)[:k]
        return [int(i) for i in sorted(top, key=lambda i: (-x[i], i)) if x[i] > 1e-12 and i != t]


def fuse(base, extra, w, rrf):
    sc = collections.defaultdict(float)
    for r, i in enumerate(base, 1):
        sc[i] += 1 / (rrf + r)
    if w:
        for r, i in enumerate(extra, 1):
            sc[i] += w / (rrf + r)
    return sorted(sc, key=lambda i: (-sc[i], i))[:TOP]


def score(res, gold, proof):
    hits = [r for r, i in enumerate(res, 1) if i in gold]
    m = {f'recall@{k}': sum(r <= k for r in hits) / len(gold) for k in (5, 10, 50)}
    m['MAP'] = sum((n + 1) / r for n, r in enumerate(hits)) / len(gold)
    m['R_precision'] = sum(r <= len(gold) for r in hits) / len(gold)
    m['proof_recall@10'] = len(proof & set(res[:10])) / len(proof) if proof else None
    return m


def boot(diff, mods, n=2000):
    groups = collections.defaultdict(lambda: [0.0, 0])
    for d, m in zip(diff, mods):
        groups[m][0] += d
        groups[m][1] += 1
    a = np.array(list(groups.values()))
    rng = np.random.default_rng(1)
    s = a[rng.integers(0, len(a), (n, len(a)))].sum(1)
    v = s[:, 0] / s[:, 1]
    p = min(1.0, 2 * (min((v <= 0).sum(), (v >= 0).sum()) + 1) / (n + 1))
    return {'diff': float(a[:, 0].sum() / a[:, 1].sum()),
            'ci95': [float(np.quantile(v, .025)), float(np.quantile(v, .975))], 'p_boot': float(p)}


def edge_quality(lean, lex, matched, mods):
    tp = fp = fn = 0
    for i in matched:
        a, b = lex[i], lean[i] & matched
        tp += len(a & b)
        fp += len(a - b)
        fn += len(b - a)
    out = {'tp': tp, 'fp': fp, 'fn': fn, 'precision': tp / max(tp + fp, 1), 'recall': tp / max(tp + fn, 1)}
    groups = collections.defaultdict(lambda: np.zeros(3))
    for i in matched:
        a, b = lex[i], lean[i] & matched
        groups[mods[i]] += (len(a & b), len(a - b), len(b - a))
    g = np.array(list(groups.values()))
    s = g[np.random.default_rng(1).integers(0, len(g), (2000, len(g)))].sum(1)
    for name, col in (('precision', 1), ('recall', 2)):
        v = s[:, 0] / np.maximum(s[:, 0] + s[:, col], 1)
        out[name + '_ci95'] = [float(np.quantile(v, .025)), float(np.quantile(v, .975))]
    return out


def main(path, outpath):
    rows, _ = load_decls(path)
    names = [r['name'] for r in rows]
    idx = {n: i for i, n in enumerate(names)}
    lt, lv = lean_deps(rows, resolver(idx))
    xt, xv, matched, share = lex_deps(idx, len(rows))
    mods = [r['module'] for r in rows]
    lean = [a | b for a, b in zip(lt, lv)]
    lex = [a | b for a, b in zip(xt, xv)]
    report = {'n_decls': len(rows), 'lex_nodes_matched_share': share,
              'edges': {'type': edge_quality(lt, xt, matched, mods), 'value': edge_quality(lv, xv, matched, mods)}}
    graphs = {'lex': Graph(lex), 'lean': Graph(lean), 'shuffled': Graph(shuffle(lex))}
    index = BM25([{'name': r['name'], 'lean_type': r['type']} for r in rows])
    queries = [i for i, r in enumerate(rows) if r['kind'] == 'theorem' and lean[i]]
    modlist = sorted(set(mods))
    random.Random(5).shuffle(modlist)
    fold = {m: k % 5 for k, m in enumerate(modlist)}
    pop = []  # популярность по обучающим фолдам
    for f in range(5):
        c = collections.Counter(d for i in range(len(rows)) if fold[mods[i]] != f for d in lean[i])
        pop.append(c)
    configs = {}
    for g in graphs:
        configs[g] = [('0', 0, 0, 0, 60)] + [(kind, s, al, w, rrf) for kind in ('step', 'ppr') for s in (3, 10, 20)
                      for al in ((0,) if kind == 'step' else (0.3, 0.6)) for w in (0.25, 0.5, 1.0) for rrf in (10, 60)]
    configs['popularity'] = [('0', 0, 0, 0, 60)] + [('pop', 0, 0, w, rrf) for w in (0.1, 0.25, 0.5, 1.0) for rrf in (10, 60)]
    res = {c: [] for c in ['bm25'] + list(configs)}
    for n, t in enumerate(queries):
        q = rows[t]['name'] + ' ' + rows[t]['type']
        base = [i for i in index.rank(q, TOP + 1) if i != t][:TOP]
        gold, proof = lean[t], lv[t] - lt[t]
        res['bm25'].append([score(base, gold, proof)])
        cache = {}
        f = fold[mods[t]]
        for cond, cfg in configs.items():
            row = []
            for kind, s, al, w, rrf in cfg:
                if kind == '0':
                    extra = []
                elif kind == 'pop':
                    extra = sorted(base, key=lambda i: (-pop[f][i], i))
                else:
                    key = (cond, kind, s, al)
                    if key not in cache:
                        g = graphs[cond]
                        cache[key] = g.one_step(t, base[:s]) if kind == 'step' else g.ppr(t, base[:s], al)
                    extra = cache[key]
                row.append(score(fuse(base, extra, w, rrf), gold, proof))
            res[cond].append(row)
        if n % 500 == 0:
            print(n, len(queries), flush=True)
    chosen = {}
    for cond, per in res.items():
        r10 = np.array([[m['recall@10'] for m in row] for row in per])
        qf = np.array([fold[mods[t]] for t in queries])
        best = {f: int(r10[qf != f].mean(0).argmax()) for f in set(qf.tolist())}
        chosen[cond] = [per[k][best[qf[k]]] for k in range(len(queries))]
        report.setdefault('chosen', {})[cond] = {f: (configs[cond][b] if cond in configs else None) for f, b in best.items()}
    qm = [mods[t] for t in queries]
    miss = [k for k, m in enumerate(chosen['bm25']) if m['recall@10'] == 0]
    report['n_queries'], report['n_bm25_miss'] = len(queries), len(miss)
    for cond, ms in chosen.items():
        keys = ms[0].keys()
        d = {k: float(np.mean([m[k] for m in ms if m[k] is not None])) for k in keys}
        areas = collections.defaultdict(list)
        for t, m in zip(queries, ms):
            areas[mods[t].split('.')[1] if '.' in mods[t] else mods[t]].append(m['recall@10'])
        d['area_macro_recall@10'] = float(np.mean([np.mean(v) for v in areas.values()]))
        d['recall@10_on_bm25_miss'] = float(np.mean([ms[k]['recall@10'] for k in miss])) if miss else None
        report.setdefault('metrics', {})[cond] = d
        if cond != 'bm25':
            for key in ('recall@10', 'proof_recall@10'):
                use = [k for k, m in enumerate(ms) if m[key] is not None]
                report.setdefault('vs_bm25', {}).setdefault(key, {})[cond] = boot(
                    [ms[k][key] - chosen['bm25'][k][key] for k in use], [qm[k] for k in use])
    holm = sorted(('lex', 'lean', 'shuffled'), key=lambda c: report['vs_bm25']['recall@10'][c]['p_boot'])
    prev = 0
    for i, c in enumerate(holm):
        prev = max(prev, min(1.0, report['vs_bm25']['recall@10'][c]['p_boot'] * (3 - i)))
        report['vs_bm25']['recall@10'][c]['p_holm'] = prev
    Path(outpath).write_text(json.dumps(report, ensure_ascii=False, indent=1))
    print('done', outpath)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
