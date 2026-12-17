#!/usr/bin/env python3
"""graph.json с рёбрами из Lean (формат PhysKG + пометки) и эксперимент v3.
  python3 tools/las_graph_v3.py <decls.jsonl.gz> <out_graph.json> <out_results.json>"""
import collections, itertools, json, random, re, sys
from pathlib import Path
import numpy as np
from las_search2 import BM25, ROOT
from las_graph_v2 import LEX, TOP, Graph, load_decls, resolver, lean_deps, lex_deps, fuse, score, boot

SRC = ROOT / 'external/physkg_v3/physlib'  # копия .lean того же коммита, только читается


def written_flags(rows, deps):
    files, starts = {}, collections.defaultdict(list)
    for r in rows:
        if r['line']:
            starts[r['module']].append(r['line'])
    for m in starts:
        starts[m] = sorted(set(starts[m]))
    out = []
    for i, r in enumerate(rows):
        words, m, l = set(), r['module'], r['line']
        path = SRC / (m.replace('.', '/') + '.lean')
        if l and path.is_file():
            if m not in files:
                files[m] = path.read_text(errors='replace').split('\n')
            nxt = next((x for x in starts[m] if x > l), l + 80)
            for w in re.findall(r"[^\W\d][\w'.]*", '\n'.join(files[m][l - 1:nxt - 1])):
                words.update(w.split('.'))
        out.append({j for j in deps[i] if rows[j]['name'].rpartition('.')[2] in words})
    return out


def export(rows, lt, lv, xt, xv, written, path):
    nodes = []
    for i, r in enumerate(rows):
        ns, _, nm = r['name'].rpartition('.')
        parts = r['module'].split('.')
        nodes.append({'id': i, 'name': nm, 'kind': 'lemma' if r['kind'] == 'theorem' else r['kind'],
                      'module': r['module'], 'library': 'Physlib', 'area': parts[1] if len(parts) > 1 else '',
                      'domain': '.'.join(parts[:2]), 'namespace': ns, 'doc': r['docstring'] or '',
                      'line': r['line'], 'anonymous': False})
    edges = [{'src': i, 'dst': j, 'role': role, 'in_lexical': j in lex[i], 'name_in_text': j in written[i],
              'target_instance': rows[j]['kind'] == 'instance'}
             for role, dep, lex in (('usesInType', lt, xt), ('usesInValue', lv, xv))
             for i in range(len(rows)) for j in sorted(dep[i])]
    Path(path).write_text(json.dumps({'nodes': nodes, 'edges': edges}, ensure_ascii=False))
    return len(nodes), len(edges)


def main(decls, graph_out, res_out):
    rows, _ = load_decls(decls)
    idx = {r['name']: i for i, r in enumerate(rows)}
    lt, lv = lean_deps(rows, resolver(idx))
    xt, xv, _, _ = lex_deps(idx, len(rows))
    lean = [a | b for a, b in zip(lt, lv)]
    lex = [a | b for a, b in zip(xt, xv)]
    written = written_flags(rows, lean)
    print('export', export(rows, lt, lv, xt, xv, written, graph_out), flush=True)
    inst = {i for i, r in enumerate(rows) if r['kind'] == 'instance'}
    deps = {'lex': lex, 'lean': lean, 'lean_noinst': [s - inst for s in lean],
            'lean_written': [written[i] | (lean[i] & lex[i]) for i in range(len(rows))]}
    graphs = {k: Graph(v) for k, v in deps.items()}
    mods = [r['module'] for r in rows]
    index = BM25([{'name': r['name'], 'lean_type': r['type']} for r in rows])
    queries = [i for i, r in enumerate(rows) if r['kind'] == 'theorem' and lean[i]]
    modlist = sorted(set(mods))
    random.Random(5).shuffle(modlist)
    fold = {m: k % 5 for k, m in enumerate(modlist)}
    pop = [collections.Counter(d for i in range(len(rows)) if fold[mods[i]] != f for d in lean[i]) for f in range(5)]
    S, W, P, R = (1, 3, 5, 10), (0.5, 1, 2, 4), (0, 0.5, 1, 2), (10, 60)
    cfg = {'bm25': [(0, 0, 0, 60)], 'pop': [(0, 0, p, r) for p, r in itertools.product(P[1:], R)]}
    for g in graphs:
        cfg[g] = [(s, w, 0, r) for s, w, r in itertools.product(S, W, R)]
        cfg[g + '+pop'] = [(s, w, p, r) for s, w, p, r in itertools.product(S, W, P, R)]
    r10 = {c: np.zeros((len(queries), len(v)), np.float32) for c, v in cfg.items()}

    def run_one(t, c, conf, base, bypop, cache):
        s, w, p, rrf = conf
        sc = collections.defaultdict(float)
        for r, i in enumerate(base, 1):
            sc[i] += 1 / (rrf + r)
        if w:
            g = c.split('+')[0]
            if (g, s) not in cache:
                cache[g, s] = graphs[g].one_step(t, base[:s])
            for r, i in enumerate(cache[g, s], 1):
                sc[i] += w / (rrf + r)
        if p:
            for r, i in enumerate(bypop, 1):
                sc[i] += p / (rrf + r)
        return sorted(sc, key=lambda i: (-sc[i], i))[:TOP]

    def prepare(t):
        base = [i for i in index.rank(rows[t]['name'] + ' ' + rows[t]['type'], TOP + 1) if i != t][:TOP]
        c = pop[fold[mods[t]]]
        return base, sorted(base, key=lambda i: (-c[i], i))

    # проход 1: только recall@10 всех настроек
    for n, t in enumerate(queries):
        base, bypop = prepare(t)
        cache, gold = {}, lean[t]
        for c, confs in cfg.items():
            for k, conf in enumerate(confs):
                r10[c][n, k] = len(gold & set(run_one(t, c, conf, base, bypop, cache)[:10])) / len(gold)
        if n % 500 == 0:
            print(n, len(queries), flush=True)
    qf = np.array([fold[mods[t]] for t in queries])
    best = {c: {f: int(m[qf != f].mean(0).argmax()) for f in range(5)} for c, m in r10.items()}
    # проход 2: все метрики выбранных настроек
    got = {c: [] for c in cfg}
    for n, t in enumerate(queries):
        base, bypop = prepare(t)
        cache, gold, proof = {}, lean[t], lv[t] - lt[t]
        for c, confs in cfg.items():
            res = run_one(t, c, confs[best[c][qf[n]]], base, bypop, cache)
            m = score(res, gold, proof)
            g2 = gold - inst
            m['recall@10_noinst_gold'] = len(g2 & set(res[:10])) / len(g2) if g2 else None
            got[c].append(m)
    qm = [mods[t] for t in queries]
    rep = {'n_queries': len(queries), 'edges': {k: sum(map(len, v)) for k, v in deps.items()},
           'chosen_s_w_p_rrf': {c: {f: cfg[c][b] for f, b in v.items()} for c, v in best.items()},
           'metrics': {c: {k: float(np.mean([m[k] for m in ms if m[k] is not None])) for k in ms[0]}
                       for c, ms in got.items()}, 'paired': {}}
    for a, b in (('lex+pop', 'pop'), ('lex', 'pop'), ('lex+pop', 'lex'), ('lean+pop', 'lean'),
                 ('lean_noinst', 'lean'), ('lean_written', 'lean')):
        for key in ('recall@10', 'proof_recall@10', 'recall@10_noinst_gold'):
            use = [k for k in range(len(queries)) if got[a][k][key] is not None]
            rep['paired'][f'{a} - {b} | {key}'] = boot([got[a][k][key] - got[b][k][key] for k in use], [qm[k] for k in use])
    Path(res_out).write_text(json.dumps(rep, ensure_ascii=False, indent=1))
    print('done', flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
