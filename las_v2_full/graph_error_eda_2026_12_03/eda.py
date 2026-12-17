#!/usr/bin/env python3
"""Four-cell EDA of proof-only premise retrieval on the module-disjoint dev fold."""
import collections
import hashlib
import json
import math
import random
import re
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'tools'))
from las_graph_v2 import lean_deps, lex_deps, load_decls, resolver  # noqa: E402
from las_search2 import BM25  # noqa: E402

D = ROOT / 'thesis/agent_formalized_tasks/las_v2'
OUT = Path(__file__).with_name('results.json')
rows, _ = load_decls(D / 'dataset/decls_physlib_89365c8.jsonl.gz')
n = len(rows)
idx = {r['name']: i for i, r in enumerate(rows)}
lt, lv = lean_deps(rows, resolver(idx))
xt, xv, _, _ = lex_deps(idx, n)
inst = {i for i, r in enumerate(rows) if r['kind'] == 'instance'}
mods = [r['module'] for r in rows]
mh = {m: int(hashlib.md5(m.encode()).hexdigest(), 16) for m in set(mods)}
ev = [i for i, r in enumerate(rows) if r['kind'] == 'theorem'
      and mh[mods[i]] % 5 != 0 and (mh[mods[i]] // 5) % 5 == 0
      and (lv[i] - lt[i] - inst)]

src = ROOT / 'external/physkg_v3/physlib'
imports = {}
for f in src.rglob('*.lean'):
    m = '.'.join(f.relative_to(src).with_suffix('').parts)
    imports[m] = re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Physlib[\w.]*)',
                            f.read_text(errors='replace'), re.M)
closures = {}


def closure(m):
    if m not in closures:
        seen, stack = set(), [m]
        while stack:
            for x in imports.get(stack.pop(), ()):
                if x not in seen:
                    seen.add(x)
                    stack.append(x)
        closures[m] = seen
    return closures[m]


def visible(t, i):
    if i == t or i in inst:
        return False
    if mods[i] == mods[t]:
        return (rows[i]['line'] or 0) < (rows[t]['line'] or 0)
    return mods[i] in closure(mods[t])


users = collections.defaultdict(set)
for i in range(n):
    for d in lt[i]:
        users[d].add(i)
idf = {d: math.log(n / (1 + len(u))) for d, u in users.items()}
pv = collections.Counter(d for ds in lv for d in ds)
idf2 = {d: math.log(n / (1 + c)) for d, c in pv.items()}
bm = BM25([{'name': r['name'], 'lean_type': r['type']} for r in rows])


def side_scores(t, source):
    """Typed path: query type object <- other theorem -> its proof premise."""
    sc = collections.defaultdict(float)
    for d in lt[t] - inst:
        for c in users.get(d, ()):
            if rows[c]['kind'] == 'theorem':
                sc[c] += idf[d]
    for c in sc:
        sc[c] /= math.sqrt(1 + sum(idf.get(d, 0) for d in lt[c] - inst))
    neighbors = [c for c in sorted(sc, key=lambda i: (-sc[i], i))
                 if visible(t, c) and t not in lv[c]][:50]
    down = collections.defaultdict(float)
    for c in neighbors:
        for d in source[c]:
            if d != t and visible(t, d):
                down[d] += sc[c] * idf2.get(d, 0)
    return down, neighbors


def rrf(b, sd):
    sc = collections.defaultdict(float)
    for arr in (b, sd):
        for rank, i in enumerate(arr[:200], 1):
            sc[i] += 1 / (10 + rank)
    return sorted(sc, key=lambda i: (-sc[i], i))


def summary(values):
    return {'n': len(values), 'mean': round(statistics.mean(values), 3),
            'median': round(statistics.median(values), 3)} if values else {'n': 0}


groups = {g: collections.defaultdict(list) for g in ('TP', 'FN', 'FP', 'TN_sample')}
counts = collections.Counter()
retrieval = collections.defaultdict(list)
subsets = collections.Counter()
curve_k = (50, 100, 200, 500, 1000)
curves = {name: {k: collections.Counter() for k in curve_k}
          for name in ('bm', 'bm_lean', 'bm_lean_lex')}
ranking_metrics = {name: collections.defaultdict(list) for name in ('bm', 'rrf_lean', 'rrf_lex')}
graph_rerank_metrics = {name: collections.defaultdict(list)
                        for name in ('graph_score', 'graph_then_bm25', 'graph_oracle')}
graph_pool_sizes = []
examples = {'FN_graph_recovers': [], 'FN_no_graph_path': [], 'FP_graph_promoted': []}
uncovered1000 = collections.Counter()
uncovered1000_examples = []
eligible_sizes = []
ranked_sizes = []
gold_sizes = []
rng = random.Random(740)
for qi, t in enumerate(ev, 1):
    gold_all = lv[t] - lt[t] - inst
    gold = {i for i in gold_all if visible(t, i)}
    eligible = [i for i in range(n) if visible(t, i)]
    b = [i for i in bm.rank(rows[t]['name'] + ' ' + rows[t]['type'], n) if visible(t, i)]
    eligible_sizes.append(len(eligible))
    ranked_sizes.append(len(b))
    gold_sizes.append(len(gold))
    b_top = set(b[:50])
    lean_sc, neighbors = side_scores(t, lv)
    lex_sc, _ = side_scores(t, xv)
    sd = sorted(lean_sc, key=lambda i: (-lean_sc[i], i))
    lex_sd = sorted(lex_sc, key=lambda i: (-lex_sc[i], i))
    for k in curve_k:
        for name, pool in (('bm', set(b[:k])),
                           ('bm_lean', set(b[:k]) | set(sd[:k])),
                           ('bm_lean_lex', set(b[:k]) | set(sd[:k]) | set(lex_sd[:k]))):
            found = len(gold & pool)
            curves[name][k].update({'gold_found': found, 'gold_total': len(gold),
                                    'all_queries': int(found == len(gold)),
                                    'queries': 1, 'pool_size': len(pool)})
    fused = rrf(b, sd)
    fused_top = set(fused[:50])
    lex_fused = rrf(b, lex_sd)
    lex_fused_top = set(lex_fused[:50])
    if gold:
        for name, ranked in (('bm', b), ('rrf_lean', fused), ('rrf_lex', lex_fused)):
            full_rank = ranked + sorted(set(eligible) - set(ranked))
            positions = {i: pos for pos, i in enumerate(full_rank, 1) if i in gold}
            ranking_metrics[name]['last_gold_rank'].append(max(positions.values()))
            ranking_metrics[name]['mrr'].append(1 / min(positions.values()))
            for k in (10, 50):
                dcg = sum(1 / math.log2(pos + 1) for pos in positions.values() if pos <= k)
                idcg = sum(1 / math.log2(pos + 1) for pos in range(1, min(len(gold), k) + 1))
                ranking_metrics[name][f'ndcg@{k}'].append(dcg / idcg)
                ranking_metrics[name][f'all@{k}'].append(float(max(positions.values()) <= k))
    tp, fn, fp = gold & b_top, gold - b_top, b_top - gold
    tn = set(eligible) - gold - b_top
    counts.update({'queries': 1, 'gold_all': len(gold_all), 'gold_visible': len(gold),
                   'TP': len(tp), 'FN': len(fn), 'FP': len(fp), 'TN': len(tn),
                   'lex_gold_edges': len(gold & xv[t]),
                   'lean_graph_reachable_gold': len(gold & lean_sc.keys()),
                   'lex_graph_reachable_gold': len(gold & lex_sc.keys())})
    retrieval['bm_recall50'].append(len(tp) / len(gold) if gold else 0)
    retrieval['fused_recall50'].append(len(gold & fused_top) / len(gold) if gold else 0)
    retrieval['lex_fused_recall50'].append(len(gold & lex_fused_top) / len(gold) if gold else 0)
    retrieval['bm_all50'].append(float(gold <= b_top))
    retrieval['fused_all50'].append(float(gold <= fused_top))
    retrieval['lex_fused_all50'].append(float(gold <= lex_fused_top))
    subsets['bm_miss_graph_top50'] += len(fn & set(sd[:50]))
    subsets['bm_miss_lex_graph_top50'] += len(fn & set(lex_sd[:50]))
    subsets['bm_miss_fused_top50'] += len(fn & fused_top)
    subsets['bm_miss_lex_fused_top50'] += len(fn & lex_fused_top)
    subsets['bm_hit_fused_lost'] += len(tp - fused_top)
    subsets['bm_hit_lex_fused_lost'] += len(tp - lex_fused_top)
    subsets['bm_miss_no_lean_path'] += len(fn - lean_sc.keys())
    subsets['bm_miss_no_lex_path'] += len(fn - lex_sc.keys())
    subsets['bm_miss_no_bm_or_lean_top200'] += len(fn - set(b[:200]) - set(sd[:200]))
    b_rank = {i: r for r, i in enumerate(b, 1)}
    sd_rank = {i: r for r, i in enumerate(sd, 1)}
    graph_pool_sizes.append(len(sd))
    if gold:
        graph_bm = sorted(sd, key=lambda i: (b_rank.get(i, n + 1), -lean_sc[i], i))
        graph_oracle = sorted(sd, key=lambda i: (i not in gold, -lean_sc[i], i))
        for name, ranked in (('graph_score', sd), ('graph_then_bm25', graph_bm),
                             ('graph_oracle', graph_oracle)):
            positions = {i: pos for pos, i in enumerate(ranked, 1) if i in gold}
            graph_rerank_metrics[name]['pool_recall'].append(len(positions) / len(gold))
            for k in (10, 50):
                hits = [pos for pos in positions.values() if pos <= k]
                dcg = sum(1 / math.log2(pos + 1) for pos in hits)
                idcg = sum(1 / math.log2(pos + 1) for pos in range(1, min(len(gold), k) + 1))
                graph_rerank_metrics[name][f'ndcg@{k}'].append(dcg / idcg)
                graph_rerank_metrics[name][f'recall@{k}'].append(len(hits) / len(gold))
                graph_rerank_metrics[name][f'all@{k}'].append(float(len(hits) == len(gold)))
    missing1000 = gold - set(b[:1000]) - set(sd[:1000]) - set(lex_sd[:1000])
    for i in missing1000:
        uncovered1000.update({'total': 1, 'no_lean_path': int(i not in lean_sc),
                              'no_lex_path': int(i not in lex_sc),
                              'bm_unranked': int(i not in b_rank)})
        if len(uncovered1000_examples) < 20:
            uncovered1000_examples.append({'query': rows[t]['name'],
                                           'candidate': rows[i]['name'],
                                           'bm_rank': b_rank.get(i, 'unranked'),
                                           'lean_path': i in lean_sc,
                                           'lex_path': i in lex_sc})
    sample = rng.sample(sorted(tn), min(5, len(tn)))
    for group, ids in (('TP', tp), ('FN', fn), ('FP', fp), ('TN_sample', sample)):
        for i in ids:
            g = groups[group]
            g['theorem'].append(int(rows[i]['kind'] == 'theorem'))
            g['same_module'].append(int(mods[i] == mods[t]))
            g['same_area'].append(int(mods[i].split('.')[1:2] == mods[t].split('.')[1:2]))
            g['shared_type_object'].append(int(bool(lt[t] & lt[i])))
            g['lean_neighbor_path'].append(int(i in lean_sc))
            g['lex_neighbor_path'].append(int(i in lex_sc))
            g['lean_neighbor_score'].append(lean_sc.get(i, 0))
            g['proof_popularity'].append(pv[i] - int(i in lv[t]))
            g['bm_rank'].append(b_rank.get(i, n + 1))
            g['graph_rank'].append(sd_rank.get(i, n + 1))
            if group in ('TP', 'FN'):
                g['lex_target_edge_diagnostic'].append(int(i in xv[t]))
    for i in fn:
        item = {'query': rows[t]['name'], 'candidate': rows[i]['name'],
                'bm_rank': b_rank.get(i, f'>{len(b)}'), 'graph_rank': sd_rank.get(i, 'absent'),
                'same_module': mods[i] == mods[t], 'neighbors': len(neighbors)}
        key = 'FN_graph_recovers' if i in fused_top else 'FN_no_graph_path' if i not in lean_sc else None
        if key and len(examples[key]) < 12:
            examples[key].append(item)
    for i in fp & fused_top:
        if i in lean_sc and len(examples['FP_graph_promoted']) < 12:
            examples['FP_graph_promoted'].append({'query': rows[t]['name'],
                                                 'candidate': rows[i]['name'],
                                                 'bm_rank': b_rank.get(i),
                                                 'graph_rank': sd_rank.get(i)})
    if qi % 200 == 0:
        print(f'{qi}/{len(ev)}', flush=True)

out = {'design': {'fold': 'module-disjoint dev, md5(module)%5 != 0 and (hash//5)%5 == 0',
                  'query_count': len(ev), 'k': 50, 'gold': 'Lean value_deps minus type_deps and instances; PhysLib only',
                  'TN_features': 'up to five uniform random true negatives per query; counts use all eligible',
                  'graph': '50 visible same-type-object theorem neighbors, then their proof dependencies',
                  'seed': 'Lean type_deps of query; oracle formalization, not text translation'},
       'counts': dict(counts), 'retrieval': {k: summary(v) for k, v in retrieval.items()},
       'subsets': dict(subsets),
       'candidate_curves': {name: {str(k): dict(v) for k, v in by_k.items()}
                            for name, by_k in curves.items()},
       'ranking_metrics': {name: {metric: summary(values) for metric, values in metrics.items()}
                           for name, metrics in ranking_metrics.items()},
       'graph_rerank_metrics': {name: {metric: summary(values) for metric, values in metrics.items()}
                                for name, metrics in graph_rerank_metrics.items()},
       'graph_pool_size': {'min': min(graph_pool_sizes),
                           'median': statistics.median(graph_pool_sizes),
                           'max': max(graph_pool_sizes),
                           'mean': round(statistics.mean(graph_pool_sizes), 1)},
       'uncovered1000': dict(uncovered1000),
       'uncovered1000_examples': uncovered1000_examples,
       'size_distribution': {name: {'min': min(values),
                                    'median': statistics.median(values),
                                    'p90': sorted(values)[int(.9 * (len(values) - 1))],
                                    'max': max(values), 'sum': sum(values)}
                             for name, values in (('eligible', eligible_sizes),
                                                  ('bm_ranked', ranked_sizes),
                                                  ('gold', gold_sizes))},
       'groups': {k: {feat: summary(values) for feat, values in v.items()} for k, v in groups.items()},
       'examples': examples}
OUT.write_text(json.dumps(out, ensure_ascii=False, indent=2))
print('wrote', OUT)
