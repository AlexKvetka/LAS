#!/usr/bin/env python3
"""P4a: identical Walk protocol with alternate type and body graphs."""

import hashlib
import json
import math
import random
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'graph_recheck'))
import las_graph_walk_noleak as walk

GRAPH = walk.ROOT / 'external/physkg_v3/out/graph.json'
GRAPH_SHA256 = 'f91300cea9874218c322236aaa9aaf7700540f1d0c10d19fe50c9b2f7a87b90c'
CUTOFFS = (10, 50, 200)
BODY_POLICIES = {
    'imported_held': walk.imported_held_bodies,
    'nonheld_only': walk.nonheld_bodies,
}


def load_ivan():
    raw = GRAPH.read_bytes()
    if hashlib.sha256(raw).hexdigest() != GRAPH_SHA256:
        raise ValueError(f'Unexpected graph checksum: {GRAPH}')
    graph = json.loads(raw)
    by_position = defaultdict(list)
    for i, row in enumerate(walk.rows):
        by_position[row['module'], row['line']].append(i)

    match = {}
    for node in graph['nodes']:
        full_name = '.'.join(filter(None, (node['namespace'], node['name'])))
        i = walk.idx.get(full_name)
        if i is None or walk.mods[i] != node['module']:
            candidates = [
                j for j in by_position[node['module'], node['line']]
                if walk.rows[j]['name'] == node['name']
                or walk.rows[j]['name'].endswith('.' + node['name'])
            ]
            i = candidates[0] if len(candidates) == 1 else None
        if i is not None:
            match[node['id']] = i

    types = [set() for _ in walk.rows]
    bodies = [set() for _ in walk.rows]
    roles = {'usesInType': types, 'usesInValue': bodies}
    for edge in graph['edges']:
        src, dst = match.get(edge['src']), match.get(edge['dst'])
        if src is not None and dst is not None and src != dst and edge['role'] in roles:
            roles[edge['role']][src].add(dst)
    return types, bodies, match, len(graph['nodes'])


def shuffle_edges(edges, rng):
    shuffled = [set(targets) for targets in edges]
    groups = defaultdict(list)
    for src, targets in enumerate(edges):
        module = walk.mods[src]
        group = module if module in walk.held_modules else None
        groups[group].extend((src, dst) for dst in sorted(targets))

    attempts = accepted = 0
    for pairs in groups.values():
        if len(pairs) < 2:
            continue
        for _ in range(10 * len(pairs)):
            attempts += 1
            i, j = rng.sample(range(len(pairs)), 2)
            src, dst = pairs[i]
            other_src, other_dst = pairs[j]
            if (src == other_src or src == other_dst or other_src == dst
                    or other_dst in shuffled[src] or dst in shuffled[other_src]):
                continue
            shuffled[src].remove(dst)
            shuffled[other_src].remove(other_dst)
            shuffled[src].add(other_dst)
            shuffled[other_src].add(dst)
            pairs[i], pairs[j] = (src, other_dst), (other_src, dst)
            accepted += 1

    assert list(map(len, edges)) == list(map(len, shuffled))
    assert all(src not in targets for src, targets in enumerate(shuffled))
    for group, pairs in groups.items():
        # The source set is unchanged, as is each source's out-degree.
        sources = {src for src, _ in pairs}
        original = Counter(dst for src in sources for dst in edges[src])
        assert original == Counter(dst for _, dst in pairs), group
        assert original == Counter(dst for src in sources for dst in shuffled[src]), group

    n_edges = sum(map(len, edges))
    retained = sum(len(original & changed) for original, changed in zip(edges, shuffled))
    return shuffled, {
        'edges': n_edges, 'attempts': attempts, 'accepted': accepted, 'retained': retained,
    }


def graph_index(types, bodies, train_ids):
    users = defaultdict(set)
    for src, targets in enumerate(types):
        for dst in targets:
            users[dst].add(src)

    def idfs(edges):
        counts = Counter(dst for src in train_ids for dst in edges[src])
        return {dst: math.log(len(train_ids) / (1 + count)) for dst, count in counts.items()}

    type_idf, body_idf = idfs(types), idfs(bodies)
    normalizers = [
        math.sqrt(1 + sum(type_idf.get(d, 0) for d in targets - walk.inst))
        for targets in types
    ]
    return users, type_idf, body_idf, normalizers


def sidedown(t, types, bodies, index, can_use_body):
    """The reference Walk scoring with the supplied graph's two edge roles."""
    users, type_idf, body_idf, normalizers = index
    scores = defaultdict(float)
    for dependency in types[t] - walk.inst:
        for candidate in users.get(dependency, ()):
            if candidate != t and walk.rows[candidate]['kind'] == 'theorem':
                scores[candidate] += type_idf.get(dependency, 0)
    for candidate in scores:
        scores[candidate] /= normalizers[candidate]

    neighbors = [
        candidate for candidate in sorted(scores, key=lambda i: (-scores[i], i))
        if walk.visible(t, candidate) and can_use_body(t, candidate) and t not in bodies[candidate]
    ]
    down_scores = defaultdict(float)
    for candidate in neighbors[:50]:
        for dependency in bodies[candidate]:
            down_scores[dependency] += scores[candidate] * body_idf.get(dependency, 0)
    return [
        candidate for candidate in sorted(down_scores, key=lambda i: (-down_scores[i], i))
        if walk.visible(t, candidate)
    ]


def recall(ranking, gold):
    return {k: len(gold & set(ranking[:k])) / len(gold) for k in CUTOFFS}


def main():
    train_ids = [i for i, m in enumerate(walk.mods) if m not in walk.held_modules]
    queries = {
        t: walk.lv[t] - walk.lt[t] - walk.inst
        for t, row in enumerate(walk.rows)
        if row['kind'] == 'theorem' and walk.mods[t] in walk.held_modules
        and (walk.lv[t] - walk.lt[t] - walk.inst)
    }
    modules = [walk.mods[t] for t in queries]
    if (len(queries), len(set(modules))) != (1061, 100):
        raise SystemExit(f'Unexpected held set: {len(queries)} queries in {len(set(modules))} modules')

    bm25 = walk.BM25([{'name': row['name'], 'lean_type': row['type']} for row in walk.rows])
    baseline, baseline_recalls = {}, []
    for t, gold in queries.items():
        row = walk.rows[t]
        query = row['name'] + ' ' + row['type']
        baseline[t] = [i for i in bm25.rank(query, len(walk.rows)) if walk.visible(t, i)][:400]
        baseline_recalls.append(recall(baseline[t], gold))
    baseline_at_50 = sum(r[50] for r in baseline_recalls) / len(queries)
    print(f'BM25 recall@50 = {baseline_at_50:.12f} ({len(queries)} queries)', flush=True)
    if f'{baseline_at_50:.3f}' != '0.751':
        raise SystemExit('Expected BM25 recall@50 of 0.751 at three decimals. Graph runs skipped.')

    types, bodies, match, n_nodes = load_ivan()
    rng = random.Random(0)
    shuffled_types, shuffle_type = shuffle_edges(types, rng)
    shuffled_bodies, shuffle_body = shuffle_edges(bodies, rng)
    print(f'Ivan graph: {len(match)}/{n_nodes} nodes matched', flush=True)

    archive = json.loads(Path(walk.__file__).with_name('graph_walk_noleak_held.json').read_text())
    recalls = {'bm25': baseline_recalls}
    for label, graph_types, graph_bodies in (
        ('ivan', types, bodies),
        ('lean', walk.lt, walk.lv),
        ('shuffled_ivan', shuffled_types, shuffled_bodies),
    ):
        index = graph_index(graph_types, graph_bodies, train_ids)
        for policy, can_use_body in BODY_POLICIES.items():
            name = f'{label}_{policy}'
            recalls[name] = [
                recall(walk.rrf(baseline[t], sidedown(t, graph_types, graph_bodies, index, can_use_body)), gold)
                for t, gold in queries.items()
            ]
            print(f'Finished {name}', flush=True)

    metrics = {}
    for name, measures in recalls.items():
        metrics[name] = {}
        for k in CUTOFFS:
            values = [r[k] for r in measures]
            delta = walk.boot([x - r[k] for x, r in zip(values, baseline_recalls)], modules)
            metrics[name][f'recall@{k}'] = {
                'recall': sum(values) / len(values),
                'recall_ci95': walk.boot(values, modules)['ci95'],
                'delta': delta['diff'],
                'delta_ci95': delta['ci95'],
            }

    for label, archived_label in (
        ('bm25', 'bm25'),
        ('lean_imported_held', 'held_imported_bodies'),
        ('lean_nonheld_only', 'nonheld_bodies_only'),
    ):
        for measure, result in metrics[label].items():
            reference = archive['metrics'][archived_label][measure]
            assert math.isclose(result['recall'], reference['recall'], abs_tol=1e-12, rel_tol=0)
            assert result['delta_ci95'] == reference['ci95']

    matched_ids = set(match.values())
    output = {
        'queries': len(queries),
        'query_modules': len(set(modules)),
        'graph_sha256': GRAPH_SHA256,
        'graph_nodes': n_nodes,
        'matched_nodes': len(match),
        'matched_lean_declarations': len(matched_ids),
        'lean_declarations': len(walk.rows),
        'matched_queries': len(matched_ids & queries.keys()),
        'shuffle': {'types': shuffle_type, 'bodies': shuffle_body},
        'metrics': metrics,
    }
    (HERE / 'results.json').write_text(json.dumps(output, indent=2) + '\n')


if __name__ == '__main__':
    main()
