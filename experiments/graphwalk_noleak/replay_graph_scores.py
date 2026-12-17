"""Пересчёт recall@10 с сохранёнными параметрами v2/v3 и аудит статистик Walk."""
import collections
import hashlib
import json
import math
import random
from pathlib import Path

from las_graph_v2 import Graph, TOP, fuse, lean_deps, lex_deps, load_decls, resolver
from las_search2 import BM25, ROOT

LAS = ROOT / 'thesis/agent_formalized_tasks/las_v2'
PROTOCOL = LAS / 'benchmark_protocol'


def main():
    rows, _ = load_decls(LAS / 'dataset/decls_physlib_89365c8.jsonl.gz')
    index_by_name = {row['name']: i for i, row in enumerate(rows)}
    type_deps, value_deps = lean_deps(rows, resolver(index_by_name))
    gold = [type_part | value_part for type_part, value_part in zip(type_deps, value_deps)]
    lex_type, lex_value, _, _ = lex_deps(index_by_name, len(rows))
    graph = Graph([type_part | value_part for type_part, value_part in zip(lex_type, lex_value)])
    bm25 = BM25([{'name': row['name'], 'lean_type': row['type']} for row in rows])
    modules = sorted({row['module'] for row in rows})
    random.Random(5).shuffle(modules)
    folds = {module: i % 5 for i, module in enumerate(modules)}
    popularity = [
        collections.Counter(dep for row, deps in zip(rows, gold) if folds[row['module']] != held for dep in deps)
        for held in range(5)
    ]
    v2 = json.loads((PROTOCOL / 'graph_v2_results.json').read_text())['chosen']
    v3 = json.loads((PROTOCOL / 'graph_v3_results.json').read_text())['chosen_s_w_p_rrf']
    recalls = collections.defaultdict(list)
    for target, row in enumerate(rows):
        if row['kind'] != 'theorem' or not gold[target]:
            continue
        fold_number = folds[row['module']]
        fold = str(fold_number)
        base = [i for i in bm25.rank(row['name'] + ' ' + row['type'], TOP + 1) if i != target][:TOP]
        by_pop = sorted(base, key=lambda i: (-popularity[fold_number][i], i))
        kind, seeds, _, weight, rrf = v2['lex'][fold]
        assert kind == 'step'
        rankings = {
            'bm25': base,
            'v2_lex': fuse(base, graph.one_step(target, base[:seeds]), weight, rrf),
            'v2_pop': fuse(base, by_pop, *v2['popularity'][fold][-2:]),
        }
        for name in ('lex', 'pop', 'lex+pop'):
            seeds, graph_weight, pop_weight, rrf = v3[name][fold]
            scores = collections.defaultdict(float)
            for weight, ranking in (
                (1, base),
                (graph_weight, graph.one_step(target, base[:seeds]) if graph_weight else []),
                (pop_weight, by_pop if pop_weight else []),
            ):
                for rank, candidate in enumerate(ranking, 1):
                    scores[candidate] += weight / (rrf + rank)
            rankings['v3_' + name] = sorted(scores, key=lambda i: (-scores[i], i))
        for name, ranking in rankings.items():
            recalls[name].append(len(gold[target].intersection(ranking[:10])) / len(gold[target]))

    held_modules = {module for module in modules if int(hashlib.md5(module.encode()).hexdigest(), 16) % 5 == 0}
    statistics = {}
    for name, deps in [('type', type_deps), ('value', value_deps)]:
        full = collections.Counter(dep for dependencies in deps for dep in dependencies)
        held = collections.Counter(
            dep for row, dependencies in zip(rows, deps) if row['module'] in held_modules for dep in dependencies
        )
        held_links = sum(held.values())
        statistics[name] = {
            'all_links': sum(full.values()), 'held_links': held_links, 'held_share': held_links / sum(full.values()),
            'targets_with_held_contribution': len(held), 'all_targets': len(full),
        }

    result = {
        'mode': 'saved settings, no grid selection',
        'n_queries': len(recalls['bm25']),
        'recall@10': {name: math.fsum(values) / len(values) for name, values in recalls.items()},
        'walk_global_stats': statistics,
    }
    Path(__file__).with_name('replay_results.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
