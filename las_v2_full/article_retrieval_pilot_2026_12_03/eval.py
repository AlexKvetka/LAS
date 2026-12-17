#!/usr/bin/env python3
"""Single-article diagnostic, not a held-out retrieval benchmark."""
import collections
import gzip
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v4 import RichBM25, scored  # noqa: E402
from las_search2 import tokenize  # noqa: E402

DATA = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"
OUT = Path(__file__).with_name("results.json")
TARGET_MODULE = "Physlib.Particles.BeyondTheStandardModel.RHN.AnomalyCancellation.PlusU1.QuadSol"

# Fixed from the paper-to-source map before looking at ranks. C_table is absent.
GOLD = {
    "SMνCharges", "SMRHN.PlusU1", "ACCSystemLinear.LinSols",
    "SMνACCs.quadBiLin", "SMνACCs.accQuad", "ACCSystemQuad.QuadSols",
    "SMRHN.PlusU1.QuadSol.add_AFL_quad",
    "SMRHN.PlusU1.QuadSol.genericToQuad",
    "SMRHN.PlusU1.QuadSol.specialToQuad",
    "SMRHN.PlusU1.QuadSol.toQuadInv",
    "SMRHN.PlusU1.QuadSol.toQuad_rightInverse",
    "SMRHN.PlusU1.QuadSol.toQuad_surjective",
}

# Paper vocabulary; no PhysLib declaration name or Lean type was copied into query.
QUERY = (
    "Anomaly cancellation with an extra gauge boson. Rational charges of three "
    "generations of standard model fermions and right handed neutrinos. Four "
    "linear anomaly equations and a quadratic anomaly equation define a quadric. "
    "Choose a rational point C on the quadric and intersect every line through C "
    "with the quadric. Formulae for the generic second intersection and the "
    "degenerate line contained in the quadric. Prove that this construction "
    "gives every rational solution of the linear and quadratic equations."
)
FACETS = (
    "anomaly cancellation rational fermion charges right handed neutrinos",
    "four linear anomaly equations quadratic anomaly equation charge solutions",
    "rational point on quadric line second intersection quadratic form",
    "degenerate line contained in quadric every rational solution",
)


def main():
    with gzip.open(DATA, "rt", encoding="utf8") as f:
        rows = [json.loads(line) for line in f]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    idx = {r["name"]: i for i, r in enumerate(rows)}
    missing = sorted(GOLD - idx.keys())
    if missing:
        raise RuntimeError(f"Gold missing from corpus: {missing}")
    n = len(rows)
    bm = RichBM25(rows)
    bm_scores = scored(bm, QUERY, n)
    base = list(bm_scores)
    # Retain all declarations, even those with no lexical overlap.
    base += [i for i in range(n) if i not in bm_scores]
    facet_scores = collections.defaultdict(float)
    for facet in FACETS:
        ranking = list(scored(bm, facet, n))
        for rank, i in enumerate(ranking, 1):
            facet_scores[i] += 1 / (60 + rank)
    facet_order = sorted(range(n), key=lambda i: (-facet_scores[i], i))

    # Type-sharing + proof-premise evidence from *other* modules. The target
    # module's proof edges are held out, so this cannot read the pilot answer.
    type_users = collections.defaultdict(set)
    for i, row in enumerate(rows):
        for dep in row["type_deps"]:
            type_users[dep].add(i)
    graph = collections.defaultdict(float)
    for rank, seed in enumerate(base[:30], 1):
        row = rows[seed]
        for dep in row["type_deps"]:
            if dep in idx:
                graph[idx[dep]] += 1 / rank
            users = type_users[dep]
            if 1 < len(users) <= 100:
                for candidate in users:
                    if candidate != seed:
                        graph[candidate] += 1 / (rank * len(users))
        if row["module"] != TARGET_MODULE:
            for dep in row["value_deps"]:
                if dep in idx:
                    graph[idx[dep]] += 1 / rank
    graph_order = sorted(graph, key=lambda i: (-graph[i], i))
    grank = {i: rank for rank, i in enumerate(graph_order, 1)}
    brank = {i: rank for rank, i in enumerate(base, 1)}
    fused = sorted(range(n), key=lambda i: (
        -(1 / (60 + brank[i]) + (0.5 / (60 + grank[i]) if i in grank else 0)), i
    ))

    by_module = collections.defaultdict(set)
    for i, row in enumerate(rows):
        by_module[row["module"]].add(i)

    selected_modules = {rows[i]["module"] for i in base[:100]}
    pool = [i for i in base if rows[i]["module"] in selected_modules]
    graph_pool = set(base[:30]) | set(graph)
    module_pool = set(pool)

    def coverage(candidates):
        found = {rows[i]["name"] for i in candidates} & GOLD
        return {
            "candidate_count": len(candidates),
            "gold_found": len(found),
            "gold_missing": sorted(GOLD - found),
        }
    module_queues = collections.defaultdict(list)
    for i in pool:
        module_queues[rows[i]["module"]].append(i)
    module_order = sorted(module_queues, key=lambda m: brank[module_queues[m][0]])
    # One declaration per selected source file in each pass; preserve BM25
    # order within a file. This does not use gold names or proof edges.
    balanced_pool = [module_queues[m][depth]
                     for depth in range(max(map(len, module_queues.values())))
                     for m in module_order if depth < len(module_queues[m])]

    def module_closure(order, seed_count):
        modules = {rows[i]["module"] for i in order[:seed_count]}
        candidates = set().union(*(by_module[m] for m in modules))
        found = {rows[i]["name"] for i in candidates} & GOLD
        return {
            "seed_count": seed_count,
            "module_count": len(modules),
            "candidate_count": len(candidates),
            "gold_found": len(found),
            "gold_missing": sorted(GOLD - found),
        }

    def summary(order):
        rank = {i: k for k, i in enumerate(order, 1)}
        hits = sorted((rank[idx[name]], name) for name in GOLD)
        return {
            "recall_at": {str(k): sum(r <= k for r, _ in hits) / len(GOLD)
                          for k in (10, 50, 100, 500, 1000, n)},
            "minimum_k_for_all_gold": max(r for r, _ in hits),
            "gold_ranks": {name: r for r, name in hits},
            "top_20": [rows[i]["name"] for i in order[:20]],
        }

    def pool_summary(order):
        ranks = {rows[i]["name"]: rank for rank, i in enumerate(order, 1)}
        if GOLD - ranks.keys():
            raise RuntimeError("Pool misses gold; inspect candidate recall separately")
        def ndcg_at(k):
            dcg = sum(1 / math.log2(ranks[name] + 1) for name in GOLD if ranks[name] <= k)
            ideal = sum(1 / math.log2(rank + 1) for rank in range(1, min(k, len(GOLD)) + 1))
            return dcg / ideal
        return {
            "recall_at": {str(k): sum(ranks[name] <= k for name in GOLD) / len(GOLD)
                          for k in (10, 50, 100, 500, 1000)},
            "ndcg_at": {str(k): ndcg_at(k) for k in (100, 500, 1000)},
            "minimum_k_for_all_gold": max(ranks[name] for name in GOLD),
            "gold_ranks": {name: ranks[name] for name in sorted(GOLD)},
            "mrr": 1 / min(ranks[name] for name in GOLD),
        }

    result = {
        "corpus": n, "gold": len(GOLD), "query": QUERY,
        "graph_method": "type shared-neighbor plus proof edges from top-30 BM25 seeds outside target module; RRF weight 0.5, constant 60; full corpus retained",
        "graph_covered_candidates": len(graph),
        "candidate_pool_diagnostic": {
            "graph_seed30_closure": coverage(graph_pool),
            "bm25_module100": coverage(module_pool),
            "union": coverage(graph_pool | module_pool),
        },
        "facets": FACETS,
        "bm25": summary(base), "bm25_facets": summary(facet_order),
        "bm25_graph": summary(fused),
        "module_closure": {
            method: [module_closure(order, k) for k in (10, 20, 50, 100, 200, 500)]
            for method, order in (("bm25", base), ("bm25_graph", fused))
        },
        "module100_pool_ordering": {
            "bm25": pool_summary(pool),
            "round_robin": pool_summary(balanced_pool),
        },
        "query_tokens_missing_in_index": sorted(set(tokenize(QUERY)) - bm.postings.keys()),
    }
    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    # Export the fixed top-100 module expansion for a later reranker. Selection
    # uses only the query ranking and source modules, never gold labels.
    candidates_path = OUT.with_name("candidates_bm25_module100.jsonl")
    with candidates_path.open("w", encoding="utf8") as stream:
        balanced_rank = {i: rank for rank, i in enumerate(balanced_pool, 1)}
        for i in pool:
            stream.write(json.dumps({
                    "name": rows[i]["name"],
                    "module": rows[i]["module"],
                    "kind": rows[i]["kind"],
                    "type": rows[i]["type"],
                    "docstring": rows[i].get("docstring"),
                    "bm25_rank": brank[i],
                    "module_round_robin_rank": balanced_rank[i],
            }, ensure_ascii=False) + "\n")
    print(json.dumps({k: result[k] for k in ("corpus", "gold", "graph_covered_candidates")}, ensure_ascii=False))
    for method in ("bm25", "bm25_facets", "bm25_graph"):
        print(method, result[method]["recall_at"], "all@", result[method]["minimum_k_for_all_gold"])


if __name__ == "__main__":
    main()
