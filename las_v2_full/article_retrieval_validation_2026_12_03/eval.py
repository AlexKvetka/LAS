#!/usr/bin/env python3
"""Evaluate source-linked claim cards without tuning retrieval parameters."""
import collections
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v4 import RichBM25, scored  # noqa: E402

DATA = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"
BUDGETS = (10, 50, 100, 200, 500, 1000, 2000, 5000)


def main():
    cards = json.loads((HERE / "cards.json").read_text(encoding="utf8"))
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(line) for line in stream]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    index = {row["name"]: i for i, row in enumerate(rows)}
    bm = RichBM25(rows)
    users = collections.defaultdict(set)
    modules = collections.defaultdict(set)
    for i, row in enumerate(rows):
        modules[row["module"]].add(i)
        for dep in row["type_deps"]:
            users[dep].add(i)

    def closure(seed, excluded_modules):
        out = set(seed)
        for i in seed:
            row = rows[i]
            for dep in row["type_deps"]:
                if dep in index:
                    out.add(index[dep])
                related = users[dep]
                if 1 < len(related) <= 100:
                    out.update(related)
            # Target source proofs may directly name the answer. Excluding their
            # value edges avoids using a finished formalization as an oracle.
            if row["module"] not in excluded_modules:
                out.update(index[d] for d in row["value_deps"] if d in index)
        return out

    def ranks(order, names):
        positions = {rows[i]["name"]: rank for rank, i in enumerate(order, 1)}
        return {name: positions.get(name) for name in names}

    def pool_result(pool, names):
        found = sorted(name for name in names if index[name] in pool)
        return {"candidates": len(pool), "found": found,
                "missing": sorted(set(names) - set(found)),
                "recall": len(found) / len(names)}

    results = {"corpus": len(rows), "selection_note": cards["selection_note"], "articles": {}}
    for article in cards["articles"]:
        article_results = {}
        for card in article["claims"]:
            names = card["direct_formalizations"]
            support = card["supporting_definitions"]
            for name in names + support:
                if name not in index:
                    raise ValueError(f"Not in corpus: {name}")
            ranked = list(scored(bm, card["query"], len(rows)))
            present = set(ranked)
            ranked.extend(i for i in range(len(rows)) if i not in present)
            target_modules = {rows[index[name]]["module"] for name in names}
            graph = closure(ranked[:30], target_modules)
            module = set().union(*(modules[rows[i]["module"]] for i in ranked[:100]))
            by_budget = {}
            for budget in BUDGETS:
                top = set(ranked[:budget])
                by_budget[str(budget)] = {
                    "bm25": pool_result(top, names),
                    "bm25_plus_graph": pool_result(top | graph, names),
                    "bm25_plus_modules": pool_result(top | module, names),
                    "bm25_plus_both": pool_result(top | graph | module, names),
                }
            article_results[card["id"]] = {
                "source_location": card["source_location"],
                "direct_gold_ranks": ranks(ranked, names),
                "support_ranks_diagnostic_only": ranks(ranked, support),
                "pools": {"graph_seed30": pool_result(graph, names),
                          "module_seed100": pool_result(module, names),
                          "union": pool_result(graph | module, names),
                          "full_corpus": pool_result(set(range(len(rows))), names)},
                "budget_curve": by_budget,
            }
        results["articles"][article["id"]] = article_results
    (HERE / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    for article_id, claims in results["articles"].items():
        for claim_id, data in claims.items():
            print(article_id, claim_id, data["direct_gold_ranks"], data["pools"])


if __name__ == "__main__":
    main()
