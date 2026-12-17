#!/usr/bin/env python3
"""Summarize saved retrieval experiments; no model calls or index rebuild."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PILOT = BASE / "article_retrieval_pilot_2026_12_03/results.json"
VALIDATION = BASE / "article_retrieval_validation_2026_12_03/results.json"
BUDGETS = (20, 100, 500, 1000, 1308, 2584)


def missed(ranks, budget):
    return sorted(name for name, rank in ranks.items() if rank > budget)


def main():
    pilot = json.loads(PILOT.read_text(encoding="utf8"))
    validation = json.loads(VALIDATION.read_text(encoding="utf8"))
    gold = set(pilot["bm25"]["gold_ranks"])
    assert len(gold) == pilot["gold"] == 12
    pools = pilot["candidate_pool_diagnostic"]
    assert all(set(p["gold_missing"]) <= gold for p in pools.values())
    assert pools["graph_seed30_closure"]["gold_found"] == 9
    assert pools["bm25_module100"]["gold_found"] == 12

    hard = {"article": "2006.03588v2", "gold_count": len(gold), "budgets": {}}
    for budget in BUDGETS:
        hard["budgets"][str(budget)] = {
            method: {"found": len(gold) - len(missing), "missing": missing}
            for method, missing in (
                (method, missed(pilot[method]["gold_ranks"], budget))
                for method in ("bm25", "bm25_graph")
            )
        }
    hard["pools"] = pools
    hard["per_declaration"] = {
        name: {
            "bm25_rank": pilot["bm25"]["gold_ranks"][name],
            "bm25_graph_rank": pilot["bm25_graph"]["gold_ranks"][name],
            "graph_seed30_member": name not in pools["graph_seed30_closure"]["gold_missing"],
            "module100_member": name not in pools["bm25_module100"]["gold_missing"],
            "module100_bm25_rank": pilot["module100_pool_ordering"]["bm25"]["gold_ranks"][name],
        }
        for name in sorted(gold)
    }

    easy = []
    for article, claims in validation["articles"].items():
        for claim, data in claims.items():
            ranks = data["direct_gold_ranks"]
            assert ranks and max(ranks.values()) <= 20
            easy.append({
                "article": article, "claim": claim,
                "gold_ranks": ranks,
                "graph_pool_size": data["pools"]["graph_seed30"]["candidates"],
                "module_pool_size": data["pools"]["module_seed100"]["candidates"],
            })
    result = {"corpus_size": pilot["corpus"], "hard_case": hard,
              "easy_cases": easy, "easy_case_count": len(easy)}
    (HERE / "diagnostic.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8"
    )
    print("hard case: graph pool", pools["graph_seed30_closure"]["gold_found"],
          "/12; module pool", pools["bm25_module100"]["gold_found"], "/12")
    for budget in BUDGETS:
        b = hard["budgets"][str(budget)]
        print("@", budget, "BM25", b["bm25"]["found"],
              "BM25+graph", b["bm25_graph"]["found"])
    print("easy cases with gold in BM25 top-20:", len(easy))


if __name__ == "__main__":
    main()
