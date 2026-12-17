#!/usr/bin/env python3
"""Diagnostic module-pool coverage for one open article claim; no model training."""
import collections
import gzip
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v4 import RichBM25, scored  # noqa: E402
from thesis.agent_formalized_tasks.las_v2.article_retrieval_pilot_2026_12_03.eval import (  # noqa: E402
    DATA, FACETS, GOLD, QUERY,
)


def main():
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(line) for line in stream]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    bm = RichBM25(rows)
    all_modules = collections.Counter(r["module"] for r in rows)
    gold_module = {r["name"]: r["module"] for r in rows if r["name"] in GOLD}
    if set(gold_module) != GOLD:
        raise RuntimeError("Gold missing in corpus")

    def modules(query):
        ranking = list(scored(bm, query, len(rows)))
        ranked = set(ranking)
        ranking.extend(i for i in range(len(rows)) if i not in ranked)
        return list(dict.fromkeys(rows[i]["module"] for i in ranking))

    full = modules(QUERY)
    facets = [modules(q) for q in FACETS]
    seen = set()
    balanced = []
    for depth in range(max(map(len, facets))):
        for lane in facets:
            if depth < len(lane) and lane[depth] not in seen:
                m = lane[depth]
                seen.add(m)
                balanced.append(m)

    def measure(order, module_count):
        chosen = set(order[:module_count])
        found = sorted(n for n, m in gold_module.items() if m in chosen)
        return {
            "modules": len(chosen),
            "candidates": sum(all_modules[m] for m in chosen),
            "gold_found": len(found),
            "gold_missing": sorted(GOLD - set(found)),
        }

    budgets = (5, 10, 20, 30, 40, 50, 80, 100)
    result = {
        "corpus": len(rows),
        "gold": len(GOLD),
        "facet_queries": FACETS,
        "by_module_budget": {
            label: {str(k): measure(order, k) for k in budgets}
            for label, order in [("full_query", full), ("facet_round_robin", balanced)]
            + [(f"facet_{i+1}", order) for i, order in enumerate(facets)]
        },
        "first_gold_module_position": {
            label: {m: order.index(m) + 1 for m in sorted(set(gold_module.values()))}
            for label, order in [("full_query", full), ("facet_round_robin", balanced)]
            + [(f"facet_{i+1}", order) for i, order in enumerate(facets)]
        },
    }
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    for label, curves in result["by_module_budget"].items():
        print(label, [(k, v["candidates"], v["gold_found"]) for k, v in curves.items()])


if __name__ == "__main__":
    main()
