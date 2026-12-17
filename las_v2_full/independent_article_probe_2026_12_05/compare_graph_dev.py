#!/usr/bin/env python3
"""Diagnostic BM25 versus one-step lexical graph fusion on external claims."""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))

from las_graph_v2 import Graph, lex_deps, load_decls  # noqa: E402
from las_graph_v4 import RichBM25, scored  # noqa: E402

DATA = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"


def graph_order(base, graph):
    neighbors = {}
    for rank, seed in enumerate(base[:5], 1):
        for candidate in graph.nb[seed]:
            neighbors[candidate] = neighbors.get(candidate, 0.0) + 1.0 / rank
    extra = sorted(neighbors, key=lambda i: (-neighbors[i], i))[:200]
    fusion = {}
    for ranking in (base[:200], extra):
        for rank, candidate in enumerate(ranking, 1):
            fusion[candidate] = fusion.get(candidate, 0.0) + 1.0 / (10 + rank)
    head = sorted(fusion, key=lambda i: (-fusion[i], i))
    seen = set(head)
    return head + [i for i in base if i not in seen]


def main():
    raw = (HERE / "claims.json").read_bytes()
    cards = json.loads(raw)["claims"]
    labels = json.loads((HERE / "adjudication.json").read_text(encoding="utf8"))["claims"]
    rows, _ = load_decls(DATA)
    names = {row["name"]: i for i, row in enumerate(rows)}
    lt, lv, matched, ratio = lex_deps(names, len(rows))
    graph = Graph([a | b for a, b in zip(lt, lv)])
    bm = RichBM25(rows)
    result = {
        "status": "development_diagnostic_post_rank_labels",
        "claims_sha256": hashlib.sha256(raw).hexdigest(),
        "corpus_size": len(rows),
        "graph": "PhysKG lexical usesInType + usesInValue, undirected one-step",
        "graph_nodes_matched": len(matched),
        "graph_nodes_match_ratio": ratio,
        "method": "BM25 top-5 seeds; top-200 one-step neighbors; equal-weight RRF(k=10) over BM25 top-200 and graph top-200; remaining candidates in BM25 order",
        "claims": [],
    }
    for card in cards:
        label = labels[card["id"]]
        if label["coverage"] != "direct":
            continue
        base = list(scored(bm, card["query"], len(rows)))
        seen = set(base)
        base.extend(i for i in range(len(rows)) if i not in seen)
        fused = graph_order(base, graph)
        before = {i: rank for rank, i in enumerate(base, 1)}
        after = {i: rank for rank, i in enumerate(fused, 1)}
        required = label["required"]
        missing = set(required) - names.keys()
        if missing:
            raise ValueError(f"Missing declarations: {sorted(missing)}")
        result["claims"].append({
            "id": card["id"],
            "required_ranks": {name: {"bm25": before[names[name]], "bm25_lex_graph": after[names[name]]}
                               for name in required},
            "all_required_at_20": {
                "bm25": max(before[names[name]] for name in required) <= 20,
                "bm25_lex_graph": max(after[names[name]] for name in required) <= 20,
            },
            "all_required_at_100": {
                "bm25": max(before[names[name]] for name in required) <= 100,
                "bm25_lex_graph": max(after[names[name]] for name in required) <= 100,
            },
        })
    result["summary"] = {
        f"all_required_at_{k}": {
            method: sum(item[f"all_required_at_{k}"][method] for item in result["claims"])
            for method in ("bm25", "bm25_lex_graph")
        } for k in (20, 100)
    }
    (HERE / "graph_dev_comparison.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8"
    )
    print(json.dumps(result["summary"], ensure_ascii=False))


if __name__ == "__main__":
    main()
