#!/usr/bin/env python3
"""Apply the oscillator probe's fixed graph ranking to source-sealed pendulum claims."""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(HERE.parent / "independent_article_probe_2026_12_05"))

from compare_graph_dev import graph_order  # noqa: E402
from las_graph_v2 import Graph, lex_deps, load_decls  # noqa: E402
from las_graph_v4 import RichBM25, scored  # noqa: E402

DATA = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"


def sealed(name):
    raw = (HERE / name).read_bytes()
    seal = HERE / (name.removesuffix(".json").upper() + ".sha256")
    digest, filename = seal.read_text().split()
    if filename != name or hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Seal mismatch: {name}")
    return json.loads(raw), digest


def main():
    cards, cards_hash = sealed("claims.json")
    labels, labels_hash = sealed("adjudication.json")
    rows, _ = load_decls(DATA)
    names = {row["name"]: i for i, row in enumerate(rows)}
    lt, lv, _, _ = lex_deps(names, len(rows))
    graph = Graph([a | b for a, b in zip(lt, lv)])
    bm = RichBM25(rows)
    result = {
        "status": "development_transfer_diagnostic_not_sealed_test",
        "article": cards["article"],
        "claims_sha256": cards_hash,
        "adjudication_sha256": labels_hash,
        "corpus_size": len(rows),
        "method": "Fixed oscillator-probe graph_order: BM25 top-5, one-step PhysKG lexical neighbors top-200, equal-weight RRF(k=10) over top-200 lists",
        "claims": [],
    }
    for card in cards["claims"]:
        label = labels["claims"][card["id"]]
        if label["coverage"] != "exact":
            continue
        base = list(scored(bm, card["query"], len(rows)))
        seen = set(base)
        base.extend(i for i in range(len(rows)) if i not in seen)
        fused = graph_order(base, graph)
        before = {i: rank for rank, i in enumerate(base, 1)}
        after = {i: rank for rank, i in enumerate(fused, 1)}
        required = label["anchors"]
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
    (HERE / "graph_transfer_dev_comparison.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8"
    )
    print(json.dumps(result["summary"], ensure_ascii=False))


if __name__ == "__main__":
    main()
