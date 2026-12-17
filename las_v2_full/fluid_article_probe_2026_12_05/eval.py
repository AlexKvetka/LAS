#!/usr/bin/env python3
"""Evaluate pre-adjudicated partial anchors against all PhysLib declarations."""
import gzip
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v4 import RichBM25, scored  # noqa: E402

DATA = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"


def verified_json(filename):
    raw = (HERE / filename).read_bytes()
    expected, recorded_name = (HERE / (filename.removesuffix(".json").upper() + ".sha256")).read_text().split()
    if recorded_name != filename or hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"Seal mismatch for {filename}")
    return json.loads(raw)


def main():
    cards = verified_json("claims.json")
    labels = verified_json("adjudication.json")["claims"]
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(line) for line in stream]
    rows = [row for row in rows if row["module"].startswith("Physlib.") and row["kind"] != "constructor"]
    names = {row["name"]: i for i, row in enumerate(rows)}
    if len(names) != len(rows):
        raise ValueError("Duplicate declaration names")
    if set(labels) != {card["id"] for card in cards["claims"]}:
        raise ValueError("Claim and annotation IDs disagree")
    bm = RichBM25(rows)
    result = {"corpus": len(rows), "queries": []}
    for card in cards["claims"]:
        label = labels[card["id"]]
        anchors = label["anchors"]
        if set(anchors) - names.keys():
            raise ValueError(f"Unknown anchors: {set(anchors) - names.keys()}")
        order = list(scored(bm, card["query"], len(rows)))
        if len(set(order)) != len(order):
            raise ValueError("Ranking contains duplicate indices")
        seen = set(order)
        order.extend(i for i in range(len(rows)) if i not in seen)
        positions = {rows[i]["name"]: rank for rank, i in enumerate(order, 1)}
        ranks = {name: positions[name] for name in anchors}
        result["queries"].append({
            "id": card["id"], "coverage": label["coverage"],
            "partial_anchor_ranks": ranks,
            "all_partial_anchors_at_20": bool(anchors) and max(ranks.values()) <= 20,
            "all_partial_anchors_at_100": bool(anchors) and max(ranks.values()) <= 100,
            "all_partial_anchors_at_1000": bool(anchors) and max(ranks.values()) <= 1000,
        })
    (HERE / "results.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
