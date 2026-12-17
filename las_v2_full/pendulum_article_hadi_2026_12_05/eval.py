#!/usr/bin/env python3
"""Source-sealed PhysLib coverage and full-corpus retrieval diagnostic."""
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
    seal = HERE / (filename.removesuffix(".json").upper() + ".sha256")
    expected, recorded_name = seal.read_text().split()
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
    dependencies = {
        row["name"]: set(row["value_deps"]) & names.keys() for row in rows
    }
    bm = RichBM25(rows)
    result = {"corpus": len(rows), "exact_claims": 0, "queries": []}
    for card in cards["claims"]:
        label = labels[card["id"]]
        anchors = label["anchors"]
        unknown = set(anchors) - names.keys()
        if unknown:
            raise ValueError(f"Unknown anchors: {unknown}")
        order = list(scored(bm, card["query"], len(rows)))
        if len(set(order)) != len(order):
            raise ValueError("Ranking contains duplicate indices")
        seen = set(order)
        order.extend(i for i in range(len(rows)) if i not in seen)
        positions = {rows[i]["name"]: rank for rank, i in enumerate(order, 1)}
        ranks = {name: positions[name] for name in anchors}
        entry = {"id": card["id"], "coverage": label["coverage"], "anchor_ranks": ranks}
        # Exploratory channel: union of forward Lean proof dependencies from
        # the lexical top 20. Preserve the original full-corpus tail.
        seeds = [rows[i]["name"] for i in order[:20]]
        frontier = set(seeds)
        discovered = set(seeds)
        for _ in range(2):
            frontier = set().union(*(dependencies[name] for name in frontier)) - discovered
            discovered.update(frontier)
        entry["top20_two_hop_dependency_pool_size"] = len(discovered)
        entry["anchors_in_dependency_pool"] = {name: name in discovered for name in anchors}
        if label["coverage"] == "exact":
            result["exact_claims"] += 1
            entry["all_anchors_at"] = max(ranks.values())
            entry["hit_at_20"] = entry["all_anchors_at"] <= 20
            entry["hit_at_100"] = entry["all_anchors_at"] <= 100
            entry["hit_at_1000"] = entry["all_anchors_at"] <= 1000
        else:
            entry["partial_anchors_only"] = True
        result["queries"].append(entry)
    (HERE / "results.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
