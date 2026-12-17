#!/usr/bin/env python3
"""Rank fixed external-article claims against the full PhysLib declaration index."""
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


def main():
    raw = (HERE / "claims.json").read_bytes()
    cards = json.loads(raw)
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(line) for line in stream]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    bm = RichBM25(rows)
    labels = json.loads((HERE / "adjudication.json").read_text(encoding="utf8"))["claims"]
    name_to_index = {row["name"]: i for i, row in enumerate(rows)}
    result = {"claims_sha256": hashlib.sha256(raw).hexdigest(), "corpus": len(rows), "claims": []}
    for card in cards["claims"]:
        order = list(scored(bm, card["query"], len(rows)))
        seen = set(order)
        order.extend(i for i in range(len(rows)) if i not in seen)
        positions = {i: rank for rank, i in enumerate(order, 1)}
        required = labels[card["id"]]["required"]
        unknown = set(required) - name_to_index.keys()
        if unknown:
            raise ValueError(f"Missing declarations: {sorted(unknown)}")
        ranks = {name: positions[name_to_index[name]] for name in required}
        result["claims"].append({"id": card["id"], "coverage": labels[card["id"]]["coverage"],
                                  "required_ranks": ranks,
                                  "all_required_at_20": bool(required) and max(ranks.values()) <= 20,
                                  "all_required_at_100": bool(required) and max(ranks.values()) <= 100,
                                  "all_required_at_1000": bool(required) and max(ranks.values()) <= 1000,
                                  "top20": [
            {"rank": rank, "name": rows[i]["name"], "module": rows[i]["module"],
             "kind": rows[i]["kind"], "docstring": (rows[i].get("docstring") or "")[:240]}
            for rank, i in enumerate(order[:20], 1)]})
    (HERE / "ranked.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(json.dumps({"claims_sha256": result["claims_sha256"], "corpus": len(rows),
                      "queries": len(result["claims"])}, ensure_ascii=False))


if __name__ == "__main__":
    main()
