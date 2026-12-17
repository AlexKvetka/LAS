#!/usr/bin/env python3
"""Transparent single-article diagnostic; this is not a learned or held-out ranker."""

import json
import math
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
POOL = HERE.parent / "article_retrieval_pilot_2026_12_03/candidates_bm25_module100.jsonl"
LABELS = HERE / "audit_labels.tsv"
FOLLOWUP = HERE / "top20_followup.tsv"
OUT = HERE / "role_rerank_results.json"
ORDER = HERE / "role_rerank_order.jsonl"

# This profile was manually mapped from the paper to PhysLib namespaces. It is
# a diagnostic upper-bound on usefulness of a correct model/stage resolver.
# No gold declaration names or audit labels participate in ranking.
CORE = "Physlib.Particles.BeyondTheStandardModel.RHN.AnomalyCancellation.PlusU1."
RHN_BASIC = "Physlib.Particles.BeyondTheStandardModel.RHN.AnomalyCancellation.Basic"
GENERIC_BASIC = "Physlib.QFT.AnomalyCancellation.Basic"
ROLE_TOKENS = ("quad", "linear", "lin", "bilin", "surject", "inverse", "charge", "anom")
WRONG_STAGE = re.compile(r"cube|cubic", re.IGNORECASE)


def score(row):
    module = row["module"]
    if module.startswith(CORE):
        model = 3
    elif module == RHN_BASIC:
        model = 2
    elif module == GENERIC_BASIC:
        model = 1
    else:
        model = 0
    identifier = row["name"].lower()
    typ = (row.get("type") or "").lower()
    role = sum(token in identifier or token in typ for token in ROLE_TOKENS)
    if WRONG_STAGE.search(identifier):
        role -= 2
    # Module compatibility is primary; role and original retrieval rank break
    # ties. This makes the simple rule inspectable and avoids hidden weights.
    return model, role, -row["bm25_rank"]


def metrics(order, gold):
    rank = {row["name"]: i for i, row in enumerate(order, 1)}
    ranks = sorted(rank[name] for name in gold)
    return {
        "known_gold": len(gold),
        "recall_at": {str(k): sum(r <= k for r in ranks) / len(ranks)
                      for k in (20, 50, 100, 200, 500, 1000)},
        "all_known_at": max(ranks),
        "ndcg_at_500": sum(1 / math.log2(r + 1) for r in ranks if r <= 500)
        / sum(1 / math.log2(r + 1) for r in range(1, len(ranks) + 1)),
        "gold_ranks": {name: rank[name] for name in sorted(gold)},
    }


def main():
    rows = [json.loads(line) for line in POOL.open(encoding="utf8")]
    assert len(rows) == len({row["name"] for row in rows})
    import csv
    labels = {}
    for path in (LABELS, FOLLOWUP):
        with path.open(encoding="utf8") as f:
            for x in csv.DictReader(f, delimiter="\t"):
                assert x["name"] not in labels
                labels[x["name"]] = x["label"]
    gold = {name for name, label in labels.items() if label == "direct"}
    assert gold <= {row["name"] for row in rows}
    bm25 = sorted(rows, key=lambda row: row["bm25_rank"])
    round_robin = sorted(rows, key=lambda row: row["module_round_robin_rank"])
    reranked = sorted(rows, key=score, reverse=True)
    result = {
        "scope": "single open diagnostic article; manually resolved model-to-namespace profile",
        "pool_size": len(rows),
        "baselines": {
            "bm25": metrics(bm25, gold),
            "module_round_robin": metrics(round_robin, gold),
        },
        "role_rerank": metrics(reranked, gold),
        "top_20": [{"name": row["name"], "bm25_rank": row["bm25_rank"],
                    "score": score(row), "audit_label": labels.get(row["name"], "unreviewed")}
                   for row in reranked[:20]],
    }
    OUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    with ORDER.open("w", encoding="utf8") as f:
        for i, row in enumerate(reranked, 1):
            f.write(json.dumps({"rank": i, "name": row["name"],
                                "module": row["module"], "bm25_rank": row["bm25_rank"],
                                "score": score(row)}, ensure_ascii=False) + "\n")
    print(json.dumps({name: (value["recall_at"], value["all_known_at"])
                      for name, value in {**result["baselines"],
                                          "role_rerank": result["role_rerank"]}.items()},
                     ensure_ascii=False))


if __name__ == "__main__":
    main()
