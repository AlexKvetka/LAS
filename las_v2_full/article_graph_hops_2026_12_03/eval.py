#!/usr/bin/env python3
"""Diagnose graph-pool false negatives on one open article claim."""
import collections
import gzip
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]
from las_graph_v4 import RichBM25, scored  # noqa: E402
from thesis.agent_formalized_tasks.las_v2.article_retrieval_pilot_2026_12_03.eval import (  # noqa: E402
    DATA, GOLD, QUERY, TARGET_MODULE,
)


def main():
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(line) for line in stream]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    idx = {r["name"]: i for i, r in enumerate(rows)}
    bm = RichBM25(rows)
    first = list(scored(bm, QUERY, len(rows)))
    ranked = set(first)
    first.extend(i for i in range(len(rows)) if i not in ranked)
    users = collections.defaultdict(set)
    for i, row in enumerate(rows):
        for dep in row["type_deps"]:
            users[dep].add(i)

    def neighbors(i):
        row = rows[i]
        out = set()
        for dep in row["type_deps"]:
            if dep in idx:
                out.add(idx[dep])
            related = users[dep]
            if 1 < len(related) <= 100:
                out.update(related)
        if row["module"] != TARGET_MODULE:
            out.update(idx[d] for d in row["value_deps"] if d in idx)
        out.discard(i)
        return out

    seeds = set(first[:30])
    wave1 = set().union(*(neighbors(i) for i in seeds))
    pool1 = seeds | wave1
    wave2 = set().union(*(neighbors(i) for i in wave1))
    pool2 = pool1 | wave2

    # Same first-hop weights as the pilot, used only to order second-hop seeds.
    graph_score = collections.defaultdict(float)
    for rank, i in enumerate(first[:30], 1):
        row = rows[i]
        for dep in row["type_deps"]:
            if dep in idx:
                graph_score[idx[dep]] += 1 / rank
            related = users[dep]
            if 1 < len(related) <= 100:
                for j in related:
                    if j != i:
                        graph_score[j] += 1 / (rank * len(related))
        if row["module"] != TARGET_MODULE:
            for dep in row["value_deps"]:
                if dep in idx:
                    graph_score[idx[dep]] += 1 / rank
    second_seed_order = sorted(wave1, key=lambda i: (-graph_score[i], i))
    second_seed_rank = {i: rank for rank, i in enumerate(second_seed_order, 1)}

    def measure(pool):
        found = {rows[i]["name"] for i in pool} & GOLD
        return {"candidate_count": len(pool), "gold_found": len(found),
                "gold_missing": sorted(GOLD - found)}

    missing_detail = {}
    for name in sorted(GOLD - {rows[i]["name"] for i in pool1}):
        row = rows[idx[name]]
        missing_detail[name] = {
            "module": row["module"],
            "bm25_rank": first.index(idx[name]) + 1,
            "type_deps_in_corpus": sorted(d for d in row["type_deps"] if d in idx),
            "type_dep_fanouts": {d: len(users[d]) for d in row["type_deps"] if d in users},
            "value_deps_in_corpus": sorted(d for d in row["value_deps"] if d in idx),
            "reached_at_two_hops": idx[name] in pool2,
            "two_hop_witnesses": [
                {"name": rows[i]["name"], "seed_rank": second_seed_rank[i]}
                for i in second_seed_order if idx[name] in neighbors(i)
            ][:5],
        }

    second_hop_curve = {}
    for count in (10, 30, 100, 300, 1000):
        expanded = set().union(*(neighbors(i) for i in second_seed_order[:count]))
        second_hop_curve[str(count)] = measure(pool1 | expanded)

    result = {"corpus": len(rows), "seed_count": len(seeds),
              "one_hop": measure(pool1), "two_hops": measure(pool2),
              "selected_second_hop": second_hop_curve,
              "missing_detail": missing_detail}
    Path(__file__).with_name("results.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
