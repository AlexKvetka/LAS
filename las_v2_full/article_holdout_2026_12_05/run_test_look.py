#!/usr/bin/env python3
"""First (and only planned) equal-budget BM25 vs graph-insertion test look.

Verifies source/gold/corpus seals, builds full-permutation rankings for the
6 frozen cards, runs the sealed evaluate.py, and writes split-level metrics
plus a clearly separated partial-anchor diagnostic.
"""

import gzip
import hashlib
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v4 import RichBM25, scored  # noqa: E402

DATA = HERE.parent / "dataset/decls_physlib_89365c8.jsonl.gz"
DATA_SHA256 = "0ca5ad18cadcdefc7e56b091da623b12ab0878984d579bc7c4c0241678010efc"
BUDGETS = (20, 100, 1000, 12693)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def full_order(index, query, size):
    ranked = list(scored(index, query, size))
    seen = set(ranked)
    ranked.extend(i for i in range(size) if i not in seen)
    return ranked


def expanded_order(order, dependencies, seed_count=20, hops=2):
    seeds = order[:seed_count]
    discovered = set(seeds)
    frontier = set(seeds)
    for _ in range(hops):
        frontier = set().union(*(dependencies[i] for i in frontier)) - discovered
        discovered.update(frontier)
    inserted = [i for i in order[seed_count:] if i in discovered]
    tail = [i for i in order[seed_count:] if i not in discovered]
    return seeds + inserted + tail, len(discovered)


def split_metrics(source, gold, rankings, universe):
    pos = {cid: {name: i for i, name in enumerate(order, 1)}
           for cid, order in rankings.items()}
    out = {}
    for split in ("test", "dev-exposed"):
        cards = [c for c in gold["cards"] if c["split"] == split]
        exact_roles = [(c["id"], r) for c in cards for r in c["roles"] if r["label"] == "exact"]
        known = [c for c in cards if all(r["label"] != "unknown" for r in c["roles"])]
        avail = [c for c in cards if all(r["label"] == "exact" for r in c["roles"])]
        out[split] = {
            "cards": len(cards),
            "known_cards": len(known),
            "corpus_available": len(avail),
            "exact_roles": len(exact_roles),
            "budgets": {},
        }
        for b in BUDGETS:
            hits = sum(
                any(all(pos[cid][n] <= b for n in support)
                    for support in ([ [a] for a in r["exact_alternatives"] ] + r.get("exact_support_sets", [])))
                for cid, r in exact_roles
            )
            out[split]["budgets"][str(b)] = {"role_recall": {"count": hits, "denominator": len(exact_roles)}}
    return out


def partial_diagnostic(source, gold, rankings):
    """Secondary diagnostic only: ranks of partial anchors, never exact hits."""
    pos = {method: {cid: {name: i for i, name in enumerate(order, 1)}
                    for cid, order in card_orders.items()}
           for method, card_orders in rankings.items()}
    rows = []
    for c in gold["cards"]:
        if c["split"] != "test":
            continue
        for r in c["roles"]:
            if r["label"] != "partial" or not r["partial_candidates"]:
                continue
            best = {}
            for method, card_pos in pos.items():
                cand_ranks = [(n, card_pos[c["id"]][n]) for n in r["partial_candidates"] if n in card_pos[c["id"]]]
                best[method] = min(cand_ranks, key=lambda x: x[1]) if cand_ranks else None
            rows.append({"card": c["id"], "role": r["role"], "best_partial_rank": best})
    return rows


def main():
    if (HERE / "test_looks.jsonl").exists():
        raise SystemExit("A test look is already recorded; refusing an unplanned repeat")
    for name in ("source_cards.json", "articles.json"):
        entries = dict(l.split()[::-1] for l in (HERE / "source_lock.sha256").read_text().splitlines())
        if sha(HERE / name) != entries[name]:
            raise SystemExit(f"Source seal mismatch: {name}")
    gold_entries = dict(l.split()[::-1] for l in (HERE / "gold.sha256").read_text().splitlines())
    for name in ("gold.json", "evaluate.py"):
        if sha(HERE / name) != gold_entries[name]:
            raise SystemExit(f"Gold seal mismatch: {name}")
    if sha(DATA) != DATA_SHA256:
        raise SystemExit("Corpus SHA mismatch")

    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(l) for l in stream]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    names = {r["name"]: i for i, r in enumerate(rows)}
    deps = [{names[n] for n in r["value_deps"] if n in names} for r in rows]
    bm = RichBM25(rows)
    source = json.loads((HERE / "source_cards.json").read_text())
    gold = json.loads((HERE / "gold.json").read_text())
    universe = set(names)

    bm_rankings, gr_rankings, pool_sizes = {}, {}, {}
    for card in source["cards"]:
        lexical = full_order(bm, card["query"], len(rows))
        expanded, pool_size = expanded_order(lexical, deps)
        bm_rankings[card["id"]] = [rows[i]["name"] for i in lexical]
        gr_rankings[card["id"]] = [rows[i]["name"] for i in expanded]
        pool_sizes[card["id"]] = pool_size

    runs = {"corpus_commit": "89365c8", "rankings": {}}
    runs_bm = HERE / "runs_look1_bm25.json"
    runs_gr = HERE / "runs_look1_graph.json"
    runs_bm.write_text(json.dumps({**runs, "rankings": bm_rankings}, ensure_ascii=False))
    runs_gr.write_text(json.dumps({**runs, "rankings": gr_rankings}, ensure_ascii=False))

    eval_bm = json.loads(subprocess.check_output([sys.executable, str(HERE / "evaluate.py"), str(runs_bm)], text=True))
    eval_gr = json.loads(subprocess.check_output([sys.executable, str(HERE / "evaluate.py"), str(runs_gr)], text=True))

    result = {
        "look": 1,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "algorithm": "RichBM25 full order vs BM25 top-20 seeds + 2 forward value_deps hops, reachable tail inserted by original BM25 rank, remaining tail preserved",
        "seals": {"gold": sha(HERE / "gold.json"), "evaluator": sha(HERE / "evaluate.py"), "corpus": DATA_SHA256},
        "graph_pool_sizes": pool_sizes,
        "overall_bm25": eval_bm,
        "overall_graph": eval_gr,
        "by_split": {
            "bm25": split_metrics(source, gold, bm_rankings, universe),
            "graph": split_metrics(source, gold, gr_rankings, universe),
        },
        "secondary_partial_diagnostic_test": partial_diagnostic(source, gold, {"bm25": bm_rankings, "graph": gr_rankings}),
    }
    (HERE / "results_look1.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    look_record = {
        "look": 1,
        "timestamp_utc": result["timestamp_utc"],
        "reason": "Pre-registered equal-budget comparison after gold lock; no prior ranks opened",
        "code_sha256": {"run_test_look.py": sha(__file__), "evaluate.py": sha(HERE / "evaluate.py")},
        "data_sha256": {"gold.json": sha(HERE / "gold.json"), "source_cards.json": sha(HERE / "source_cards.json"), "corpus": DATA_SHA256},
        "runs_sha256": {"bm25": sha(runs_bm), "graph": sha(runs_gr)},
        "summary": {
            "corpus_available": eval_bm["corpus_available"],
            "exact_roles": eval_bm["exact_roles"],
            "test_split_exact_roles": result["by_split"]["bm25"]["test"]["exact_roles"],
            "bm25_exact_role_hits": eval_bm["budgets"]["100"]["role_recall"],
            "graph_exact_role_hits": eval_gr["budgets"]["100"]["role_recall"],
        },
    }
    (HERE / "test_looks.jsonl").write_text(json.dumps(look_record, ensure_ascii=False) + "\n")
    print(json.dumps(look_record["summary"], ensure_ascii=False, indent=2))
    print("graph pools:", pool_sizes)
    for row in result["secondary_partial_diagnostic_test"]:
        print(f"  partial {row['card']}/{row['role']}: bm25={row['best_partial_rank']['bm25']} graph={row['best_partial_rank']['graph']}")


if __name__ == "__main__":
    main()
