#!/usr/bin/env python3
"""Evaluate a fixed dependency insertion order on two development article probes."""
import gzip
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v4 import RichBM25, scored  # noqa: E402

BASE = ROOT / "thesis/agent_formalized_tasks/las_v2"
DATA = BASE / "dataset/decls_physlib_89365c8.jsonl.gz"
PROBES = {
    "pendulum": BASE / "pendulum_article_hadi_2026_12_05",
    "oscillator": BASE / "independent_article_probe_2026_12_05",
    "fluid": BASE / "fluid_article_probe_2026_12_05",
}
INPUT_SHA256 = {
    "pendulum": ("bbe8cd5bf715fefb6e6a1c868a0bd843a8877be95ca654577f55a3310408e20f",
                 "7aaa716786e76c65c2083b44608f740df104eb14f6c18df17982a0ca7cdb4465"),
    "oscillator": ("162627b2c03e866d8dd13240c45e52c28105060922e3b995b3c3e95ae58cb326",
                   "a46e1d4d133b49e71d3784b327e55deacf9f33f17af31bb873029463c6587578"),
    "fluid": ("1d3ede8c8655c989deceb58e4aee275f67769ca83398773ef017a9b94d4e02c2",
              "d7100301ae79488f183b6da1c96c55684dd2b904da5f978203643690621bf308"),
}


def pinned_json(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"Input SHA-256 changed: {path}")
    return json.loads(raw)


def full_order(index, query, size):
    ranked = list(scored(index, query, size))
    seen = set(ranked)
    ranked.extend(i for i in range(size) if i not in seen)
    if len(ranked) != size or len(set(ranked)) != size:
        raise ValueError("BM25 order is not a full permutation")
    return ranked


def expanded_order(order, dependencies, seed_count=20, hops=2):
    seeds = order[:seed_count]
    discovered = set(seeds)
    frontier = set(seeds)
    for _ in range(hops):
        frontier = set().union(*(dependencies[i] for i in frontier)) - discovered
        discovered.update(frontier)
    # Keep lexical top-20 fixed; insert reachable declarations by their original
    # BM25 rank; retain every remaining declaration after the inserted pool.
    inserted = [i for i in order[seed_count:] if i in discovered]
    tail = [i for i in order[seed_count:] if i not in discovered]
    new_order = seeds + inserted + tail
    if len(new_order) != len(order) or len(set(new_order)) != len(order):
        raise ValueError("Expansion dropped or duplicated candidates")
    return new_order, len(discovered)


def main():
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = [json.loads(line) for line in stream]
    rows = [r for r in rows if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    names = {r["name"]: i for i, r in enumerate(rows)}
    if len(names) != len(rows):
        raise ValueError("Duplicate declaration names")
    deps = [{names[n] for n in r["value_deps"] if n in names} for r in rows]
    bm = RichBM25(rows)
    out = {"corpus": len(rows), "algorithm": "BM25 top20; forward value_deps 2 hops; insert reachable by BM25 rank; retain full tail", "probes": {}}
    for probe_id, path in PROBES.items():
        claim_sha, label_sha = INPUT_SHA256[probe_id]
        claims = pinned_json(path / "claims.json", claim_sha)["claims"]
        labels = pinned_json(path / "adjudication.json", label_sha)["claims"]
        if set(labels) != {c["id"] for c in claims}:
            raise ValueError(f"Label mismatch in {probe_id}")
        result = []
        for claim in claims:
            label = labels[claim["id"]]
            required = label.get("anchors", label.get("required", []))
            unknown = set(required) - names.keys()
            if unknown:
                raise ValueError(f"Unknown declaration names: {sorted(unknown)}")
            lexical = full_order(bm, claim["query"], len(rows))
            expanded, pool_size = expanded_order(lexical, deps)
            before = {i: rank for rank, i in enumerate(lexical, 1)}
            after = {i: rank for rank, i in enumerate(expanded, 1)}
            old_ranks = {n: before[names[n]] for n in required}
            new_ranks = {n: after[names[n]] for n in required}
            result.append({"id": claim["id"], "coverage": label["coverage"],
                           "pool_size": pool_size, "required_in_pool": {n: after[names[n]] <= pool_size for n in required},
                           "bm25_ranks": old_ranks, "expanded_ranks": new_ranks,
                           "bm25_all_at": max(old_ranks.values()) if old_ranks else None,
                           "expanded_all_at": max(new_ranks.values()) if new_ranks else None})
        exact = [r for r in result if r["coverage"] in ("exact", "direct")]
        summary = {f"all_required_at_{k}": {"bm25": sum(r["bm25_all_at"] <= k for r in exact),
                                                "expanded": sum(r["expanded_all_at"] <= k for r in exact),
                                                "denominator": len(exact)} for k in (20, 100, 200, 1000)}
        out["probes"][probe_id] = {"summary": summary, "claims": result}
    (HERE / "results.json").write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(json.dumps({k: v["summary"] for k, v in out["probes"].items()}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
