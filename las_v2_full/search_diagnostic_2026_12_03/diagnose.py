#!/usr/bin/env python3
"""Reproduce LAS-049 retrieval and isolate the semantic channel's contribution.

Uses exactly the 600 seed-36 queries from LAS-049, the existing candidate
corpus, and its cached MiniLM candidate matrix. No model or index is trained.
"""
import json
import random
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tools"))
from las_search2 import BM25, DATASET, SEED, Semantic, fuse, load_pairs, metrics

MATRIX = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/concept_index.matrix.npy"
META = MATRIX.with_name("concept_index.jsonl.meta.json")
OUT = Path(__file__).with_name("results.json")


def rank_weighted(bm, sem, bm_weight, k=20, rrf_k=60):
    scores = {}
    for weight, ranked in ((bm_weight, bm), (1.0, sem)):
        for rank, candidate in enumerate(ranked, 1):
            scores[candidate] = scores.get(candidate, 0.0) + weight / (rrf_k + rank)
    return sorted(scores, key=lambda i: (-scores[i], i))[:k]


def main():
    rows = load_pairs(DATASET)
    meta = json.loads(META.read_text())
    if meta["backend"] != "model" or meta["corpus_theorems"] != len(rows):
        raise ValueError("Cached matrix does not match the current retrieval corpus")
    matrix = np.load(MATRIX, mmap_mode="r")
    if matrix.shape[0] != len(rows):
        raise ValueError("Cached matrix has the wrong row count")

    rng = random.Random(SEED)
    selected = []
    for library in ("Mathlib", "PhysLib"):
        ids = [i for i, row in enumerate(rows) if row["library"] == library]
        selected.extend(rng.sample(ids, 300))

    bm25 = BM25(rows)
    semantic = Semantic(rows, backend="model", precomputed_matrix=matrix)
    names = ("bm25", "semantic", "rrf_equal", "rrf_bm2", "rrf_bm4")
    ranks = {library: {name: [] for name in names} for library in ("Mathlib", "PhysLib")}
    coverage = {library: {"union20": 0, "bm100": 0, "sem100": 0, "union100": 0,
                          "semantic_only100": 0} for library in ("Mathlib", "PhysLib")}
    queries = [rows[i]["nl"] for i in selected]
    for target, sem in zip(selected, semantic.rank_many(queries, k=100, batch_size=32)):
        bm = bm25.rank(rows[target]["nl"], k=100)
        library = rows[target]["library"]
        coverage[library]["bm100"] += target in bm
        coverage[library]["sem100"] += target in sem
        coverage[library]["union20"] += target in set(bm[:20]) | set(sem[:20])
        coverage[library]["union100"] += target in set(bm) | set(sem)
        coverage[library]["semantic_only100"] += target in sem and target not in bm
        results = {
            "bm25": bm[:20], "semantic": sem[:20],
            "rrf_equal": fuse(bm, sem, k=20),
            "rrf_bm2": rank_weighted(bm, sem, 2),
            "rrf_bm4": rank_weighted(bm, sem, 4),
        }
        for name, result in results.items():
            ranks[library][name].append(result.index(target) + 1 if target in result else None)
    out = {"seed": SEED, "n_per_library": 300, "corpus_theorems": len(rows),
           "source": str(DATASET.relative_to(ROOT)), "matrix": str(MATRIX.relative_to(ROOT)),
           "metrics": {lib: {name: metrics(values) for name, values in methods.items()}
                       for lib, methods in ranks.items()},
           "coverage@100": coverage}
    out["metrics"]["all"] = {name: metrics(ranks["Mathlib"][name] + ranks["PhysLib"][name])
                             for name in names}
    OUT.write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(out, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
