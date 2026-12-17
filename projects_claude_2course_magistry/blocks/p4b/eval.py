#!/usr/bin/env python3
"""CPU retrieval metrics for saved P4b vectors."""

import argparse
from collections import Counter, defaultdict
import gzip
import json
import math
from pathlib import Path
import re

import numpy as np

from kernel.kernel_script import (
    MODELS, POOLS, SHA, generation_spec, read_inputs, read_json, saved_vectors,
    select_translation_rows, translation_cache, vector_spec, write_json,
)


CUTOFFS = (10, 50, 200)
DEPTH = max(CUTOFFS)


def tokens(text):
    text = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", text)
    return [t for t in re.split(r"[^A-Za-z0-9Ͱ-Ͽ∀-⋿]+", text.lower())
            if len(t) > 1 or t in ("φ", "ψ")]


class BM25:
    """Name and type weights from graph_recheck's BM25 baseline."""

    def __init__(self, corpus):
        postings = defaultdict(list)
        lengths = []
        for i, row in enumerate(corpus):
            counts = Counter(tokens(row["name"]))
            counts = Counter({token: 3 * count for token, count in counts.items()})
            counts.update(tokens(row["type"]))
            lengths.append(sum(counts.values()))
            for token, count in counts.items():
                postings[token].append((i, count))
        size = len(corpus)
        average = sum(lengths) / size
        self.postings = {}
        for token, posting in postings.items():
            idf = math.log(1 + (size - len(posting) + 0.5) / (len(posting) + 0.5))
            self.postings[token] = [
                (i, idf * count * 2.5 / (count + 1.5 * (0.25 + 0.75 * lengths[i] / average)))
                for i, count in posting
            ]

    def rank(self, text, visible=None):
        scores = defaultdict(float)
        for token in sorted(set(tokens(text))):
            for i, score in self.postings.get(token, ()):
                scores[i] += score
        if visible is not None:
            scores = {i: score for i, score in scores.items() if visible[i]}
        return sorted(scores, key=lambda i: (-scores[i], i))[:DEPTH]


def rrf(*rankings):
    scores = defaultdict(float)
    for ranking in rankings:
        for rank, i in enumerate(ranking[:DEPTH], 1):
            scores[i] += 1 / (10 + rank)
    return sorted(scores, key=lambda i: (-scores[i], i))[:DEPTH]


def dense_ranks(corpus, queries, cases, valid):
    for start in range(0, len(queries), 32):
        window = slice(start, start + 32)
        scores = queries[window].astype(np.float32) @ corpus.T
        for row, case, accepted in zip(scores, cases[window], valid[window]):
            if not accepted:
                yield []
                continue
            visible = case["visible"]
            indices = np.arange(len(row)) if visible is None else np.flatnonzero(visible)
            order = np.argsort(-row[indices], kind="stable")[:DEPTH]
            yield indices[order].tolist()


def load_matrix(path, alias, pooling, split, rows, hashes, translation=None):
    try:
        meta = read_json(path / "meta.json")
        revision = meta["revision"]
        fixed = MODELS[alias][1]
        if not SHA.fullmatch(revision) or (fixed is not None and fixed != revision):
            return None, None
        expected = vector_spec(MODELS[alias][0], revision, split, rows, hashes,
                               meta["max_length"], translation)
        expected.update({"pooling": pooling, "shape": meta["shape"]})
        vectors = saved_vectors(path, expected, [row["id"] for row in rows], np)
        if vectors is not None:
            return vectors, meta
    except (OSError, TypeError, ValueError, KeyError):
        pass
    return None, None


def cases_for(split, queries, labels, size, bm25):
    cases = []
    for query in queries:
        label = labels[query["id"]]
        visible = None
        walk = []
        if split == "T":
            visible = np.zeros(size, dtype=bool)
            indices = [i for i in label["visible"] if i < size]
            visible[indices] = True
            walk = [i for i in label["walk"] if i < size and visible[i]]
        cases.append({
            "gold": set(label["gold"]), "visible": visible, "walk": walk,
            "bm25": bm25.rank(query["text"], visible),
        })
    return cases


def summarize(split, method, rankings, cases):
    totals = dict.fromkeys(CUTOFFS, 0.0)
    for ranking, case in zip(rankings, cases, strict=True):
        gold = case["gold"]
        for k in CUTOFFS:
            totals[k] += len(gold.intersection(ranking[:k])) / len(gold)
    return {"set": split, "method": method, "n": len(cases),
            **{f"recall@{k}": totals[k] / len(cases) for k in CUTOFFS}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepared", type=Path, default=Path("prepared"))
    parser.add_argument("--vectors", type=Path, required=True, help="GPU output root containing full/ or smoke/")
    parser.add_argument("--out", type=Path, default=Path("summary.json"))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    root = args.vectors / ("smoke" if args.smoke else "full")
    corpus, groups, hashes = read_inputs(args.prepared / "data", args.smoke)
    with gzip.open(args.prepared / "eval-data.json.gz", "rt", encoding="utf-8") as stream:
        evaluation = json.load(stream)
    if evaluation["files"] != hashes:
        raise ValueError("CPU labels do not match the input files")
    corpus = corpus[:len(groups["corpus"])]
    bm25 = BM25(corpus)
    all_cases = {}
    summary = []
    missing = []
    for split in ("T", "N"):
        cases = cases_for(split, groups[split], evaluation["labels"][split], len(corpus), bm25)
        all_cases[split] = cases
        summary.append(summarize(split, "bm25", [case["bm25"] for case in cases], cases))
        if split == "T":
            summary.append(summarize(split, "walk", [case["walk"] for case in cases], cases))
            summary.append(summarize(split, "bm25+walk",
                                     [rrf(case["bm25"], case["walk"]) for case in cases], cases))

    translation_path = root / "stepfun" / "translations.json"
    translation = None
    translation_rows = select_translation_rows(groups["N"], args.smoke)
    translation_ids = [row["id"] for row in translation_rows]
    try:
        meta = read_json(translation_path)["meta"]
        spec = generation_spec(translation_rows, meta["max_length"], meta["max_new_tokens"])
        state = translation_cache(translation_path, spec, translation_ids)
        if len(state["results"]) == len(translation_ids):
            translation = state
    except (OSError, TypeError, ValueError, KeyError):
        pass
    n_cases_by_id = dict(zip((row["id"] for row in groups["N"]), all_cases["N"], strict=True))

    for alias in MODELS:
        for pool in POOLS:
            name = f"{alias}/{pool}"
            matrix, corpus_meta = load_matrix(root / name / "corpus", alias, pool, "corpus",
                                              groups["corpus"], hashes)
            splits = ("T", "N", "N_lean") if alias == "qwen" else ("T", "N")
            if matrix is None:
                missing.extend(f"{name}/{split}" for split in splits)
                continue
            matrix = matrix.astype(np.float32)
            for split in splits:
                source = translation if split == "N_lean" else None
                if split == "N_lean" and source is None:
                    missing.append(f"{name}/{split}")
                    continue
                rows = (groups[split] if source is None else
                        [{"id": row["id"], "text": row["lean"]} for row in source["results"]])
                query_matrix, query_meta = load_matrix(root / name / split, alias, pool, split,
                                                       rows, hashes, source)
                if (
                    query_matrix is None or matrix.shape[1] != query_matrix.shape[1]
                    or any(corpus_meta[key] != query_meta[key] for key in ("revision", "max_length"))
                ):
                    missing.append(f"{name}/{split}")
                    continue
                dataset = "N" if split == "N_lean" else split
                cases = (all_cases[dataset] if source is None else
                         [n_cases_by_id[row["id"]] for row in rows])
                valid = [bool(row["text"]) for row in rows]
                dense = list(dense_ranks(matrix, query_matrix, cases, valid))
                method = f"{name}/stepfun_lean" if source is not None else name
                rankings = {
                    method: dense,
                    f"{method}+bm25": [rrf(rank, case["bm25"])
                                       for rank, case in zip(dense, cases)],
                }
                if split == "T":
                    rankings[f"{method}+walk"] = [
                        rrf(rank, case["walk"]) for rank, case in zip(dense, cases)
                    ]
                    rankings[f"{method}+bm25+walk"] = [
                        rrf(rank, case["bm25"], case["walk"]) for rank, case in zip(dense, cases)
                    ]
                for variant, ranking in rankings.items():
                    summary.append(summarize(dataset, variant, ranking, cases))

    write_json(args.out, {
        "corpus": len(corpus), "smoke": args.smoke, "input_files_sha256": hashes,
        "rrf_k": 10, "rrf_depth": DEPTH, "missing_methods": missing, "summary": summary,
    })
    print(f"Wrote {len(summary)} metric rows to {args.out}. Missing vector splits: {len(missing)}.")


if __name__ == "__main__":
    main()
