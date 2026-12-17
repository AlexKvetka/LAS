#!/usr/bin/env python3
"""Prepare the Kaggle text inputs and a separate CPU evaluation file."""

import argparse
import gzip
import hashlib
import importlib
import json
from collections import Counter, defaultdict
from pathlib import Path
import random
import sys


def write_json(path, value):
    with path.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, ensure_ascii=False, separators=(",", ":"))
        stream.write("\n")


def build(graph):
    rows = graph.rows
    names = [row["name"] for row in rows]
    if len(rows) != 12_693 or len(set(names)) != len(rows):
        raise ValueError("Expected 12,693 unique PhysLib declarations")
    corpus = [{"name": row["name"], "type": row["type"]} for row in rows]
    queries = {"T": [], "N": []}
    labels = {"T": {}, "N": {}}
    users = defaultdict(set)
    for source, dependencies in enumerate(graph.lt):
        for dependency in dependencies:
            users[dependency].add(source)
    weights = graph.dependency_weights(
        [i for i, module in enumerate(graph.mods) if module not in graph.held_modules]
    )
    for target, row in enumerate(rows):
        gold = graph.lv[target] - graph.lt[target] - graph.inst
        if row["kind"] != "theorem" or row["module"] not in graph.held_modules or not gold:
            continue
        query_id = names[target]
        queries["T"].append({"id": query_id, "text": f"{query_id}\n{row['type']}"})
        labels["T"][query_id] = {
            "gold": sorted(gold),
            "visible": [i for i in range(len(rows)) if graph.visible(target, i)],
            "walk": graph.sidedown(target, users, weights, graph.nonheld_bodies)[:200],
        }
    if len(queries["T"]) != 1061:
        raise ValueError(f"Expected 1061 held queries, got {len(queries['T'])}")

    docstrings = {row["name"]: (row.get("docstring") or "").strip() for row in rows}
    frequencies = Counter(docstrings.values())
    eligible = sorted(name for name, doc in docstrings.items() if doc and frequencies[doc] == 1)
    index = {name: i for i, name in enumerate(names)}
    for number, name in enumerate(random.Random(36).sample(eligible, 300), 1):
        query_id = f"N{number:03d}"
        queries["N"].append({"id": query_id, "text": docstrings[name]})
        labels["N"][query_id] = {"gold": [index[name]]}
    return corpus, queries, labels


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("prepared"))
    parser.add_argument("--graph-recheck", type=Path,
                        default=Path(__file__).resolve().parent.parent / "graph_recheck")
    args = parser.parse_args()

    # Reuse the exact graph_recheck corpus, dependency resolution and visibility rules.
    # The reference module reads the fixed LAS dump and PhysLib imports on import.
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(args.graph_recheck.resolve()))
    graph = importlib.import_module("las_graph_walk_noleak")
    corpus, queries, labels = build(graph)

    upload = args.out / "data"
    upload.mkdir(parents=True, exist_ok=True)
    corpus_path = upload / "corpus.jsonl.gz"
    with corpus_path.open("wb") as raw:
        with gzip.GzipFile(fileobj=raw, filename="", mode="wb", mtime=0) as stream:
            for row in corpus:
                stream.write((json.dumps(row, ensure_ascii=False) + "\n").encode("utf-8"))
    queries_path = upload / "queries.json"
    write_json(queries_path, queries)
    hashes = {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
              for path in (corpus_path, queries_path)}
    with gzip.open(args.out / "eval-data.json.gz", "wt", encoding="utf-8") as stream:
        json.dump({"files": hashes, "labels": labels}, stream, ensure_ascii=False,
                  separators=(",", ":"))
    print(f"Corpus: {len(corpus)}. Queries: T={len(queries['T'])}, N={len(queries['N'])}.")


if __name__ == "__main__":
    main()
