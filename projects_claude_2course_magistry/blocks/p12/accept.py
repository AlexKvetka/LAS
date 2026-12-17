#!/usr/bin/env python3
"""Локальная приёмка PhysKG по корпусу Lean и протоколу Р12."""

import argparse
from collections import Counter, defaultdict
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path
import random
from statistics import median
import sys


BLOCKS = Path(__file__).resolve().parent.parent
ROLES = {"usesInType": "type_deps", "usesInValue": "value_deps"}
DEF_KINDS = {"def", "structure", "inductive", "opaque"}
K, VERSION = 20, 1


class Counts(Counter):
    def report(self):
        return {"received": self.total(), "accepted": self["accepted"],
                "discarded": {k: v for k, v in self.items() if k != "accepted"}}


def load_corpus(path):
    rows, counts = {}, Counts()
    with gzip.open(path, "rt", encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            name = sys.intern(row["name"])
            if name in rows:
                counts["duplicate_name"] += 1
                continue
            rows[name] = {key: sys.intern(row[key]) for key in ("module", "kind")}
            for field in ROLES.values():
                rows[name][field] = tuple(map(sys.intern, row[field]))
            counts["accepted"] += 1
    return rows, counts.report()


def match_graph(graph, rows):
    nodes, node_counts = {}, Counts()
    ids = Counter(node["id"] for node in graph["nodes"])
    for node in graph["nodes"]:
        node_id = node["id"]
        name = node.get("name", node_id)
        namespace = node.get("namespace")
        if namespace:
            name = f"{namespace}.{name}"
        # New exports may carry the canonical Lean name in the id itself.
        if isinstance(node_id, str) and node_id in rows:
            name = node_id
        if ids[node_id] > 1:
            node_counts["duplicate_id"] += 1
        elif name not in rows:
            node_counts["name_outside_corpus"] += 1
        elif node["module"] != rows[name]["module"]:
            node_counts["different_module"] += 1
        else:
            nodes[node_id] = name
            node_counts["accepted"] += 1

    edges, edge_counts = {}, Counts()
    for edge in graph["edges"]:
        src, dst = nodes.get(edge["src"]), nodes.get(edge["dst"])
        role = edge["role"]
        if src is None or dst is None:
            edge_counts["unmatched_endpoint"] += 1
        elif src == dst:
            edge_counts["self"] += 1
        elif role not in ROLES and role != "usesInstance":
            edge_counts["unknown_role"] += 1
        else:
            key = (src, dst, role)
            edge_counts["duplicate_edge" if key in edges else "accepted"] += 1
            edges[key] = edges.get(key, False) or edge.get("source", "text") in {"text", "both"}
    matched = set(nodes.values())
    return matched, edges, {"nodes": node_counts.report(), "edges": edge_counts.report(),
                            "matched_declarations": len(matched)}


def interval(values):
    values = sorted(v for v in values if v is not None)
    if not values:
        return None
    return [values[int(p * (len(values) - 1) + 0.5)] for p in (0.025, 0.975)]


def bootstrap(groups, statistic):
    modules = [groups[m] for m in sorted(groups)]
    rng = random.Random(0)
    samples = [statistic(rng.choices(modules, k=len(modules))) for _ in range(2000)]
    return [dict(estimate=point, ci95=interval(draws))
            for point, draws in zip(statistic(modules), zip(*samples))]


def edge_scores(rows, matched, edges, text_only=False):
    result = {}
    for role, field in ROLES.items():
        predicted = defaultdict(set)
        for (src, dst, edge_role), text in edges.items():
            if role == edge_role and (text or not text_only):
                predicted[src].add(dst)
        groups = defaultdict(Counter)
        counts = Counts()
        for src in sorted(matched):
            deps = set(rows[src][field])
            gold = (deps & matched) - {src}
            counts["accepted"] += len(gold)
            counts["self"] += int(src in deps)
            counts["target_outside_corpus"] += sum(dst not in rows for dst in deps - matched)
            counts["target_unmatched"] += sum(dst in rows for dst in deps - matched)
            group = groups[rows[src]["module"]]
            group["gold"] += len(gold)
            group["predicted"] += len(predicted[src])
            group["tp"] += len(gold & predicted[src])

        def ratios(sample):
            tp = sum(g["tp"] for g in sample)
            return [tp / n if n else None for n in
                    (sum(g[key] for g in sample) for key in ("predicted", "gold"))]

        precision, recall = bootstrap(groups, ratios)
        totals = sum(groups.values(), Counter())
        result[role] = {"gold_edges": counts.report(), "predicted": totals["predicted"],
                        "true_positive": totals["tp"], "precision": precision, "recall": recall}
    return result


def read_rankings(path, rows):
    rankings, counts = defaultdict(dict), Counts()
    with path.open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            if row["cohort"] != "physics":
                counts["outside_physics_cohort"] += 1
                continue
            name, candidate, rank = row["theorem"], row["candidate"], int(row["rank"])
            ranking = rankings[name]
            if name not in rows:
                counts["query_outside_corpus"] += 1
            elif candidate not in rows:
                counts["candidate_outside_corpus"] += 1
            elif name == candidate:
                counts["self"] += 1
            elif rank < 1:
                counts["invalid_rank"] += 1
            elif candidate in ranking:
                counts["duplicate_candidate"] += 1
            else:
                ranking[candidate] = rank
                counts["accepted"] += 1
    return rankings, counts.report()


def retrieval(rows, edges, rankings):
    definitions = {name for name, row in rows.items() if row["kind"] in DEF_KINDS}
    physical = {name for name, row in rows.items()
                if row["module"].split(".", 1)[0].lower().startswith("phys")}
    freq = Counter(dst for row in rows.values() for dst in row["type_deps"])
    allowed = definitions - {dst for dst, _ in freq.most_common(300)}
    graph = defaultdict(set)
    for src, dst, role in edges:
        if src in physical and dst in allowed and role in ROLES:
            graph[src].add(dst)

    groups, counts = defaultdict(list), Counts()
    sizes = {"physkg": [], "lean": []}
    capped = Counter()
    for name, candidates in rankings.items():
        if name not in rows:
            counts["query_outside_corpus"] += 1
            continue
        gold = {dst for dst in rows[name]["type_deps"] if dst in physical and dst in definitions}
        if not gold:
            counts["empty_gold"] += 1
            continue
        top = sorted(candidates, key=lambda dst: (candidates[dst], dst))
        if [candidates[dst] for dst in top[:K]] != list(range(1, K + 1)):
            counts["incomplete_top20"] += 1
            continue
        counts["accepted"] += 1
        seeds = set(top[:K])
        kg_extra = {dst for src in seeds for dst in graph.get(src, ())}
        lean_extra = {dst for src in seeds & physical for dst in rows[src]["type_deps"]
                      if dst in allowed}
        methods = [seeds]
        for label, extra in (("physkg", kg_extra), ("lean", lean_extra)):
            expanded = seeds | (extra - {name})
            size = len(expanded)
            sizes[label].append(size)
            capped[label] += size > len(top)
            methods.extend((expanded, set(top[:size])))
        groups[rows[name]["module"]].append([len(gold & found) / len(gold) for found in methods])

    # Cluster totals preserve the query-weighted mean and allow a paired comparison.
    totals = {module: [len(records), *map(sum, zip(*records))] for module, records in groups.items()}

    def recalls(sample):
        if not sample:
            return [None] * 8
        n, *sums = map(sum, zip(*sample))
        seed, kg, bm_kg, lean, bm_lean = sums
        return [100 * v / n for v in (*sums, kg - bm_kg, lean - bm_lean, kg - lean)]

    labels = ("bm25_top20", "physkg", "bm25_physkg_size", "lean", "bm25_lean_size",
              "physkg_minus_bm25", "lean_minus_bm25", "physkg_minus_lean")
    metrics = dict(zip(labels, bootstrap(totals, recalls)))
    return {"queries": counts.report(), "modules": len(totals), "recall_pct_and_delta_pp": metrics,
            "median_size": {label: median(v) if v else None for label, v in sizes.items()},
            "bm25_capped_queries": dict(capped),
            "physkg_by_module": {m: [v[0], v[2]] for m, v in totals.items()}}


def compare(current, previous):
    if previous is None:
        return {"verdict": "Предыдущая версия не указана."}
    if (current["version"], current["inputs"]) != (previous.get("version"), previous.get("inputs")):
        return {"verdict": "Сравнение невозможно: различаются входные данные или протокол."}
    now = current["retrieval"]["physkg_by_module"]
    old = previous["retrieval"]["physkg_by_module"]
    if not now or {m: v[0] for m, v in now.items()} != {m: v[0] for m, v in old.items()}:
        return {"verdict": "Сравнение невозможно: нет общей выборки запросов."}
    groups = {m: (n, total - old[m][1]) for m, (n, total) in now.items()}

    def delta(sample):
        n, total = map(sum, zip(*sample))
        return [100 * total / n]

    change, = bootstrap(groups, delta)
    lo, hi = change["ci95"]
    verdict = "Стало лучше." if lo > 0 else "Стало хуже." if hi < 0 else "Улучшение не подтверждено."
    return {"verdict": verdict, "physkg_recall_delta_pp": change}


def fingerprint(path):
    digest = sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", type=Path, required=True)
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--corpus", type=Path, default=BLOCKS / "p11/corpus/out/decls.jsonl.gz")
    parser.add_argument("--candidates", type=Path, default=BLOCKS / "p27/p32_candidates.tsv")
    args = parser.parse_args()
    previous = json.loads(args.previous.read_text(encoding="utf-8")) if args.previous else None
    rows, corpus_counts = load_corpus(args.corpus)
    matched, edges, mapping = match_graph(json.loads(args.graph.read_text(encoding="utf-8")), rows)
    rankings, candidate_counts = read_rankings(args.candidates, rows)
    report = {"version": VERSION, "graph": str(args.graph), "graph_sha256": fingerprint(args.graph),
              "inputs": {label: fingerprint(path) for label, path in
                         (("corpus_sha256", args.corpus), ("candidates_sha256", args.candidates))},
              "corpus": corpus_counts, "candidates": candidate_counts, "mapping": mapping,
              "edge_scores": edge_scores(rows, matched, edges), "retrieval": retrieval(rows, edges, rankings)}
    if not all(edges.values()):
        report["text_edge_scores"] = edge_scores(rows, matched, edges, text_only=True)
    report["previous"] = compare(report, previous)
    print(json.dumps(report, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
