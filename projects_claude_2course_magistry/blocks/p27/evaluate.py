"""Offline P27/P37/P32. Run with python3 -B evaluate.py."""
import argparse
from array import array
from collections import Counter, defaultdict
import csv
import gzip
from hashlib import sha256
import json
from math import log1p
from pathlib import Path
import random
import re
import sys

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "p11"))
from p11 import Corpus, PAIRS, corpus_info, read_dev, words

DUMP = HERE.parent / "p11/corpus/out/decls.jsonl.gz"
PHYSKG = Path("/home/[user]/claude_2course_magistry/external/physkg_v3/data/source/graph.json")
CUTS = (10, 20, 50, 200)
DEF_KINDS = {"def", "structure", "inductive", "opaque"}
INLINE = re.compile(r"`[^`\n]+`")
COERCION = re.compile(r"to(_)?[A-Za-z]*[A-Z]")


class Counts(Counter):
    def result(self):
        return {"received": self.total(), "accepted": self["accepted"],
                "discarded": {k: v for k, v in self.items() if k != "accepted"}}


def physical(module):
    return module.split(".", 1)[0].casefold() in {"physlib", "physlean"}


def mask(query):
    return INLINE.sub(" ", query)


def load(path):
    rows, counts = {}, Counts()
    with gzip.open(path, "rt", encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if row["name"] in rows:
                counts["duplicate_name"] += 1
                continue
            row["module"] = sys.intern(row["module"])
            for field in ("type_deps", "value_deps"):
                row[field] = tuple(map(sys.intern, row[field]))
            rows[row["name"]] = row
            counts["accepted"] += 1
    return rows, counts.result()


class BatchBM25:
    """Vectorize the P11 postings loop without changing its per-term arithmetic."""
    def __init__(self, corpus):
        self.corpus = corpus
        self.names = sorted(corpus.entries)
        self.ids = {name: i for i, name in enumerate(self.names)}
        self.norm = 1.2 * (0.25 + 0.75 * np.array(
            [corpus.lengths[n] for n in self.names], dtype=float
        ) / max(corpus.mean_length, 1))
        self.terms = {}

    def term(self, word):
        if word not in self.terms:
            hits = self.corpus.postings.get(word, {})
            ids = np.fromiter((self.ids[n] for n in hits), dtype=np.int32)
            counts = np.fromiter(hits.values(), dtype=float)
            order = ids.argsort()
            ids, counts = ids[order], counts[order]
            idf = log1p((len(self.names) - len(ids) + 0.5) / (len(ids) + 0.5))
            numerator = counts * 2.2
            denominator = counts + self.norm[ids]
            self.terms[word] = (ids, idf, numerator, denominator, idf * numerator / denominator)
        return self.terms[word]

    def rank(self, query, exclude, limit=200):
        scores = np.zeros(len(self.names))
        for word, multiplicity in Counter(words(query)).items():
            ids, idf, num, denom, once = self.term(word)
            scores[ids] += once if multiplicity == 1 else (multiplicity * idf) * num / denom
        excluded = self.ids.get(exclude)
        if excluded is not None:
            scores[excluded] = -np.inf
        limit = min(limit, len(scores) - (excluded is not None))
        if not limit:
            return []
        cutoff = np.partition(scores, -limit)[-limit]
        above = np.flatnonzero(scores > cutoff)
        ties = np.flatnonzero(scores == cutoff)[:limit - len(above)]
        selected = np.concatenate((above, ties))
        return [self.names[i] for i in selected[np.lexsort((selected, -scores[selected]))]]


def baseline(index, query, exclude, limit=200):
    return [n for n in index.bm25(query, limit + 1) if n != exclude][:limit]


def service(name, module):
    last = name.rsplit(".", 1)[-1]
    if module.startswith("Mathlib.Tactic"):
        return "tactic_module"
    if name.startswith("Mathlib."):
        return "mathlib_name"
    if last.startswith("inst"):
        return "instance_name"
    if COERCION.match(last):
        return "to_prefix"
    if name == "RingHomInvPair.ids":
        return "ring_hom_ids"
    return ""


def premises(row, theorems):
    return (set(row["value_deps"]) & theorems) - {row["name"]}


def filter_sample(rows, physics, theorems):
    buckets = {"removed": [], "kept": []}
    counts = Counts()
    for row in physics:
        raw = set(row["value_deps"])
        eligible = premises(row, theorems)
        counts["self"] += int(row["name"] in raw)
        counts["not_a_corpus_theorem"] += len(raw - eligible - {row["name"]})
        for name in sorted(eligible):
            reason = service(name, rows[name]["module"])
            counts[reason or "accepted"] += 1
            status = "removed" if reason else "kept"
            buckets[status].append((row["name"], name, reason))
    rng = random.Random(0)
    sample = []
    sample_counts = Counts()
    for status, bucket in buckets.items():
        selected = rng.sample(sorted(bucket), min(50, len(bucket)))
        sample_counts["accepted"] += len(selected)
        sample_counts[f"{status}_not_sampled"] += len(bucket) - len(selected)
        for i, (query, name, reason) in enumerate(selected, 1):
            sample.append({"id": f"{status}-{i:02}", "status": status,
                           "reason": reason, "theorem": query, "premise": name,
                           "premise_module": rows[name]["module"],
                           "theorem_doc": (rows[query]["docstring"] or "").strip(),
                           "premise_type": rows[name]["type"]})
    return sample, counts.result(), sample_counts.result()


def metrics(records, counts):
    # Each nonempty gold set contributes one vector. Resample entire modules.
    groups = defaultdict(list)
    for module, gold, ranking in records:
        if not gold:
            counts["empty_gold"] += 1
            continue
        counts["accepted"] += 1
        hits = [len(set(ranking[:k]) & gold) for k in CUTS]
        groups[module].append([h / len(gold) for h in hits] + [h == len(gold) for h in hits])
    result = {**counts.result(), "modules": len(groups)}
    if groups:
        clusters = [groups[m] for m in sorted(groups)]
        totals = np.array([np.sum(group, axis=0) for group in clusters])
        sizes = np.array([len(group) for group in clusters])
        rng = np.random.default_rng(0)
        sample = rng.integers(len(clusters), size=(2000, len(clusters)))
        boot = totals[sample].sum(axis=1) / sizes[sample].sum(axis=1)[:, None]
        bands = np.percentile(boot, [2.5, 97.5], axis=0).T
        points = totals.sum(axis=0) / sizes.sum()
        for label, point, (lo, hi) in zip(
            [f"{metric}@{k}" for metric in ("recall", "all") for k in CUTS], points, bands
        ):
            result[label] = [float(point), float(lo), float(hi)]
    return result


def file_is_test(file):
    # LAS article_plan_2026_12/pairs.py::split_of, using corpus paths only.
    return int(sha256(file.encode()).hexdigest(), 16) % 5 != 0


def value_dependencies(row):
    return set(row["value_deps"]) - {row["name"]}


def frequencies(rows):
    test_modules = {r["module"] for r in rows.values()
                    if physical(r["module"]) and r.get("file") and file_is_test(r["file"])}
    counts = Counts()
    totals = Counter()
    for row in rows.values():
        if row["module"] in test_modules:
            counts["test_module"] += 1
        elif physical(row["module"]) and not row.get("file"):
            counts["missing_physlib_file"] += 1
        else:
            totals.update(value_dependencies(row))
            counts["accepted"] += 1
    return totals, test_modules, counts


def lean_graph(rows, excluded):
    names = {name: i for i, name in enumerate(rows)}
    links, indptr = array("i"), array("i", [0])
    counts = Counts()
    for name, row in rows.items():
        deps = set(row["type_deps"]) | set(row["value_deps"])
        for dst in deps:
            if dst == name:
                counts["self"] += 1
            elif name in excluded or dst in excluded:
                counts["edge_incident_to_evaluation_theorem"] += 1
            elif dst not in names:
                counts["target_outside_corpus"] += 1
            else:
                links.append(names[dst])
                counts["accepted"] += 1
        indptr.append(len(links))
    graph = csr_matrix((np.ones(len(links), dtype=np.uint8), np.asarray(links),
                        np.asarray(indptr, dtype=np.int32)), shape=(len(names), len(names)))
    return names, graph.maximum(graph.T).tocsr(), counts.result()


def physkg(path, rows):
    if not path.is_file():
        return None, {"status": "not_found", "path": str(path)}
    graph = json.loads(path.read_text(encoding="utf-8"))
    nodes = {}
    node_counts = Counts()
    for node in graph["nodes"]:
        name = ".".join(filter(None, (node["namespace"], node["name"])))
        if name not in rows:
            node_counts["name_outside_corpus"] += 1
        elif node["module"] != rows[name]["module"]:
            node_counts["different_module"] += 1
        else:
            nodes[node["id"]] = name
            node_counts["accepted"] += 1
    edges = set()
    counts = Counts()
    for edge in graph["edges"]:
        src, dst = nodes.get(edge["src"]), nodes.get(edge["dst"])
        if src is None or dst is None:
            counts["unmatched_endpoint"] += 1
        elif src == dst:
            counts["self"] += 1
        else:
            edges.add((src, dst))
            counts["accepted"] += 1
    return (set(nodes.values()), edges), {"path": str(path), "edges": counts.result(),
                                          "nodes": node_counts.result(),
                                          "matched_declarations": len(set(nodes.values()))}


def physkg_edge(kg, name, candidate):
    return int((name, candidate) in kg[1]) if kg and {name, candidate} <= kg[0] else ""


def write_tsv(name, fields, rows):
    with (HERE / name).open("w", encoding="utf-8", newline="") as file:
        writer = csv.DictWriter(file, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({k: v.replace("\t", " ").replace("\n", " ").replace("\r", " ")
                             if isinstance(v, str) else v for k, v in row.items()})


def candidate_features(rows, cohorts, rankings, gold, definitions, kg):
    totals, held, freq_counts = frequencies(rows)
    excluded = {row["name"] for cohort in cohorts.values() for row, _ in cohort}
    ids, graph, graph_counts = lean_graph(rows, excluded)
    anchors = defaultdict(list)
    for name in definitions:
        anchors[rows[name]["module"]].append(ids[name])
    by_module = defaultdict(list)
    for cohort, queries in cohorts.items():
        for row, _ in queries:
            by_module[row["module"]].append((cohort, row))
    counts = Counts()
    results = []
    for module, queries in by_module.items():
        distances = (dijkstra(graph, directed=True, indices=anchors[module],
                              unweighted=True, min_only=True)
                     if anchors[module] else None)
        for cohort, row in queries:
            name = row["name"]
            own = (value_dependencies(row) if module not in held and
                   (not physical(module) or row.get("file")) else set())
            candidates = rankings[cohort, name]
            counts["short_ranking"] += CUTS[-1] - len(candidates)
            for rank, candidate in enumerate(candidates, 1):
                cmod = rows[candidate]["module"]
                distance = distances[ids[candidate]] if distances is not None else np.inf
                edge = physkg_edge(kg, name, candidate)
                counts["accepted"] += 1
                results.append(dict(cohort=cohort, theorem=name, candidate=candidate, rank=rank,
                                    in_gold=int(candidate in gold[name]),
                                    frequency=totals[candidate] - int(candidate in own),
                                    same_module=int(cmod == module),
                                    same_section=int(cmod.split(".")[:2] == module.split(".")[:2]),
                                    lean_distance=int(distance) if np.isfinite(distance) else "",
                                    physkg_edge=edge))
    fields = ("cohort", "theorem", "candidate", "rank", "in_gold", "frequency",
              "same_module", "same_section", "lean_distance", "physkg_edge")
    write_tsv("p32_candidates.tsv", fields, results)
    summary = {}
    groups = defaultdict(list)
    for record in results:
        groups[record["cohort"], record["in_gold"]].append(record)
    for (cohort, label), records in groups.items():
        distances = [r["lean_distance"] for r in records if r["lean_distance"] != ""]
        edges = [r["physkg_edge"] for r in records if r["physkg_edge"] != ""]
        freq = [r["frequency"] for r in records]
        summary[f"{cohort}/{label}"] = {
            "n": len(records), "frequency_mean": float(np.mean(freq)),
            "frequency_median": float(np.median(freq)),
            "same_module": float(np.mean([r["same_module"] for r in records])),
            "same_section": float(np.mean([r["same_section"] for r in records])),
            "distance_n": len(distances),
            "distance_median": float(np.median(distances)) if distances else None,
            "physkg_n": len(edges), "physkg_edges": sum(edges)}
    return {"candidates": counts.result(), "frequency_sources": freq_counts.result(),
            "excluded_test_modules": len(held), "lean_edges": graph_counts, "groups": summary}


def run(args):
    dev, _ = read_dev(args.pairs)
    print("Loading corpus", flush=True)
    rows, corpus_counts = load(args.corpus)
    theorems = {n for n, r in rows.items() if r["kind"] == "theorem"}
    definitions = {n for n, r in rows.items() if r["kind"] in DEF_KINDS}
    phys_defs = {n for n in definitions if physical(rows[n]["module"])}
    physics = sorted((rows[n] for n in theorems if physical(rows[n]["module"])),
                     key=lambda r: r["name"])
    cohorts = {"dev": [], "physics": []}
    eligibility = {"dev": Counts(), "physics": Counts()}
    for task in dev:
        row = rows.get(task.name)
        reason = ("missing_theorem" if task.name not in theorems else
                  "empty_docstring" if not task.docstring.strip() else "accepted")
        eligibility["dev"][reason] += 1
        if reason == "accepted":
            cohorts["dev"].append((row, task.docstring))
    for row in physics:
        doc = (row["docstring"] or "").strip()
        eligibility["physics"]["accepted" if doc else "empty_docstring"] += 1
        if doc:
            cohorts["physics"].append((row, doc))

    sample, filtered, sampled = filter_sample(rows, physics, theorems)
    fields = ("id", "status", "reason", "theorem", "premise", "premise_module",
              "theorem_doc", "premise_type")
    review_file = HERE / "filter_review.tsv"
    if review_file.exists():
        with review_file.open(encoding="utf-8", newline="") as source:
            review = {r["id"]: r for r in csv.DictReader(source, delimiter="\t")}
        if set(review) != {r["id"] for r in sample}:
            raise ValueError("Review IDs do not match the sample")
        for record in sample:
            item = review[record["id"]]
            if (item["theorem"], item["premise"]) != (record["theorem"], record["premise"]):
                raise ValueError(f"Review mismatch: {record['id']}")
            record.update(model_judgment=item["model_judgment"])
        fields += ("model_judgment",)
    write_tsv("filter_sample.tsv", fields, sample)
    results = {"corpus": corpus_info(args.corpus), "corpus_rows": corpus_counts,
               "definition_count": len(definitions), "physical_definition_count": len(phys_defs),
               "cohorts": {k: v.result() for k, v in eligibility.items()},
               "index": {}, "p27": {}, "p37": {"filter": filtered, "sample": sampled, "recall": {}}}
    gold = {n: set(rows[n]["type_deps"]) & definitions for n in theorems if physical(rows[n]["module"])}
    for row, _ in cohorts["dev"]:
        gold[row["name"]] = set(row["type_deps"]) & definitions
    p32_rankings = {}
    for variant, pool in (("all", rows), ("definitions", definitions)):
        print("Building index:", variant, flush=True)
        corpus = Corpus((rows[n] for n in pool), dev)
        counts = Counts(accepted=len(corpus.entries))
        counts["empty_type"] = sum(n not in corpus.entries and not rows[n]["type"] for n in pool)
        counts["p11_dev_guard"] = len(pool) - counts.total()
        results["index"][variant] = counts.result()
        index = BatchBM25(corpus)
        for cohort, queries in cohorts.items():
            for masked in (False, True):
                ranks = {}
                for i, (row, doc) in enumerate(queries):
                    name = row["name"]
                    query = mask(doc) if masked else doc
                    ranks[name] = index.rank(query, name)
                    if i == 0:
                        assert ranks[name] == baseline(corpus, query, name), (variant, cohort, masked)
                    if cohort == "dev":
                        ranks[name] = baseline(corpus, query, name)
                for target in ("all", "physical"):
                    key = f"{cohort}/{variant}/{'masked' if masked else 'literal'}/{target}"
                    results["p27"][key] = metrics(
                        ((r["module"], gold[r["name"]] if target == "all" else gold[r["name"]] & phys_defs,
                          ranks[r["name"]]) for r, _ in queries),
                        Counts({k: v for k, v in eligibility[cohort].items() if k != "accepted"}))
                if variant == "all" and not masked:
                    raw, clean, paired_raw = [], [], []
                    for r, _ in queries:
                        targets = premises(r, theorems)
                        cleaned = {n for n in targets if not service(n, rows[n]["module"])}
                        raw.append((r["module"], targets, ranks[r["name"]]))
                        clean.append((r["module"], cleaned, ranks[r["name"]]))
                        paired_raw.append((r["module"], targets if cleaned else set(), ranks[r["name"]]))
                    for state, records in (("raw", raw), ("clean", clean), ("raw_on_clean_queries", paired_raw)):
                        counts = Counts({k: v for k, v in eligibility[cohort].items() if k != "accepted"})
                        results["p37"]["recall"][f"{cohort}/{state}"] = metrics(records, counts)
                if variant == "definitions" and masked:
                    p32_rankings.update({(cohort, name): rank for name, rank in ranks.items()})
                print(variant, cohort, "masked" if masked else "literal", len(ranks), flush=True)
        del index, corpus

    print("Computing graph features", flush=True)
    kg, results["physkg"] = physkg(args.physkg, rows)
    results["p32"] = candidate_features(rows, cohorts, p32_rankings, gold, definitions, kg)
    (HERE / "results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"corpus": corpus_counts, "cohorts": results["cohorts"],
                      "index": results["index"], "filter": filtered, "sample": sampled,
                      "candidates": results["p32"]["candidates"]}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, default=DUMP)
    parser.add_argument("--pairs", type=Path, default=PAIRS)
    parser.add_argument("--physkg", type=Path, default=PHYSKG)
    run(parser.parse_args())
