"""Build translator contexts from descriptions using offline Lean retrieval."""
import argparse
from collections import Counter, defaultdict
from itertools import islice
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "p43"))
from prepare import closure_edges, load_dev, p27
from embed import np, rank

VECTORS = HERE.parent / "p43/full_out"
DEFAULT_CHARS = 12_000
HEADING = "Definitions and notation (already available in the environment):"


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def ivan_edges(path, rows, definitions, entries):
    """Рёбра графа PhysKG без unique_visible (Р33) по правилам добора P12: обе роли, без 300 самых частых."""
    sys.path.append(str(HERE.parent / "p12"))
    from accept import ROLES, match_graph

    graph = read_json(Path(path))
    kept = [e for e in graph["edges"] if e.get("resolution") != "unique_visible"]
    _, matched, report = match_graph({"nodes": graph["nodes"], "edges": kept}, rows)
    freq = Counter(dst for row in rows.values() for dst in row["type_deps"])
    allowed = (definitions & entries.keys()) - {dst for dst, _ in freq.most_common(300)}
    edges, stats = defaultdict(set), p27.Counts()
    stats["unique_visible"] = len(graph["edges"]) - len(kept)
    stats["unmatched_or_duplicate"] = len(kept) - len(matched)
    for src, dst, role in matched:
        if role not in ROLES or not p27.physical(rows[src]["module"]):
            stats["role_or_nonphysical_source"] += 1
        elif dst not in allowed:
            stats["target_common_or_outside_index"] += 1
        else:
            stats["duplicate_role" if dst in edges[src] else "accepted"] += 1
            edges[src].add(dst)
    return dict(edges), {**stats.result(), "nodes": report["nodes"]}


def load_index(graph=None):
    rows, corpus_counts = p27.load(p27.DUMP)
    dev = load_dev(rows)
    definitions = {n for n, row in rows.items() if row["kind"] in p27.DEF_KINDS}
    index = p27.Corpus((rows[n] for n in sorted(definitions)), dev)
    physical = {n for n in definitions if p27.physical(rows[n]["module"])}
    stats = p27.Counts(accepted=len(index.entries))
    for name in definitions - index.entries.keys():
        stats["dev_guard" if rows[name]["type"] else "empty_type"] += 1
    # P43 exposes the Lean version of P27 closure.py as a callable.
    edges = closure_edges(rows, definitions, index.entries)
    graph_stats = p27.Counts()
    for seed, targets in edges.items():
        refs = set(rows[seed]["type_deps"])
        graph_stats.update(accepted=len(targets), common_dependency=len(refs & definitions) - len(targets),
                           not_a_definition=len(refs - definitions))
    graph_report = graph_stats.result()
    if graph:
        edges, graph_report = ivan_edges(graph, rows, definitions, index.entries)
    return rows, dev, index, physical, edges, {
        "corpus": corpus_counts, "index": stats.result(), "graph_index": graph_report,
    }


class CachedRanker:
    def __init__(self, path, entries, rows):
        manifest = read_json(path / "vectors.json")
        self.documents = [(name,) for name in manifest["documents"]]
        self.indices = {}
        for i, (cohort, name) in enumerate(manifest["queries"]):
            if cohort == "dev" or name not in self.indices:
                self.indices[name] = i
        self.description = {name: p27.mask((rows[name]["docstring"] or "").strip())
                            for name in self.indices}
        self.docs = np.load(path / "documents.npy", mmap_mode="r")
        self.queries = np.load(path / "queries.npy", mmap_mode="r")
        if (manifest["documents"] != sorted(entries) or self.docs.ndim != 2
                or self.queries.ndim != 2
                or self.docs.shape != (len(entries), self.queries.shape[1])
                or len(self.queries) != len(manifest["queries"])):
            raise ValueError("P43 vector manifest does not match the index or matrix shapes")

    def __call__(self, requests, limit):
        results, indices, queries = [], [], []
        for name, masked in requests:
            if name not in self.indices:
                results.append(([], "missing_query_vector"))
            elif masked != self.description[name]:
                results.append(([], "query_text_mismatch"))
            else:
                results.append(None)
                indices.append(self.indices[name])
                queries.append({"name": name})
        if not indices:
            return results
        rankings = iter(rank(self.docs, self.queries[indices], self.documents, queries, limit))
        return [(next(rankings), None) if result is None else result for result in results]


class Pipeline:
    def __init__(self, entries, aliases, physical, neighbors, search):
        self.entries, self.aliases = entries, aliases
        self.physical, self.neighbors, self.search = physical, neighbors, search

    def rankings(self, requests, top_k):
        inputs = [(self.aliases.get(row["id"], row["id"]), row["text"].strip()) for row in requests]
        ranked = iter(self.search([(name, p27.mask(text)) for name, text in inputs if text], top_k))
        return [next(ranked) if text else ([], "empty_text") for _, text in inputs]

    def context(self, request_id, ranking, max_chars, reason=None):
        target = self.aliases.get(request_id, request_id)
        counts = defaultdict(p27.Counts)
        counts["query"][reason or "accepted"] += 1
        ordered, seen = [], set()

        def add(name, source):
            if name == target:
                status = "target_theorem"
            elif name in seen:
                status = "duplicate"
            elif name not in self.entries:
                status = "outside_definition_index"
            else:
                status = "accepted"
                seen.add(name)
                ordered.append(dict(self.entries[name], source=source))
            counts[source][status] += 1

        for name in ranking:
            add(name, "search")
        for seed in [entry["name"] for entry in ordered if entry["name"] in self.physical]:
            for name in sorted(self.neighbors(seed)):
                add(name, "graph")

        context, chars = [], 0
        for entry in ordered:
            size = len(f"\n- {entry['name']} : {entry['type']}")
            if entry["docstring"]:
                size += 1 + len(entry["docstring"])
            if not context:
                size += 1 + len(HEADING)
            if max_chars is not None and chars + size > max_chars:
                break
            chars += size
            context.append(dict(entry, rank=len(context) + 1))
        counts["context"].update(accepted=len(context), char_limit=len(ordered) - len(context))
        return {"id": request_id, "context": context, "counts": {
            **{key: counts[key].result() for key in ("query", "search", "graph", "context")},
            "characters": chars,
        }}


def make_pipeline(data, mode, vectors=VECTORS):
    rows, dev, index, physical, edges, _ = data
    if mode == "embeddings":
        search = CachedRanker(vectors, index.entries, rows)
    else:
        def search(requests, limit):
            return [(p27.baseline(index, text, name, limit), None) for name, text in requests]
    return Pipeline(index.entries, {t.id: t.name for t in dev}, physical,
                    lambda name: edges.get(name, ()), search)


def read_requests(stream, counts):
    for line in stream:
        try:
            row = json.loads(line)
        except ValueError:
            counts["invalid_json"] += 1
            continue
        if (not isinstance(row, dict) or type(row.get("id")) not in (str, int)
                or not isinstance(row.get("text"), str)):
            counts["invalid_record"] += 1
        else:
            yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--mode", choices=("bm25", "embeddings"), default="bm25")
    parser.add_argument("--vectors", type=Path, default=VECTORS)
    parser.add_argument("--top-k", type=int, default=20)
    parser.add_argument("--max-chars", type=int, default=DEFAULT_CHARS)
    parser.add_argument("--graph", type=Path, help="PhysKG graph_visible.json вместо графа из дампа Lean")
    args = parser.parse_args()
    if args.top_k < 1 or args.max_chars < 0 or args.input.resolve() == args.output.resolve():
        parser.error("Require top-k > 0, max-chars >= 0 and separate input/output files")

    data = load_index(args.graph)
    pipeline = make_pipeline(data, args.mode, args.vectors)
    counts = p27.Counts()
    with args.input.open(encoding="utf-8") as source, args.output.open("w", encoding="utf-8") as output:
        requests = read_requests(source, counts)
        while batch := list(islice(requests, 64)):
            for row, (ranking, reason) in zip(batch, pipeline.rankings(batch, args.top_k), strict=True):
                counts[reason or "accepted"] += 1
                result = pipeline.context(row["id"], ranking, args.max_chars, reason)
                print(json.dumps(result, ensure_ascii=False), file=output)
    print(json.dumps({**data[-1], "input": counts.result()}), file=sys.stderr)


if __name__ == "__main__":
    main()
