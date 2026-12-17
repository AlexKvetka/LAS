"""Build both Kaggle packages from the local P27 corpus and P15 dev-only export."""
import base64
from collections import Counter, defaultdict
import csv
import gzip
from inspect import getsource
import json
from pathlib import Path
import sys
from textwrap import wrap

from embed import assess, log, write_json

HERE = Path(__file__).resolve().parent
P27 = HERE.parent / "p27"
sys.path.insert(0, str(P27))
import evaluate as p27
from p11 import Task


def counts(accepted, **discarded):
    return p27.Counts(accepted=accepted, **discarded).result()


def select_queries(rows, dev, definitions):
    physical = {name for name in definitions if p27.physical(rows[name]["module"])}
    cohorts = {"dev": [(rows[t.name], t.docstring) for t in dev], "physics": []}
    for name, row in sorted(rows.items()):
        if row["kind"] == "theorem" and p27.physical(row["module"]):
            cohorts["physics"].append((row, (row["docstring"] or "").strip()))
    queries, eligibility = [], {}
    for cohort, items in cohorts.items():
        accepted = 0
        for row, doc in items:
            if not doc.strip():
                continue
            gold = set(row["type_deps"]) & definitions
            queries.append(dict(cohort=cohort, name=row["name"], module=row["module"],
                                text=p27.mask(doc), gold=dict(all=sorted(gold), physical=sorted(gold & physical))))
            accepted += 1
        discarded = {"empty_docstring": len(items) - accepted} if len(items) > accepted else {}
        eligibility[cohort] = counts(accepted, **discarded)
    return queries, eligibility


def load_dev(rows):
    # Pairs producer copies type and stripped docstring verbatim from this exact dump.
    export = json.loads((HERE.parent / "p15/dev.json").read_text(encoding="utf-8"))
    dev = []
    for entry in export:
        name = entry["name"]
        row = rows[name]
        if (entry["split"] != "dev" or p27.file_is_test(entry["file"])
                or row["kind"] != "theorem" or (row["file"], row["type"]) != (entry["file"], entry["original"])):
            raise ValueError(f"P15 dev export disagrees with the corpus for {name}")
        dev.append(Task(f"d{len(dev)+1:02}", name, row["file"], (row["docstring"] or "").strip(), row["type"]))
    if len(dev) != 20 or len({t.name for t in dev}) != 20:
        raise ValueError("Expected 20 unique dev records")
    return dev


def closure_edges(rows, definitions, candidates):
    # Preserve dump order for Counter.most_common tie handling in P27 closure.py.
    freq = Counter(dst for row in rows.values() for dst in row["type_deps"])
    common = {name for name, _ in freq.most_common(300)}
    return {n: sorted((set(rows[n]["type_deps"]) & definitions) - common)
            for n in candidates if rows[n]["module"].split(".")[0].lower().startswith("phys")}


def read_baseline():
    ranks = defaultdict(list)
    with (P27 / "p32_candidates.tsv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            ranks[row["cohort"], row["theorem"]].append((int(row["rank"]), row["candidate"]))
    return {key: [name for _, name in sorted(items)] for key, items in ranks.items()}


def verify(data, upstream):
    queries = data["queries"]
    summary, lean, _ = assess(queries, [q["bm25"] for q in queries], data["edges"],
                              data["counts"]["cohorts"], p27.metrics, p27.Counts, p27.CUTS)
    for key, values in summary.items():
        reference = upstream["p27"][key]
        for field, value in values.items():
            if isinstance(value, list):
                if not p27.np.allclose(value, reference[field], rtol=0, atol=1e-14):
                    raise ValueError(f"P27 metric mismatch: {key}/{field}")
            elif value != reference[field]:
                raise ValueError(f"P27 count mismatch: {key}/{field}")
    for reference in json.loads((P27 / "closure_lean.json").read_text(encoding="utf-8")):
        key = f"{reference['cohort']}/{reference['k']}"
        values = lean[key]
        aliases = {"bm25_k": "recall_k", "bm25_same_size": "recall_same_size", "all_found_bm25": "all_found_same_size"}
        for field in reference.keys() - {"cohort", "k"}:
            if values[aliases.get(field, field)] != reference[field]:
                raise ValueError(f"P27 closure mismatch: {key}/{field}")


def pack_probe(data, rows, dev):
    selected = [q.copy() for cohort in ("dev", "physics")
                for q in [item for item in data["queries"] if item["cohort"] == cohort and item["gold"]["physical"]][:5]]
    # Keep a representative workload with real targets and BM25 negatives.
    prioritized = dict.fromkeys(n for q in selected for n in q["gold"]["physical"])
    prioritized.update(dict.fromkeys(n for q in selected for n in q["bm25"][:20]))
    prioritized.update(dict.fromkeys(doc[0] for doc in data["documents"]))
    pool = set(list(prioritized)[:200])
    docs = [doc for doc in data["documents"] if doc[0] in pool]
    pool = {doc[0] for doc in docs}
    index = p27.BatchBM25(p27.Corpus((rows[n] for n in sorted(pool)), dev))
    for q in selected:
        q["bm25"] = index.rank(q["text"], q["name"], p27.CUTS[-1])
    edges = {n: [dst for dst in deps if dst in pool] for n, deps in data["edges"].items() if n in pool}
    return dict(data, mode="probe", documents=docs, queries=selected, edges=edges,
                counts=dict(corpus=data["counts"]["corpus"], index=counts(len(docs), not_sampled=len(data["documents"]) - len(docs)),
                            cohorts={c: counts(5, not_sampled=v["accepted"] - 5, **v["discarded"])
                                     for c, v in data["counts"]["cohorts"].items()}))


def packages(full, probe):
    target = HERE / "kaggle_full/dataset"
    target.mkdir(parents=True, exist_ok=True)
    full_bytes = json.dumps(full, ensure_ascii=False, separators=(",", ":")).encode()
    (target / "p43-input.json.gz").write_bytes(gzip.compress(full_bytes, mtime=0))
    write_json(target / "dataset-metadata.json", dict(id="[kaggle-user-3]/p43-embed-data",
                                                     title="P43 embedding inputs", licenses=[{"name": "other"}]))
    source = (HERE / "embed.py").read_text(encoding="utf-8")
    shared = f"\nCUTS = {p27.CUTS!r}\n\n{getsource(p27.Counts)}\n\n{getsource(p27.metrics)}"
    encoded = base64.b85encode(gzip.compress(json.dumps(probe, ensure_ascii=False).encode(), mtime=0)).decode()
    literal = "(\n" + "\n".join(f"    {line!r}" for line in wrap(encoded, 100, break_on_hyphens=False)) + "\n)"
    for folder, slug, payload, datasets in (
        ("kaggle_probe", "p43-probe", literal, []),
        ("kaggle_full", "p43-embed", "None", ["[kaggle-user-3]/p43-embed-data"]),
    ):
        directory = HERE / folder
        directory.mkdir(exist_ok=True)
        (directory / "kernel_script.py").write_text(
            source + shared + f'\n\nPAYLOAD = {payload}\n\nif __name__ == "__main__":\n    main(PAYLOAD, metrics, Counts, CUTS)\n',
            encoding="utf-8")
        write_json(directory / "kernel-metadata.json", dict(
            id=f"[kaggle-user-3]/{slug}", title=f"P43 {slug.split('-')[1]}", code_file="kernel_script.py",
            language="python", kernel_type="script", is_private=True, enable_gpu=True, enable_internet=True,
            dataset_sources=datasets, competition_sources=[], kernel_sources=[]))


def main():
    upstream = json.loads((P27 / "results.json").read_text(encoding="utf-8"))
    corpus = p27.corpus_info(p27.DUMP)
    if corpus != upstream["corpus"] or not corpus["matches_pairs"]:
        raise ValueError("Corpus checksum disagrees with P27")
    log("loading P27 corpus")
    rows, corpus_counts = p27.load(p27.DUMP)
    dev = load_dev(rows)
    definitions = {name for name, row in rows.items() if row["kind"] in p27.DEF_KINDS}
    index = p27.Corpus((rows[n] for n in sorted(definitions)), dev)
    documents = [[entry[key] for key in ("name", "type", "docstring")] for entry in index.entries.values()]
    empty = sum(not rows[n]["type"] for n in definitions)
    queries, cohorts = select_queries(rows, dev, definitions)
    index_counts = counts(len(documents), empty_type=empty, p11_dev_guard=len(definitions) - len(documents) - empty)
    if (corpus_counts, index_counts, cohorts) != (upstream["corpus_rows"], upstream["index"]["definitions"], upstream["cohorts"]):
        raise ValueError("Input counts disagree with P27")
    log("verifying BM25 ranks against P27")
    baseline = read_baseline()
    batch = p27.BatchBM25(index)
    for i, q in enumerate(queries, 1):
        key = (q["cohort"], q["name"])
        if q["cohort"] == "dev":
            calculated = p27.baseline(index, q["text"], q["name"])
        else:
            calculated = batch.rank(q["text"], q["name"])
        q["bm25"] = baseline.pop(key)
        if calculated != q["bm25"]:
            raise ValueError(f"P27 ranking mismatch: {key}")
        if i % 500 == 0 or i == len(queries):
            log(f"verified ranks {i}/{len(queries)}")
    if baseline:
        raise ValueError("Some P27 queries are missing")
    counts_by_stage = dict(corpus=corpus_counts, index=index_counts, cohorts=cohorts)
    edges = closure_edges(rows, definitions, index.entries)
    data = dict(mode="full", corpus=corpus, counts=counts_by_stage, documents=documents, queries=queries, edges=edges)
    verify(data, upstream)
    packages(data, pack_probe(data, rows, dev))
    log(json.dumps(counts_by_stage, ensure_ascii=False))


if __name__ == "__main__":
    main()
