"""Build the local P30 dataset and the two self-contained Kaggle scripts."""
from collections import Counter, defaultdict
import gzip
from importlib.util import module_from_spec, spec_from_file_location
from inspect import getsource
import json
from pathlib import Path
import random
import re
from statistics import mean
import sys

import train

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "p43"))
import embed as p43_embed

spec = spec_from_file_location("prepare_p43", HERE.parent / "p43/prepare.py")
p43 = module_from_spec(spec)
spec.loader.exec_module(p43)
p27 = p43.p27


def type_key(row):
    return " ".join((row["type"] or "").split())


def split(rows, dev):
    modules = sorted({r["module"] for r in rows.values()
                      if r["kind"] == "theorem" and p27.physical(r["module"])})
    dev_modules = {rows[t.name]["module"] for t in dev}
    candidates = [m for m in modules if m not in dev_modules]
    random.Random(0).shuffle(candidates)
    test_size, val_size = max(1, round(len(modules) * .20)), max(1, round(len(modules) * .10))
    if len(candidates) <= test_size + val_size:
        raise ValueError("Too few physics modules for disjoint splits")
    return dict(dev=sorted(dev_modules), dev_names=sorted(t.name for t in dev),
                test=sorted(candidates[:test_size]), validation=sorted(candidates[test_size:test_size + val_size]),
                train=sorted(candidates[test_size + val_size:]))


def cohorts(rows, split_lists, definitions):
    module_split = {m: s for s in ("dev", "test", "validation", "train") for m in split_lists[s]}
    reserved_modules = {m for m, s in module_split.items() if s != "train"}
    reserved = {r["name"] for r in rows.values() if r["kind"] == "theorem" and r["module"] in reserved_modules}
    forbidden = {type_key(rows[n]) for n in reserved}
    physical_defs = {n for n in definitions if p27.physical(rows[n]["module"])}
    queries = defaultdict(list)
    counts = defaultdict(p27.Counts)
    for name, row in sorted(rows.items()):
        module = row["module"]
        cohort = module_split.get(module, "mathlib" if module.split(".")[0] == "Mathlib" else None)
        if row["kind"] != "theorem" or cohort in (None, "dev", "test", "validation"):
            continue
        if type_key(row) in forbidden:
            counts[cohort]["reserved_type"] += 1
            continue
        text = p27.mask((row["docstring"] or "").strip()).strip()
        gold = definitions.intersection(row["type_deps"])
        physical_gold = gold & physical_defs
        if not text:
            reason = "empty_masked_docstring"
        elif len(set(re.findall(r"[^\W\d_]+", text.casefold()))) < 5 or re.match(
                r"(?i)^(?:note that|see also|see\s|auxiliary lemma\b|helper lemma\b|technical lemma\b)", text):
            reason = "uninformative"
        elif not gold:
            reason = "no_indexed_gold"
        else:
            reason = "accepted"
            queries[cohort].append(dict(name=name, module=module, text=text,
                                        gold=dict(all=sorted(gold), physical=sorted(physical_gold))))
        counts[cohort][reason] += 1
    # The same P43 graph construction, with frequency counts isolated from held-out theorems.
    blocked = reserved | {n for n, r in rows.items() if r["kind"] == "theorem" and type_key(r) in forbidden}
    training_rows = {}
    for name, row in rows.items():
        if name not in blocked:
            deps = tuple(d for d in row["type_deps"] if d not in blocked)
            training_rows[name] = dict(row, type_deps=deps) if deps != row["type_deps"] else row
    edges = p43.closure_edges(training_rows, definitions, sorted(definitions))
    freq = Counter(dst for row in training_rows.values() for dst in row["type_deps"] if dst in definitions)
    common = [name for name, _ in freq.most_common(300)]
    return queries, {k: v.result() for k, v in counts.items()}, edges, common


def validation_reference(path, rows, modules):
    definitions = {n for n, r in rows.items() if r["kind"] in p27.DEF_KINDS}
    physical = {n for n in definitions if p27.physical(rows[n]["module"])}
    modules = set(modules)
    queries, recalls = [], []
    counts = p27.Counts()
    with path.open(encoding="utf-8") as source:
        for line in source:
            entry = json.loads(line)
            if entry["cohort"] != "physics" or entry["module"] not in modules:
                continue
            result = entry["qwen"]
            if not result["physical"]["gold"]:
                counts["empty_physical_gold"] += 1
                continue
            row = rows[entry["name"]]
            gold = definitions.intersection(row["type_deps"])
            targets = gold & physical
            if (row["module"], len(targets), len(gold)) != (
                    entry["module"], result["physical"]["gold"], result["all"]["gold"]):
                raise ValueError(f"P43 validation mismatch for {entry['name']}")
            queries.append(dict(name=entry["name"], module=row["module"],
                                text=p27.mask(row["docstring"].strip()),
                                gold=dict(all=sorted(gold), physical=sorted(targets))))
            counts["accepted"] += 1
            recalls.append(result["lean"]["20"][2] / len(targets))
    if not queries:
        raise ValueError("No P43 validation queries with physical gold")
    return queries, counts.result(), {"source": "P43 full_out/per_query.jsonl",
                                      "recall@20": mean(recalls), "queries": len(queries)}


def save_gz(path, data):
    path.write_bytes(gzip.compress(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode(), mtime=0))


def package():
    source = (HERE / "train.py").read_text()
    # Inline the P43/P27 primitives for Kaggle's single script entry point.
    source = re.sub(r"(?ms)^# BEGIN LOCAL IMPORTS\n.*?^# END LOCAL IMPORTS\n", "", source)
    source += f"\nMODEL = {p43_embed.MODEL!r}\nINSTRUCTION = {p43_embed.INSTRUCTION!r}\n"
    source += f"MAX_LENGTH = {p43_embed.MAX_LENGTH!r}\nCUTS = {p27.CUTS!r}\nSTART = time.monotonic()\n"
    source += "\n\n".join(getsource(f) for f in (p43_embed.log, p43_embed.closure, p43_embed.rank, p27.Counts, p27.metrics))
    for probe, mode, slug in ((True, "probe", "p30-probe"), (False, "full", "p30-train")):
        target = HERE / f"kaggle_{mode}"
        target.mkdir(exist_ok=True)
        (target / "kernel_script.py").write_text(source + f"\n\nif __name__ == '__main__':\n    main({probe})\n")
        train.write_json(target / "kernel-metadata.json", dict(
            id=f"[kaggle-user-4]/{slug}", title=slug, code_file="kernel_script.py", language="python",
            kernel_type="script", is_private=True, enable_gpu=True, enable_internet=True,
            dataset_sources=["[kaggle-user-4]/p30-data"], competition_sources=[], kernel_sources=[]))


def main():
    reference = json.loads((HERE.parent / "p43/full_out/results.json").read_text())
    revision = (HERE.parent / "p43/full_out/revision.txt").read_text().strip()
    corpus = p27.corpus_info(p27.DUMP)
    if corpus != reference["corpus"] or revision != reference["revision"] or not corpus["matches_pairs"]:
        raise ValueError("P43 corpus or model revision mismatch")
    rows, row_counts = p27.load(p27.DUMP)
    dev = p43.load_dev(rows)
    index = p27.Corpus((r for _, r in sorted(rows.items()) if r["kind"] in p27.DEF_KINDS), dev)
    documents = [[d["name"], d["type"], d["docstring"]] for d in index.entries.values()]
    baseline_index = json.loads((HERE.parent / "p43/full_out/vectors.json").read_text())["documents"]
    if list(index.entries) != baseline_index:
        raise ValueError("P43 definition index mismatch")
    splits = split(rows, dev)
    if splits != json.loads((HERE / "splits.json").read_text()):
        raise ValueError("Splits disagree with the frozen test package")
    queries, counts, edges, common = cohorts(rows, splits, set(index.entries))
    queries["validation"], counts["validation"], validation = validation_reference(
        HERE.parent / "p43/full_out/per_query.jsonl", rows, splits["validation"])
    target = HERE / "kaggle_full/dataset"
    target.mkdir(parents=True, exist_ok=True)
    data = dict(revision=revision, corpus=corpus, documents=documents, edges=edges,
                common_dependencies=common, validation_reference=validation,
                counts={k: counts[k] for k in ("train", "mathlib", "validation")},
                **{k: queries[k] for k in ("train", "mathlib", "validation")})
    save_gz(target / "p30-input.json.gz", data)
    train.write_json(target / "dataset-metadata.json", dict(id="[kaggle-user-4]/p30-data", title="P30 embedding inputs",
                                                           licenses=[{"name": "other"}]))
    package()
    print(json.dumps(dict(corpus=row_counts, index=reference["counts"]["index"], **data["counts"],
                          dev=p43.counts(0, held_out=len(dev)),
                          modules={k: len(v) for k, v in splits.items() if k != "dev_names"}), ensure_ascii=False))


if __name__ == "__main__":
    main()
