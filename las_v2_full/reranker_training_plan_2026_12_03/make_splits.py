#!/usr/bin/env python3
"""Make a reproducible module-disjoint proposal for premise-reranker splits."""
import collections
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v2 import lean_deps, load_decls, resolver  # noqa: E402

HERE = Path(__file__).resolve().parent
DATA = ROOT / "thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"
rows, _ = load_decls(DATA)
idx = {row["name"]: i for i, row in enumerate(rows)}
type_deps, value_deps = lean_deps(rows, resolver(idx))
instances = {i for i, row in enumerate(rows) if row["kind"] == "instance"}


def split(module):
    # Independent salt; this is an internal split, since the corpus was used in earlier EDA.
    bucket = int(hashlib.sha256(("las-rerank-v1:" + module).encode()).hexdigest(), 16) % 20
    return "train" if bucket < 14 else "val" if bucket < 17 else "test"


manifest = {part: [] for part in ("train", "val", "test")}
stats = {part: collections.Counter() for part in manifest}
modules = {part: set() for part in manifest}
for i, row in enumerate(rows):
    if row["kind"] != "theorem":
        continue
    part = split(row["module"])
    modules[part].add(row["module"])
    gold = value_deps[i] - type_deps[i] - instances
    manifest[part].append(row["name"])
    stats[part]["theorems"] += 1
    stats[part]["with_proof_only_gold"] += bool(gold)
    stats[part]["proof_only_edges"] += len(gold)

assert not (modules["train"] & modules["val"] | modules["train"] & modules["test"] | modules["val"] & modules["test"])
output = {
    "source": str(DATA.relative_to(ROOT)),
    "corpus_declarations": len(rows),
    "warning": "Internal test is not pristine: earlier analyses exposed this PhysLib commit.",
    "splits": {
        part: {"modules": len(modules[part]), "counts": dict(stats[part]), "query_names": manifest[part]}
        for part in manifest
    },
}
(HERE / "split_proposal.json").write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"corpus": len(rows), "splits": {p: {"modules": len(modules[p]), **stats[p]} for p in manifest}}, ensure_ascii=False))
