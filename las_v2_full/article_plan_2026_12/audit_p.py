#!/usr/bin/env python3
"""Read-only, independent audit of the frozen P-test artifacts."""
import collections
import gzip
import json
import pathlib

H = pathlib.Path(__file__).resolve().parent
read = lambda name: json.loads((H / name).read_text())
key = read("data/p_test_key.json")
meta = read("data/p_meta.json")
results = json.load(gzip.open(H / "data/results.json.gz", "rt"))
lookup = {row["name"]: row for row in results}
assert len(meta["pairs"]) == 120
assert collections.Counter(row["split"] for row in meta["pairs"]) == {"test": 100, "dev": 20}
files = {split: {row["file"] for row in meta["pairs"] if row["split"] == split}
         for split in ("dev", "test")}
assert not files["dev"] & files["test"]
for row in meta["pairs"]:
    source = lookup[row["name"]]
    matches = [m for m in source["mutants"] if m["mutant"] == row["mutant"]]
    assert row["original"] == source["original"] and len(matches) == 1
    mutant = matches[0]
    assert mutant["typechecks"] and not (mutant["orig_implies_mut"] and mutant["mut_implies_orig"])

verdicts = {}
for name in ("b0", "prosecutor"):
    rows = [json.loads(line) for line in (H / f"runs/p_test_{name}.jsonl").read_text().splitlines()]
    assert len(rows) == len(key) == len({row["id"] for row in rows})
    verdicts[name] = {row["id"]: row["verdict"] for row in rows}
    assert set(verdicts[name]) == set(key)
verdicts["m1"] = {
    i: verdicts["b0"][i] if verdicts["b0"][i] == verdicts["prosecutor"][i]
    and verdicts["b0"][i] in ("yes", "no") else "unsure"
    for i in key
}

for name, values in verdicts.items():
    false_accept = sum(values[i] == "yes" for i, label in key.items() if not label)
    false_reject = sum(values[i] == "no" for i, label in key.items() if label)
    unsure_bad = sum(values[i] == "unsure" for i, label in key.items() if not label)
    unsure_good = sum(values[i] == "unsure" for i, label in key.items() if label)
    both = sum(values[f"test-{j}-o"] == "yes" and values[f"test-{j}-m"] == "no"
               for j in range(100))
    print(name, false_accept, false_reject, unsure_bad, unsure_good, both)
