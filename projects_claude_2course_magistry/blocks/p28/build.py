"""Freeze the dev/corpus controls and the P19 round-one translations offline."""
import argparse
import ast
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

from runtime import MUTATIONS, controls_pass, counts, run, write_json

HERE = Path(__file__).resolve().parent
P11 = HERE.parent / "p11"
P19 = HERE.parent / "p19"
DEV_PAIRS = [(1, 4), (2, 11), (3, 12), (5, 7), (6, 8),
             (9, 14), (10, 20), (13, 19), (15, 17), (16, 18)]
LIBRARY_PAIRS = [
    ("Nat.add_choose", "Nat.add_choose_mul_factorial_mul_factorial"),
    ("Nat.add_div_eq_of_le_mod_add_mod", "Nat.add_div_of_dvd_left"),
    ("Nat.add_factorial_le_factorial_add", "Nat.add_factorial_lt_factorial_add"),
    ("Nat.bit_lt_bit", "Nat.append_lt"),
    ("Nat.bitIndices_nodup", "Nat.bitIndices_sorted"),
    ("List.append_left_injective", "List.append_subset_of_subset_of_subset"),
    ("Nat.factorial_lt", "Nat.factorial_eq_one"),
]
LIBRARY_DESCRIPTIONS = {
    "Nat.add_choose": "The number of ways to choose j objects from i + j is (i + j)! divided by i! times j! (with the product in the denominator).",
    "Nat.add_choose_mul_factorial_mul_factorial": "Choosing j objects from i + j, then ordering the chosen and unchosen groups, gives (i + j)! possibilities.",
    "Nat.add_div_eq_of_le_mod_add_mod": "For a positive natural divisor c, if the sum of the remainders of a and b is at least c, the quotient of a + b is the sum of their quotients plus one.",
    "Nat.add_div_of_dvd_left": "If c divides b, the natural quotient of a + b by c is the sum of the quotients of a and b by c.",
    "Nat.add_factorial_le_factorial_add": "If n is at least one, then i + n! is at most (i + n)!.",
    "Nat.add_factorial_lt_factorial_add": "If i is at least two and n is at least one, then i + n! is less than (i + n)!.",
    "Nat.bit_lt_bit": "If m is less than n, appending any single binary digit to m gives a smaller number than appending any single binary digit to n.",
    "Nat.bitIndices_nodup": "The list of bit positions set in a natural number contains no repetitions.",
    "Nat.bitIndices_sorted": "The list of bit positions set in a natural number is strictly increasing.",
    "List.append_left_injective": "Appending the same fixed list to the front of a list is an injective operation.",
    "List.append_subset_of_subset_of_subset": "If each of two lists is contained in a third list, their concatenation is also contained in that list.",
    "Nat.factorial_lt": "For positive n, n! is less than m! exactly when n is less than m.",
    "Nat.factorial_eq_one": "A natural number has factorial one exactly when it is at most one.",
}


def matchups(pairs):
    return {a: b for pair in pairs for a, b in (pair, pair[::-1])}


def make_controls():
    sys.path.insert(0, str(P11))
    from p11 import PAIRS, read_dev

    dev, _ = read_dev(PAIRS)
    dev_names = {i: row.name for i, row in enumerate(dev, 1)}
    alternatives = matchups([(dev_names[a], dev_names[b]) for a, b in DEV_PAIRS] + LIBRARY_PAIRS)
    selected = {}
    received = 0
    with gzip.open(P11 / "corpus/out/decls.jsonl.gz", "rt", encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            received += 1
            if row["name"] in alternatives and row["kind"] == "theorem":
                if row["name"] in selected:
                    raise ValueError(f"Duplicate corpus theorem: {row['name']}")
                selected[row["name"]] = row
    missing = alternatives.keys() - selected.keys()
    if missing:
        raise ValueError(f"Controls missing from the corpus: {sorted(missing)}")
    dev_by_name = {row.name: row for row in dev}
    print(json.dumps({"corpus": {"received": received, "accepted": len(selected),
                                 "discarded": received - len(selected),
                                 "discarded_by_reason": {"outside_control_theorems": received - len(selected)}}}))
    controls = []
    for i, (name, other) in enumerate(alternatives.items(), 1):
        source = selected[name]
        docstring = dev_by_name[name].docstring if name in dev_by_name else source["docstring"]
        metadata = {"docstring": docstring or LIBRARY_DESCRIPTIONS[name], "name": name,
                    "namespace": name.rpartition(".")[0], "file": source["file"]}
        for label, expression in [("same", f"p28_same% {name}"), ("other_true", f"p28_decl% {other}")]:
            controls.append(dict(metadata, id=f"control-{i:02}-{label}", lean_type=expression, label=label))
        for kind in MUTATIONS:
            controls.append(dict(metadata, id=f"control-{i:02}-corrupt-{kind}", label="corrupt",
                                 kind=kind, lean_type=f"p28_mutate% {name} {kind}"))
    return controls


def load_p19():
    # Load the exact literal frozen by P19 without executing its kernel.
    script = ast.parse((P19 / "kaggle/kernel_script.py").read_text(encoding="utf-8"))
    data = ast.literal_eval(script.body[-1].body[0].value)
    saved = json.loads((P19 / "run-out/out/summary.json").read_text(encoding="utf-8"))
    rows = data["rows"]
    if (len(rows) != 17 or [row["id"] for row in rows] != [row["id"] for row in saved["attempts"]]
            or any(data[k] != saved[k] for k in ("batch_id", "physlib_commit"))):
        raise ValueError("Frozen P19 inputs differ from the saved P19 run")
    return {k: data[k] for k in ("batch_id", "physlib_commit", "rows")}


def build():
    controls = make_controls()
    labels = Counter(row["label"] for row in controls)
    if min(labels.values()) < 30:
        raise ValueError("Too few controls")
    (HERE / "controls.jsonl").write_text(
        "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in controls), encoding="utf-8")
    data = load_p19()
    print(json.dumps({"controls": counts([None] * len(controls)), "labels": labels,
                      "p19": counts([None] * len(data["rows"]))}))
    data["rows"] = [*controls, *data["rows"]]
    data["prelude"] = (HERE / "prelude.lean").read_text(encoding="utf-8")
    out = HERE / "kaggle"
    out.mkdir(exist_ok=True)
    metadata = json.loads((P19 / "kaggle/kernel-metadata.json").read_text(encoding="utf-8"))
    metadata.update(id="[kaggle-user-3]/p28-strict-r1", title="p28-strict-r1",
                    enable_internet=False, enable_gpu=False)
    write_json(out / "kernel-metadata.json", metadata)
    code = (HERE / "runtime.py").read_text(encoding="utf-8")
    frozen = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    (out / "kernel_script.py").write_text(
        code + f"\n\nif __name__ == '__main__':\n    kaggle_main(json.loads({frozen!r}))\n", encoding="utf-8")
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--library-lean", type=Path, help="also run local Mathlib controls with this Lean binary")
    args = parser.parse_args()
    data = build()
    if args.library_lean:
        data["rows"] = [row for row in data["rows"] if row.get("file", "").startswith("Mathlib/")]
        modules = sorted({row["file"].removesuffix(".lean").replace("/", ".") for row in data["rows"]})
        summary = run(data, HERE / "out", HERE, [str(args.library_lean.resolve())], modules)
        if not controls_pass(summary):
            raise SystemExit(1)


if __name__ == "__main__":
    main()
