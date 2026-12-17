"""Freeze the accepted P11 attempts and a small P28 control panel offline."""
import hashlib
import json
from pathlib import Path
import sys

from report import attempt_key

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "p28")]
sys.dont_write_bytecode = True
from p28.build import HERE as P28, counts, write_json

RUN = HERE.parent / "p11/runs/sf2"
# Matched triples with successful export and expected verdicts in the prior Physlib run.
CONTROL_MUTATIONS = {"01": "drop_premise", "02": "change_numeral", "05": "negate_conclusion",
                     "11": "strictness", "12": "swap_inequality"}


def digest(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def read_jsonl(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").split("\n") if line.strip()]


def by_id(rows):
    indexed = {row["id"]: row for row in rows}
    if len(indexed) != len(rows):
        raise ValueError("Duplicate IDs")
    return indexed


def load_round(run_dir, n):
    folder = run_dir / f"round-{n}"
    batch = read_json(folder / "batch.json")
    results = read_json(folder / "results.json")
    rows = by_id(batch["rows"])
    checked = by_id(results["results"])
    answers = by_id(read_jsonl(folder / "answers.jsonl"))
    if (batch["round"] != n or batch["batch_id"] != results["batch_id"]
            or batch["batch_id"] != digest({k: v for k, v in batch.items() if k != "batch_id"})
            or rows.keys() != checked.keys() or rows.keys() != answers.keys()
            or batch["answers_sha256"] != digest([answers[key] for key in rows])):
        raise ValueError(f"Inconsistent inputs in {folder}")

    selected, reasons = [], []
    for key, row in rows.items():
        arm, task, round_number = attempt_key(key)
        answer = answers[key]
        accepted = checked[key]["accepted"]
        if round_number != n or row["lean_type"] != answer["lean_type"] or type(accepted) is not bool:
            raise ValueError(f"Inconsistent attempt {key}")
        reasons.append(None if accepted else "not_accepted_in_p11")
        if accepted:
            entry = {field: row[field] for field in ("id", "name", "file", "lean_type")}
            if "reused_from" in answer:
                entry["reused_from"] = answer["reused_from"]
            selected.append(dict(entry, task_id=task, arm=arm))
    return batch, selected, counts(reasons)


def build(run_dir=RUN, out=HERE / "kaggle"):
    batches, translations, input_counts = zip(*(load_round(run_dir, n) for n in (1, 2, 3)))
    revisions = {batch["physlib_commit"] for batch in batches}
    if len(revisions) != 1:
        raise ValueError("The rounds use different Physlib revisions")
    controls = by_id(read_jsonl(P28 / "controls.jsonl"))
    panel = [controls[f"control-{n}-{label}"] for n, mutation in CONTROL_MUTATIONS.items()
             for label in ("same", f"corrupt-{mutation}", "other_true")]
    data = {
        "batch_id": digest({"rounds": [batch["batch_id"] for batch in batches], "controls": panel}),
        "physlib_commit": revisions.pop(),
        "rows": [*panel, *(row for group in translations for row in group)],
        "prelude": (P28 / "prelude.lean").read_text(encoding="utf-8"),
    }
    out.mkdir(parents=True, exist_ok=True)
    metadata = read_json(P28 / "kaggle/kernel-metadata.json")
    metadata.update(id="[kaggle-user-3]/p28b-strict", title="p28b-strict")
    write_json(out / "kernel-metadata.json", metadata)
    code = (P28 / "runtime.py").read_text(encoding="utf-8")
    frozen = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    (out / "kernel_script.py").write_text(
        code + f"\n\nif __name__ == '__main__':\n    kaggle_main(json.loads({frozen!r}))\n", encoding="utf-8")
    print(json.dumps({"rounds": dict(enumerate(input_counts, 1)), "controls": {
        label: sum(row["label"] == label for row in panel) for label in ("same", "corrupt", "other_true")
    }}))
    return data


if __name__ == "__main__":
    build()
