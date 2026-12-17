"""Recount the downloaded P28 run without invoking Lean."""
import ast
import json
from pathlib import Path
import re

from runtime import parse_output, summarize, write_json

HERE = Path(__file__).resolve().parent
# JSONL record number (1-based) to the export command identified by the
# immediately following P28_TEXT_REJECTED in this specific historical run.
EXPORT_PAIRS = {60: 422, 76: 477, 84: 499, 94: 521}


def main():
    saved = HERE / "run-out/out"
    kernel = ast.parse((HERE / "kaggle/kernel_script.py").read_text(encoding="utf-8"))
    data = json.loads(ast.literal_eval(kernel.body[-1].body[0].value.args[0].args[0]))
    old = json.loads((saved / "summary.json").read_text(encoding="utf-8"))
    if ([r["id"] for r in data["rows"]] != [r["id"] for r in old["results"]]
            or any(data[k] != old[k] for k in ("batch_id", "physlib_commit"))):
        raise ValueError("Frozen inputs differ from the saved run")
    source = (saved / "Round.lean").read_text(encoding="utf-8").splitlines()
    locations, proofs = {}, {}
    for pos, line in enumerate(source, 1):
        if match := re.match(r"abbrev p28_ref_(\d+) ", line):
            locations[pos] = int(match[1]), "reference"
        elif match := re.match(r"p28_(?:prop|variant) p28_cand_(\d+) ", line):
            locations[pos] = int(match[1]), "candidate"
        elif match := re.search(r"\bp28_prove (p28_(forward|backward)_(\d+)) ", line):
            key = locations[pos] = int(match[3]), match[2]
            proofs[key] = match[1]
        elif match := re.search(r"\bp28_export p28_cand_(\d+) ", line):
            locations[pos] = int(match[1]), "text"
    messages = [json.loads(line) for line in (saved / "lean.jsonl").read_text(encoding="utf-8").splitlines()]
    corrected = {}
    for first, pos in EXPORT_PAIRS.items():
        following = messages[first + 1]
        if (following["pos"]["line"] != pos or locations[pos][1] != "text"
                or following["data"] != "P28_TEXT_REJECTED printed_elaboration_error"):
            raise ValueError(f"Unexpected export status after JSONL records {first}–{first + 1}")
        for record, detail in zip((first, first + 1), ("NormedAddCommGroup ℕ", "Nat.toRealGroupElem")):
            message = messages[record - 1]
            if message["severity"] != "error" or detail not in message["data"]:
                raise ValueError(f"Unexpected saved diagnostic at JSONL record {record}")
            for endpoint in ("pos", "endPos"):
                message[endpoint]["line"] = pos
            corrected[record] = pos
    # The snapshot does not record Lean's exit code. Use the code for a
    # completed Lean process with source errors and require its end marker.
    results = parse_output(data["rows"], "\n".join(map(json.dumps, messages)), 1,
                           locations, proofs, {}, len(source))
    summary = summarize(data, results)
    del summary["results"]
    summary["replay"] = {"source": "run-out/out/lean.jsonl", "assumed_lean_exit_code": 1,
                         "jsonl_record_to_round_line": corrected,
                         "export_counts_from_diagnostics_only": True}
    write_json(HERE / "out/physlib-replay-counts.json", summary)
    print(json.dumps(summary["counts"], ensure_ascii=False))


if __name__ == "__main__":
    main()
