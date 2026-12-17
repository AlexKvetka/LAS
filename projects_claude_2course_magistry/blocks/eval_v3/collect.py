"""Validate completed eval v3 shards and restore the planned answer order.

Analog of blocks/p47/collect.py, with the same strictness: every planned
answer must come back exactly once with its expected prompt_id, otherwise the
merge fails loudly. Prints received/discarded counters per variant so a
partial Kaggle run is visible, never silent.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from design import HERE, OUT, p11, write_json


def collect(manifest: dict, results: Path, out: Path = OUT / "answers") -> dict:
    out = out.resolve()
    if not out.is_relative_to(HERE):
        raise ValueError(f"Output must be inside {HERE}")
    merged, counters = {}, {}
    for variant, plan in manifest.items():
        found = {}
        for slug, expected in plan["shards"].items():
            path = results / slug / "answers.jsonl"
            if not path.is_file():
                raise ValueError(f"Missing shard {slug}: {len(expected)} expected answers")
            present = set()
            with path.open(encoding="utf-8") as stream:
                for line in stream:
                    row = json.loads(line)
                    key = row["id"]
                    if key in found:
                        raise ValueError(f"{slug}: duplicate {key}")
                    if key not in expected or row.get("prompt_id") != expected[key]:
                        raise ValueError(f"{slug}: unexpected id or prompt_id for {key}")
                    present.add(key)
                    found[key] = row
            if missing := expected.keys() - present:
                raise ValueError(f"{slug}: missing {len(missing)} answers: {', '.join(sorted(missing))}")
        rows = [found[key] for key in plan["order"]]
        merged[variant] = rows
        counters[variant] = {
            "planned": len(rows),
            "merged": len(rows),
            "received": sum(row.get("output_tokens") is not None for row in rows),
            "discarded": sum(bool(row.get("reason")) or row.get("output_tokens") is None
                              for row in rows),
            "discarded_by_reason": _reasons(rows),
        }
    for variant, rows in merged.items():
        dest = out / f"e3-{variant}" / "answers.jsonl"
        dest.parent.mkdir(parents=True, exist_ok=True)
        tmp = dest.with_suffix(".tmp")
        tmp.write_text("".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows),
                       encoding="utf-8")
        tmp.replace(dest)
    write_json(out / "collect_counters.json", counters)
    for variant, row in counters.items():
        print(f"{variant}: planned={row['planned']} merged={row['merged']} "
              f"received={row['received']} discarded={row['discarded']}")
    if any(c["merged"] != c["planned"] for c in counters.values()):
        raise ValueError("Merged answers do not match the plan")
    return counters


def _reasons(rows: list[dict]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for row in rows:
        reason = row.get("reason") or ("missing_output" if row.get("output_tokens") is None else None)
        if reason:
            counts[reason] = counts.get(reason, 0) + 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, help="Directory with <slug>/answers.jsonl from Kaggle")
    parser.add_argument("--out", type=Path, default=OUT / "answers")
    args = parser.parse_args()
    manifest = json.loads((HERE / "shards" / "manifest.json").read_text(encoding="utf-8"))
    try:
        collect(manifest, args.results, args.out)
    except (ValueError, KeyError, OSError) as error:
        parser.exit(1, f"{error}\n")
