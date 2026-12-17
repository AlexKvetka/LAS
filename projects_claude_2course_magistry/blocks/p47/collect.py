"""Validate completed P47 parts and restore P45 answer order."""

import argparse
import json
from pathlib import Path

from build import local_output


def collect(manifest, results, out):
    out = local_output(out)
    merged = {}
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
        merged[variant] = [found[key] for key in plan["order"]]
    for variant, rows in merged.items():
        dest = local_output(out / f"p45-{variant}" / "answers.jsonl")
        dest.parent.mkdir(parents=True, exist_ok=True)
        tmp = local_output(dest.with_suffix(".tmp"))
        tmp.write_text("".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows),
                       encoding="utf-8")
        tmp.replace(dest)
        received = sum(row.get("output_tokens") is not None for row in rows)
        discarded = sum(bool(row.get("reason")) for row in rows)
        print(f"{variant}: planned={len(rows)} merged={len(rows)} received={received} discarded={discarded}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        collect(json.loads(args.manifest.read_text(encoding="utf-8")), args.results, args.out)
    except (ValueError, KeyError, OSError) as error:
        parser.exit(1, f"{error}\n")
