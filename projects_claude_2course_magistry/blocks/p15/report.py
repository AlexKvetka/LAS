"""Summarize results downloaded from the P15 Kaggle output."""
import argparse
import json
from pathlib import Path


def summarize(data, expected_names):
    by_case = {"control": {}, "mutant": {}}
    for row in data["results"]:
        case = by_case[row["case"]]
        if row["name"] in case:
            raise ValueError(f"Duplicate result: {row['case']} {row['name']}")
        directions = (row["forward"], row["backward"])
        unchecked = bool(row["reference_errors"] or row["candidate_errors"])
        valid = (directions == (None, None) if unchecked
                 else all(isinstance(direction, bool) for direction in directions))
        accepted = row["forward"] is True and row["backward"] is True
        if row["accepted"] is not accepted or not valid:
            raise ValueError(f"Inconsistent result: {row['case']} {row['name']}")
        case[row["name"]] = row
    if any(set(rows) != expected_names for rows in by_case.values()):
        raise ValueError("Results must include one control and one mutant for every dev pair")

    controls = by_case["control"].values()
    mutants = by_case["mutant"].values()
    return {
        "profile": data["profile"],
        "max_heartbeats": data["max_heartbeats"],
        "pairs": len(expected_names),
        "true_accepted": sum(row["accepted"] for row in controls),
        "false_accepted": sum(row["accepted"] for row in mutants),
        "controls_permuted": sum(row["permuted"] for row in controls),
        "controls_renamed": sum(row["renamed"] for row in controls),
        "controls_unchecked": sum(row["forward"] is None for row in controls),
        "mutants_unchecked": sum(row["forward"] is None for row in mutants),
        "mutants_checked": sum(row["forward"] is not None for row in mutants),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path, help="Profile results.json files or Kaggle output directory")
    parser.add_argument("--json", action="store_true", help="Emit JSON instead of a text table")
    args = parser.parse_args()
    dev = json.loads(Path(__file__).with_name("dev.json").read_text(encoding="utf-8"))
    names = {row["name"] for row in dev}
    summaries = {}
    for path in args.paths:
        paths = sorted(path.rglob("results.json")) if path.is_dir() else [path]
        if not paths:
            parser.error(f"No results.json in {path}")
        for result in paths:
            row = summarize(json.loads(result.read_text(encoding="utf-8")), names)
            if row["profile"] in summaries:
                parser.error(f"Duplicate profile {row['profile']}")
            summaries[row["profile"]] = row
    if args.json:
        print(json.dumps(list(summaries.values()), ensure_ascii=False, indent=2))
        return
    print("profile          true accepted  false accepted  mutants checked  unchecked +/−  renamed/permuted")
    for row in summaries.values():
        total = row["pairs"]
        print(f"{row['profile']:<16} {row['true_accepted']:>3}/{total:<10} "
              f"{row['false_accepted']:>3}/{total:<11} {row['mutants_checked']:>3}/{total:<11} "
              f"{row['controls_unchecked']:>3}/{row['mutants_unchecked']:<11} "
              f"{row['controls_renamed']}/{row['controls_permuted']}")


if __name__ == "__main__":
    main()
