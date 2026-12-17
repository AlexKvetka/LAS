"""Count unique tasks among the strict checker's translation results."""
import argparse
import json
from pathlib import Path
import re
import sys

ATTEMPT_ID = re.compile(r"([ABC])-(d\d+)-r([123])-a\d+")


def attempt_key(attempt_id):
    match = ATTEMPT_ID.fullmatch(attempt_id)
    if not match:
        raise ValueError(f"Invalid attempt ID: {attempt_id}")
    arm, task, round_number = match.groups()
    return arm, task, int(round_number)


def table(summary):
    translated = [(attempt_key(row["id"]), row["reason"]) for row in summary["results"]
                  if "label" not in row]
    lines = [
        "| Вариант | Раунд 1 | Раунд 2 | Раунд 3 | Всего |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    for arm in "ABC":
        cells = []
        for n in (1, 2, 3, None):
            rows = [(task, reason) for (variant, task, round_number), reason in translated
                    if arm == variant and (n is None or n == round_number)]
            accepted = len({task for task, _ in rows})
            equivalent = len({task for task, reason in rows if reason is None})
            cells.append(f"{accepted} / " + ("—" if summary["failure"] else str(equivalent)))
        lines.append("| " + " | ".join([arm, *cells]) + " |")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("summary", nargs="?", type=Path, default=Path(__file__).parent / "out/summary.json")
    args = parser.parse_args()
    summary = json.loads(args.summary.read_text(encoding="utf-8"))
    print("Ячейки показывают число задач с принятым / строго эквивалентным переводом.")
    print(table(summary))
    if summary["failure"]:
        print(summary["failure"], file=sys.stderr)
        raise SystemExit(1)
    controls = [row for row in summary["results"] if "label" in row]
    passed = sum(row["control_ok"] and row["text_reason"] is None for row in controls)
    print(f"Контрольные строки с ожидаемым результатом и экспортом: {passed}/{len(controls)}",
          file=sys.stderr)


if __name__ == "__main__":
    main()
