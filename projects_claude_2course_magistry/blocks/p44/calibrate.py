import argparse
import json
import math
from pathlib import Path

from jsonl import LABELS, counts, read_rows
from judge import valid_verdict

MAX_MISSED_CORRUPTION = 0.10
MAX_FALSE_REJECTION = 0.20
Z_95 = 1.959963984540054


def rate(events, total):
    result = {"events": events, "total": total, "rate": None, "wilson_95": None}
    if total:
        p = events / total
        z2 = Z_95 ** 2
        denominator = 1 + z2 / total
        center = (p + z2 / (2 * total)) / denominator
        radius = Z_95 * math.sqrt(p * (1 - p) / total + z2 / (4 * total ** 2)) / denominator
        result.update(rate=p, wilson_95=[0.0 if events == 0 else center - radius,
                                         1.0 if events == total else center + radius])
    return result


def valid_label(row):
    return isinstance(row.get("label"), str) and row["label"] in LABELS


def calibrate(verdict_path, label_path):
    verdicts, verdict_dropped = read_rows(verdict_path, valid_verdict)
    labels, label_dropped = read_rows(label_path, valid_label)
    matched = verdicts.keys() & labels.keys()
    for extra, dropped, reason in (
        (verdicts.keys() - matched, verdict_dropped, "missing_label"),
        (labels.keys() - matched, label_dropped, "missing_verdict"),
    ):
        if extra:
            dropped[reason] += len(extra)

    same, corrupt, other, missed, rejected, unsure, other_same = (0,) * 7
    for key in matched:
        verdict = verdicts[key]["verdict"]
        unsure += verdict == "unsure"
        if labels[key]["label"] == "same":
            same += 1
            rejected += verdict == "different"
        elif labels[key]["label"] == "corrupt":
            corrupt += 1
            missed += verdict == "same"
        else:
            other += 1
            other_same += verdict == "same"

    missed_rate, rejected_rate = rate(missed, corrupt), rate(rejected, same)
    passed = None
    if same and corrupt and not (label_dropped or verdict_dropped):
        passed = (missed_rate["wilson_95"][1] <= MAX_MISSED_CORRUPTION
                  and rejected_rate["wilson_95"][1] <= MAX_FALSE_REJECTION)
    return {
        "verdicts": counts(len(matched), verdict_dropped),
        "labels": counts(len(matched), label_dropped),
        "missed_corruption": missed_rate,
        "false_rejection": rejected_rate,
        "unsure": rate(unsure, len(matched)),
        "other_true_called_same": rate(other_same, other),
        "thresholds": {"missed_corruption_upper": MAX_MISSED_CORRUPTION,
                       "false_rejection_upper": MAX_FALSE_REJECTION},
        "passed": passed,
    }


def main():
    parser = argparse.ArgumentParser(description="Calibrate model verdicts against control labels")
    parser.add_argument("verdicts", type=Path)
    parser.add_argument("labels", type=Path, help="JSONL with id and label, or controls JSONL")
    args = parser.parse_args()
    print(json.dumps(calibrate(args.verdicts, args.labels), indent=2))


if __name__ == "__main__":
    main()
