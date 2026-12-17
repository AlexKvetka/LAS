"""Prepare the P28 CPU batch and analyze paired gold-minus-removal differences."""
import argparse
from collections import Counter, defaultdict
import math
from pathlib import Path
from statistics import mean

from build import HERE, P28, dev_tasks, p11, write_json
from p28.runtime import controls_pass

METRICS = ("strict", "accepted")
FEATURES = ("logprob_delta", "in_type", "distance", "frequency", "same_module")


def unique(rows):
    return p11.by_id(rows, {r["id"]: None for r in rows}, "row")


def strict_results(summary, batch):
    if (any(summary.get(k) != batch[k] for k in ("batch_id", "physlib_commit"))
            or not controls_pass(summary)):
        raise ValueError("P28 batch identity or controls failed")
    expected = unique(batch["rows"])
    results = p11.by_id(summary["results"], expected, "P28 result")
    if results.keys() != expected.keys() or any(
        row["verdict"] not in {"эквивалентно", "не установлено"}
        or (expected[key].get("label") and type(row.get("control_ok")) is not bool)
        for key, row in results.items()
    ):
        raise ValueError("Invalid or incomplete P28 results")
    return results


def prepare(design, ablation, baseline, out):
    drops, gold = unique(design["prompts"]), unique(design["baselines"])
    expected = {**drops, **gold}
    by_arm = [p11.read_jsonl(path) for path in (ablation, baseline)]
    rows = by_arm[0] + [r for r in by_arm[1] if r["id"] in gold]
    if any(r["id"] not in drops for r in by_arm[0]):
        raise ValueError("P29 answers contain unexpected IDs")
    answers = p11.checked_answers(rows, expected)
    tasks = [p11.Task(key, row["name"], row["file"], "", row["original"])
             for key, row in dev_tasks().items()]
    usable = {r["id"]: answers[r["id"]] for r in rows
              if r.get("output_tokens") is not None and r.get("reason") != "deadline" and r["lean_type"].strip()}
    batch = p11.build_batch(1, tasks, expected, usable)
    if batch["physlib_commit"] != design["physlib_commit"]:
        raise ValueError("Wrong Physlib revision")
    strict = {"physlib_commit": batch["physlib_commit"], "answers_sha256": batch["answers_sha256"],
              "rows": p11.read_jsonl(P28 / "controls.jsonl") + batch["rows"],
              "prelude": (P28 / "prelude.lean").read_text(encoding="utf-8")}
    unique(strict["rows"])
    strict["batch_id"] = p11.digest(strict)
    out.mkdir(parents=True, exist_ok=True)
    write_json(out / "observed.json", rows)
    write_json(out / "strict_batch.json", strict)
    cpu = out / "p28_cpu"
    cpu.mkdir(exist_ok=True)
    metadata = p11.read_json(P28 / "kaggle/kernel-metadata.json")
    write_json(cpu / "kernel-metadata.json", {**metadata, "id": "korol2000bc/p29-p28-cpu",
                                            "title": "P29 P28 CPU"})
    code = (P28 / "runtime.py").read_text(encoding="utf-8")
    (cpu / "kernel_script.py").write_text(
        code + f"\n\nif __name__ == '__main__':\n    kaggle_main(json.loads({p11.json_text(strict)!r}))\n",
        encoding="utf-8")
    counts = Counter(r["reason"] for r in rows if r.get("reason"))
    print(p11.json_text({"planned": len(expected), "sent": len(rows),
                         "received": sum(r.get("output_tokens") is not None for r in rows),
                         "discarded": sum(counts.values()), "discarded_by_reason": counts,
                         "cpu_candidates": len(usable), "controls": len(strict["rows"]) - len(usable)}))


def outcomes(row, result):
    if row.get("output_tokens") is None or row.get("reason") == "deadline":
        return None
    if not row["lean_type"].strip():
        return dict.fromkeys(METRICS, False)
    reason = result["reason"]
    if result["errors"].keys() & {"reference", "context"}:
        return None
    if reason in {"candidate_error", "invalid_candidate_term"}:
        return dict.fromkeys(METRICS, False)
    if not result["directions"]:
        return None
    return {"strict": result["verdict"] == "эквивалентно", "accepted": True}


def effects(design, observed, strict, scores):
    known = unique(design["prompts"] + design["baselines"])
    p11.checked_answers(observed, known)
    values = {r["id"]: outcomes(r, strict.get(r["id"])) for r in observed}
    expected = unique(design["scores"])
    logprob = {}
    for key, row in p11.by_id(scores, expected, "logprob").items():
        item = expected[key]
        if row["prompt_id"] != item["prompt_id"]:
            raise ValueError(f"Mismatched logprob prompt_id {key}")
        if row.get("reason"):
            continue
        if not math.isfinite(row["mean_logprob"]) or row["target_tokens"] < 1:
            raise ValueError(f"Invalid logprob for {key}")
        logprob[item["task_id"], item["arm"]] = (row["mean_logprob"], row["target_tokens"])

    groups = defaultdict(list)
    for row in design["prompts"]:
        groups[row["task_id"], row["arm"], row["element"]].append(row)
    table = []
    for (task, arm, element), rows in groups.items():
        pairs = [(values.get(r["baseline_id"]), values.get(r["id"])) for r in rows]
        deltas = [{k: a[k] - b[k] for k in METRICS} for a, b in pairs if a is not None and b is not None]
        gold, drop = logprob.get((task, "gold")), logprob.get((task, arm))
        if gold and drop and gold[1] != drop[1]:
            raise ValueError(f"Inconsistent target tokenization for {task}")
        table.append({"task_id": task, "element": element, "matched_attempts": len(deltas),
                      **{f"u_{k}": mean(d[k] for d in deltas) if deltas else None for k in METRICS},
                      "logprob_gold": gold[0] if gold else None, "logprob_drop": drop[0] if drop else None,
                      "logprob_delta": gold[0] - drop[0] if gold and drop else None,
                      **design["graph"][task][element]})
    return table


def correlation(rows, feature, metric, reps):
    import numpy as np
    from scipy.stats import rankdata

    def rho(x, y):
        if len(x) < 2 or np.ptp(x) == 0 or np.ptp(y) == 0:
            return None
        a, b = rankdata(x), rankdata(y)
        a -= a.mean()
        b -= b.mean()
        return float(np.clip((a @ b) / (np.linalg.norm(a) * np.linalg.norm(b)), -1, 1))

    data = defaultdict(list)
    for r in rows:
        if r["matched_attempts"] == 4 and r[feature] is not None:
            data[r["task_id"]].append((r[feature], r[metric]))
    groups = [np.asarray(v, dtype=float) for v in data.values()]
    point = rho(*np.concatenate(groups).T) if groups else None
    draws = []
    if point is not None and len(groups) >= 2:
        rng = np.random.default_rng(42)
        for draw in rng.integers(len(groups), size=(reps, len(groups))):
            value = rho(*np.concatenate([groups[i] for i in draw]).T)
            if value is not None:
                draws.append(value)
    return {"spearman": point, "ci95": np.quantile(draws, [.025, .975]).tolist() if draws else None,
            "tasks": len(groups), "elements": sum(map(len, groups)), "bootstrap_valid": len(draws)}


def report(design, out, p28_path, logprob_path, reps):
    batch = p11.read_json(out / "strict_batch.json")
    strict = strict_results(p11.read_json(p28_path), batch)
    rows = p11.read_json(out / "observed.json")
    scores = p11.read_jsonl(logprob_path)
    table = effects(design, rows, strict, scores)
    comparisons = {metric: {f: correlation(table, f, f"u_{metric}", reps) for f in FEATURES}
                   for metric in METRICS}
    for metrics in comparisons.values():
        result = metrics["logprob_delta"]
        result["passes_x2"] = result["spearman"] > 0 and result["ci95"][0] > 0 if result["ci95"] else None
    summary = {"coverage": {"elements": len(table), "matched_attempts": dict(Counter(
                   r["matched_attempts"] for r in table)), "lp_planned": len(design["scores"]),
                   "lp_sent": len(scores), "lp_received": sum("target_tokens" in r for r in scores),
                   "lp_discarded_by_reason": dict(Counter(r["reason"] for r in scores if r.get("reason")))},
               "correlations": comparisons, "elements": table}
    write_json(out / "table.json", summary)
    print(p11.json_text({"coverage": summary["coverage"], "correlations": comparisons}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE / "out")
    commands = parser.add_subparsers(dest="command", required=True)
    prep = commands.add_parser("prepare")
    prep.add_argument("ablation", type=Path)
    prep.add_argument("baseline", type=Path)
    reporting = commands.add_parser("report")
    reporting.add_argument("p28_summary", type=Path)
    reporting.add_argument("logprobs", type=Path)
    reporting.add_argument("--bootstrap", type=int, default=10000)
    args = parser.parse_args()
    design = p11.read_json(HERE / "design.json")
    if args.command == "prepare":
        prepare(design, args.ablation, args.baseline, args.out)
    else:
        if args.bootstrap < 1:
            parser.error("--bootstrap must be positive")
        report(design, args.out, args.p28_summary, args.logprobs, args.bootstrap)
