"""P46. Negative utility rho favors R24; positive rho favors its alternative."""
import argparse
from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import re

import numpy as np
from scipy.stats import rankdata

from build import BLOCKS, read
from kaggle.kernel_script import INPUTS, unpack


def joined(path, index):
    rows = {}
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            key = row["id"]
            if key in rows or key not in index or row["prompt_id"] != index[key]["prompt_id"]:
                raise ValueError(f"Unexpected ID, duplicate or prompt mismatch in {path}: {key}")
            rows[key] = row
    return rows


def attempts(blocks):
    root = blocks / "p31"
    design = read(root / "design.json")["prompts"]
    out, counts = defaultdict(dict), Counter()
    for arm in ("empty", "gold"):
        index = {r["id"]: r for r in design if r["arm"] == arm}
        rows = joined(root / "shards_out" / f"p31-{arm}" / "answers.jsonl", index)
        counts[f"{arm}_missing"] = len(index) - len(rows)
        for key, row in rows.items():
            if row.get("output_tokens") is None or row.get("reason") == "deadline":
                counts[f"{arm}_discarded"] += 1
                continue
            item = index[key]
            out[item["task_id"], arm][item["attempt"]] = row["lean_type"]
            counts[f"{arm}_accepted"] += 1
    return out, counts


def p29_scores(blocks):
    root = blocks / "p29"
    index = {r["id"]: r for r in read(root / "design.json")["scores"]}
    rows = joined(root / "logprob_out/logprobs.jsonl", index)
    out, counts = {}, Counter(missing=len(index) - len(rows))
    for key, row in rows.items():
        if reason := row.get("reason"):
            counts[reason] += 1
            continue
        val, size = row["mean_logprob"], row["target_tokens"]
        if not math.isfinite(val) or size < 1:
            raise ValueError(f"Invalid P29 score {key}")
        item = index[key]
        out[item["task_id"], item["arm"]] = val, size
        counts["accepted"] += 1
    return out, counts


def mention_pattern(name):
    chunks = re.findall(r"«[^»]*»|[^.]+", name)
    choices = "|".join(re.escape(".".join(chunks[i:])) for i in range(len(chunks)))
    return re.compile(rf"(?<![\w.?!'«])(?:{choices})(?![\w.?!'»])")


def outcomes(data, answers, logprobs):
    for i, row in enumerate(data["declarations"]):
        pattern = mention_pattern(row["name"])
        for task, arm, index in row["uses"]:
            if arm != "gold":
                continue
            empty, gold = (answers.get((task, a), {}) for a in ("empty", "gold"))
            seen = {a: int(bool(pattern.search(s))) for a, s in empty.items()}
            paired = seen.keys() & gold.keys()
            full, drop = (logprobs.get((task, a)) for a in ("gold", f"drop{index:02}"))
            if full and drop and full[1] != drop[1]:
                raise ValueError(f"P29 target length mismatch for {task}/{index}")
            yield {
                "id": i, "task": task, "library": row["library"],
                "empty": sum(seen.values()) / len(seen) if seen else None,
                "gold_gain": (sum(bool(pattern.search(gold[a])) - seen[a] for a in paired) / len(paired)
                              if paired else None),
                "p29_delta": full[0] - drop[0] if full and drop else None,
            }


def partial_spearman(values):
    ranked = np.array([rankdata(c) for c in values.T])
    x, y, length = ranked - ranked.mean(axis=1, keepdims=True)
    if length @ length:
        x = x - (x @ length) / (length @ length) * length
        y = y - (y @ length) / (length @ length) * length
    if min(np.linalg.norm(x), np.linalg.norm(y)) <= 1e-10:
        return None
    return float(np.clip((x @ y) / (np.linalg.norm(x) * np.linalg.norm(y)), -1, 1))


def bootstrap(groups, reps):
    if not groups:
        return None, None, 0
    point = partial_spearman(np.concatenate(groups))
    if point is None or len(groups) < 2:
        return point, None, 0
    rng = np.random.default_rng(46)
    draws = []
    for _ in range(reps):
        sample = np.concatenate([groups[i] for i in rng.integers(len(groups), size=len(groups))])
        if (rho := partial_spearman(sample)) is not None:
            draws.append(rho)
    # A CI from only the non-degenerate tail would be misleading.
    interval = np.percentile(draws, [2.5, 97.5]).tolist() if len(draws) >= 0.95 * reps else None
    return point, interval, len(draws)


def read_scores(folder, data, digest):
    meta = read(folder / "perplexity_meta.json")
    summary = read(folder / "perplexity_summary.json")
    if (meta["inputs_sha256"] != digest or any(meta.get(k) != v for k, v in data["meta"].items())
            or summary["status"] != "complete"):
        raise ValueError("Expected a completed run on the frozen P46 inputs")
    with (folder / "perplexities.jsonl").open(encoding="utf-8") as stream:
        records = [json.loads(line) for line in stream]
    scores = {r["id"]: r for r in records}
    if (len(scores) != len(records) or scores.keys() != set(range(len(data["declarations"])))
            or any(summary[k] != len(scores) for k in ("planned", "sent", "received"))
            or summary["discarded"] or summary["unsent"]):
        raise ValueError("Incomplete or inconsistent P46 scores")
    for row in scores.values():
        for key in ("name", "declaration"):
            value = row[key]
            if row.get("reason") or not math.isfinite(value["nll"]) or value["tokens"] < 1:
                raise ValueError(f"Invalid P46 score {row['id']}/{key}")
    return scores


def verdict(metric, interval):
    if metric != "empty" and interval:
        if interval[1] < 0:
            return "гипотеза пользователя"
        if interval[0] > 0:
            return "альтернатива"
    return None


def panels(rows, scores, reps):
    for library in ("Physlib", "Mathlib"):
        gold = [r for r in rows if r["library"] == library]
        for field in ("declaration", "name"):
            for metric in ("empty", "gold_gain", "p29_delta"):
                groups = defaultdict(list)
                for r in gold:
                    if r[metric] is not None:
                        score = scores[r["id"]][field]
                        groups[r["task"]].append((score["nll"], r[metric], score["tokens"]))
                rho, ci, valid = bootstrap([np.array(g) for g in groups.values()], reps)
                n = sum(map(len, groups.values()))
                result = {"library": library, "score": field, "metric": metric, "n": n,
                          "missing": len(gold) - n, "tasks": len(groups), "rho": rho,
                          "ci95": ci, "valid_bootstrap": valid, "bootstrap": reps}
                if favored := verdict(metric, ci):
                    result["favors"] = favored
                yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory with completed Kaggle outputs")
    parser.add_argument("--reps", type=int, default=2000)
    args = parser.parse_args()
    if args.reps < 1:
        parser.error("--reps must be positive")
    data, digest = unpack(INPUTS)
    scores = read_scores(args.output, data, digest)
    answers, a_counts = attempts(BLOCKS)
    logprobs, lp_counts = p29_scores(BLOCKS)
    rows = list(outcomes(data, answers, logprobs))
    print(json.dumps({"scored": len(scores), "occurrences": data["occurrences"],
                      "attempts": a_counts, "p29_logprob": lp_counts}, ensure_ascii=False))
    for row in panels(rows, scores, args.reps):
        print(json.dumps(row, ensure_ascii=False))


if __name__ == "__main__":
    main()
