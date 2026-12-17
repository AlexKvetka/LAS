"""Offline dev measurement for notation-augmented P38 BM25 queries."""
import argparse
from collections import Counter, defaultdict
from functools import cache
import json
from pathlib import Path
import random
import re
from statistics import mean, median
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / part) for part in ("p38", "notation")]
from p38 import DEFAULT_CHARS, load_index, make_pipeline, p27
from measure import COMMIT, latest, scan, source

K, SEED, REPLICATES = 20, 1, 2000
POSITIVE_MIN = 0.05
BUDGETS = {"graph": None, "graph_12000": DEFAULT_CHARS}
ARMS = ("A", "B", "C", "D", "E", "+")


def identifiers(names):
    escaped = "|".join(re.escape(n) for n in sorted(names, key=lambda n: (-len(n), n)))
    return re.compile(rf"(?<![\w'!?])(?:{escaped})(?![\w'!?])" if escaped else r"(?!)")


def aliases(name):
    return {name, name.rsplit(".", 1)[-1]}


def additions(found, description, gold):
    def render(pairs):
        return " ".join(" ".join(part for part in (name, kind) if part) for name, kind in pairs).strip()

    words = {name for name, _ in found["earlier"] if name and identifiers({name}).search(description)}
    earlier = [(name, kind) for name, kind in found["earlier"] if name in words]
    variables = latest(found["variables"])
    redact = identifiers(set().union(*(aliases(name) for name in gold)))
    return {
        "A": "",
        "B": render(variables),
        "C": render(latest(earlier + found["variables"])),
        "D": render((name, " ".join(redact.sub(" ", kind).split())) for name, kind in variables),
        "+": " ".join(sorted(gold)),
    }


def cohort(rows, physical, read_source=source):
    read_file = cache(read_source)
    candidates, counts = [], Counter()
    for row in rows.values():
        if row["kind"] != "theorem" or not p27.physical(row["module"]):
            continue
        name, path = row["name"], row.get("file")
        if not path:
            counts["missing_corpus_path"] += 1
        elif p27.file_is_test(path):  # Exact P15 pairs.py::split_of on the same dump.
            counts["test_file"] += 1
        else:
            doc = (row["docstring"] or "").strip()
            gold = set(row["type_deps"]) & physical
            if not doc:
                counts["empty_docstring"] += 1
            elif not gold:
                counts["empty_physical_gold"] += 1
            else:
                candidates.append((name, row["module"], path, doc, gold))
                counts["accepted"] += 1

    tasks, scanned = [], Counter()
    for name, module, path, doc, gold in sorted(candidates):
        text = read_file(path)
        found = None if text is None else scan(text, name)
        if found is None:
            scanned["source_file_missing" if text is None else "target_not_found_by_scan"] += 1
            continue
        description = p27.mask(doc).strip()
        tasks.append((name, module, description, gold, additions(found, description, gold)))
        scanned["accepted"] += 1
    return tasks, {key: p27.Counts(value).result() for key, value in (
        ("eligibility", counts), ("source_alignment", scanned))}


def bootstrap(pairs):
    by_module = defaultdict(list)
    for module, delta in pairs:
        by_module[module].append(delta)
    if not by_module:
        return {"tasks": 0, "modules": 0, "delta": None, "ci95": None}
    groups = list(by_module.values())
    sizes = p27.np.array([len(group) for group in groups])
    sums = p27.np.array([sum(group) for group in groups])
    rng = p27.np.random.default_rng(SEED)
    sampled = rng.integers(len(groups), size=(REPLICATES, len(groups)))
    draws = sums[sampled].sum(axis=1) / sizes[sampled].sum(axis=1)
    return {"tasks": int(sizes.sum()), "modules": len(groups), "delta": float(sums.sum() / sizes.sum()),
            "ci95": p27.np.quantile(draws, [0.025, 0.975]).tolist()}


def score(pipeline, name, query, gold):
    # P38's BM25 search accepts already masked text. Mask only the description.
    ranking, reason = pipeline.search([(name, query)], K)[0] if query else ([], "empty_text")
    result = {"top20": len(gold.intersection(ranking)) / len(gold)}
    for label, budget in BUDGETS.items():
        context = pipeline.context(name, ranking, budget, reason)
        names = {item["name"] for item in context["context"]}
        result[label] = (len(gold & names) / len(gold), len(names), context["counts"])
    return result


def leakage(tasks, arm):
    hits = [sum(bool(identifiers(aliases(n)).search(extra[arm] if arm else doc)) for n in gold)
            for _, _, doc, gold, extra in tasks]
    total_gold = sum(len(task[3]) for task in tasks)
    return {"tasks_with_hit": sum(hit > 0 for hit in hits), "gold_hits": sum(hits),
            "task_fraction": sum(hit > 0 for hit in hits) / len(tasks),
            "gold_fraction": sum(hits) / total_gold, "gold_total": total_gold}


def summarize(tasks, scores, arm):
    results = scores[arm]
    summary = {"recall_top20": mean(result["top20"] for result in results),
               "nonempty_fraction": mean(bool(task[4][arm]) for task in tasks)}
    for label in BUDGETS:
        recall, entries, stats = zip(*(result[label] for result in results))
        summary[label] = {"recall": mean(recall), "median_entries": median(entries),
                          "median_chars": median(s["characters"] for s in stats),
                          "counts": {stage: p27.Counts(
                              Counter(accepted=sum(s[stage]["accepted"] for s in stats))
                              + sum_counts(s[stage]["discarded"] for s in stats)).result()
                              for stage in ("query", "search", "graph", "context")}}
    if arm != "A":
        differences = [b["graph_12000"][0] - a["graph_12000"][0]
                       for a, b in zip(scores["A"], results, strict=True)]
        pairs = [(task[1], delta) for task, delta in zip(tasks, differences, strict=True)]
        summary["vs_base"] = {"all": bootstrap(pairs), "nonempty": bootstrap(
            pair for task, pair in zip(tasks, pairs, strict=True) if task[4][arm])}
    return summary


def sum_counts(items):
    result = Counter()
    for item in items:
        result.update(item)
    return result


def run(limit=None):
    start = monotonic()
    provenance = p27.corpus_info(p27.DUMP)
    if not provenance["matches_pairs"]:
        raise ValueError("P15 split equivalence requires the matching Lean dump")
    data = load_index()
    tasks, counts = cohort(data[0], data[3])
    available = len(tasks)
    if limit is not None and available > limit:
        tasks = sorted(random.Random(SEED).sample(tasks, limit), key=lambda task: task[0])
    if len({task[1] for task in tasks}) < 2:
        raise ValueError("Shuffled control requires at least two modules")
    counts["sampling"] = p27.Counts(accepted=len(tasks))
    if available > len(tasks):
        counts["sampling"]["limit"] = available - len(tasks)
    counts["sampling"] = counts["sampling"].result()
    print(f"Selected {len(tasks)}/{available} tasks in {monotonic() - start:.1f}s", flush=True)
    rng = random.Random(SEED)
    for task in tasks:
        donors = [other for other in tasks if other[1] != task[1]]
        task[4]["E"] = rng.choice(donors)[4]["B"]

    pipeline = make_pipeline(data, "bm25")
    scores = defaultdict(list)
    started = monotonic()
    for i, (name, _, doc, gold, extra) in enumerate(tasks, 1):
        by_addition = {}
        for arm in ARMS:
            add = extra[arm]
            if add not in by_addition:
                by_addition[add] = score(pipeline, name, f"{doc} {add}".strip(), gold)
            scores[arm].append(by_addition[add])
        if i % 30 == 0 or i == len(tasks):
            print(f"Scored {i}/{len(tasks)} in {monotonic() - started:.1f}s", flush=True)

    arms = {arm: summarize(tasks, scores, arm) for arm in ARMS}
    positive = arms["+"]["vs_base"]["all"]
    return {
        "provenance": {"dump": provenance, "notation_commit": COMMIT, "graph": "p38_lean_dump",
                       "ranker": "p38_bm25", "top_k": K, "max_chars": DEFAULT_CHARS,
                       "limit": limit, "seed": SEED, "bootstrap_replicates": REPLICATES},
        "counts": {**counts, "p38": data[5]},
        "modules": len({t[1] for t in tasks}),
        "leakage": {label: leakage(tasks, arm) for label, arm in (
            ("description", None), ("B", "B"), ("C", "C"), ("D", "D"))},
        "arms": arms,
        "positive_control": {"minimum_delta": POSITIVE_MIN, "valid": (
            positive["delta"] >= POSITIVE_MIN and positive["ci95"][0] > 0)},
        "seconds": {"scoring": monotonic() - started, "total": monotonic() - start},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, help="Sample at most this many aligned dev tasks with seed 1")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 2:
        parser.error("--limit must be at least 2")
    results = run(args.limit)
    output = HERE / "out" / "results.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{output.name}: positive control valid = {results['positive_control']['valid']}", flush=True)
    sys.exit(not results["positive_control"]["valid"])
