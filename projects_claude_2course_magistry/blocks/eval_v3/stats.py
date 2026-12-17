"""Eval v3 stats: per-variant counters, module-level bootstrap, usefulness journal.

Inputs (all optional but at least answers):
  out/answers/e3-<variant>/answers.jsonl  -- collected answers
  --lean <results.json>                   -- p11 lean checker results {results: [...]}
  --strict <summary.json>                 -- p28 strict summary {results: [...]}
  --physlib <dir>                         -- Physlib source root for the triviality flag

Bootstrap unit is the *module* (P49 tasks carry the `module` field), matching
the plan's "бутстрэп по модулям": task-level metric means are clustered by
module, modules are resampled with replacement (seeded, 10000 reps).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
import random
from statistics import mean
from pathlib import Path

from design import (ATTEMPTS, BOOTSTRAP_SEED, HERE, OUT, REPS, VARIANTS, load_tasks, modules_of,
                    p11, write_json)
from contexts import context_ids

METRICS = ("accepted", "strict", "input_tokens")


def bootstrap(values: list[float], draws: list[list[int]]) -> dict:
    if not values:
        return {"mean": None, "ci95": None, "units": 0}
    samples = sorted(mean(values[i] for i in draw) for draw in draws)
    ci = [samples[round(q * (len(samples) - 1))] for q in (0.025, 0.975)]
    return {"mean": mean(values), "ci95": ci, "units": len(values)}


def module_draws(modules: list[str], reps: int = REPS, seed: int = BOOTSTRAP_SEED):
    """Resample modules with replacement; a module keeps all its tasks."""
    rng = random.Random(seed)
    unique = sorted(set(modules))
    index = {module: [i for i, m in enumerate(modules) if m == module] for module in unique}
    return [[i for module in rng.choices(unique, k=len(unique)) for i in index[module]]
            for _ in range(reps)]


def summarize(answers_root: Path, tasks: list[dict], lean: dict | None, strict: dict | None,
              trivial: dict[str, bool] | None, variants: tuple[str, ...] = VARIANTS,
              reps: int = REPS) -> tuple[dict, list[dict]]:
    plan_rows = {row["id"]: row for row in p11.read_json(HERE / "shards" / "plan.json")}
    module_by_task = modules_of(tasks)
    result, journal = {}, []
    for variant in variants:
        path = answers_root / f"e3-{variant}" / "answers.jsonl"
        rows = p11.read_jsonl(path) if path.is_file() else []
        expected = [key for key, row in plan_rows.items() if row["arm"] == variant]
        observed = {row["id"]: row for row in rows}
        missing = [key for key in expected if key not in observed]
        if missing:
            raise ValueError(f"{variant}: {len(missing)} planned answers missing from {path}")
        if len(rows) != len(expected):
            raise ValueError(f"{variant}: unexpected extra answers in {path}")

        reasons = Counter()
        reasons.update(row.get("reason") or ("missing_output" if row.get("output_tokens") is None else None)
                       for row in rows)
        reasons.pop(None, None)
        by_task, attempts = defaultdict(lambda: defaultdict(list)), {}
        for row in rows:
            key, planned = row["id"], plan_rows[row["id"]]
            task_id = planned["task_id"]
            values = {}
            if row.get("input_tokens") is not None:
                values["input_tokens"] = row["input_tokens"]
            lean_row = (lean or {}).get(key)
            if lean_row:
                values["accepted"] = bool(lean_row["accepted"])
                if not lean_row["accepted"]:
                    reasons[f"lean:{lean_row['errors'][0]}"] += 1
            strict_row = (strict or {}).get(key)
            if strict_row:
                values["strict"] = strict_row.get("verdict") == "эквивалентно"
            attempts[key] = values
            for metric, value in values.items():
                by_task[task_id][metric].append(value)
            first_error = None
            if lean_row and not lean_row["accepted"] and lean_row["errors"]:
                first_error = lean_row["errors"][0]
            trivial_flag = None
            if trivial is not None:
                name = next(t["name"] for t in tasks if t["id"] == task_id)
                trivial_flag = trivial.get(name)
            journal.append({
                "attempt_id": key,
                "task_id": task_id,
                "module": module_by_task[task_id],
                "variant": variant,
                "round": planned["round"], "attempt": planned["attempt"],
                "context_ids": context_ids_from_plan(plan_rows, tasks, variant, task_id),
                "accepted": values.get("accepted"),
                "strict": values.get("strict"),
                "first_error": first_error,
                "first_error_category": (p11.parse_error(first_error)[0] if first_error else None),
                "trivial_reference": trivial_flag,
                "input_tokens": row.get("input_tokens"),
                "output_tokens": row.get("output_tokens"),
            })

        task_metrics = {task["id"]: {metric: mean(vals) if vals else None
                                     for metric, vals in by_task[task["id"]].items()}
                        for task in tasks}
        modules = [module_by_task[task["id"]] for task in tasks]
        draws = module_draws(modules, reps)
        result[variant] = {
            "planned": len(expected), "sent": len(rows),
            "received": sum(row.get("output_tokens") is not None for row in rows),
            "discarded": sum(bool(row.get("reason")) or row.get("output_tokens") is None
                              for row in rows),
            "discarded_by_reason": dict(reasons),
            "accepted": sum(1 for key in expected
                            if key in (lean or {}) and lean[key]["accepted"]),
            "lean_checked": sum(key in (lean or {}) for key in expected),
            "strict_equivalent": sum(1 for key in expected
                                     if key in (strict or {})
                                     and strict[key].get("verdict") == "эквивалентно"),
            "strict_checked": sum(key in (strict or {}) for key in expected),
            "discarded_first_error": dict(reasons),
            "triviality": _triviality_counts(journal, variant),
            "by_task": task_metrics,
            **{metric + "_bootstrap": bootstrap(
                [task_metrics[t][metric] for t in task_metrics if task_metrics[t][metric] is not None],
                draws)
               for metric in METRICS},
        }
        result[variant]["paired_vs_empty"] = _paired(result, attempts, plan_rows, tasks, variant, reps)
    return result, journal


def context_ids_from_plan(plan_rows: dict, tasks: list[dict], variant: str, task_id: str) -> list[str]:
    contexts = json.loads((OUT / f"contexts-{variant}.json").read_text(encoding="utf-8")) \
        if (OUT / f"contexts-{variant}.json").is_file() else None
    if contexts is None or task_id not in contexts:
        return []
    return context_ids(contexts[task_id])


def _triviality_counts(journal: list[dict], variant: str) -> dict:
    flags = [row["trivial_reference"] for row in journal if row["variant"] == variant]
    return {"flagged": sum(f is True for f in flags),
            "not_trivial": sum(f is False for f in flags),
            "unknown_no_source": sum(f is None for f in flags)}


def _paired(result: dict, attempts: dict, plan_rows: dict, tasks: list[dict], variant: str,
            reps: int = REPS) -> dict:
    paired = {}
    rng = random.Random(BOOTSTRAP_SEED + 1)
    for metric in METRICS:
        differences = []
        for key, values in attempts.items():
            planned = plan_rows[key]
            if planned["arm"] != variant:
                continue
            base_key = next((k for k, row in plan_rows.items()
                             if row["arm"] == "empty" and row["task_id"] == planned["task_id"]
                             and row["attempt"] == planned["attempt"]), None)
            baseline = attempts.get(base_key, {})
            if metric in values and metric in baseline:
                differences.append(values[metric] - baseline[metric])
        draws = [rng.choices(range(len(differences)), k=len(differences))
                 for _ in range(reps)] if differences else []
        paired[metric] = {**bootstrap(differences, draws), "pairs": len(differences)}
    return paired


def report(out: Path = OUT, answers_root: Path | None = None, lean_path: Path | None = None,
           strict_path: Path | None = None, physlib: Path | None = None) -> dict:
    tasks = load_tasks()
    answers_root = answers_root or out / "answers"
    lean = _lean_results(lean_path) if lean_path else None
    strict = _strict_results(strict_path) if strict_path else None
    trivial = None
    if physlib:
        from triviality import scan
        trivial = scan(physlib)
    table, journal = summarize(answers_root, tasks, lean, strict, trivial)
    write_json(out / "table.json", table)
    write_json(out / "journal.jsonl", journal)
    lines = ["| Вариант | Отпр./план | Получено | Отброшено | Принято Lean | Строго экв. | Тривиальные (из принятых) |",
             "|---|---:|---:|---:|---:|---:|---:|"]
    for variant, row in table.items():
        trivial_row = row["triviality"]
        lines.append(f"| {variant} | {row['sent']}/{row['planned']} | {row['received']} | "
                     f"{row['discarded']} | {row['accepted']}/{row['lean_checked']} | "
                     f"{row['strict_equivalent']}/{row['strict_checked']} | "
                     f"{trivial_row['flagged']} (+неизв. {trivial_row['unknown_no_source']}) |")
    markdown = "\n".join(lines) + "\n"
    (out / "table.md").write_text(markdown, encoding="utf-8")
    print(markdown, end="")
    return table


def _lean_results(path: Path) -> dict:
    data = p11.read_json(path)
    rows = data.get("results")
    if not isinstance(rows, list):
        raise ValueError(f"Not a p11 lean results.json: {path}")
    return p11.by_id(rows, {row["id"]: None for row in rows}, "lean result")


def _strict_results(path: Path) -> dict:
    data = p11.read_json(path)
    rows = data.get("results")
    if not isinstance(rows, list):
        raise ValueError(f"Not a p28 summary.json: {path}")
    return p11.by_id(rows, {row["id"]: None for row in rows}, "strict result")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--answers", type=Path, default=None)
    parser.add_argument("--lean", type=Path, default=None)
    parser.add_argument("--strict", type=Path, default=None)
    parser.add_argument("--physlib", type=Path, default=None, help="Physlib source root for triviality")
    args = parser.parse_args()
    report(args.out, args.answers, args.lean, args.strict, args.physlib)
