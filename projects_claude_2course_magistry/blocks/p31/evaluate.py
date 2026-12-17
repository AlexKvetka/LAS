"""Prepare P11/P28 CPU kernels and report the P31 outcomes.

The strict kernel runs batches larger than 289 rows in separate Lean
invocations. It keeps diagnostics in part-* and combines results in summary.json.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from inspect import getsource
import json
from pathlib import Path
import random
from statistics import mean
from tempfile import TemporaryDirectory

from build import ATTEMPTS, HERE, SEED, SHARDS, VARIANTS, p11, write_json

P28 = HERE.parent / "p28"
P28B = HERE.parent / "p28b"
SHARDS_OUT = HERE / "shards_out"
STRICT_ROWS_PER_RUN = 289  # Size of the completed P28 run in Р15.

METRICS = ("accepted", "strict", "input_tokens")


def unique(rows):
    return p11.by_id(rows, {row["id"]: None for row in rows}, "row")


def run_strict_parts(run_part, summarize_parts, publish_summary, data, out, project, command,
                     modules=("Physlib",), env=None):
    """Run inside the strict kernel after restoring the cache once."""
    rows = data["rows"]
    results, controls_text = [], []
    failure = None
    for index in range(0, len(rows), STRICT_ROWS_PER_RUN):
        part_dir = out / f"part-{index // STRICT_ROWS_PER_RUN + 1:02d}"
        part = run_part({**data, "rows": rows[index:index + STRICT_ROWS_PER_RUN]},
                        part_dir, project, command, modules, env)
        results.extend(part["results"])
        if part["failure"]:
            failure = f"{part_dir.name}: {part['failure']}"
            break
        controls_text.append((part_dir / "controls_text.jsonl").read_bytes())
    text_path = out / "controls_text.jsonl"
    if failure:
        text_path.unlink(missing_ok=True)
    else:
        text_path.write_bytes(b"".join(controls_text))
    summary = summarize_parts(data, results, failure)
    publish_summary(out / "summary.json", summary)
    return summary


def write_packages(out, batch, strict):
    with TemporaryDirectory(dir=out) as temp:
        stage = Path(temp)
        lean_slug = "p31-eval-lean"
        p11.write_checker_package(batch, stage / "kaggle_lean", f"[kaggle-user-3]/{lean_slug}", lean_slug)
        strict_slug = "p31-eval-strict"
        package = stage / "kaggle_strict"
        package.mkdir()
        metadata = p11.read_json(P28B / "kaggle/kernel-metadata.json")
        metadata.update(id=f"[kaggle-user-3]/{strict_slug}", title=strict_slug)
        write_json(package / "kernel-metadata.json", metadata)
        code = (P28 / "runtime.py").read_text(encoding="utf-8")
        if len(strict["rows"]) > STRICT_ROWS_PER_RUN:
            code += (f"\n\nfrom functools import partial\n\nSTRICT_ROWS_PER_RUN = {STRICT_ROWS_PER_RUN}\n\n"
                     + getsource(run_strict_parts)
                     + "\n\nrun = partial(run_strict_parts, run, summarize, write_json)\n")
        frozen = json.dumps(strict, ensure_ascii=False, separators=(",", ":"))
        (package / "kernel_script.py").write_text(
            code + f"\n\nif __name__ == '__main__':\n    kaggle_main(json.loads({frozen!r}))\n",
            encoding="utf-8")
        for package in stage.iterdir():
            destination = out / package.name
            destination.mkdir(exist_ok=True)
            for path in package.iterdir():
                path.replace(destination / path.name)


def prepare(answers_root, out):
    design = p11.read_json(SHARDS / "design.json")
    prompts = unique(design["prompts"])
    rows, answers = [], {}
    for variant in VARIANTS:
        path = answers_root / f"p31-{variant.replace('_', '-')}" / "answers.jsonl"
        if not path.is_file():
            path = answers_root / variant / "answers.jsonl"
        if not path.is_file():
            continue
        shard_rows = p11.read_jsonl(path)
        shard_prompts = {key: row for key, row in prompts.items() if row["arm"] == variant}
        answers.update({key: row for key, row in p11.checked_answers(shard_rows, shard_prompts).items()
                        if row.get("output_tokens") is not None})
        rows.extend(shard_rows)
    if not rows:
        raise ValueError(f"No shard answers.jsonl found under {answers_root}")
    tasks, _ = p11.read_dev(p11.PAIRS)
    batch = p11.build_batch(1, tasks, prompts, answers)
    if batch["physlib_commit"] != design["physlib_commit"]:
        raise ValueError("Unexpected Physlib revision")
    strict = {k: batch[k] for k in ("physlib_commit", "answers_sha256")}
    strict["rows"] = p11.read_jsonl(P28 / "controls.jsonl") + batch["rows"]
    unique(strict["rows"])
    strict["prelude"] = (P28 / "prelude.lean").read_text(encoding="utf-8")
    strict["batch_id"] = p11.digest(strict)
    out.mkdir(parents=True, exist_ok=True)
    write_packages(out, batch, strict)
    write_json(out / "lean_batch.json", batch)
    write_json(out / "strict_batch.json", strict)
    observed = []
    for row in rows:
        prompt = prompts[row["id"]]
        observed.append({**row, "task_id": prompt["task_id"], "attempt": prompt["attempt"],
                         "variant": prompt["arm"]})
    write_json(out / "observed.json", {"rows": observed,
                     "tasks": [task.id for task in tasks]})
    print(f"Подготовлено {len(batch['rows'])} из {len(prompts)} попыток и "
          f"{len(strict['rows']) - len(batch['rows'])} контролей P28")


def strict_results(summary, batch):
    if (summary.get("failure") or any(summary.get(k) != batch[k]
                                      for k in ("batch_id", "physlib_commit"))):
        raise ValueError("P28 summary failed or belongs to a different batch")
    expected = unique(batch["rows"])
    results = p11.by_id(summary["results"], expected, "P28 result")
    if results.keys() != expected.keys():
        raise ValueError("Incomplete P28 summary")
    if any(row.get("verdict") not in {"эквивалентно", "не установлено"} for row in results.values()):
        raise ValueError("Unknown P28 verdict")
    false_accepts = [key for key, row in expected.items() if row.get("label") in {"corrupt", "other_true"}
                     and results[key]["verdict"] == "эквивалентно"]
    if false_accepts:
        raise ValueError(f"P28 accepted false controls: {', '.join(false_accepts)}")
    return results


def bootstrap(values, draws):
    if not values:
        return {"mean": None, "ci95": None, "tasks": 0}
    samples = sorted(mean(values[i] for i in draw) for draw in draws)
    ci = [samples[round(q * (len(samples) - 1))] for q in (0.025, 0.975)]
    return {"mean": mean(values), "ci95": ci, "tasks": len(values)}


def summarize(rows, tasks, lean, strict, reps=10000):
    groups = defaultdict(list)
    for row in rows:
        groups[row["variant"]].append(row)

    @lru_cache(maxsize=None)
    def draws(size):
        rng = random.Random(SEED)
        return [rng.choices(range(size), k=size) for _ in range(reps)] if size else []

    def estimate(values):
        point = [value for value in values if value is not None]
        return bootstrap(point, draws(len(point)))

    result = {}
    attempts = {}
    for variant in VARIANTS:
        group = groups[variant]
        by_task = defaultdict(lambda: defaultdict(list))
        reasons, discarded, lean_reasons, strict_reasons = Counter(), Counter(), Counter(), Counter()
        for row in group:
            key = row["id"]
            values = {}
            if row.get("reason"):
                reasons[row["reason"]] += 1
            if row.get("output_tokens") is None:
                discarded[row.get("reason") or "missing_output"] += 1
            if row.get("input_tokens") is not None:
                values["input_tokens"] = row["input_tokens"]
            if key in lean:
                accepted = lean[key]["accepted"]
                values["accepted"] = accepted
                if not accepted:
                    lean_reasons[lean[key]["errors"][0]] += 1
            if key in strict:
                equivalent = strict[key]["verdict"] == "эквивалентно"
                values["strict"] = equivalent
                if not equivalent:
                    strict_reasons[strict[key].get("reason") or "not_established"] += 1
            attempts[variant, row["task_id"], row["attempt"]] = values
            for metric, value in values.items():
                by_task[row["task_id"]][metric].append(value)
        task_metrics = {
            task: {metric: mean(by_task[task][metric]) if by_task[task][metric] else None
                   for metric in METRICS}
            for task in tasks
        }
        result[variant] = {
            "planned": ATTEMPTS * len(tasks), "sent": len(group),
            "received": sum(row.get("output_tokens") is not None for row in group),
            "discarded": sum(discarded.values()), "discarded_by_reason": dict(discarded),
            "answer_reasons": dict(reasons),
            "accepted": sum(row["id"] in lean and lean[row["id"]]["accepted"] for row in group),
            "lean_checked": sum(row["id"] in lean for row in group),
            "strict_equivalent": sum(row["id"] in strict and strict[row["id"]]["verdict"] == "эквивалентно"
                                     for row in group),
            "strict_checked": sum(row["id"] in strict for row in group),
            "tasks_with_accepted": sum(bool(task_metrics[task]["accepted"]) for task in tasks),
            "tasks_with_equivalent": sum(bool(task_metrics[task]["strict"]) for task in tasks),
            "lean_discarded_by_reason": dict(lean_reasons),
            "strict_discarded_by_reason": dict(strict_reasons),
            "by_task": task_metrics,
            **{metric + "_bootstrap": estimate(task_metrics[task][metric] for task in tasks)
               for metric in METRICS},
        }
    for variant in VARIANTS:
        paired = {}
        for metric in METRICS:
            differences = defaultdict(list)
            for task in tasks:
                for attempt in range(1, ATTEMPTS + 1):
                    treatment = attempts.get((variant, task, attempt), {})
                    baseline = attempts.get(("empty", task, attempt), {})
                    if metric in treatment and metric in baseline:
                        differences[task].append(treatment[metric] - baseline[metric])
            paired[metric] = {**estimate(mean(values) for values in differences.values()),
                              "pairs": sum(map(len, differences.values()))}
        result[variant]["paired_vs_empty"] = paired
    return result


def report(out, lean_path, strict_path):
    observed = p11.read_json(out / "observed.json")
    batch = p11.read_json(out / "lean_batch.json")
    lean = (p11.checked_results(p11.read_json(lean_path), batch, unique(batch["rows"]))
            if lean_path else {})
    strict = {}
    lines = []
    if strict_path:
        strict_batch = p11.read_json(out / "strict_batch.json")
        strict = strict_results(p11.read_json(strict_path), strict_batch)
        controls = [strict[row["id"]] for row in strict_batch["rows"] if row.get("label")]
        inapplicable = sum(row.get("reason") == "mutation_inapplicable" for row in controls)
        unchecked = sum(row.get("control_ok") is not True and row.get("reason") != "mutation_inapplicable"
                        for row in controls)
        lines.extend([f"Контроли P28: не проверилось {unchecked} из {len(controls) - inapplicable} "
                      f"применимых, неприменимых мутаций {inapplicable}, ложных приёмов 0.", ""])
    table = summarize(observed["rows"], observed["tasks"], lean, strict)
    write_json(out / "table.json", table)

    def display(stats, scale):
        if stats["mean"] is None:
            return "—"
        low, high = stats["ci95"]
        return f"{scale * stats['mean']:.1f} [{scale * low:.1f}, {scale * high:.1f}]"

    lines.extend([
        "| Вариант | Отпр./план | Получено | Отброшено | Принято Lean, n/N и % [95%] | "
        "Строго эквивалентно, n/N и % [95%] | Задач с принятым / эквивалентным | Токены [95%] |",
        "|---|---:|---:|---:|---|---|---|---|",
    ])
    for variant, row in table.items():
        accepted = display(row["accepted_bootstrap"], 100)
        equivalent = display(row["strict_bootstrap"], 100)
        tokens = display(row["input_tokens_bootstrap"], 1)
        status = ""
        if not row["sent"]:
            status = " (нет данных)"
        elif row["received"] < row["planned"]:
            status = " (неполный)"
        tasks_lean = row["tasks_with_accepted"] if row["lean_checked"] else "—"
        tasks_strict = row["tasks_with_equivalent"] if row["strict_checked"] else "—"
        lines.append(f"| {variant}{status} | {row['sent']}/{row['planned']} | "
                     f"{row['received']} | {row['discarded']} | "
                     f"{row['accepted']}/{row['lean_checked']} · {accepted} | "
                     f"{row['strict_equivalent']}/{row['strict_checked']} · {equivalent} | "
                     f"{tasks_lean} / {tasks_strict} | {tokens} |")
    lines.extend(["", "Парные разности по совпавшим попыткам. 95% интервалы бутстрэпа по задачам.", "",
                  "| Вариант − empty | Δ Lean, п.п. [95%] | Δ P28, п.п. [95%] | Δ токены [95%] |",
                  "|---|---:|---:|---:|"])
    for variant, row in table.items():
        if variant == "empty":
            continue
        cells = []
        for metric in METRICS:
            stats = row["paired_vs_empty"][metric]
            cells.append(f"{display(stats, 1 if metric == 'input_tokens' else 100)}"
                         f" (задач {stats['tasks']}, пар {stats['pairs']})")
        lines.append(f"| {variant} | {' | '.join(cells)} |")
    markdown = "\n".join(lines) + "\n"
    (out / "table.md").write_text(markdown, encoding="utf-8")
    print(markdown, end="")
    return table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE / "out")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prepare").add_argument(
        "answers", type=Path, nargs="?", default=SHARDS_OUT,
        help="Directory containing p31-<hyphenated-variant>/answers.jsonl or <variant>/answers.jsonl")
    reporting = commands.add_parser("report")
    reporting.add_argument("--lean", type=Path)
    reporting.add_argument("--p28", type=Path)
    options = parser.parse_args()
    if options.command == "prepare":
        prepare(options.answers, options.out)
    else:
        report(options.out, options.lean, options.p28)
