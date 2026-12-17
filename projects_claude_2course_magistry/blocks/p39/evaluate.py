"""Merge P31/P39 answers, prepare CPU checks, and report by retrieval variant."""

import argparse
from collections import Counter
import json
from pathlib import Path
import random
from statistics import mean
import sys
from tempfile import NamedTemporaryFile

from build import HERE, MODES, P31, p11

P28 = HERE.parent / "p28"
sys.path.insert(0, str(HERE.parent))
from p28.runtime import controls_pass


def p31_answers():
    paths = [p for p in sorted(P31.rglob("answers.jsonl"))
             if not any("probe" in part for part in p.relative_to(P31).parts)
             and (not p.with_name("meta.json").exists()
                  or p11.read_json(p.with_name("meta.json")).get("mode") == "full")]
    if len(paths) > 1:
        raise ValueError("Multiple P31 runs found. Select one with --p31")
    return next(iter(paths), None)


def prepare(path, out, baseline=None):
    designs = [p11.read_json(folder / "design.json") for folder in (P31, HERE)]
    if any(d["physlib_commit"] != p11.PHYS_REV or d["corpus_sha256"] != p11.PAIRS_DUMP
           for d in designs):
        raise ValueError("Unexpected Physlib revision or corpus")
    tasks = [p11.Task(f"d{i:02}", row["name"], row["file"], "", row["original"])
             for i, row in enumerate(p11.read_json(HERE.parent / "p15/dev.json"), 1)
             if row["split"] == "dev"]
    planned = [row for d in designs for row in d["prompts"]]
    prompts = p11.by_id(planned, {r["id"]: r for r in planned}, "prompt")
    observed = []
    checked = {}
    for source, design in zip((baseline, path), designs, strict=True):
        if source is not None:
            rows = p11.read_jsonl(source)
            checked.update(p11.checked_answers(rows, {r["id"]: r for r in design["prompts"]}))
            observed.extend(rows)
    lean = p11.build_batch(1, tasks, prompts, checked)
    controls = p11.read_jsonl(P28 / "controls.jsonl")
    strict = {k: lean[k] for k in ("physlib_commit", "answers_sha256")}
    strict["rows"] = controls + lean["rows"]
    strict["prelude"] = (P28 / "prelude.lean").read_text(encoding="utf-8")
    strict["batch_id"] = p11.digest(strict)
    frozen = json.dumps(strict, ensure_ascii=True, separators=(",", ":"))
    code = (P28 / "runtime.py").read_text(encoding="utf-8")
    p11.publish(out / "kaggle_p28/kernel_script.py",
                code + f"\n\nif __name__ == '__main__':\n    kaggle_main(json.loads({frozen!r}))\n")
    metadata = p11.read_json(P28 / "kaggle/kernel-metadata.json")
    p11.publish_json(out / "kaggle_p28/kernel-metadata.json",
                     {**metadata, "id": "korol2000bc/p39-p28", "title": "P39 strict CPU"})
    p11.write_checker_package(lean, out / "kaggle_lean", "korol2000bc/p39-lean", "P39 Lean CPU")
    p11.publish_json(out / "lean_batch.json", lean)
    p11.publish_json(out / "strict_batch.json", strict)
    p11.publish_json(out / "observed.json", {
        "tasks": [t.id for t in tasks], "planned": dict(Counter(r["arm"] for r in planned)),
        "rows": [{**row, **{k: prompts[row["id"]][k] for k in ("task_id", "arm")}} for row in observed],
    })
    print(json.dumps({"planned": len(planned), "sent": len(observed),
                      "received": sum(r.get("output_tokens") is not None for r in observed),
                      "discarded": dict(Counter(r["reason"] for r in observed if r.get("reason"))),
                      "controls": len(controls)}))


def strict_results(summary, batch):
    if (summary.get("failure") or any(summary.get(k) != batch[k] for k in ("batch_id", "physlib_commit"))):
        raise ValueError("P28 check failed or belongs to another batch")
    expected = {r["id"]: r for r in batch["rows"]}
    results = p11.by_id(summary["results"], expected, "P28 result")
    if (results.keys() != expected.keys()
            or any(type(results[k].get("control_ok")) is not bool for k, r in expected.items() if r.get("label"))
            or not controls_pass(summary)):
        raise ValueError("P28 check incomplete or controls failed")
    if any(r.get("verdict") not in {"эквивалентно", "не установлено"} for r in results.values()):
        raise ValueError("Unknown P28 verdict")
    return results


def score(group, tasks, values, draws):
    recorded = [(r["task_id"], values[r["id"]]) for r in group if r["id"] in values]
    by_task = {task: [value for key, value in recorded if key == task] for task in tasks}
    rates = {task: mean(v) for task, v in by_task.items() if v}
    means = []
    for draw in draws if rates else ():
        sample = [rates[t] for t in draw if t in rates]
        if sample:
            means.append(mean(sample))
    means.sort()
    bounds = [means[round(q * (len(means) - 1))] for q in (0.025, 0.975)] if means else None
    return {"count": sum(v for _, v in recorded), "checked": len(recorded), "by_task": rates,
            "mean": mean(rates.values()) if rates else None, "ci95": bounds}


def summarize(observed, lean, strict, reps=10_000):
    tasks, rows = observed["tasks"], observed["rows"]
    rng = random.Random(42)
    draws = [rng.choices(tasks, k=len(tasks)) for _ in range(reps)]
    accepted = {key: row["accepted"] for key, row in lean.items()}
    equivalent = {key: row["verdict"] == "эквивалентно" for key, row in strict.items()}
    table = {}
    for arm in sorted(observed["planned"], key=lambda arm: (arm in MODES, arm)):
        group = [r for r in rows if r["arm"] == arm]
        reasons = Counter(r["reason"] for r in group if r.get("reason"))
        table[arm] = {
            "planned": observed["planned"][arm], "sent": len(group),
            "received": sum(r.get("output_tokens") is not None for r in group),
            "discarded": sum(reasons.values()), "discarded_by_reason": dict(reasons),
            "accepted": score(group, tasks, accepted, draws),
            "strict_equivalent": score(group, tasks, equivalent, draws),
        }
    return table


def report(out, lean_path, strict_path):
    lean_batch = p11.read_json(out / "lean_batch.json")
    lean = p11.checked_results(p11.read_json(lean_path), lean_batch,
                               {r["id"]: r for r in lean_batch["rows"]}) if lean_path else {}
    strict = strict_results(p11.read_json(strict_path), p11.read_json(out / "strict_batch.json")) if strict_path else {}
    table = summarize(p11.read_json(out / "observed.json"), lean, strict)
    with NamedTemporaryFile(mode="w", dir=out, encoding="utf-8", delete=False) as stream:
        json.dump(table, stream, ensure_ascii=False, indent=2)
    Path(stream.name).replace(out / "table.json")

    def display(metric):
        interval = metric["ci95"]
        if interval is None:
            return "—"
        lo, hi = interval
        return f"{metric['count']}/{metric['checked']} · {metric['mean']:.1%} [{lo:.1%}, {hi:.1%}]"

    print("| Вариант | Отпр./план | Получено | Отброшено | Принято Lean [95%] | Строго эквивалентно [95%] |")
    print("|---|---:|---:|---:|---|---|")
    for arm, row in table.items():
        print(f"| {arm} | {row['sent']}/{row['planned']} | {row['received']} | {row['discarded']} | "
              f"{display(row['accepted'])} | {display(row['strict_equivalent'])} |")
    return table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE / "out")
    actions = parser.add_subparsers(dest="action", required=True)
    preparation = actions.add_parser("prepare")
    preparation.add_argument("answers", type=Path)
    preparation.add_argument("--p31", type=Path)
    reporting = actions.add_parser("report")
    reporting.add_argument("--lean", type=Path)
    reporting.add_argument("--p28", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    if not out.is_relative_to(HERE):
        parser.error("Output must stay inside P39")
    if args.action == "prepare":
        prepare(args.answers, out, args.p31 or p31_answers())
    else:
        report(out, args.lean, args.p28)
