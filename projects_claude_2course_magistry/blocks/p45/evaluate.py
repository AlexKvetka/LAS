"""Prepare the P31 Lean and P28 CPU checks for P45, then report against P31."""

import argparse
from pathlib import Path
import runpy

from build import HERE, P31, SHARDS, VARIANTS, dev_tasks, p11, write_json

P31_EVAL = runpy.run_path(str(P31 / "evaluate.py"))
P28 = P31_EVAL["P28"]
BASELINES = ("empty", "gold")
DEFAULT_OUT = HERE / "out"


def prepare(answers_root, out):
    design = p11.read_json(SHARDS / "design.json")
    prompts = P31_EVAL["unique"](design["prompts"])
    observed, answers = [], {}
    for arm in VARIANTS:
        paths = [answers_root / subdir / "answers.jsonl" for subdir in (f"p45-{arm}", f"p45-{arm}".replace("_", "-"), arm)]
        path = next((path for path in paths if path.is_file()), None)
        if path is None:
            continue
        expected = {key: row for key, row in prompts.items() if row["arm"] == arm}
        raw = p11.read_jsonl(path)
        rows = p11.checked_answers(raw, expected)
        answers.update({key: row for key, row in rows.items() if row.get("output_tokens") is not None})
        for row in raw:
            key = row["id"]
            prompt = prompts[key]
            observed.append({**row, "task_id": prompt["task_id"], "attempt": prompt["attempt"],
                             "variant": arm})
    if not observed:
        raise ValueError(f"No P45 shard answers.jsonl found under {answers_root}")
    tasks = dev_tasks(p11.read_json(P31 / "context.json"))
    batch = p11.build_batch(1, tasks, prompts, answers)
    if batch["physlib_commit"] != design["physlib_commit"]:
        raise ValueError("Unexpected Physlib revision")
    strict = {k: batch[k] for k in ("physlib_commit", "answers_sha256")}
    strict["rows"] = p11.read_jsonl(P28 / "controls.jsonl") + batch["rows"]
    P31_EVAL["unique"](strict["rows"])
    strict["prelude"] = (P28 / "prelude.lean").read_text(encoding="utf-8")
    strict["batch_id"] = p11.digest(strict)

    out.mkdir(parents=True, exist_ok=True)
    P31_EVAL["write_packages"](out, batch, strict)
    for check in ("lean", "strict"):
        path = out / f"kaggle_{check}/kernel-metadata.json"
        slug = f"p45-eval-{check}"
        write_json(path, {**p11.read_json(path), "id": f"OWNER/{slug}", "title": slug})
    write_json(out / "lean_batch.json", batch)
    write_json(out / "strict_batch.json", strict)
    write_json(out / "observed.json", {"rows": observed, "tasks": [task.id for task in tasks]})
    print(f"Получено {len(answers)} из {len(observed)}, отброшено {len(observed) - len(answers)}, "
          f"запланировано {len(prompts)}, контролей P28 {len(strict['rows']) - len(batch['rows'])}.")


def report(out, lean_path=None, strict_path=None):
    if (out / "observed.json").is_file():
        observed = p11.read_json(out / "observed.json")
    else:
        observed = {"rows": [], "tasks": list(p11.read_json(P31 / "context.json"))}
    lean, strict = {}, {}
    if lean_path:
        batch = p11.read_json(out / "lean_batch.json")
        lean = p11.checked_results(p11.read_json(lean_path), batch, P31_EVAL["unique"](batch["rows"]))
    if strict_path:
        batch = p11.read_json(out / "strict_batch.json")
        strict = P31_EVAL["strict_results"](p11.read_json(strict_path), batch)
    base = P31 / "out"
    baseline = p11.read_json(base / "table.json")
    baseline_rows = [row for row in p11.read_json(base / "observed.json")["rows"]
                     if row["variant"] in BASELINES]
    lean.update({row["id"]: row for row in
                 p11.read_json(base / "run-p31-eval-lean/out/results.json")["results"]})
    strict.update({row["id"]: row for row in
                   p11.read_json(base / "run-p31-eval-strict/out/summary.json")["results"]})
    summarize = P31_EVAL["summarize"]
    summarize.__globals__["VARIANTS"] = BASELINES + VARIANTS
    table = {arm: baseline[arm] for arm in BASELINES}
    scored = summarize(baseline_rows + observed["rows"], observed["tasks"], lean, strict)
    table.update({arm: scored[arm] for arm in VARIANTS})
    out.mkdir(parents=True, exist_ok=True)
    write_json(out / "table.json", table)
    lines = [
        "| Вариант | Отпр./план | Получено | Отброшено | Принято Lean | Строго эквивалентно |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for variant, row in table.items():
        label = variant + (" (P31)" if variant in BASELINES else "")
        accepted = f"{row['accepted']}/{row['lean_checked']}" if row["lean_checked"] else "—"
        equivalent = f"{row['strict_equivalent']}/{row['strict_checked']}" if row["strict_checked"] else "—"
        lines.append(f"| {label} | {row['sent']}/{row['planned']} | {row['received']} | "
                     f"{row['discarded']} | {accepted} | {equivalent} |")
    markdown = "\n".join(lines) + "\n"
    (out / "table.md").write_text(markdown, encoding="utf-8")
    print(markdown, end="")
    return table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prepare").add_argument("answers", type=Path, nargs="?", default=HERE / "shards_out")
    reporting = commands.add_parser("report")
    reporting.add_argument("--lean", type=Path)
    reporting.add_argument("--p28", type=Path)
    options = parser.parse_args()
    out = options.out.resolve()
    if not out.is_relative_to(HERE):
        parser.error("Output must stay inside P45")
    if options.command == "prepare":
        prepare(options.answers, out)
    else:
        report(out, options.lean, options.p28)
