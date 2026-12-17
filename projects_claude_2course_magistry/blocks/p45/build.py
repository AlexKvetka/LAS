"""Build and audit the five P45 shards locally."""

import ast
from collections import Counter
import json
from pathlib import Path
from statistics import mean
import sys

HERE = Path(__file__).resolve().parent
P31 = HERE.parent / "p31"
SHARDS = HERE / "shards"
CORPUS = HERE.parent / "p11/corpus/out/decls.jsonl.gz"
sys.path.insert(0, str(HERE.parent / "p11"))

import p11
from stepfun import make

from context import BODY_LIMIT, SOURCE, USAGE_LIMIT, audit, enrich
from runtime import enrich_template

ATTEMPTS = 4
SEED = make.BASE_SEED
VARIANTS = ("header", "gold_header", "gold_body", "gold_usage", "gold_all")


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def dev_tasks(frozen):
    # The checked P31 dev batch contains the references without opening pairs.json.
    batch = p11.read_json(P31 / "out/lean_batch.json")
    if batch["physlib_commit"] != p11.PHYS_REV:
        raise ValueError("Unexpected P31 check revision")
    refs = {}
    for row in batch["rows"]:
        task_id = row["id"].split("-")[1]
        reference = p11.Task(task_id, row["name"], row["file"],
                             frozen[task_id]["gold"]["docstring"], row["original"])
        if refs.setdefault(task_id, reference) != reference:
            raise ValueError(f"Inconsistent P31 reference for {task_id}")
    if len(refs) != 20 or refs.keys() != frozen.keys():
        raise ValueError("Expected the original 20 P31 dev tasks")
    return [refs[task_id] for task_id in frozen]


class PromptText:
    def apply_chat_template(self, messages, **kwargs):
        return messages[-1]["content"]


def package(contexts, template, baseline, metadata):
    prompts = []
    for variant in VARIANTS:
        rows = []
        for row in baseline["prompts"]:
            task = row["task_id"]
            request = {**row, "id": f"p45-{task}-{variant}-a{row['attempt']}", "arm": variant}
            del request["prompt_id"]
            rows.append({**request, "prompt_id": p11.digest({**request, "prompt": contexts[task][variant]})})
        prompts.extend(rows)
        meta = {**baseline["meta"], "variant": variant, "seeds": {
            row["id"]: baseline["meta"]["seeds"][old["id"]]
            for row, old in zip(rows, baseline["prompts"])
        }}
        data = {"prompts": rows, "meta": meta, "contexts": {
            task: arms[variant] for task, arms in contexts.items()
        }}
        slug = f"p45-{variant}"
        dest = SHARDS / variant
        dest.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(data, ensure_ascii=True, separators=(",", ":"))
        (dest / "kernel_script.py").write_text(
            template + f"\nP45_INPUTS = json.loads({payload!r})\n\n"
            "if __name__ == '__main__':\n    run_shard(P45_INPUTS)\n", encoding="utf-8")
        write_json(dest / "kernel-metadata.json", {**metadata, "id": f"OWNER/{slug}", "title": slug})
    return prompts


def report(contexts, stats, render):
    lines = [
        "# P45 — контекст для StepFun-Formalizer-7B", "",
        "Объём контекста в символах измерен по отрисованным подсказкам для 20 задач. "
        "Из длины вычтен тот же промпт без контекста.", "",
        "| Вариант | Всего | Среднее | Минимум | Максимум | Нет тел | Обрезано тел | Нет примеров |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for variant in VARIANTS:
        sizes = []
        for arms in contexts.values():
            prompt = arms[variant]
            sizes.append(len(render(prompt)) - len(render({"context": [], "docstring": prompt["docstring"]})))
        b = ("body" in variant or variant == "gold_all")
        u = ("usage" in variant or variant == "gold_all")
        lines.append(f"| {variant} | {sum(sizes)} | {mean(sizes):.1f} | {min(sizes)} | {max(sizes)} | "
                     f"{stats['bodies_missing'] if b else '—'} | {stats['bodies_truncated'] if b else '—'} | "
                     f"{stats['usages_missing'] if u else '—'} |")
    lines.extend(["", f"Физических элементов gold с повторами между задачами — {stats['physical_entries']}. "
                  f"Файловые шапки без активных namespace/open — {stats.get('empty_headers', 0)}.",
                  f"Тела ограничены {BODY_LIMIT} символами. Для примера выбрана кратчайшая безопасная "
                  f"формулировка до {USAGE_LIMIT} символов с прямой зависимостью в типе, "
                  "вне файла цели. Совпадение типов проверяется по токенам Lean.",
                  f"Проверены 20 dev-задач × 5 вариантов. Нарушений — {stats['violations']}.", "",
                  "Генерация подготовлена локально. CPU-проверки Lean и P28 используют результаты генерации. "
                  "Сводка с готовыми empty и gold — [out/table.md](out/table.md)."])
    (HERE / "REPORT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


def build():
    baseline_path = P31 / "shards/gold"
    script = (baseline_path / "kernel_script.py").read_text(encoding="utf-8")
    template, payload = script.rsplit("\nP31_INPUTS = ", 1)
    call = ast.parse(payload.splitlines()[0], mode="eval").body
    baseline = json.loads(ast.literal_eval(call.args[0]))
    frozen = p11.read_json(P31 / "context.json")
    design = p11.read_json(P31 / "shards/design.json")
    if (p11.corpus_info(CORPUS)["sha256"] != design["corpus_sha256"]
            or (SOURCE / ".git/HEAD").read_text().strip() != design["physlib_commit"]):
        raise ValueError("Unexpected corpus or source revision")
    contexts, guard, stats = enrich(dev_tasks(frozen), frozen, CORPUS, SOURCE)
    template = enrich_template(template)
    namespace = {}
    exec(compile(template, str(baseline_path / "kernel_script.py"), "exec"), namespace)

    def render(prompt):
        return namespace["build_prompt"](PromptText(), prompt)

    violations = audit(contexts, guard, render)
    if violations:
        raise ValueError(f"{len(violations)} context violations: {violations}")
    prompts = package(contexts, template, baseline, p11.read_json(baseline_path / "kernel-metadata.json"))
    write_json(SHARDS / "context.json", contexts)
    write_json(SHARDS / "design.json", {**design, "prompts": prompts})
    report(contexts, {**stats, "violations": len(violations)}, render)
    print(json.dumps({**stats, "tasks_checked": len(contexts), "violations": len(violations),
                      "prompts_built": Counter(row["arm"] for row in prompts), "sent": 0}))


if __name__ == "__main__":
    build()
