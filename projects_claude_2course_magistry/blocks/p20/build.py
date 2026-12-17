"""Build the offline P20 records and P19 report from frozen run artifacts."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re

from schema import nonempty, require, strings, validate

HERE = Path(__file__).resolve().parent
P11 = HERE.parent / "p11"
P28B = HERE.parent / "p28b/run-out/out"
UNKNOWN = re.compile(r"^(unknown (identifier|constant)|undeclared identifier)\b", re.I)
NAMES = re.compile(r"^invalid field\s+[`‘]", re.I)
TYPES = re.compile(r"\btype mismatch\b|^type expected|^function expected|"
                   r"^typeclass instance problem|^failed to synthesize|"
                   r"^invalid (field notation|coercion notation)", re.I)
BLOCKS = ("names", "types", "empty", "other", "meaning")


def read(path):
    data = path.read_text(encoding="utf-8")
    return [json.loads(line) for line in data.split("\n") if line.strip()] if path.suffix == ".jsonl" else json.loads(data)


def index(rows):
    result = {}
    for row in rows:
        key = row.get("id")
        require(nonempty(key) and key not in result, f"Empty or duplicate ID {key!r}")
        result[key] = row
    return result


def digest(obj):
    return hashlib.sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def round_data(folder, n):
    batch, results = (read(folder / name) for name in ("batch.json", "results.json"))
    rows, checks, prompts, answers = (
        index(data) for data in (batch["rows"], results["results"],
                                read(folder / "prompts.jsonl"), read(folder / "answers.jsonl")))
    require(rows and rows.keys() == checks.keys() == prompts.keys() == answers.keys(),
            f"Inconsistent attempt IDs in {folder}")
    require(batch["round"] == n and batch["batch_id"] == results["batch_id"]
            == digest({k: v for k, v in batch.items() if k != "batch_id"})
            and batch["answers_sha256"] == digest([answers[key] for key in rows])
            and results == read(folder / "checked.json"), f"Inconsistent batch in {folder}")
    for key, row in rows.items():
        p, a = prompts[key], answers[key]
        require(key == f"{p['arm']}-{p['task_id']}-r{n}-a{p['attempt']}"
                and p["round"] == n and p["prompt_id"] == a["prompt_id"]
                == digest({k: v for k, v in p.items() if k != "prompt_id"})
                and isinstance(a["lean_type"], str) and row["lean_type"] == a["lean_type"]
                and type(checks[key]["accepted"]) is bool and strings(checks[key]["errors"]),
                f"Inconsistent prompt, answer or Lean verdict for {key}")
    return batch["physlib_commit"], [(row, prompts[k], answers[k], checks[k]) for k, row in rows.items()]


def references(path, names):
    physlib, refs = set(), {}
    # The local dump stores Mathlib and Physlib. P11 retrieves only Physlib.
    with gzip.open(path, "rb") as stream:
        for line in stream:
            if b'"module":"Physlib' not in line:
                continue
            row = json.loads(line)
            if row["module"].startswith("Physlib"):
                name = row["name"]
                physlib.add(name)
                if name in names:
                    require(name not in refs, f"Duplicate declaration {name}")
                    refs[name] = row
    require(refs.keys() == names, f"Missing corpus references: {names - refs.keys()}")
    return physlib, refs


def source_step(row, key, evidence, kind):
    name, file = row["name"], row["file"]
    require(nonempty(name) and nonempty(file) and nonempty(key), "Empty source or step reference")
    source_id = f"source:{name}"
    return {"id": f"{source_id}/{key}", "source_id": source_id,
            "source": {"id": source_id, "file": file, "name": name, "evidence": evidence},
            "kind": kind, "attempts": []}


def verdict(attempt_id, kind, evidence, outcome, details):
    return {"id": f"{attempt_id}/{kind}", "attempt_id": attempt_id,
            "evidence": evidence, "outcome": outcome, "details": details}


def attempt(step, key, evidence, term, context=None, missing_deps=None, lean_errors=None,
            answer=None, lean=None, strict=None):
    answer = answer or {}
    require(nonempty(key) and ("reused_from" not in answer or nonempty(answer["reused_from"])),
            f"Empty attempt reference for {key!r}")
    aid = f"{step['id']}/{key}"
    base = evidence.rsplit("#", 1)[0].rsplit("/", 1)[0]
    return {"id": aid, "step_id": step["id"], "evidence": evidence, "term": term,
            "context": context, "missing_deps": missing_deps, "lean_errors": lean_errors or [],
            "usage": {f: answer.get(f) for f in ("input_tokens", "output_tokens")},
            "reused_from": f"{step['id']}/{answer['reused_from']}" if "reused_from" in answer else None,
            "lean": verdict(aid, "lean", f"{base}/results.json#{key}",
                            "accepted" if lean["accepted"] else "rejected", lean) if lean else None,
            "strict": verdict(aid, "strict", f"../p28b/run-out/out/summary.json#{key}",
                              strict["verdict"], strict) if strict else None,
            "judge": None}


def classify(a):
    if a["lean"]["outcome"] == "accepted":
        return None if a["strict"]["outcome"] == "эквивалентно" else "meaning"
    if not a["term"].strip():
        return "empty"
    if any(UNKNOWN.search(e) or NAMES.search(e) for e in a["lean_errors"]):
        return "names"
    return "types" if any(TYPES.search(e) for e in a["lean_errors"]) else "other"


def measure(attempts):
    blocks = Counter(a["block"] for a in attempts)
    unknown = [a for a in attempts if a["block"] is not None and a["unknown_name"]]
    return {"received": len(attempts), "accepted": blocks[None],
            "discarded": len(attempts) - blocks[None],
            "discarded_by_reason": {k: blocks[k] for k in BLOCKS},
            "search_gap": sum(a["block"] is not None and bool(a["missing_deps"]) for a in attempts),
            "unknown": len(unknown),
            "unknown_with_gap": sum(bool(a["missing_deps"]) for a in unknown)}


def collect(p11=P11, p28b=P28B):
    runs = [round_data(p11 / "runs/sf2" / f"round-{n}", n) for n in (1, 2, 3)]
    inputs = [x for _, rows in runs for x in rows]
    index(row for row, *_ in inputs)
    summary = read(p28b / "summary.json")
    require(nonempty(summary["batch_id"]) and summary["failure"] is None
            and {rev for rev, _ in runs} == {summary["physlib_commit"]}, "Inconsistent P28b run")
    strict = index(summary["results"])
    controls = index(read(p28b / "controls_text.jsonl"))
    for v in strict.values():
        require((v["reason"] is None and v["verdict"] == "эквивалентно")
                or (nonempty(v["reason"]) and v["verdict"] == "не установлено"),
                f"Inconsistent strict result for {v['id']}")
    require({k for k, v in strict.items() if "label" in v} == controls.keys()
            and strict.keys() - controls.keys() == {r["id"] for r, _, _, v in inputs if v["accepted"]},
            "Unmatched strict verdicts or control rows")
    physlib, refs = references(p11 / "corpus/out/decls.jsonl.gz", {r["name"] for r, *_ in inputs})
    steps, translations = {}, []
    for row, p, ans, lean in inputs:
        key, task, name = row["id"], p["task_id"], row["name"]
        ref, checked = refs[name], strict.get(key)
        require((ref["type"], ref["file"]) == (row["original"], row["file"]),
                f"Corpus mismatch for {key}")
        require(checked is None or all(checked.get(f) == obj.get(f) for f, obj in
                (("name", row), ("task_id", p), ("arm", p), ("reused_from", ans))),
                f"Inconsistent strict verdict for {key}")
        path = f"../p11/runs/sf2/round-{p['round']}"
        evidence = f"../p11/corpus/out/decls.jsonl.gz#{name}"
        step = steps.setdefault(task, source_step(row, task, evidence, "translation"))
        require(step["source"]["name"] == name, f"Conflicting task reference for {key}")
        deps = step.setdefault("physlib_type_deps", sorted(set(ref["type_deps"]) & physlib))
        context = [hit["name"] for hit in p["prompt"]["context"]]
        a = attempt(step, key, f"{path}/answers.jsonl#{key}", row["lean_type"], context,
                    sorted(set(deps) - set(context)), lean["errors"], ans, lean, checked)
        a.update(round=p["round"], arm=p["arm"], prompt_ref=f"{path}/prompts.jsonl#{p['prompt_id']}",
                 unknown_name=any(UNKNOWN.search(e) for e in a["lean_errors"]))
        a["block"] = classify(a)
        step["attempts"].append(a)
        translations.append(a)

    for step in steps.values():
        attempts = step["attempts"]
        if any(a["block"] is None for a in attempts):
            status, reason = "unproven", "Эквивалентность перевода установлена, доказательство шага не проверялось."
        elif any(a["block"] == "meaning" for a in attempts):
            status, reason = "abstain", "Lean принял перевод, эквивалентность не установлена."
        else:
            status, reason = "not_formalized", "Lean отклонил все переводы."
        step.update(status=status, reason=reason)

    for key, row in controls.items():
        v = strict[key]
        require((row["name"], row["label"]) == (v["name"], v["label"]), f"Control mismatch for {key}")
        evidence = f"../p11/corpus/out/decls.jsonl.gz#{row['name']}" if row["name"] in refs else (
            f"../p28b/run-out/out/controls_text.jsonl#name={row['name']}")
        step = source_step(row, key, evidence, "control")
        step.update(status="abstain", reason="Контроль строгой проверки, статус шага статьи неприменим.")
        step["attempts"].append(attempt(step, key, f"../p28b/run-out/out/controls_text.jsonl#{key}",
                                        row["lean_type"], strict=v))
        require(key not in steps, f"Duplicate step {key}")
        steps[key] = step
    records = list(steps.values())
    validate(records)
    return records, translations, summary


def report(records, attempts, strict):
    validate(records)
    groups = {"Все попытки": attempts, **{
        f"Раунд {n}": [a for a in attempts if a["round"] == n] for n in (1, 2, 3)},
        "Вызовы модели": [a for a in attempts if a["reused_from"] is None]}
    stats = {label: measure(rows) for label, rows in groups.items()}
    table, shares = [], []
    for label, s in stats.items():
        cells = [s["received"], s["accepted"], s["discarded"], s["search_gap"],
                 *s["discarded_by_reason"].values()]
        table.append("| " + " | ".join(map(str, [label, *cells])) + " |")
        k, n = s["unknown_with_gap"], s["unknown"]
        percent = f"{k / n:.1%}".replace(".", ",") if n else "—"
        shares.append(f"| {label} | {k} | {n} | {percent} |")

    controls = [v for v in strict["results"] if "label" in v]
    counts = Counter(v["reason"] for v in strict["results"])
    reasons = ", ".join(f"`{r}` — {counts[r]}" for r in sorted(counts.keys() - {None}))
    tokens = []
    for field, title in (("input_tokens", "вход"), ("output_tokens", "выход")):
        values = [a["usage"][field] for a in groups["Вызовы модели"]]
        known = [v for v in values if v is not None]
        tokens.append(f"{title}е учтено {sum(known)} токенов по {len(known)} из {len(values)} вызовов")
    return f"""# P20 и P19 — разбор сохранённых прогонов

`schema.py` проверяет записи и ссылки между источником, шагом, попыткой и вердиктом.
`build.py` сверяет артефакты StepFun по ID и контрольным суммам, связывает их со строгой
проверкой P28b и сохраняет {len(records)} записей в `steps.jsonl`.
В записи отдельно хранятся решение Lean, строгий вердикт P28b и поле судьи.
Вердиктов судьи в проанализированных данных нет.
На заглушках проверены поля и ссылки, классификация, сборка отчёта и отказ при
отсутствующем строгом вердикте для принятого Lean перевода.

## Отказы переводов

| Выборка | Получено | Принято строго | Отброшено | Пробел поиска | Имена | Типы | Пусто | Прочее | Смысл |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
{chr(10).join(table)}

Единица подсчёта — попытка. Строка «Вызовы модели» исключает переиспользованные ответы.
В графе «Смысл» Lean принял тип, а P28b не установил эквивалентность. Среди отклонённых Lean
сначала учитывается пустой ответ, затем диагностика имени, диагностика типа и прочие ошибки.
Отказ на проверке импликации в P28b после принятия типа учитывается в графе «Смысл».

«Пробел поиска» отмечает отброшенную попытку, если в сохранённом контексте отсутствовало
хотя бы одно объявление Physlib из `type_deps` эталона. Сравнивались полные имена из
всего контекста попытки и локального дампа. Эта графа пересекается с остальными рубриками.
Соответствие имён не измеряет достаточность контекста для альтернативных формулировок.

## Пробел контекста среди отказов с неизвестным именем

Учитывались диагностики `Unknown identifier`, `Unknown constant` и
`Undeclared identifier` в проверке перевода Lean. Ошибки проекций без такой
диагностики входят в рубрику «Имена», но не в знаменатель доли.

| Выборка | С пробелом | С неизвестным именем | Доля |
|---|---:|---:|---:|
{chr(10).join(shares)}

Это наблюдаемое пересечение признаков. Влияние пропуска объявления на ошибку не измерялось.

## Строгая проверка и расход

- В P28b с контрольными примерами получено {len(strict["results"])}, принято {counts[None]},
  отброшено {len(strict["results"]) - counts[None]} ({reasons}).
- Контрольные строки вынесены из таблиц переводов. Ожидаемый результат получен
  у {sum(v["control_ok"] for v in controls)} из {len(controls)}. Общий флаг
  `controls_pass` сохранённого прогона имеет значение `{str(strict["controls_pass"]).lower()}`.
  Проверка флага также учитывает размер панели мутаций.
- По сохранённым ответам модели на {", на ".join(tokens)}.

## Что не проверено

Модель, Lean и строгая проверка повторно не запускались. Доказательства шагов,
оценки отдельного судьи и эффект добавления пропущенных объявлений не проверялись.
Тестовая часть `pairs.json` не читалась.
"""


def main():
    records, attempts, strict = collect()
    markdown = report(records, attempts, strict)
    rows = "\n".join(json.dumps(r, ensure_ascii=False) for r in records) + "\n"
    (HERE / "steps.jsonl").write_text(rows, encoding="utf-8")
    (HERE / "REPORT.md").write_text(markdown, encoding="utf-8")
    print(json.dumps(measure(attempts), ensure_ascii=False))


if __name__ == "__main__":
    main()
