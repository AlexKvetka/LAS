#!/usr/bin/env python3
"""T6: собрать train.jsonl для QLoRA-пилота. Рецепт — в README.md (зафиксирован до сборки)."""

import json
import random
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(BLOCKS / "p49"))
sys.path.insert(0, str(BLOCKS / "p11"))

import rules  # noqa: E402
from stepfun.kernel_template import build_prompt  # noqa: E402

PAIRS = BLOCKS.parent / "datasets/las-pairs-docstring/pairs_docstring.jsonl"
SPLITS = BLOCKS / "p30/splits.json"
P49 = BLOCKS / "p49"
PHYS_COMMIT = "6231fbba670fa335efaf285c327cf518cda59e40"
CONTEXT_FRACTION = 0.5
TOP_K = 20
MAX_CHARS = 12_000


class Messages:
    def apply_chat_template(self, messages, **_):
        self.value = messages
        return ""


def normalize(doc):
    return " ".join((doc or "").split())


def load_jsonl(path):
    with path.open(encoding="utf-8") as source:
        return [json.loads(line) for line in source if line.strip()]


def load_blocklist():
    """Имена, нормализованные описания и type_key типов из validation P49 и rejected."""
    names, types, docs = set(), set(), set()
    for path in (P49 / "tasks_v2_main.jsonl", P49 / "rejected.jsonl"):
        for row in load_jsonl(path):
            names.add(row["name"])
            types.add(rules.type_key(row["lean_type"]))
            docs.add(normalize(row["docstring"]).casefold())
    splits = json.loads(SPLITS.read_text(encoding="utf-8"))
    names.update(splits.get("dev_names", ()))
    return splits, names, types, docs


def build_declarations(rows):
    declarations = defaultdict(set)
    for row in rows:
        name = row["name"]
        declarations[name].add(name)
        declarations[name.rsplit(".", 1)[-1]].add(name)
    return declarations


def reject_reason(row, blocklist, declarations):
    names, types, docs = blocklist
    doc, typ, name = row["nl"], row["lean_type"], row["name"]
    if name in names or (doc and normalize(doc).casefold() in docs) or rules.type_key(typ) in types:
        return "dev_task"
    checks = (
        ("uninformative", lambda: rules.uninformative(doc)),
        ("declaration_reference", lambda: rules.refers_to_declaration(doc, name, declarations)),
        ("compound_lean_name", lambda: rules.compound_lean_name(doc)),
        ("short_description", lambda: rules.fewer_than_eight_words(doc)),
        ("no_assertion", lambda: rules.no_assertion(doc)),
        ("long_type", lambda: rules.long_type(typ)),
    )
    return next((label for label, test in checks if test()), None)


def select(rows, blocklist, declarations, seen_desc, seen_types, counters):
    accepted, rejected = [], []
    for row in sorted(rows, key=lambda r: (r["module"], r["name"])):
        counters["received"] += 1
        label = reject_reason(row, blocklist, declarations)
        norm = normalize(row["nl"])
        if not label and norm in seen_desc:
            label = "duplicate_description"
        if not label:
            key = rules.type_key(row["lean_type"])
            if key in seen_types:
                label = "near_duplicate"
        if label:
            counters["rejected_" + label] += 1
            rejected.append({**row, "reason": label})
        else:
            seen_desc.add(norm)
            seen_types[rules.type_key(row["lean_type"])] = row["name"]
            counters["accepted"] += 1
            accepted.append(row)
    return accepted, rejected


def make_context_pipeline():
    sys.path.insert(0, str(BLOCKS / "p38"))
    from p38 import load_index, make_pipeline
    from prepare import p27  # noqa: E402  (как в p38.py: p43/prepare.py реэкспортирует p27)

    mask = p27.mask

    pipeline = make_pipeline(load_index(), "bm25")
    return pipeline, mask


def context_for(pipeline, mask, name, nl, target_type):
    short = name.rsplit(".", 1)[-1]
    ranking, reason = pipeline.search([(name, mask(nl.strip()))], TOP_K)[0]
    result = pipeline.context(name, ranking, MAX_CHARS, reason)

    def safe(entry):
        other = entry["name"]
        doc = entry.get("docstring") or ""
        tt = target_type.strip()
        # целевая теорема и её алиасы (леммы равенств в её неймспейсе)
        if other == name or other.startswith(name + "."):
            return False
        if other.rsplit(".", 1)[-1] == short:
            return False
        # имя цели в имени/описании контекстной декларации
        if name in other or name in doc:
            return False
        # эталонный тип цели (как подстрока) в типе или описании контекста
        if tt and tt in entry["type"]:
            return False
        if tt and tt in doc:
            return False
        # короткое имя-алиас в бэктиках/тексте, если оно дистинктивное
        if rules.compound_token(short) and short in doc:
            return False
        return True

    return [entry for entry in result["context"] if safe(entry)]


def render(nl, context):
    collector = Messages()
    build_prompt(collector, {"docstring": nl, "context": context})
    return collector.value


def main():
    splits, block_names, block_types, block_docs = load_blocklist()
    train_modules = set(splits["train"])
    rows = load_jsonl(PAIRS)
    declarations = build_declarations(rows)

    phys = [r for r in rows if r["library"] == "PhysLib"
            and r["kind"] == "theorem" and r["module"] in train_modules]
    phys_counters = Counter()
    seen_desc, seen_types = set(), {}
    phys_ok, phys_rej = select(phys, (block_names, block_types, block_docs),
                               declarations, seen_desc, seen_types, phys_counters)

    target_math = len(phys_ok)
    math = [r for r in rows if r["library"] == "Mathlib" and r["kind"] == "theorem"]
    math_counters = Counter()
    # mathlib идёт тем же потоком дедупа: видит описания/типы принятых PhysLib
    math_ok, math_rej = select(math, (block_names, block_types, block_docs),
                               declarations, seen_desc, seen_types, math_counters)
    math_ok = math_ok[:target_math]

    combined = sorted(phys_ok + math_ok, key=lambda r: (r["library"], r["module"], r["name"]))
    with_context = set(random.Random(0).sample(
        [row["name"] for row in combined], int(len(combined) * CONTEXT_FRACTION)))

    pipeline = mask = None
    output, mode_counts = [], Counter()
    for row in combined:
        name, nl = row["name"], row["nl"]
        context, size = [], 0
        if name in with_context:
            if pipeline is None:
                pipeline, mask = make_context_pipeline()
            context = context_for(pipeline, mask, name, nl, row["lean_type"])
            size = sum(len(e["name"]) + len(e["type"]) + len(e.get("docstring") or "") for e in context)
        mode = "bm25" if name in with_context else "empty"
        messages = render(nl, context)
        user_text = messages[1]["content"]
        leaked = (name in user_text or (row["lean_type"].strip() and row["lean_type"].strip() in user_text))
        if leaked:
            context, size = [], 0  # страховка: контекст убран, строка не бракуется
            messages = render(nl, [])
        mode_counts[mode] += 1
        output.append({
            "id": f"t6:{row['library']}:{name}", "library": row["library"],
            "module": row["module"], "name": name, "context_mode": mode,
            "context_size": size, "messages": render(nl, context),
            "target": row["lean_type"],
        })

    out_path = HERE / "train.jsonl"
    with out_path.open("w", encoding="utf-8") as stream:
        for row in output:
            stream.write(json.dumps(row, ensure_ascii=False) + "\n")
    out_path.chmod(0o600)

    report = {
        "physlib_commit": PHYS_COMMIT,
        "physlib": dict(phys_counters),
        "mathlib": {**dict(math_counters), "capped_to": target_math},
        "context_modes": dict(mode_counts),
        "total_rows": len(output),
    }
    (HERE / "report_counters.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
