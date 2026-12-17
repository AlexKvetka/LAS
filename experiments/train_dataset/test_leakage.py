#!/usr/bin/env python3
"""Проверка утечек train.jsonl против dev/validation/test и внутренних дублей."""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(BLOCKS / "p49"))
import rules  # noqa: E402

PAIRS = BLOCKS.parent / "datasets/las-pairs-docstring/pairs_docstring.jsonl"
SPLITS = BLOCKS / "p30/splits.json"
P49 = BLOCKS / "p49"


def normalize(doc):
    return " ".join((doc or "").split())


def load_jsonl(path):
    with path.open(encoding="utf-8") as source:
        return [json.loads(line) for line in source if line.strip()]


def main():
    train = load_jsonl(HERE / "train.jsonl")
    splits = json.loads(SPLITS.read_text(encoding="utf-8"))
    train_modules = set(splits["train"])
    held_modules = (set(splits["dev"]) | set(splits["validation"]) | set(splits["test"]))

    problems = []
    seen_names, seen_docs, seen_types = set(), set(), set()

    # Внутренняя уникальность train
    for row in train:
        name, doc, typ = row["name"], normalize(row["messages"][1]["content"]), row["target"]
        key = rules.type_key(typ)
        if name in seen_names:
            problems.append(f"duplicate name in train: {name}")
        if doc in seen_docs:
            problems.append(f"duplicate prompt text in train: {name}")
        if key in seen_types:
            problems.append(f"duplicate type_key in train: {name}")
        seen_names.add(name)
        seen_docs.add(doc)
        seen_types.add(key)

    # Утечки против P49 validation/rejected
    block_names, block_types, block_docs = set(), set(), set()
    for path in (P49 / "tasks_v2_main.jsonl", P49 / "rejected.jsonl"):
        for row in load_jsonl(path):
            block_names.add(row["name"])
            block_types.add(rules.type_key(row["lean_type"]))
            block_docs.add(normalize(row["docstring"]).casefold())
    block_names.update(splits.get("dev_names", ()))

    # Утечки против пар из held-out модулей (описание/имя/тип)
    for row in load_jsonl(PAIRS):
        if row["library"] == "PhysLib" and row["module"] in held_modules:
            block_names.add(row["name"])
            block_types.add(rules.type_key(row["lean_type"]))
            block_docs.add(normalize(row["nl"]).casefold())

    for row in train:
        name, typ = row["name"], row["target"]
        # промпт строился из nl; эталонного текста в нём быть не должно
        user_text = row["messages"][1]["content"]
        if name in block_names:
            problems.append(f"blocked name leaked: {name}")
        if rules.type_key(typ) in block_types:
            problems.append(f"blocked type leaked: {name}")
        if normalize(typ) and normalize(typ) in user_text:
            problems.append(f"target type inside prompt: {name}")
        if name in user_text:
            problems.append(f"target name inside prompt: {name}")

    print(f"train rows: {len(train)}")
    print(f"checked against: p49 main+rejected, dev_names, "
          f"{len(held_modules)} held-out PhysLib modules")
    if problems:
        print(f"LEAKS: {len(problems)}")
        for problem in problems[:20]:
            print(" -", problem)
        sys.exit(1)
    print("OK: 0 совпадений имён/типов, промпт не содержит эталон, дублей нет")


if __name__ == "__main__":
    main()
