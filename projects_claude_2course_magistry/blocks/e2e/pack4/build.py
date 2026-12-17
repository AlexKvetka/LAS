"""Build the offline Kaggle upload from published TeX and local search."""

import ast
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent.parent
BASE = BLOCKS / "p45/shards_push/header"
PUSH = HERE / "push"
SLUG = "live-block4-stepfun"
MARKER = "\nP45_INPUTS = "
sys.path[:0] = [str(HERE.parent), str(BLOCKS / "p11"), str(BLOCKS / "p45")]

import live
import replay
from article import article_query, published_lines
from context import BODY_LIMIT
from p11 import digest

FORBIDDEN = re.compile(
    r"\b(?:ref_lean|ref_name|claim|lean_decl|lean_shape|why|verdict|correct_translation)\b"
    r"|inputs\.yaml"
)
THEOREM_TEXT = re.compile(r"\b(?:theorems?|lemmas?)\b", re.IGNORECASE)
PRIVATE = re.compile(r"/(?:home|Users|root|tmp)/|~/|\.env\b|(?:api[_-]?key|password)\s*[:=]", re.I)


def json_lines(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream]


def read_package(folder):
    template, tail = (folder / "kernel_script.py").read_text(encoding="utf-8").split(MARKER, 1)
    payload, entry = tail.split("\n", 1)
    call = ast.parse(payload, mode="eval").body
    return template, json.loads(ast.literal_eval(call.args[0])), entry


def unsafe(text):
    names = {name.rsplit(".", 1)[-1] for name in live.IDENTIFIERS.findall(text)}
    return bool(FORBIDDEN.search(text) or PRIVATE.search(text) or names & live.SOLVER_NAMES)


def selected_steps():
    lines = published_lines(live.ARTICLE.read_text(encoding="utf-8"))
    decisions = json.loads((HERE / "steps.json").read_text(encoding="utf-8"))
    ids = [f"{replay.DOC}/{step['id']}" for step in replay.steps()]
    if len(ids) != 84 or [row["step_id"] for row in decisions] != ids[:len(decisions)]:
        raise ValueError("Review must follow the fixed 84-step order")
    texts = {}
    for row in decisions:
        if set(row) == {"step_id", "fragments"}:
            texts[row["step_id"]] = article_query(lines, row["fragments"])
        elif set(row) != {"step_id", "reason"} or not row["reason"].strip():
            raise ValueError(f"Missing decision for {row['step_id']}")
    if not (0 < len(texts) <= 20 and (len(texts) == 20 or len(decisions) == len(ids))):
        raise ValueError("Review must reach 20 accepted steps or exhaust the 84 steps")
    if len(set(texts.values())) != len(texts):
        raise ValueError("Duplicate article queries")
    if len(texts) == 20 and decisions[-1]["step_id"] != next(reversed(texts)):
        raise ValueError("Review must stop at the twentieth accepted step")
    return texts


def live_contexts(texts):
    queries = [dict(step_id=step_id, text=text, symbols=[]) for step_id, text in texts.items()]
    results = live.run.command(live.SEARCH, queries)
    if [row["step_id"] for row in results] != list(texts):
        raise ValueError("Unexpected steps in local search output")
    return [(row["step_id"], texts[row["step_id"]], row.get("context", [])) for row in results]


def definition_names(entries):
    pending = {entry["name"] for _, _, context in entries for entry in context}
    definitions = set()
    with gzip.open(BLOCKS / "p11/corpus/out/decls.jsonl.gz", "rb") as stream:
        for line in stream:
            row = json.loads(line)
            name = row["name"]
            if name in pending:
                pending.remove(name)
                if not row["is_theorem"] and row["kind"] in {"def", "structure", "inductive", "opaque"}:
                    definitions.add(name)
                if not pending:
                    break
    if pending:
        raise ValueError(f"Search declarations missing from the Lean corpus: {sorted(pending)}")
    return definitions


def search_prompt(text, entries, definitions, stats):
    context = []
    for entry in entries:
        stats["search_entries"] += 1
        name, typ, doc = (entry[key] for key in ("name", "type", "docstring"))
        if name not in definitions or unsafe(f"{name}\n{typ}"):
            stats["entries_removed"] += 1
            continue
        if unsafe(doc) or THEOREM_TEXT.search(doc):
            stats["docstrings_removed"] += 1
            doc = ""
        item = dict(name=name, type=typ, docstring=doc)
        if (body := entry.get("body")) and not (unsafe(body) or THEOREM_TEXT.search(body)):
            stats["bodies_truncated"] += len(body) > BODY_LIMIT
            item["body"] = body[:BODY_LIMIT]
        context.append(item)
    return dict(docstring=text, context=context)


def build():
    template, baseline, entry = read_package(BASE)
    source = live_contexts(selected_steps())
    definitions = definition_names(source)
    stats = Counter(search_entries=0, entries_removed=0, docstrings_removed=0, bodies_truncated=0)
    contexts = {key: search_prompt(step, rows, definitions, stats) for key, step, rows in source}
    slots = sorted({row["task_id"] for row in baseline["prompts"]})
    seeds = {(row["task_id"], row["attempt"]): baseline["meta"]["seeds"][row["id"]]
             for row in baseline["prompts"]}
    if len(slots) != 20 or len(seeds) != 4 * len(slots):
        raise ValueError("Expected 20 P45 seed slots with four attempts each")
    prompts, live_seeds = [], {}
    for attempt in range(1, 5):
        for slot, (step_id, prompt) in zip(slots[:len(contexts)], contexts.items(), strict=True):
            attempt_id = f"{step_id}/stepfun-7b-a{attempt}"
            row = dict(id=attempt_id, task_id=step_id, attempt=attempt, arm="live", round=1)
            prompts.append(dict(row, prompt_id=digest(dict(row, prompt=prompt))))
            live_seeds[attempt_id] = seeds[slot, attempt]
    meta = dict(baseline["meta"], variant="live", seeds=live_seeds)
    payload = json.dumps(dict(prompts=prompts, meta=meta, contexts=contexts), separators=(",", ":"))
    script = f"{template}{MARKER}json.loads({payload!r})\n{entry}"
    metadata = json.loads((BASE / "kernel-metadata.json").read_text(encoding="utf-8"))
    metadata.update(id=f"[kaggle-user-4]/{SLUG}", title=SLUG)
    if unsafe(script) or unsafe(payload) or unsafe(json.dumps(metadata)):
        raise ValueError("Forbidden data in upload")
    PUSH.mkdir(exist_ok=True)
    (PUSH / "kernel_script.py").write_text(script, encoding="utf-8")
    (PUSH / "kernel-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(stats))


if __name__ == "__main__":
    build()
