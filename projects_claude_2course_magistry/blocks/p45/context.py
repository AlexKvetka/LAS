"""Extract P45 context from the frozen corpus and read-only Lean sources."""

from collections import defaultdict
from functools import lru_cache
import gzip
import json
from pathlib import Path
import re

from stepfun.kernel_template import COMMENT_DELIMITER, TOKEN, top_level_tokens

SOURCE = Path("/tmp/claude-1000/s/298474480101/scratchpad/physlib_src")
PHYS = ("Physlib/", "PhyslibAlpha/", "QuantumInfo/")
BODY_LIMIT = 1500
USAGE_LIMIT = 500
IDENT = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
DECL = re.compile(r"(?:private |protected |noncomputable |unsafe |partial |local )*"
                  r"(def|abbrev|opaque|instance|class|structure|inductive|theorem|lemma)\s+"
                  rf"({IDENT})")
# Lean file commands start at column one. These starts can continue a command.
COMMAND = re.compile(r"(?m)^(?!deriving\b|where\b)[^\s|,()\[\]{}⟩]")
OPEN_NAME = rf"(?!(?:in|namespace|section|end|theorem|lemma|def|abbrev|instance|where)\b){IDENT}"
OPEN = re.compile(rf"open(?: scoped)?(?: {OPEN_NAME})+(?: \((?:{OPEN_NAME} ?)+\))?")


def mask_comments(text):
    """Blank Lean comments while retaining offsets, newlines and quoted text."""
    parts, cursor, offset = [], 0, 0
    while match := TOKEN.search(text, offset):
        token = match[0]
        offset = match.end()
        if token != "/-" and not token.startswith("--"):
            continue
        end = match.end()
        if token == "/-":
            depth = 1
            for delimiter in COMMENT_DELIMITER.finditer(text, end):
                depth += 1 if delimiter[0] == "/-" else -1
                if not depth:
                    end = delimiter.end()
                    break
            else:
                raise ValueError("Unclosed Lean comment")
        parts.extend((text[cursor:match.start()], re.sub(r"[^\n]", " ", text[match.start():end])))
        cursor = offset = end
    return "".join(parts) + text[cursor:]


def normalized(text):
    return " ".join(text.split())


def lean_key(text):
    return tuple(m[0] for m in TOKEN.finditer(text) if not m[0].startswith("--"))


class LeanFile:
    def __init__(self, text):
        self.text = text
        self.masked = mask_comments(text)
        self.lines = [0, *(m.end() for m in re.finditer("\n", text))]
        self.starts = [m.start() for m in COMMAND.finditer(self.masked)] + [len(text)]

    def declaration(self, row):
        if not row["line"] or not 1 <= row["line"] <= len(self.lines):
            return None
        anchor = self.lines[row["line"] - 1]
        name = row["name"]
        for start, end in zip(self.starts, self.starts[1:]):
            if end <= anchor:
                continue
            if start < anchor and not self.masked[anchor:end].strip():
                continue
            match = DECL.match(self.masked, start)
            if not match:
                command = normalized(self.masked[start:end])
                if start >= anchor and not (command.startswith("@[")
                                            or command.endswith(" in") and OPEN.fullmatch(command[:-3])):
                    break
                continue
            short = match[2].removeprefix("_root_.")
            parent = name.rsplit(".", 1)[0]
            direct = name == short or name.endswith("." + short)
            field = (start < anchor and match[1] in {"structure", "class", "inductive"}
                     and (parent == short or parent.endswith("." + short))
                     and re.match(rf"\s*\|?\s*{re.escape(name.rsplit('.', 1)[-1])}\s*:",
                                  self.masked[anchor:end]))
            if not (direct or field):
                break
            stop = start + len(self.masked[start:end].rstrip())
            return start, stop
        return None

    def header(self, target):
        scopes, local_opens = [[]], []
        for start in self.starts:
            if start >= target:
                break
            line = normalized(self.masked[start:].split("\n", 1)[0])
            if re.fullmatch(rf"namespace {IDENT}", line):
                scopes.append([line])
            elif re.fullmatch(rf"(?:(?:public |noncomputable )?section)(?: {IDENT})?", line):
                scopes.append([])
            elif re.fullmatch(rf"end(?: {IDENT})?", line) and len(scopes) > 1:
                scopes.pop()
            if OPEN.fullmatch(line):
                scopes[-1].append(line)
            if line.endswith(" in") and OPEN.fullmatch(line[:-3]):
                local_opens.append(line)
            elif not line.startswith("@["):
                local_opens.clear()
        return [line for scope in scopes for line in scope] + local_opens


def corpus_rows(path, needed):
    found, usages = {}, defaultdict(list)
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            if row["name"] in needed:
                found[row["name"]] = row
            if not row["is_theorem"] or not row["file"] or not row["type"]:
                continue
            deps = needed.intersection(row["type_deps"] or ())
            if deps and len(row["name"]) + 3 + len(row["type"]) <= USAGE_LIMIT:
                for dep in deps:
                    usages[dep].append(row)
    return found, usages


class Guard:
    def __init__(self, targets):
        self.names = re.compile(r"(?<![\w'])(" + "|".join(sorted({
            re.escape(name) for row, _, _, _ in targets
            for name in (row["name"], row["name"].rsplit(".", 1)[-1])
        })) + r")(?![\w'])")
        self.types = set()
        self.payloads = set()
        for row, original, doc, source in targets:
            self.types.update(lean_key(t) for t in (row["type"], original))
            statement, proof = split_theorem(source)
            signature = statement[DECL.match(statement).end():]
            self.payloads.update(normalized(t) for t in (doc, row["docstring"] or "", source, proof))
            self.payloads.update(" ".join(lean_key(t)) for t in
                                 (signature, proof, normalized(proof).removeprefix("by ")))
        self.payloads.update(" ".join(t) for t in self.types)
        self.payloads.discard("")

    def unsafe(self, text):
        flat = normalized(text)
        tokens = " ".join(lean_key(text))
        return bool(self.names.search(text) or any(
            p in flat or p in tokens for p in self.payloads))


def split_theorem(source):
    code = mask_comments(source)
    for match in top_level_tokens(code):
        if match[0] == ":=":
            return code[:match.start()], code[match.end():]
    raise ValueError("Cannot separate target theorem from proof")


def enrich(tasks, frozen, corpus, source):
    names = {entry["name"] for task in tasks for entry in frozen[task.id]["gold"]["context"]}
    rows, usages = corpus_rows(corpus, names | {task.name for task in tasks})

    @lru_cache(maxsize=None)
    def lean_file(file):
        path = (source / file).resolve()
        if not path.is_relative_to(source.resolve()) or path.suffix != ".lean":
            raise ValueError(f"Invalid Lean source path: {file}")
        return LeanFile(path.read_text(encoding="utf-8"))

    targets, headers = [], {}
    for task in tasks:
        row = rows[task.name]
        if row["file"] != task.file:
            raise ValueError(f"Target file mismatch for {task.id}")
        file = lean_file(row["file"])
        span = file.declaration(row)
        if not span:
            raise ValueError(f"No source theorem found for {task.id}: {task.name}")
        start, end = span
        targets.append((row, task.original, task.docstring, file.text[start:end]))
        headers[task.id] = file.header(start)
    guard = Guard(targets)
    contexts, stats = {}, defaultdict(int)
    for task in tasks:
        gold = frozen[task.id]["gold"]
        header = headers[task.id]
        if not header:
            stats["empty_headers"] += 1
        body, usage, both = [], [], []
        for entry in gold["context"]:
            row = rows[entry["name"]]
            extras = {}
            if row["file"] and row["file"].startswith(PHYS):
                stats["physical_entries"] += 1
                file = lean_file(row["file"])
                span = file.declaration(row)
                if span:
                    start, end = span
                    definition = file.text[start:end]
                    if not guard.unsafe(definition):
                        stats["bodies_truncated"] += len(definition) > BODY_LIMIT
                        extras["body"] = definition[:BODY_LIMIT]
                examples = sorted(usages[entry["name"]],
                                  key=lambda r: (len(r["name"]) + len(r["type"]), r["name"]))
                for example in examples:
                    formula = example["name"] + " : " + example["type"]
                    if (example["file"] != task.file and example["module"] != rows[task.name]["module"]
                            and lean_key(example["type"]) not in guard.types
                            and not guard.unsafe(formula)):
                        extras["usage"] = formula
                        break
                stats["bodies_missing"] += "body" not in extras
                stats["usages_missing"] += "usage" not in extras
            body.append(dict(entry, **{k: v for k, v in extras.items() if k == "body"}))
            usage.append(dict(entry, **{k: v for k, v in extras.items() if k == "usage"}))
            both.append(dict(entry, **extras))
        contexts[task.id] = {
            "header": {**gold, "context": [], "header": header},
            "gold_header": {**gold, "header": header},
            "gold_body": {**gold, "context": body},
            "gold_usage": {**gold, "context": usage},
            "gold_all": {**gold, "header": header, "context": both},
        }
    return contexts, guard, dict(stats)


def audit(contexts, guard, render):
    violations = []
    for task, arms in contexts.items():
        for arm, prompt in arms.items():
            if guard.unsafe(render({**prompt, "docstring": ""})) or any(
                not (re.fullmatch(rf"namespace {IDENT}", line) or
                     OPEN.fullmatch(line.removesuffix(" in")))
                for line in prompt.get("header", ())
            ):
                violations.append((task, arm))
    return violations
