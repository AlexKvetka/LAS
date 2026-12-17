"""P11 dev-only retrieval and offline translation/Lean round orchestration."""
import argparse
import base64
from collections import Counter, defaultdict
from dataclasses import dataclass
import gzip
import hashlib
import json
import math
from pathlib import Path
import re
from tempfile import NamedTemporaryFile
from typing import Protocol

from lean_batch import check_revision, run_batch
from stepfun.kernel_template import translation_groups


HERE = Path(__file__).resolve().parent
LAS = Path("/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2")
PAIRS = LAS / "article_plan_2026_12/out/pairs.json"
CORPUS = LAS / "dataset/decls_physlib_89365c8.jsonl.gz"
PHYS_REV = "6231fbba670fa335efaf285c327cf518cda59e40"
PAIRS_DUMP = "fbccef6ffb1e3eea61e24c9767522b4b129f90a99a6c7ec38447cadbf5aa6e59"
OLD_DUMP = "0ca5ad18cadcdefc7e56b091da623b12ab0878984d579bc7c4c0241678010efc"
OLD_REV = "89365c87643c000fa95262a07a9cf8498afef719"
ARMS = ("A", "B", "C")
ROUND_LIMIT = 3
CONTEXT_LIMIT = 10
WORD = re.compile(r"[^\W_]+", re.UNICODE)
IDENT = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*", re.UNICODE)
QUOTED = re.compile(r"`([^`\n]+)`|‘([^’\n]+)’|«([^»\n]+)»|'([^'\s]+)'")
UNKNOWN = re.compile(r"unknown (?:identifier|constant)|undeclared identifier", re.I)
MISMATCH = re.compile(r"\btype mismatch\b|\b(?:application|argument) type error\b", re.I)
DOCSPACE = re.compile(r"\s+")


@dataclass(frozen=True)
class Task:
    id: str
    name: str
    file: str
    docstring: str
    original: str


def read_dev(path):
    """Read LAS's pretty-printed format. Deserialize only objects marked dev."""
    tasks = []
    with path.open(encoding="utf-8") as source:
        header = []
        for line in source:
            if line.strip() == '"pairs": [':
                break
            header.append(line)
        else:
            raise ValueError("Expected LAS pretty-printed pairs.json")
        meta = json.loads("".join(header).rstrip().removesuffix(",") + "}")["meta"]
        for line in source:
            if line.rstrip() == "  {":
                prefix = [line]
                dev = None
            elif line.startswith('   "split": '):
                split = json.loads(line.split(":", 1)[1].strip().rstrip(","))
                if split not in ("dev", "test"):
                    raise ValueError(f"Unexpected LAS split {split!r}")
                dev = split == "dev"
                if dev:
                    prefix.append(line)
                else:
                    prefix.clear()
            elif line.rstrip() in ("  }", "  },"):
                if dev is None:
                    raise ValueError("LAS pair lacks a split")
                if dev:
                    row = json.loads("".join(prefix).rstrip().removesuffix(",") + "}")
                    tasks.append(Task(f"d{len(tasks)+1:02}", row["name"], row["file"],
                                      row["docstring"], row["original"]))
            elif dev is not False and line.startswith(('   "name": ', '   "file": ',
                                                       '   "docstring": ', '   "original": ')):
                prefix.append(line)
    if len(tasks) != 20 or len({t.name for t in tasks}) != 20:
        raise ValueError(f"Expected 20 distinct dev tasks, found {len(tasks)}")
    if meta["dump_sha256"] != PAIRS_DUMP:
        raise ValueError(f"Unrecognized LAS pairs dump {meta['dump_sha256']}")
    return tasks, meta


def corpus_info(path):
    checksum = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            checksum.update(block)
    sha = checksum.hexdigest()
    commit = {PAIRS_DUMP: PHYS_REV, OLD_DUMP: OLD_REV}.get(sha)
    return {"sha256": sha, "commit": commit, "matches_pairs": sha == PAIRS_DUMP}


def words(s):
    return WORD.findall(s.casefold())


def normalize_doc(doc):
    return DOCSPACE.sub(" ", doc).strip().casefold()


class Corpus:
    def __init__(self, rows, tasks):
        blocked = {t.name for t in tasks}
        blocked_types = {DOCSPACE.sub(" ", t.original).strip() for t in tasks}
        blocked_docs = {normalize_doc(t.docstring) for t in tasks} - {""}
        self.reference_names = re.compile(
            r"(?<![\w'])(" + "|".join(map(re.escape, sorted(blocked))) + r")(?![\w'])"
        )
        self.entries = {}
        self.suffixes = defaultdict(list)
        self.postings = defaultdict(dict)
        self.lengths = {}
        for row in rows:
            name, typ = row["name"], row.get("type") or ""
            doc = row.get("docstring") or ""
            if name in blocked or name in self.entries or not typ or DOCSPACE.sub(" ", typ).strip() in blocked_types:
                continue
            normalized = normalize_doc(doc)
            if any(d in normalized for d in blocked_docs) or self.reference_names.search(f"{typ}\n{doc}"):
                continue
            self.entries[name] = {"name": name, "type": typ, "docstring": doc}
            parts = name.split(".")
            for offset in range(1, len(parts)):
                self.suffixes[".".join(parts[offset:])].append(name)
            terms = Counter(words(f"{name}\n{typ}\n{doc}"))
            self.lengths[name] = sum(terms.values())
            for word, count in terms.items():
                self.postings[word][name] = count
        self.mean_length = sum(self.lengths.values()) / max(len(self.entries), 1)

    @classmethod
    def read(cls, path, tasks):
        with gzip.open(path, "rt", encoding="utf-8") as source:
            rows = (json.loads(line) for line in source)
            return cls((r for r in rows if r.get("module", "").startswith("Physlib")), tasks)

    def bm25(self, query, limit=CONTEXT_LIMIT):
        scores = Counter()
        for word, q_count in Counter(words(query)).items():
            hits = self.postings.get(word, {})
            idf = math.log1p((len(self.entries) - len(hits) + 0.5) / (len(hits) + 0.5))
            for name, count in hits.items():
                norm = 1.2 * (0.25 + 0.75 * self.lengths[name] / self.mean_length)
                scores[name] += q_count * idf * (count * 2.2) / (count + norm)
        return sorted(self.entries, key=lambda n: (-scores[n], n))[:limit]

    def by_error(self, names, existing, namespace="", limit=CONTEXT_LIMIT):
        seen = set(existing)
        found = []
        for token in names:
            # Prefer exact matches, then the task namespace, then qualified suffixes.
            exact = [token, f"{namespace}.{token}"] if namespace else [token]
            matches = exact + sorted(self.suffixes.get(token, ()))
            for name in matches:
                if name in self.entries and name not in seen:
                    found.append(name)
                    seen.add(name)
                    if len(found) == limit:
                        return found
        return found


def parse_error(message):
    headline = message.strip().splitlines()[0] if message.strip() else ""
    if UNKNOWN.search(headline):
        category = "unknown_identifier"
    elif MISMATCH.search(headline):
        category = "type_mismatch"
    else:
        category = "other"
    quoted = [next(group for group in match.groups() if group is not None)
              for match in QUOTED.finditer(message)]
    # Lean mismatch diagnostics print applications and types on indented lines.
    detail = "\n".join(line for line in message.splitlines() if line.startswith(("  ", "\t")))
    application = message.partition("\nin the application\n")[2]
    names = (name.removeprefix("_root_.")
             for name in IDENT.findall("\n".join([*quoted, application, detail])))
    return category, list(dict.fromkeys(names))


def json_text(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True)


def digest(value):
    return hashlib.sha256(json_text(value).encode()).hexdigest()


def publish(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_text(encoding="utf-8") != content:
            raise ValueError(f"Existing {path} differs. Start a fresh run directory.")
        return
    with NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        f.write(content)
    try:
        # A concurrent invocation can publish identical data, but cannot overwrite it.
        try:
            path.hardlink_to(temp)
        except FileExistsError:
            if path.read_text(encoding="utf-8") != content:
                raise ValueError(f"Concurrent publication differs: {path}")
    finally:
        temp.unlink()


def publish_json(path, value):
    publish(path, json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n")


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def read_jsonl(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream if line.strip()]


class Translator(Protocol):
    def translate(self, prompts: list[dict], folder: Path) -> list[dict] | None: ...


class Checker(Protocol):
    def check(self, batch: dict, folder: Path) -> dict | None: ...


class FileTranslator:
    def translate(self, prompts, folder):
        path = folder / "answers.jsonl"
        if not path.exists():
            return None
        return read_jsonl(path)


class StubTranslator:
    def translate(self, prompts, folder):
        answers = []
        for row in prompts:
            arm, round_, attempt = row["arm"], row["round"], row["attempt"]
            if arm == "A":
                term = ("Unknown.example", "True", "False")[attempt - 1]
            elif round_ == 1:
                term = "Unknown.example"
            elif arm == "C" or round_ == 3:
                term = "True"
            else:
                term = "False.missing"
            answers.append({"id": row["id"], "prompt_id": row["prompt_id"], "lean_type": term})
        return answers


class StubChecker:
    def check(self, batch, folder):
        results = []
        for row in batch["rows"]:
            term = row["lean_type"]
            accepted = term in ("True", "False")
            equivalent = term == "True" if accepted else None
            errors = [] if accepted else [f"Unknown identifier `{term}`"]
            results.append({"id": row["id"], "accepted": accepted, "errors": errors,
                            "reference_ok": True if accepted else None, "reference_errors": [],
                            "forward": equivalent, "backward": equivalent, "equivalent": equivalent})
        return {"batch_id": batch["batch_id"], "results": results}


def write_checker_package(batch, package, kernel_id, title):
    prelude = (HERE / "batch_prelude.lean").read_text(encoding="utf-8")
    payload = base64.b64encode(json_text({"batch": batch, "prelude": prelude}).encode()).decode()
    runner = (HERE / "lean_batch.py").read_text(encoding="utf-8")
    script = f'{runner}\nif __name__ == "__main__":\n    kaggle_main({payload!r})\n'
    publish(package / "kernel_script.py", script)
    publish_json(package / "kernel-metadata.json", {
        "id": kernel_id, "title": title,
        "code_file": "kernel_script.py", "language": "python", "kernel_type": "script",
        "is_private": True, "enable_gpu": False, "enable_tpu": False, "enable_internet": False,
        "dataset_sources": [], "competition_sources": [],
        "kernel_sources": ["[kaggle-user-3]/lean-cache-build"],
    })


class KaggleChecker:
    def __init__(self, kernel_id):
        if not re.fullmatch(r"[A-Za-z0-9_-]+/[A-Za-z0-9_-]+", kernel_id):
            raise ValueError("Kernel ID must be owner/slug")
        self.kernel_id = kernel_id

    def check(self, batch, folder):
        kernel_id = f"{self.kernel_id}-r{batch['round']}"
        write_checker_package(batch, folder / "kaggle", kernel_id, kernel_id.split("/")[1])
        result = folder / "results.json"
        return read_json(result) if result.exists() else None


def by_id(rows, expected, label):
    indexed = {row["id"]: row for row in rows}
    if len(indexed) != len(rows) or not indexed.keys() <= expected.keys():
        raise ValueError(f"Unexpected or duplicate {label} IDs")
    return indexed


def checked_answers(answers, prompts):
    indexed = by_id(answers, prompts, "answer")
    for key, answer in indexed.items():
        if answer.get("prompt_id") != prompts[key]["prompt_id"] or not isinstance(answer.get("lean_type"), str):
            raise ValueError(f"Wrong prompt_id or missing lean_type for {key}")
        if "reused_from" in answer and (
            not isinstance(answer["reused_from"], str)
            or answer["reused_from"] == key or answer["reused_from"] not in prompts
        ):
            raise ValueError(f"Invalid reused_from for {key}")
        for field in ("input_tokens", "output_tokens"):
            value = answer.get(field)
            if value is not None and (type(value) is not int or value < 0):
                raise ValueError(f"Invalid {field} for {key}")
    return {key: {field: answer[field] for field in
                  ("id", "prompt_id", "lean_type", "input_tokens", "output_tokens", "reused_from")
                  if field in answer}
            for key, answer in indexed.items()}


def fill_reused_answers(answers, groups):
    for group in groups:
        ids = [row["id"] for row in group]
        sources = {key: answers[key] for key in ids
                   if key in answers and "reused_from" not in answers[key]}
        for key in ids:
            answer = answers.get(key)
            if answer is None or "reused_from" not in answer:
                continue
            source = sources.get(answer["reused_from"])
            if source is None or any(answer.get(field) != source.get(field)
                                     for field in ("lean_type", "input_tokens", "output_tokens")):
                raise ValueError(f"Reused answer {key} does not match its source")
        if sources:
            source = next(iter(sources.values()))
            for row in group:
                key = row["id"]
                if key not in answers:
                    answers[key] = {**source, "id": key, "prompt_id": row["prompt_id"],
                                    "reused_from": source["id"]}


def build_batch(round_, tasks, prompts, answers):
    by_task = {t.id: t for t in tasks}
    rows = []
    for key, prompt in prompts.items():
        if key not in answers:
            continue
        task = by_task[prompt["task_id"]]
        rows.append({"id": key, "name": task.name, "file": task.file, "original": task.original,
                     "lean_type": answers[key]["lean_type"]})
    batch = {"round": round_, "physlib_commit": PHYS_REV, "rows": rows,
             "answers_sha256": digest([answers[row["id"]] for row in rows])}
    return {**batch, "batch_id": digest(batch)}


def build_lean_probe(round_dir, answer_file, out, tasks):
    rows = read_jsonl(round_dir / "prompts.jsonl")
    prompts = {row["id"]: row for row in rows}
    if not prompts or len(prompts) != len(rows) or any(row["round"] != 1 for row in rows):
        raise ValueError("Expected distinct round-one prompts")
    answers = checked_answers(read_jsonl(answer_file), prompts)
    if not answers:
        raise ValueError("Expected at least one answer")
    batch = build_batch(1, tasks, prompts, answers)
    write_checker_package(batch, out, "[kaggle-user-3]/p11-lean-probe", "P11 Lean Probe")
    return batch


def checked_results(result, batch, prompts):
    if result["batch_id"] != batch["batch_id"]:
        raise ValueError("Lean results do not match this batch_id")
    indexed = by_id(result["results"], prompts, "result")
    if indexed.keys() != prompts.keys():
        raise ValueError("Incomplete Lean results")
    for key, row in indexed.items():
        accepted, errors = row["accepted"], row["errors"]
        if (type(accepted) is not bool or not isinstance(errors, list)
                or any(not isinstance(error, str) or not error.strip() for error in errors)
                or accepted == bool(errors)):
            raise ValueError(f"Invalid Lean acceptance or errors for {key}")
        flags = (row["forward"], row["backward"], row["equivalent"])
        ref = row["reference_ok"]
        if accepted and ref is True:
            valid = all(type(v) is bool for v in flags) and flags[2] == (flags[0] and flags[1])
        else:
            valid = ref is (False if accepted else None) and flags == (None, None, None)
        if not valid:
            raise ValueError(f"Invalid Lean equivalence results for {key}")
    return indexed


def token_stats(answers, key):
    known = [a[key] for a in answers if a.get(key) is not None]
    return {"total": sum(known) if len(known) == len(answers) else None,
            "known_total": sum(known), "reported_calls": len(known)}


def summarize(attempts, task_count, completed_rounds):
    def counts(rows):
        accepted = {r["task_id"] for r in rows if r["accepted"]}
        equivalent = {r["task_id"] for r in rows if r["equivalent"] is True}
        unjudged = {r["task_id"] for r in rows if r["accepted"] and r["reference_ok"] is False}
        return {
            "calls": len(rows),
            "accepted_tasks": len(accepted), "accepted_rate": len(accepted) / task_count,
            "equivalent_tasks": len(equivalent), "equivalent_rate": len(equivalent) / task_count,
            "reference_failed_tasks": len(unjudged - equivalent),
            "input_tokens": token_stats(rows, "input_tokens"),
            "output_tokens": token_stats(rows, "output_tokens"),
        }

    report = {}
    for arm in ARMS:
        rows = [r for r in attempts if r["arm"] == arm]
        report[arm] = {
            "budget_calls": ROUND_LIMIT * task_count, **counts(rows),
            "rounds": [{"round": n, **counts([r for r in rows if r["round"] == n]),
                        "cumulative": counts([r for r in rows if r["round"] <= n])}
                       for n in range(1, completed_rounds + 1)],
        }
    return report


def experiment(tasks, corpus, out, translator: Translator, checker: Checker, config):
    publish_json(out / "config.json", config)
    initial = {t.id: corpus.bm25(t.docstring) for t in tasks}
    context = {(arm, t.id): initial[t.id].copy() for arm in ARMS for t in tasks}
    previous = {}
    attempts = []
    by_task = {t.id: t for t in tasks}

    for round_ in range(1, ROUND_LIMIT + 1):
        prompts = {}
        for task in tasks:
            for arm in ARMS:
                key = (arm, task.id)
                last = previous.get(key)
                if round_ > 1 and (arm == "A" or last["accepted"]):
                    continue
                names = context[key]
                prompt = {
                    "instruction": ("Translate the docstring into one Lean 4 proposition. "
                                    "Return only the type term, without a theorem name, proof, or Markdown."),
                    "docstring": task.docstring,
                    "context": [corpus.entries[name] for name in names],
                }
                if last:
                    prompt.update(previous_attempt=last["lean_type"],
                                  lean_errors=[corpus.reference_names.sub("[reference hidden]", error)
                                               for error in last["errors"]])
                for attempt in range(1, 4 if arm == "A" else 2):
                    id_ = f"{arm}-{task.id}-r{round_}-a{attempt}"
                    row = {"id": id_, "task_id": task.id, "arm": arm,
                           "round": round_, "attempt": attempt, "prompt": prompt}
                    prompts[id_] = {**row, "prompt_id": digest(row)}
        if not prompts:
            break

        folder = out / f"round-{round_}"
        publish(folder / "prompts.jsonl", "".join(json_text(p) + "\n" for p in prompts.values()))
        groups = translation_groups(prompts.values())
        supplied = translator.translate([group[0] for group in groups], folder)
        answers = {} if supplied is None else checked_answers(supplied, prompts)
        fill_reused_answers(answers, groups)
        if answers.keys() != prompts.keys():
            return f"{folder}: waiting for {len(prompts) - len(answers)} answer(s)"
        batch = build_batch(round_, tasks, prompts, answers)
        publish_json(folder / "batch.json", batch)
        result = checker.check(batch, folder)
        if result is None:
            return f"{folder}: waiting for Lean results.json"
        judgments = checked_results(result, batch, prompts)
        publish_json(folder / "checked.json", result)
        for id_, p in prompts.items():
            task = by_task[p["task_id"]]
            key = (p["arm"], task.id)
            judge = judgments[id_]
            categories, identifiers = [], []
            for message in judge["errors"]:
                category, names = parse_error(message)
                categories.append(category)
                identifiers.extend(names)
            record = {k: v for k, v in p.items() if k != "prompt"}
            outcome = {field: judge[field] for field in
                       ("accepted", "reference_ok", "reference_errors", "errors",
                        "forward", "backward", "equivalent")}
            record.update(answers[id_], **outcome, error_categories=categories,
                          context_names=list(context[key]))
            if p["arm"] == "C" and not judge["accepted"] and round_ < ROUND_LIMIT:
                added = corpus.by_error(identifiers, context[key], task.name.rpartition(".")[0])
                record["added_context_names"] = added
                context[key].extend(added)
            previous[key] = record
            attempts.append(record)
        publish_json(folder / "metrics.json", summarize(attempts, len(tasks), round_))

    report = summarize(attempts, len(tasks), max(r["round"] for r in attempts))
    actual_calls = Counter(r["round"] for r in attempts if "reused_from" not in r)
    publish_json(out / "report.json", {
        "config": config, "arms": report, "attempts": attempts,
        "actual_calls": sum(actual_calls.values()), "actual_calls_by_round": dict(actual_calls),
    })
    return f"{out / 'report.json'}: complete"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parsers = parser.add_subparsers(dest="command", required=True)
    inspect = parsers.add_parser("inspect", help="Check dev count and corpus provenance")
    run = parsers.add_parser("run", help="Run/resume an offline experiment")
    local = parsers.add_parser("check-local", help="Check one round using a prepared PhysLib checkout")
    probe = parsers.add_parser("lean-probe", help="Package Lean checks for supplied round-one answers")
    probe.add_argument("--round-dir", type=Path, default=HERE / "runs/stepfun/round-1")
    probe.add_argument("--answers", type=Path, default=HERE / "runs/probe2-out/answers.jsonl")
    probe.add_argument("--out", type=Path, default=HERE / "runs/lean-probe")
    probe.add_argument("--pairs", type=Path, default=PAIRS)
    for command in (inspect, run):
        command.add_argument("--pairs", type=Path, default=PAIRS)
        command.add_argument("--corpus", type=Path, default=CORPUS)
    run.add_argument("--out", type=Path, required=True)
    run.add_argument("--translator", choices=("file", "stub"), default="file")
    run.add_argument("--checker", choices=("lean", "stub"),
                     help="Defaults to lean for file translation and stub for stub translation")
    run.add_argument("--kernel-id", default="[kaggle-user-3]/p11")
    run.add_argument("--allow-mismatched-corpus", action="store_true")
    local.add_argument("folder", type=Path)
    local.add_argument("--physlib", type=Path, required=True)
    args = parser.parse_args()
    try:
        if args.command == "check-local":
            batch = read_json(args.folder / "batch.json")
            check_revision(args.physlib, batch["physlib_commit"])
            result = run_batch(batch, args.physlib, args.folder,
                               (HERE / "batch_prelude.lean").read_text(encoding="utf-8"))
            publish_json(args.folder / "results.json", result)
            return
        tasks, meta = read_dev(args.pairs)
        if args.command == "lean-probe":
            batch = build_lean_probe(args.round_dir, args.answers, args.out, tasks)
            print(f"{args.out}: packaged {len(batch['rows'])} Lean checks")
            return
        info = corpus_info(args.corpus)
        provenance = {"dev_tasks": len(tasks), "pairs_commit": PHYS_REV,
                      "pairs_dump_sha256": meta["dump_sha256"], "corpus": info}
        if args.command == "inspect":
            print(json.dumps(provenance, ensure_ascii=False, indent=2))
            return
        if not info["matches_pairs"] and not args.allow_mismatched_corpus:
            raise ValueError(f"Corpus revision {info['commit'] or 'unknown'} differs from {PHYS_REV[:7]}. "
                             "Use the exact lean-cache-dump artifact or --allow-mismatched-corpus.")
        check_mode = args.checker or ("stub" if args.translator == "stub" else "lean")
        config = {**provenance, "dev_sha256": digest([vars(t) for t in tasks]),
                  "translator": args.translator, "checker": check_mode}
        translator = StubTranslator() if args.translator == "stub" else FileTranslator()
        checker = StubChecker() if check_mode == "stub" else KaggleChecker(args.kernel_id)
        if check_mode == "lean":
            config["kernel_id"] = args.kernel_id
        print(experiment(tasks, Corpus.read(args.corpus, tasks), args.out, translator, checker, config))
    except (ValueError, OSError, RuntimeError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
