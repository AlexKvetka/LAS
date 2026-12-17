"""Run the P15 Lean equivalence experiment with a prepared PhysLib cache."""
import json
import os
from pathlib import Path
import re
import subprocess


DONE = "P15_BATCH_COMPLETE"
CASES = ("control", "mutant")
DIRECTIONS = ("forward", "backward")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|run_tac|p15_\w*)\b|`{2}")
LEAN_NAME = re.compile(r"[\w']+(?:\.[\w']+)*")
OPEN_LINE = re.compile(r"^open (?:scoped )?[^()\n]+$")
AUDIT = re.compile(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)")
SORRY = re.compile(r"\b(?:sorryAx|admitAx)\b")


def source_opens(project, file):
    root = project.resolve()
    source = (root / file).resolve()
    if not source.is_relative_to(root) or not source.is_file():
        raise ValueError(f"Missing PhysLib source: {file}")
    lines = (line.split("--", 1)[0].rstrip()
             for line in source.read_text(encoding="utf-8").splitlines())
    return list(dict.fromkeys(line for line in lines
                              if OPEN_LINE.fullmatch(line) and not line.endswith(" in")))


def build_source(rows, prelude, profile, project, import_module="Physlib"):
    lines = [f"import {import_module}", "import Lean", *prelude.splitlines()]
    locations = {}
    proof_lines = {}

    def emit(index, stage, code):
        for line in code.splitlines():
            lines.append(line)
            locations[len(lines)] = (index, stage)

    for i, row in enumerate(rows):
        name = row["name"]
        if not LEAN_NAME.fullmatch(name):
            raise ValueError(f"Unsupported declaration name: {name!r}")
        mutant = row.get("lean_mutant", row["mutant"])
        if not mutant.strip() or FORBIDDEN.search(mutant):
            raise ValueError(f"Invalid mutant for {name}")

        ns = name.rpartition(".")[0]
        lines.append("noncomputable section")
        if ns:
            lines.append(f"namespace {ns}")
        lines.extend(source_opens(project, row["file"]))

        ref = f"p15_ref_{i}"
        emit(i, "reference", f"abbrev {ref} : Prop := p15_reference% {name}")
        emit(i, "control", f"abbrev p15_control_{i} : Prop := p15_control% {name}")
        literal = json.dumps(mutant, ensure_ascii=False)
        emit(i, "mutant", f"p15_prop p15_mutant_{i} {literal}")
        for case in CASES:
            candidate = f"p15_{case}_{i}"
            for direction, (source, target) in zip(DIRECTIONS, [(ref, candidate), (candidate, ref)]):
                stage = f"{case}.{direction}"
                proof = f"p15_{case}_{direction}_{i}"
                proof_lines[(i, stage)] = proof
                emit(i, stage, f"set_option maxHeartbeats {profile['heartbeats']} in\n"
                     f"p15_prove {proof} : p15_imp% {source} {target} := by\n"
                     f"  intro h\n  unfold {source} at h\n  unfold {target}\n"
                     f"  {profile['tactics']}")
        if ns:
            lines.append(f"end {ns}")
        lines.append("end")

    lines.append(f'run_cmd Lean.logInfo "{DONE}"')
    return "\n".join(lines) + "\n", locations, proof_lines, len(lines)


def parse_output(stdout, returncode, locations, proof_lines, sentinel, rows):
    errors = {}
    audited = set()
    transformations = {}
    complete = False
    for line in stdout.splitlines():
        if not line.lstrip().startswith("{"):
            continue
        msg = json.loads(line)
        pos = msg["pos"]["line"]
        severity = msg["severity"]
        data = msg["data"].strip()
        stage = locations.get(pos)
        if severity == "information":
            if pos == sentinel and data == DONE:
                complete = True
            if stage and stage[1] == "control" and data in {"P15_PERMUTED", "P15_RENAMED"}:
                transformations.setdefault(stage[0], set()).add(data)

        axiom_report = AUDIT.match(data) if severity == "information" else None
        if axiom_report and stage in proof_lines and axiom_report[1].rsplit(".", 1)[-1] == proof_lines[stage]:
            if stage in audited:
                raise RuntimeError(f"Duplicate Lean axiom audit: {data}")
            audited.add(stage)
        else:
            axiom_report = None

        uses_sorry = (severity == "warning" and "declaration uses `sorry`" in data
                      or axiom_report is not None and SORRY.search(data))
        if severity == "error" or uses_sorry:
            if stage is None:
                raise RuntimeError(f"Lean error outside a check (line {pos}): {data}")
            errors.setdefault(stage, []).append(data)

    if not complete or returncode not in (0, 1) or (returncode == 1 and not errors):
        raise RuntimeError(f"Lean did not complete this batch (exit {returncode})")

    results = []
    for i, row in enumerate(rows):
        for case in CASES:
            reference_errors = errors.get((i, "reference"), [])
            candidate_errors = errors.get((i, case), [])
            flags = transformations.get(i, set())
            result = {"name": row["name"], "case": case, "mutation": row["mutation"],
                      "reference_errors": reference_errors, "candidate_errors": candidate_errors}
            if case == "control":
                result.update(renamed="P15_RENAMED" in flags, permuted="P15_PERMUTED" in flags)
            for direction in DIRECTIONS:
                stage = (i, f"{case}.{direction}")
                failures = errors.get(stage, [])
                result[f"{direction}_errors"] = failures
                if reference_errors or candidate_errors:
                    result[direction] = None
                else:
                    if not failures and stage not in audited:
                        raise RuntimeError(f"Missing Lean axiom audit for {row['name']} {stage[1]}")
                    result[direction] = not failures
            result["accepted"] = all(result[direction] is True for direction in DIRECTIONS)
            results.append(result)
    return results


def run_profile(rows, prelude, profile, project, out, env):
    out.mkdir(parents=True, exist_ok=True)
    source, locations, proof_lines, sentinel = build_source(rows, prelude, profile, project)
    lean_file = out.resolve() / "Round.lean"
    lean_file.write_text(source, encoding="utf-8")
    log = out / "lean.jsonl"
    with log.open("w", encoding="utf-8") as diagnostics:
        proc = subprocess.run(["lake", "env", "lean", "-DmaxErrors=1000000", "--json", str(lean_file)],
                              cwd=project, env=env, stdout=diagnostics,
                              stderr=subprocess.STDOUT, timeout=2400)
    results = parse_output(log.read_text(encoding="utf-8"), proc.returncode,
                           locations, proof_lines, sentinel, rows)
    return {"profile": profile["name"], "max_heartbeats": profile["heartbeats"], "results": results}


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def kaggle_main(data):
    archives = sorted(p for p in Path("/kaggle/input").rglob("lean_cache.tar.*")
                      if p.suffix in {".gz", ".zst"})
    if len(archives) != 1:
        raise RuntimeError(f"Expected exactly one Lean cache archive, found {archives}")
    flags = ["-xzf"] if archives[0].suffix == ".gz" else ["--zstd", "-xf"]
    subprocess.run(["tar", *flags, str(archives[0]), "-C", "/"], check=True, timeout=3000)

    project = Path("/tmp/work/physlib")
    out = Path("/kaggle/working/out")
    env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ["PATH"])
    failed = []
    for profile in data["profiles"]:
        folder = out / profile["name"]
        try:
            result = run_profile(data["rows"], data["prelude"], profile, project, folder, env)
            write_json(folder / "results.json", result)
            print(f"{profile['name']}: {len(result['results'])} checks", flush=True)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
            failed.append(profile["name"])
            (folder / "error.txt").write_text(str(exc) + "\n", encoding="utf-8")
            print(f"{profile['name']}: {exc}", flush=True)
    if failed:
        raise RuntimeError("Incomplete profiles: " + ", ".join(failed))
