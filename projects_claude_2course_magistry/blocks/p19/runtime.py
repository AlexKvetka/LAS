"""Check accepted P11 translations with the strong P15 Lean profiles."""
import json
import os
from pathlib import Path
import re
import subprocess


DONE = "P21_BATCH_COMPLETE"
DIRECTIONS = ("forward", "backward")
LEAN_NAME = re.compile(r"[\w']+(?:\.[\w']+)*")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|run_tac|p(?:15|21)_\w*)\b|`{2}")
OPEN_LINE = re.compile(r"^open (?:scoped )?[^()\n]+$")
AUDIT = re.compile(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)")
SORRY = re.compile(r"\b(?:sorryAx|admitAx)\b")


def build_source(rows, prelude, profile, project, import_module="Physlib"):
    lines = [f"import {import_module}", "import Lean", *prelude.splitlines()]
    locations = {}
    proofs = {}

    def emit(index, stage, command):
        for line in command.splitlines():
            lines.append(line)
            locations[len(lines)] = (index, stage)

    for i, row in enumerate(rows):
        name, term = row["name"], row["lean_type"]
        if not LEAN_NAME.fullmatch(name):
            raise ValueError(f"Unsupported reference name: {name!r}")
        if not term.strip() or FORBIDDEN.search(term):
            raise ValueError(f"Invalid frozen translation: {row['id']}")

        namespace = name.rpartition(".")[0]
        lines.append("noncomputable section")
        if namespace:
            lines.append(f"namespace {namespace}")
        lines.extend(source_opens(project, row["file"]))
        ref, cand = f"p21_ref_{i}", f"p21_candidate_{i}"
        emit(i, "reference", f"abbrev {ref} : Prop := p15_reference% {name}")
        emit(i, "candidate", f"p15_prop {cand} {json.dumps(term, ensure_ascii=False)}")
        for direction, (source, target) in zip(DIRECTIONS, [(ref, cand), (cand, ref)]):
            proof = f"p21_{direction}_{i}"
            proofs[i, direction] = proof
            emit(i, direction, f"set_option maxHeartbeats {profile['heartbeats']} in\n"
                 f"p15_prove {proof} : p15_imp% {source} {target} := by\n"
                 f"  intro h\n  unfold {source} at h\n  unfold {target}\n"
                 f"  {profile['tactics']}")
        if namespace:
            lines.append(f"end {namespace}")
        lines.append("end")
    lines.append(f'run_cmd Lean.logInfo "{DONE}"')
    return "\n".join(lines) + "\n", locations, proofs, len(lines)


def parse_output(stdout, returncode, locations, proofs, sentinel, rows):
    errors = {}
    audited = set()
    complete = False
    for line in stdout.splitlines():
        if not line.lstrip().startswith("{"):
            continue
        msg = json.loads(line)
        pos, severity, data = msg["pos"]["line"], msg["severity"], msg["data"].strip()
        stage = locations.get(pos)
        if pos == sentinel and severity == "information" and data == DONE:
            complete = True

        axiom_report = AUDIT.match(data) if severity == "information" else None
        audit_matches = (axiom_report and stage in proofs
                         and axiom_report[1].rsplit(".", 1)[-1] == proofs[stage])
        if audit_matches:
            if stage in audited:
                raise RuntimeError(f"Duplicate Lean axiom audit: {data}")
            audited.add(stage)

        uses_sorry = (severity == "warning" and "declaration uses `sorry`" in data
                      or audit_matches and SORRY.search(data))
        if severity == "error" or uses_sorry:
            if stage is None:
                raise RuntimeError(f"Lean error outside a check (line {pos}): {data}")
            errors.setdefault(stage, []).append(data)

    if not complete or returncode not in (0, 1) or (returncode == 1 and not errors):
        raise RuntimeError(f"Lean did not complete this batch (exit {returncode})")

    results = []
    for i, row in enumerate(rows):
        fields = ("id", "task_id", "arm", "name", "reused_from", "p11_reference_ok", "p11_equivalent")
        result = {key: row[key] for key in fields}
        for stage in ("reference", "candidate", *DIRECTIONS):
            result[f"{stage}_errors"] = errors.get((i, stage), [])
        well_typed = not (result["reference_errors"] or result["candidate_errors"])
        for direction in DIRECTIONS:
            failures = result[f"{direction}_errors"]
            if well_typed and not failures and (i, direction) not in audited:
                raise RuntimeError(f"Missing Lean axiom audit for {row['id']} {direction}")
            result[direction] = not failures if well_typed else None
        result["equivalent"] = all(result[d] for d in DIRECTIONS) if well_typed else None
        results.append(result)
    return results


def restore_cache(inputs):
    archives = sorted(p for p in inputs.rglob("lean_cache.tar.*") if p.suffix in {".gz", ".zst"})
    if len(archives) != 1:
        raise RuntimeError(f"Expected exactly one Lean cache archive, found {archives}")
    flags = ["-xzf"] if archives[0].suffix == ".gz" else ["--zstd", "-xf"]
    subprocess.run(["tar", *flags, str(archives[0]), "-C", "/"], check=True, timeout=3000)


def kaggle_main(data, inputs=Path("/kaggle/input"), out=Path("/kaggle/working/out"),
                project=Path("/tmp/work/physlib")):
    restore_cache(inputs)
    env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ["PATH"])
    completed = {}
    failed = {}
    for profile in data["profiles"]:
        name = profile["name"]
        folder = out / name
        try:
            result = run_profile(data["rows"], data["prelude"], profile, project, folder, env)
            write_json(folder / "results.json", {"batch_id": data["batch_id"], **result})
            completed[name] = result["results"]
            print(f"{name}: {len(result['results'])} checks", flush=True)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
            failed[name] = str(exc)
            folder.mkdir(parents=True, exist_ok=True)
            (folder / "error.txt").write_text(str(exc) + "\n", encoding="utf-8")
    attempts = []
    for i, row in enumerate(data["rows"]):
        verdicts = {name: results[i]["equivalent"] for name, results in completed.items()}
        attempts.append({"id": row["id"], "task_id": row["task_id"],
                         "p11_equivalent": row["p11_equivalent"], "profiles": verdicts,
                         "proved_by": [name for name, verdict in verdicts.items() if verdict is True]})
    write_json(out / "summary.json", {"batch_id": data["batch_id"], "physlib_commit": data["physlib_commit"],
                                      "failed_profiles": failed, "attempts": attempts})
    if failed:
        raise RuntimeError("Incomplete profiles: " + ", ".join(failed))
