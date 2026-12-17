"""Run and audit both directions of each strict equivalence check."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

STAGES = ("context", "reference", "candidate", "forward", "backward", "text")
DONE = "P28_BATCH_COMPLETE"
AUDIT = "P28_AUDIT "
MUTATIONS = ("strictness", "swap_inequality", "drop_premise", "change_numeral",
             "iff_to_imp", "negate_conclusion")
INAPPLICABLE = "P28_MUTATION_INAPPLICABLE"
EXPORTED = "P28_TEXT_EXPORTED"
TEXT_REJECTED = "P28_TEXT_REJECTED "
NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
CONTROL = re.compile(r"p28_(same|mutate|decl)% (\S+)(?: (\w+))?")
FORBIDDEN = re.compile(r"\b(?:by|sorry|admit|run_tac|p28_\w*)\b|`")
OPEN = re.compile(r"open (?:scoped )?[^()\n]+")


def counts(items):
    reasons = Counter(reason for reason in items if reason)
    return {"received": len(items), "accepted": len(items) - sum(reasons.values()),
            "discarded": sum(reasons.values()), "discarded_by_reason": dict(reasons)}


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def lean_string(s):
    return json.dumps(s, ensure_ascii=False)


def source_opens(project, file):
    path = (project / file).resolve()
    if not path.is_relative_to(project.resolve()) or not path.is_file():
        raise ValueError(f"Missing source: {file}")
    lines = (line.split("--", 1)[0].rstrip() for line in path.read_text(encoding="utf-8").splitlines())
    return list(dict.fromkeys(line for line in lines if OPEN.fullmatch(line) and not line.endswith(" in")))


def build_source(rows, prelude, project, modules):
    lines = [*(f"import {module}" for module in dict.fromkeys((*modules, "Lean"))),
             *prelude.splitlines(), "p28_export_start"]
    locations, proofs, rejected = {}, {}, {}

    def emit(stage, line):
        lines.append(line)
        locations[len(lines)] = (i, stage)

    for i, row in enumerate(rows):
        name, term = row["name"], row["lean_type"]
        if not NAME.fullmatch(name):
            rejected[i] = "invalid_reference_name"
            continue
        label = row.get("label")
        if label:
            control = CONTROL.fullmatch(term)
            mode = {"same": "same", "corrupt": "mutate", "other_true": "decl"}[label]
            if not (control and control[1] == mode and NAME.fullmatch(control[2])
                    and (control[2] != name) == (label == "other_true")
                    and control[3] == row.get("kind")
                    and (control[3] in MUTATIONS if label == "corrupt" else control[3] is None)):
                rejected[i] = "invalid_control"
                continue
            opens = []
        else:
            if not term.strip() or FORBIDDEN.search(term) or any(
                ord(c) < 32 and c not in "\r\n\t" for c in term
            ):
                rejected[i] = "invalid_candidate_term"
                continue
            try:
                opens = source_opens(project, row["file"])
            except ValueError as error:
                rejected[i] = str(error)
                continue
        ns = name.rpartition(".")[0]
        emit("context", "noncomputable section")
        if ns:
            emit("context", f"namespace {ns}")
        for line in opens:
            emit("context", line)
        ref, cand = f"p28_ref_{i}", f"p28_cand_{i}"
        emit("reference", f"abbrev {ref} : Prop := p28_decl% {name}")
        guard = ""
        if label == "corrupt":
            emit("candidate", f"p28_variant {cand} {name} {lean_string(row['kind'])}")
            guard = f"p28_when {ref} in p28_when {cand} in "
        else:
            term = term.replace("\t", "    ")
            emit("candidate", f"p28_prop {cand} {lean_string(term)}")
        for stage, a, b in (("forward", ref, cand), ("backward", cand, ref)):
            proof = proofs[i, stage] = f"p28_{stage}_{i}"
            emit("context", "set_option maxHeartbeats 80000 in")
            emit(stage, f"{guard}p28_prove {proof} forbid {name} : p28_imp% {a} {b} := p28_link%")
        if label:
            metadata = {k: v for k, v in row.items() if k != "lean_type"}
            encoded = lean_string(json.dumps(metadata, ensure_ascii=False))
            emit("text", f"p28_when {ref} in p28_when {cand} in p28_export {cand} {name} {encoded}")
        if ns:
            emit("context", f"end {ns}")
        emit("context", "end")
    lines.append(f'run_cmd Lean.logInfo "{DONE}"')
    return "\n".join(lines) + "\n", locations, proofs, rejected, len(lines)


def verdict(row, reason, directions=None, errors=None):
    result = {k: row[k] for k in ("id", "name", "label", "kind", "task_id", "arm", "reused_from") if k in row}
    result.update(verdict="не установлено" if reason else "эквивалентно", reason=reason,
                  directions=directions or {}, errors=errors or {})
    if row.get("label") == "same":
        result["control_ok"] = reason is None
    elif row.get("label"):
        checks = [d["reason"] for d in result["directions"].values()]
        allowed = {None, "no_structural_proof", "audit_blocked_constants", "audit_proof_spine"}
        result["control_ok"] = (reason in allowed and len(checks) == 2 and any(checks)
                                and all(r in allowed for r in checks))
    return result


def parse_output(rows, stdout, rc, locations, proofs, rejected, sentinel):
    errors, audits, exports = {}, {}, {}
    inapplicable = set()
    complete = False
    for line in stdout.splitlines():
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        pos, severity, data = msg["pos"]["line"], msg["severity"], msg["data"].strip()
        key = locations.get(pos)
        if severity == "information":
            if pos == sentinel and data == DONE:
                complete = True
            if data.startswith(AUDIT):
                if key is None:
                    raise RuntimeError(f"Unexpected audit at line {pos}")
                try:
                    audit = json.loads(data.removeprefix(AUDIT))
                except ValueError:
                    audit = None
                if (key not in proofs or key in audits or not isinstance(audit, dict)
                        or audit.get("proof") != proofs[key]
                        or not isinstance(audit.get("blocked"), list)
                        or not isinstance(audit.get("constants"), list)
                        or not isinstance(audit.get("spine"), bool)):
                    errors.setdefault(key, []).append(f"Invalid audit at line {pos}: {data}")
                else:
                    audits[key] = audit
            if data == INAPPLICABLE and key and key[1] == "candidate":
                inapplicable.add(key[0])
            if (data == EXPORTED or data.startswith(TEXT_REJECTED)) and key and key[1] == "text":
                if key[0] in exports:
                    errors.setdefault(key, []).append(f"Duplicate export status at line {pos}")
                exports[key[0]] = None if data == EXPORTED else data.removeprefix(TEXT_REJECTED)
        if severity == "error" or (severity == "warning" and "declaration uses `sorry`" in data):
            if key is None:
                raise RuntimeError(f"Lean error at line {pos}: {data}")
            errors.setdefault(key, []).append(data)
    if not complete or rc not in (0, 1) or (rc and not errors):
        raise RuntimeError(f"Incomplete Lean batch (exit {rc})")

    results = []
    for i, row in enumerate(rows):
        failures = {s: errors[i, s] for s in STAGES if (i, s) in errors}
        reason = rejected.get(i)
        directions = {}
        setup_error = next((s + "_error" for s in ("context", "reference", "candidate")
                            if s in failures), None)
        reason = reason or setup_error
        if not reason and i in inapplicable and not failures:
            reason = "mutation_inapplicable"
        if not reason:
            for stage in ("forward", "backward"):
                audit = audits.get((i, stage))
                stage_errors = failures.get(stage, [])
                if stage_errors and all(err == "no structural proof from the hypothesis" for err in stage_errors):
                    why = "no_structural_proof"
                elif stage_errors:
                    why = "lean_error"
                elif audit is None:
                    why = "missing_audit"
                elif audit["blocked"]:
                    why = "audit_blocked_constants"
                elif audit["spine"] is not True:
                    why = "audit_proof_spine"
                else:
                    why = None
                directions[stage] = {"reason": why, "audit": audit}
            checks = [d["reason"] for d in directions.values()]
            reason = ("text_command_error" if "text" in failures else "lean_error" if "lean_error" in checks
                      else next((why for why in checks if why), None))
        result = verdict(row, reason, directions, failures)
        if row.get("label"):
            result["text_reason"] = (rejected.get(i) or setup_error
                                     or ("text_command_error" if "text" in failures else None)
                                     or ("mutation_inapplicable" if reason == "mutation_inapplicable" else None)
                                     or exports.get(i, "missing_export_status"))
        results.append(result)
    return results


def run(data, out, project, command, modules=("Physlib",), env=None):
    out.mkdir(parents=True, exist_ok=True)
    rows = data["rows"]
    failure = None
    staged_text = out.resolve() / "controls_text.pending.jsonl"
    text_path = out / "controls_text.jsonl"
    staged_text.unlink(missing_ok=True)
    text_path.unlink(missing_ok=True)
    try:
        source, locations, proofs, rejected, sentinel = build_source(rows, data["prelude"], project, modules)
        path = out.resolve() / "Round.lean"
        path.write_text(source, encoding="utf-8")
        log = out / "lean.jsonl"
        with log.open("w", encoding="utf-8") as stream:
            proc = subprocess.run([*command, "-DmaxErrors=1000000", "--json", str(path)],
                                  cwd=project, env=dict(os.environ if env is None else env,
                                                        P28_CONTROLS_TEXT=str(staged_text)),
                                  stdout=stream, stderr=subprocess.STDOUT,
                                  timeout=2400)
        results = parse_output(rows, log.read_text(encoding="utf-8"), proc.returncode,
                               locations, proofs, rejected, sentinel)
        expected = [r["id"] for r in results if "text_reason" in r and r["text_reason"] is None]
        excluded = {r["id"] for r in results if r.get("text_reason") in
                    {"context_error", "reference_error", "candidate_error", "text_command_error"}}
        with staged_text.open(encoding="utf-8") as stream:
            raw = list(stream)
        kept = [(json.loads(line)["id"], line) for line in raw]
        kept = [(row_id, line) for row_id, line in kept if row_id not in excluded]
        actual = [row_id for row_id, _ in kept]
        if actual != expected:
            raise RuntimeError("Lean export does not match its diagnostics")
        if len(kept) != len(raw):
            staged_text.write_text("".join(line for _, line in kept), encoding="utf-8")
        staged_text.replace(text_path)
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        failure = str(exc)
        results = [verdict(row, "batch_error") for row in rows]
        for result in results:
            if "label" in result:
                result["text_reason"] = "batch_error"
    finally:
        staged_text.unlink(missing_ok=True)

    summary = summarize(data, results, failure)
    write_json(out / "summary.json", summary)
    print(json.dumps({"failure": failure, "controls_pass": summary["controls_pass"],
                      **summary["groups"], "controls_text": summary["controls_text"]},
                     ensure_ascii=False), flush=True)
    return summary


def summarize(data, results, failure=None):
    groups = {}
    for label in ("same", "corrupt", "other_true", "translations"):
        selected = [r for r in results if r.get("label", "translations") == label]
        groups[label] = counts([r["reason"] for r in selected])
        if label != "translations":
            groups[label]["expectations"] = counts([
                None if r["control_ok"] else r["reason"] or "unexpected_equivalence"
                for r in selected if r["reason"] != "mutation_inapplicable"])
    mutations = {}
    for kind in MUTATIONS:
        selected = [r for r in results if r.get("kind") == kind]
        mutations[kind] = {
            "generation": counts([None if r["directions"] else r["reason"] for r in selected]),
            "text": counts([r["text_reason"] for r in selected]),
            "accepted_by_strict": [{"id": r["id"], "name": r["name"]} for r in selected if not r["reason"]],
        }
    text = counts([r["text_reason"] for r in results if "text_reason" in r
                   and r["text_reason"] != "mutation_inapplicable"])
    summary = {k: data[k] for k in ("batch_id", "physlib_commit") if k in data}
    summary.update(failure=failure, counts=counts([r["reason"] for r in results]),
                   groups=groups, mutations=mutations, controls_text=text, results=results)
    summary["controls_pass"] = controls_pass(summary)
    return summary


def controls_pass(summary):
    usable = [kind["text"]["accepted"] for kind in summary["mutations"].values()]
    return (not summary["failure"] and sum(usable) >= 30 and sum(n > 0 for n in usable) >= 3
            and all(r.get("control_ok", True) or r["reason"] == "mutation_inapplicable"
                    for r in summary["results"]))


def kaggle_main(data):
    inputs, out = Path("/kaggle/input"), Path("/kaggle/working/out")
    project = Path("/tmp/work/physlib")
    env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ["PATH"])
    try:
        archives = sorted(p for p in inputs.rglob("lean_cache.tar.*") if p.suffix in {".gz", ".zst"})
        if len(archives) != 1:
            raise RuntimeError(f"Expected one Lean cache, found {len(archives)}")
        flags = ["-xzf"] if archives[0].suffix == ".gz" else ["--zstd", "-xf"]
        subprocess.run(["tar", *flags, str(archives[0]), "-C", "/"], check=True, timeout=3000)
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=project, text=True).strip()
        if rev != data["physlib_commit"]:
            raise RuntimeError(f"Unexpected Physlib revision: {rev}")
    except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
        out.mkdir(parents=True, exist_ok=True)
        results = [verdict(row, "cache_error") for row in data["rows"]]
        summary = {"failure": str(exc), "counts": counts([r["reason"] for r in results]), "results": results}
        write_json(out / "summary.json", summary)
        print(json.dumps(summary["counts"]), flush=True)
        raise
    summary = run(data, out, project, ["lake", "env", "lean"], env=env)
    if summary["failure"]:
        raise RuntimeError("P28 batch failed; see out/summary.json")
