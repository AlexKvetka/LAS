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


if __name__ == '__main__':
    kaggle_main(json.loads('{"batch_id":"d07a9c5055628c711a607149162a5d0419f5658921dc95d488f0254ae88b8a61","physlib_commit":"6231fbba670fa335efaf285c327cf518cda59e40","rows":[{"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.","name":"leviCivitaSymbol_eq_zero_of_eq","namespace":"","file":"Physlib/Mathematics/LeviCivita/Basic.lean","id":"control-01-same","lean_type":"p28_same% leviCivitaSymbol_eq_zero_of_eq","label":"same"},{"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.","name":"leviCivitaSymbol_eq_zero_of_eq","namespace":"","file":"Physlib/Mathematics/LeviCivita/Basic.lean","id":"control-01-corrupt-drop_premise","label":"corrupt","kind":"drop_premise","lean_type":"p28_mutate% leviCivitaSymbol_eq_zero_of_eq drop_premise"},{"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i ≠ j` carry the same value, the symbol is zero.","name":"leviCivitaSymbol_eq_zero_of_eq","namespace":"","file":"Physlib/Mathematics/LeviCivita/Basic.lean","id":"control-01-other_true","lean_type":"p28_decl% leviCivitaSymbol_eq_prod_prod_Ioi","label":"other_true"},{"docstring":"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.","name":"leviCivitaSymbol_eq_prod_prod_Ioi","namespace":"","file":"Physlib/Mathematics/LeviCivita/Basic.lean","id":"control-02-same","lean_type":"p28_same% leviCivitaSymbol_eq_prod_prod_Ioi","label":"same"},{"docstring":"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.","name":"leviCivitaSymbol_eq_prod_prod_Ioi","namespace":"","file":"Physlib/Mathematics/LeviCivita/Basic.lean","id":"control-02-corrupt-change_numeral","label":"corrupt","kind":"change_numeral","lean_type":"p28_mutate% leviCivitaSymbol_eq_prod_prod_Ioi change_numeral"},{"docstring":"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`.","name":"leviCivitaSymbol_eq_prod_prod_Ioi","namespace":"","file":"Physlib/Mathematics/LeviCivita/Basic.lean","id":"control-02-other_true","lean_type":"p28_decl% leviCivitaSymbol_eq_zero_of_eq","label":"other_true"},{"docstring":"The Poisson bracket is homogeneous of degree one in its second argument.","name":"ClassicalMechanics.poissonBracket_const_mul_right","namespace":"ClassicalMechanics","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","id":"control-05-same","lean_type":"p28_same% ClassicalMechanics.poissonBracket_const_mul_right","label":"same"},{"docstring":"The Poisson bracket is homogeneous of degree one in its second argument.","name":"ClassicalMechanics.poissonBracket_const_mul_right","namespace":"ClassicalMechanics","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","id":"control-05-corrupt-negate_conclusion","label":"corrupt","kind":"negate_conclusion","lean_type":"p28_mutate% ClassicalMechanics.poissonBracket_const_mul_right negate_conclusion"},{"docstring":"The Poisson bracket is homogeneous of degree one in its second argument.","name":"ClassicalMechanics.poissonBracket_const_mul_right","namespace":"ClassicalMechanics","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","id":"control-05-other_true","lean_type":"p28_decl% Space.deriv_dual","label":"other_true"},{"docstring":"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.","name":"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics","namespace":"FTheory.SU5.FluxesTen","file":"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean","id":"control-11-same","lean_type":"p28_same% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics","label":"same"},{"docstring":"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.","name":"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics","namespace":"FTheory.SU5.FluxesTen","file":"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean","id":"control-11-corrupt-strictness","label":"corrupt","kind":"strictness","lean_type":"p28_mutate% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics strictness"},{"docstring":"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`.","name":"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics","namespace":"FTheory.SU5.FluxesTen","file":"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean","id":"control-11-other_true","lean_type":"p28_decl% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth","label":"other_true"},{"docstring":"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.","name":"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth","namespace":"QuantumMechanics.SpaceDHilbertSpace","file":"Physlib/QuantumMechanics/Operators/Multiplication.lean","id":"control-12-same","lean_type":"p28_same% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth","label":"same"},{"docstring":"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.","name":"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth","namespace":"QuantumMechanics.SpaceDHilbertSpace","file":"Physlib/QuantumMechanics/Operators/Multiplication.lean","id":"control-12-corrupt-swap_inequality","label":"corrupt","kind":"swap_inequality","lean_type":"p28_mutate% QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth swap_inequality"},{"docstring":"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain.","name":"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth","namespace":"QuantumMechanics.SpaceDHilbertSpace","file":"Physlib/QuantumMechanics/Operators/Multiplication.lean","id":"control-12-other_true","lean_type":"p28_decl% FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics","label":"other_true"},{"id":"A-d01-r1-a1","name":"leviCivitaSymbol_eq_zero_of_eq","file":"Physlib/Mathematics/LeviCivita/Basic.lean","lean_type":"∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0","task_id":"d01","arm":"A"},{"id":"A-d01-r1-a3","name":"leviCivitaSymbol_eq_zero_of_eq","file":"Physlib/Mathematics/LeviCivita/Basic.lean","lean_type":"∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up])\\n    (i j : Fin 4) (hij : i ≠ j) (hb : b i = b j), ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0","task_id":"d01","arm":"A"},{"id":"B-d01-r1-a1","name":"leviCivitaSymbol_eq_zero_of_eq","file":"Physlib/Mathematics/LeviCivita/Basic.lean","lean_type":"∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0","reused_from":"A-d01-r1-a1","task_id":"d01","arm":"B"},{"id":"C-d01-r1-a1","name":"leviCivitaSymbol_eq_zero_of_eq","file":"Physlib/Mathematics/LeviCivita/Basic.lean","lean_type":"∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4}\\n    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita b = 0","reused_from":"A-d01-r1-a1","task_id":"d01","arm":"C"},{"id":"A-d02-r1-a2","name":"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2","file":"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean","lean_type":"∀ (v : StandardModel.HiggsVec), v ≠ 0 ↔\\n      (let M := !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) / ↑‖v‖];\\n      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)","task_id":"d02","arm":"A"},{"id":"A-d03-r1-a1","name":"ClassicalMechanics.poissonBracket_const_mul_right","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","lean_type":"∀ {X : Type u_1} [inst : NormedAddCommGroup X]\\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p\' => g p\' q) p)\\n    (h₂ : DifferentiableAt ℝ (fun q\' => g p q\') q), ClassicalMechanics.poissonBracket (fun p\' q\' => c * f p\' q\') g p q =\\n    c * ClassicalMechanics.poissonBracket f g p q","task_id":"d03","arm":"A"},{"id":"B-d03-r1-a1","name":"ClassicalMechanics.poissonBracket_const_mul_right","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","lean_type":"∀ {X : Type u_1} [inst : NormedAddCommGroup X]\\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p\' => g p\' q) p)\\n    (h₂ : DifferentiableAt ℝ (fun q\' => g p q\') q), ClassicalMechanics.poissonBracket (fun p\' q\' => c * f p\' q\') g p q =\\n    c * ClassicalMechanics.poissonBracket f g p q","reused_from":"A-d03-r1-a1","task_id":"d03","arm":"B"},{"id":"C-d03-r1-a1","name":"ClassicalMechanics.poissonBracket_const_mul_right","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","lean_type":"∀ {X : Type u_1} [inst : NormedAddCommGroup X]\\n    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\\n    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p\' => g p\' q) p)\\n    (h₂ : DifferentiableAt ℝ (fun q\' => g p q\') q), ClassicalMechanics.poissonBracket (fun p\' q\' => c * f p\' q\') g p q =\\n    c * ClassicalMechanics.poissonBracket f g p q","reused_from":"A-d03-r1-a1","task_id":"d03","arm":"C"},{"id":"A-d10-r1-a3","name":"PureU1.VectorLikeOddPlane.Shifted.swap_as_add","file":"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean","lean_type":"∀ {n : ℕ} {S S\' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\\n    (hoddshift : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S\'), S\'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j","task_id":"d10","arm":"A"},{"id":"A-d12-r1-a1","name":"Space.deriv_dual","file":"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean","lean_type":"∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i","task_id":"d12","arm":"A"},{"id":"B-d12-r1-a1","name":"Space.deriv_dual","file":"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean","lean_type":"∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i","reused_from":"A-d12-r1-a1","task_id":"d12","arm":"B"},{"id":"C-d12-r1-a1","name":"Space.deriv_dual","file":"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean","lean_type":"∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv i (k.dual) x = k.val i","reused_from":"A-d12-r1-a1","task_id":"d12","arm":"C"},{"id":"A-d13-r1-a3","name":"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows","file":"Physlib/Relativity/Causality/CausallyFollows.lean","lean_type":"∀ {u : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u), ‖u.spatialPart‖ ≤ u.timeComponent","task_id":"d13","arm":"A"},{"id":"A-d18-r1-a2","name":"spaceTime.γ.finrank_cliffordAlgebra_diracForm","file":"Physlib/Relativity/CliffordAlgebra.lean","lean_type":"Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = 16","task_id":"d18","arm":"A"},{"id":"A-d18-r1-a3","name":"spaceTime.γ.finrank_cliffordAlgebra_diracForm","file":"Physlib/Relativity/CliffordAlgebra.lean","lean_type":"Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 2 ^ 4","task_id":"d18","arm":"A"},{"id":"A-d19-r1-a2","name":"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows","file":"Physlib/Relativity/Causality/CausallyFollows.lean","lean_type":"∀ {d : ℕ} {u v : Lorentz.Vector d}\\n    (hd : d > 0) (hu : Lorentz.Vector.causallyFollows 0 u)\\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)","task_id":"d19","arm":"A"},{"id":"A-d19-r1-a3","name":"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows","file":"Physlib/Relativity/Causality/CausallyFollows.lean","lean_type":"∀ {u v : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u)\\n    (hv : Lorentz.Vector.causallyFollows 0 v), (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v) ↔\\n    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)","task_id":"d19","arm":"A"},{"id":"B-d04-r2-a1","name":"leviCivitaSymbol_eq_prod_prod_Ioi","file":"Physlib/Mathematics/LeviCivita/Basic.lean","lean_type":"∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n), leviCivitaSymbol g = Matrix.det fun i j => ↑δ[g i,j]","task_id":"d04","arm":"B"},{"id":"B-d10-r2-a1","name":"PureU1.VectorLikeOddPlane.Shifted.swap_as_add","file":"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean","lean_type":"∀ {n : ℕ} {S S\' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\\n    (h : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep (Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) (PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S\'), S\'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\\n      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j","task_id":"d10","arm":"B"},{"id":"C-d10-r2-a1","name":"PureU1.VectorLikeOddPlane.Shifted.swap_as_add","file":"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean","lean_type":"∀ {n : ℕ} {S S\' : (PureU1 (2 * n.succ)).LinSols}\\n    (j : Fin n) (hS : S.val = S\'.val) (hS\' : S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\\n      S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j) = S\'.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\\n      S\'.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)), S\'.val = S.val + (S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) -\\n      S.val (PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\\n      (PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j)","task_id":"d10","arm":"C"},{"id":"C-d18-r2-a1","name":"spaceTime.γ.finrank_cliffordAlgebra_diracForm","file":"Physlib/Relativity/CliffordAlgebra.lean","lean_type":"Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = ((2 : ℝ) ^ 4)","task_id":"d18","arm":"C"},{"id":"B-d18-r3-a1","name":"spaceTime.γ.finrank_cliffordAlgebra_diracForm","file":"Physlib/Relativity/CliffordAlgebra.lean","lean_type":"Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = ((2 : ℝ) ^ 4)","task_id":"d18","arm":"B"}],"prelude":"open Lean Elab Command Meta Term\\nset_option autoImplicit false\\nset_option linter.all false\\nset_option Elab.async false\\nuniverse u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 v w\\n\\nelab \\"p28_decl% \\" id:ident : term => return (← getConstInfo id.getId).type\\n\\nprivate partial def p28Rename (e : Expr) : Expr :=\\n  e.replace fun\\n    | .forallE n t b bi => some (.forallE (n.appendAfter \\"_p28\\") (p28Rename t) (p28Rename b) bi)\\n    | .lam n t b bi => some (.lam (n.appendAfter \\"_p28\\") (p28Rename t) (p28Rename b) bi)\\n    | _ => none\\n\\nelab \\"p28_same% \\" id:ident : term => do\\n  forallTelescope (← getConstInfo id.getId).type fun args body => do\\n    for i in [:args.size - 1] do\\n      let a ← args[i]!.fvarId!.getDecl\\n      let b ← args[i+1]!.fvarId!.getDecl\\n      if a.binderInfo.isExplicit && b.binderInfo.isExplicit &&\\n          (← isProp a.type) && (← isProp b.type) && !(b.type.containsFVar a.fvarId) then\\n        return p28Rename (← mkForallFVars ((args.set! i args[i+1]!).set! (i+1) args[i]!) body)\\n    return p28Rename (← mkForallFVars args body)\\n\\nprivate def p28Edit (kind : String) (e : Expr) : MetaM (Option Expr) := do\\n  let head := e.getAppFn\\n  let args := e.getAppArgs\\n  if args.size == 4 && (head.isConstOf ``LE.le || head.isConstOf ``LT.lt) then\\n    if kind == \\"swap_inequality\\" && args[2]! != args[3]! then\\n      return some (mkAppN head (args.swapIfInBounds 2 3))\\n    if kind == \\"strictness\\" && !args[0]!.hasLooseBVars then\\n      let op := if head.isConstOf ``LE.le then ``LT.lt else ``LE.le\\n      let cls := if head.isConstOf ``LE.le then ``LT else ``LE\\n      let levels := head.constLevels!\\n      if let some inst ← synthInstance? (mkApp (mkConst cls levels) args[0]!) then\\n        return some (mkAppN (mkConst op levels) (args.set! 1 inst))\\n  if kind == \\"change_numeral\\" then\\n    if let some n := e.rawNatLit? then\\n      return some (mkRawNatLit (n + 1))\\n    if head.isConstOf ``OfNat.ofNat && args.size == 3 && !args[0]!.hasLooseBVars then\\n      if let some n := args[1]!.rawNatLit? then\\n        let next := mkRawNatLit (n + 1)\\n        if let some inst ← synthInstance? (mkApp2 (mkConst ``OfNat head.constLevels!) args[0]! next) then\\n          return some (mkApp3 head args[0]! next inst)\\n  return none\\n\\nprivate partial def p28EditFirst (kind : String) (e : Expr) : StateRefT Bool MetaM Expr := do\\n  if ← get then return e\\n  if let some replacement ← p28Edit kind e then\\n    set true\\n    return replacement\\n  -- A numeral\'s encoded value and instance must change together.\\n  if e.isAppOfArity ``OfNat.ofNat 3 then return e\\n  e.traverseChildren (p28EditFirst kind)\\n\\nprivate def p28Mutate (kind : String) (info : ConstantInfo) : MetaM (Option Expr) :=\\n  forallTelescope info.type fun args body => do\\n    if kind == \\"negate_conclusion\\" then\\n      return some (← mkForallFVars args (mkApp (mkConst ``Not) body))\\n    if kind == \\"iff_to_imp\\" then\\n      if body.isAppOfArity ``Iff 2 then\\n        let parts := body.getAppArgs\\n        return some (← mkForallFVars args (← mkArrow parts[0]! parts[1]!))\\n      return none\\n    if kind != \\"drop_premise\\" then\\n      let (edited, changed) ← (p28EditFirst kind body).run false\\n      if changed then return some (← mkForallFVars args edited)\\n    let proof := if kind == \\"drop_premise\\" then\\n      (info.value? (allowOpaque := true)).map (·.beta args)\\n      else none\\n    for i in [:args.size] do\\n      let arg := args[i]!\\n      let decl ← arg.fvarId!.getDecl\\n      if !decl.binderInfo.isExplicit || !(← isProp decl.type) then continue\\n      let rest := args.extract (i + 1) args.size\\n      let dependent ← rest.anyM fun later => do\\n        return (← inferType later).containsFVar arg.fvarId!\\n      if dependent || body.containsFVar arg.fvarId! then continue\\n      let kept := args.extract 0 i\\n      if kind == \\"drop_premise\\" then\\n        if proof.any (·.containsFVar arg.fvarId!) then\\n          return some (← mkForallFVars (kept ++ rest) body)\\n        continue\\n      let (edited, changed) ← (p28EditFirst kind decl.type).run false\\n      if changed then\\n        return some (← mkForallFVars kept (← mkArrow edited (← mkForallFVars rest body)))\\n    return none\\n\\nelab \\"p28_mutate% \\" ref:ident kind:ident : term => do\\n  let some type ← p28Mutate kind.getId.toString (← getConstInfo ref.getId)\\n    | throwError \\"Mutation is inapplicable\\"\\n  return type\\n\\nelab \\"p28_variant \\" id:ident ref:ident kind:str : command => withRef id do\\n  let info ← getConstInfo ref.getId\\n  let some type ← liftTermElabM (p28Mutate kind.getString info)\\n    | logInfo \\"P28_MUTATION_INAPPLICABLE\\"\\n  let name := (← getCurrNamespace) ++ id.getId\\n  liftCoreM <| addDecl (.defnDecl {\\n    name, levelParams := info.levelParams,\\n    type := mkSort .zero, value := type, hints := .abbrev, safety := .safe })\\n\\nelab \\"p28_when \\" id:ident \\" in \\" cmd:command : command => do\\n  if let some info := (← getEnv).find? ((← getCurrNamespace) ++ id.getId) then\\n    if info.value?.any (·.hasSorry) then return\\n    elabCommand cmd\\n\\n-- Parsed strings have offsets in their own input. Report them at the owning command.\\nprivate def p28At (parsed ref : Syntax) : Syntax :=\\n  let start := ref.getPos?.getD 0\\n  let stop := ref.getTailPos?.getD start\\n  parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic start stop true)\\n\\nelab \\"p28_prop \\" id:ident input:str : command => do\\n  match Parser.runParserCategory (← getEnv) `term input.getString with\\n  | .error msg => throwErrorAt input msg\\n  | .ok parsed =>\\n    let prop : TSyntax `term := ⟨p28At parsed input.raw⟩\\n    elabCommand (← `(command| abbrev $id : Prop := $prop))\\n\\nprivate partial def p28Mentions (ref : String) (stx : Syntax) : Bool :=\\n  (stx.isIdent && (stx.getId.toString.splitOn \\".\\").contains ref) ||\\n    stx.getArgs.any (p28Mentions ref)\\n\\nprivate def p28Text (info : ConstantInfo) (ref : Name) : TermElabM (Except String String) := do\\n  let some original := info.value? | return .error \\"missing_candidate_value\\"\\n  let text ← withOptions (fun opts => opts.setBool `pp.fullNames true |>.setBool `pp.proofs true) do\\n    return (← ppExpr original).pretty 100\\n  let .ok stx ← pure (Parser.runParserCategory (← getEnv) `term text)\\n    | return .error \\"printed_parse_error\\"\\n  if original.getUsedConstants.contains ref || p28Mentions (ref.getString!) stx then\\n    return .error \\"reference_name_in_lean\\"\\n  try\\n    let stx := p28At stx (← getRef)\\n    let roundtrip ← Term.withLevelNames info.levelParams do\\n      Term.withoutErrToSorry do\\n        let e ← Term.elabTermEnsuringType stx (some (mkSort .zero))\\n        Term.synthesizeSyntheticMVarsNoPostponing\\n        instantiateMVars e\\n    if (← MonadLog.hasErrors) || roundtrip.hasExprMVar || roundtrip.hasSorry then\\n      return .error \\"printed_elaboration_error\\"\\n    if !(← isDefEq original roundtrip) then return .error \\"printed_type_changed\\"\\n    let roundtrip ← instantiateMVars roundtrip\\n    if roundtrip.getUsedConstants.contains ref then return .error \\"reference_name_in_lean\\"\\n    checkWithKernel roundtrip\\n    return .ok text\\n  catch _ =>\\n    return .error \\"printed_elaboration_error\\"\\n\\nelab \\"p28_export_start \\" : command => do\\n  let some file ← IO.getEnv \\"P28_CONTROLS_TEXT\\" | throwError \\"P28_CONTROLS_TEXT is missing\\"\\n  IO.FS.writeFile file \\"\\"\\n\\nelab \\"p28_export \\" id:ident ref:ident metadata:str : command => withRef id do\\n  let info ← getConstInfo ((← getCurrNamespace) ++ id.getId)\\n  match ← liftTermElabM (p28Text info ref.getId) with\\n  | .error reason => logInfo m!\\"P28_TEXT_REJECTED {reason}\\"\\n  | .ok text =>\\n    let .ok row := Json.parse metadata.getString | throwError \\"Invalid control metadata\\"\\n    let row := row.setObjVal! \\"lean_type\\" (toJson text)\\n    let some file ← IO.getEnv \\"P28_CONTROLS_TEXT\\" | throwError \\"P28_CONTROLS_TEXT is missing\\"\\n    IO.FS.withFile file .append fun handle => handle.putStrLn row.compress\\n    logInfo \\"P28_TEXT_EXPORTED\\"\\n\\nelab \\"p28_imp% \\" source:ident target:ident : term => do\\n  let prop (id : Ident) : TermElabM Expr := do\\n    let name ← realizeGlobalConstNoOverloadWithInfo id\\n    let info ← getConstInfo name\\n    return mkConst name ((List.range info.numLevelParams).map fun i =>\\n      Level.param (Name.mkSimple (\\"p28_u\\" ++ toString i)))\\n  mkArrow (← prop source) (← prop target)\\n\\n-- Unification may infer local arguments. Fill the rest only with introduced\\n-- variables, backtracking through local choices. No instance synthesis.\\nprivate partial def p28Arguments (locals : Array Expr) (args : List Expr) : MetaM Bool := do\\n  match args with\\n  | [] => return true\\n  | arg :: rest =>\\n    let arg ← instantiateMVars arg\\n    if locals.contains arg then\\n      p28Arguments locals rest\\n    else if arg.isMVar then\\n      for x in locals do\\n        let saved ← saveState\\n        if ← isDefEq (← inferType arg) (← inferType x) then\\n          arg.mvarId!.assign x\\n          if ← p28Arguments locals rest then\\n            return true\\n        saved.restore\\n      return false\\n    else\\n      return false\\n\\nprivate def p28Apply (h source target : Expr) (locals : Array Expr) : MetaM (Option Expr) := do\\n  let (args, _, conclusion) ← forallMetaTelescope source\\n  if (← isDefEq conclusion target) && (← p28Arguments locals args.toList) then\\n    return some (← instantiateMVars (mkAppN h args))\\n  return none\\n\\nprivate def p28Symmetry (target : Expr) : MetaM (Option Expr) := do\\n  let t ← whnf target\\n  let .const name levels := t.getAppFn | return none\\n  match name, t.getAppArgs.toList with\\n  | ``Eq, [α, a, b] => return some (mkAppN (mkConst ``Eq.symm levels) #[α, b, a])\\n  | ``HEq, [α, a, β, b] => return some (mkAppN (mkConst ``HEq.symm levels) #[β, b, α, a])\\n  | ``Iff, [a, b] => return some (mkAppN (mkConst ``Iff.symm levels) #[b, a])\\n  | _, _ => return none\\n\\nsyntax \\"p28_link%\\" : term\\n\\nelab_rules : term <= expected\\n  | `(p28_link%) => do\\n    let type ← whnf expected\\n    withLocalDeclD `h type.bindingDomain! fun h => do\\n      let src ← (·.getD type.bindingDomain!) <$> unfoldDefinition? type.bindingDomain!\\n      let dst ← (·.getD type.bindingBody!) <$> unfoldDefinition? type.bindingBody!\\n      if ← isDefEq src dst then\\n        return ← mkLambdaFVars #[h] h\\n      let proof ← forallTelescope dst fun locals target => do\\n        let saved ← saveState\\n        if let some proof ← p28Apply h src target locals then\\n          return ← mkLambdaFVars locals proof\\n        saved.restore\\n        if let some sym ← p28Symmetry target then\\n          let symType ← whnf (← inferType sym)\\n          if let some proof ← p28Apply h src symType.bindingDomain! locals then\\n            return ← mkLambdaFVars locals (mkApp sym proof)\\n        throwError \\"no structural proof from the hypothesis\\"\\n      mkLambdaFVars #[h] proof\\n\\n-- The proof spine must be h applied to introduced variables, optionally\\n-- inside a whitelist symmetry. Subject constants can occur in annotations\\n-- and in the parameters of a symmetry application.\\nprivate def p28Symmetries : List (Name × Nat) :=\\n  [(``Eq.symm, 4), (``HEq.symm, 5), (``Iff.symm, 3)]\\n\\nprivate partial def p28Spine (e : Expr) (depth : Nat := 0) : Bool :=\\n  match e.consumeMData with\\n  | .lam _ _ body _ => p28Spine body (depth + 1)\\n  | body =>\\n    let args := body.getAppArgs\\n    match body.getAppFn with\\n    | .bvar i => depth > 0 && i == depth - 1 &&\\n        args.all (fun x => x.isBVar && x.bvarIdx! < i)\\n    | .const n _ => (p28Symmetries.lookup n).any (fun arity =>\\n        args.size == arity && p28Spine args.back! depth)\\n    | _ => false\\n\\nelab \\"p28_prove \\" id:ident \\" forbid \\" ref:ident \\" : \\" type:term \\" := \\" proof:term : command =>\\n  withRef id do\\n    let env ← getEnv\\n    try\\n      elabCommand (← `(command| theorem $id : $type := $proof))\\n      let name := (← getCurrNamespace) ++ id.getId\\n      let info ← getConstInfo name\\n      let some value := info.value? (allowOpaque := true) | throwError \\"missing proof value\\"\\n      let allowed ← liftTermElabM do\\n        let src := info.type.bindingDomain!\\n        let dst := info.type.bindingBody!\\n        let a ← (·.getD src) <$> unfoldDefinition? src\\n        let b ← (·.getD dst) <$> unfoldDefinition? dst\\n        pure (a.getUsedConstants ++ b.getUsedConstants ++ src.getUsedConstants ++ dst.getUsedConstants)\\n      let used := value.getUsedConstants.qsort Name.quickLt\\n      let blocked := used.filter fun n => n == ref.getId || n == ``sorryAx ||\\n        !(allowed.contains n || (p28Symmetries.lookup n).isSome)\\n      let audit := Json.mkObj [\\n        (\\"proof\\", toJson id.getId.toString), (\\"constants\\", toJson (used.map Name.toString)),\\n        (\\"blocked\\", toJson (blocked.map Name.toString)), (\\"spine\\", toJson (p28Spine value))]\\n      logInfoAt id m!\\"P28_AUDIT {audit.compress}\\"\\n    finally\\n      setEnv env\\n"}'))
