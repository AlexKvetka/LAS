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


def source_opens(project, file):
    root = project.resolve()
    source = (root / file).resolve()
    if not source.is_relative_to(root) or not source.is_file():
        raise ValueError(f"Missing PhysLib source: {file}")
    lines = (line.split("--", 1)[0].rstrip()
             for line in source.read_text(encoding="utf-8").splitlines())
    return list(dict.fromkeys(line for line in lines
                              if OPEN_LINE.fullmatch(line) and not line.endswith(" in")))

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


if __name__ == '__main__':
    data = {'batch_id': 'df86d7ac1d86bb612b8175ea40a5467f631bdec1cf10564a94a174a080f451c6',
 'physlib_commit': '6231fbba670fa335efaf285c327cf518cda59e40',
 'profiles': [{'name': 'structural',
               'heartbeats': 80000,
               'tactics': 'first\n'
                          '    | exact h\n'
                          '    | (intros; exact h)\n'
                          '    | (intros; apply h <;> assumption)\n'
                          '    | (intros; symm; apply h <;> assumption)\n'
                          '    | (simpa only using h)\n'
                          '    | (intros; apply le_of_lt; apply h <;> assumption)\n'
                          '    | (intro x; apply h <;> assumption)\n'
                          '    | (intros; simpa only using h)\n'
                          '    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 '
                          '}))\n'
                          '    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 '
                          '}))\n'
                          '    | (simpa using h)\n'
                          '    | (intros; simp_all; done)'},
              {'name': 'aesop',
               'heartbeats': 120000,
               'tactics': 'first\n'
                          '    | exact h\n'
                          '    | (intros; exact h)\n'
                          '    | (intros; apply h <;> assumption)\n'
                          '    | (intros; symm; apply h <;> assumption)\n'
                          '    | (simpa only using h)\n'
                          '    | (intros; apply le_of_lt; apply h <;> assumption)\n'
                          '    | (intro x; apply h <;> assumption)\n'
                          '    | (intros; simpa only using h)\n'
                          '    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 '
                          '}))\n'
                          '    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 '
                          '}))\n'
                          '    | (simpa using h)\n'
                          '    | (intros; simp_all; done)\n'
                          '    | (intros; aesop (config := { maxRuleApplications := 60 }))'},
              {'name': 'exact_search',
               'heartbeats': 120000,
               'tactics': 'first\n'
                          '    | exact h\n'
                          '    | (intros; exact h)\n'
                          '    | (intros; apply h <;> assumption)\n'
                          '    | (intros; symm; apply h <;> assumption)\n'
                          '    | (simpa only using h)\n'
                          '    | (intros; apply le_of_lt; apply h <;> assumption)\n'
                          '    | (intro x; apply h <;> assumption)\n'
                          '    | (intros; simpa only using h)\n'
                          '    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 '
                          '}))\n'
                          '    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 '
                          '}))\n'
                          '    | (simpa using h)\n'
                          '    | (intros; simp_all; done)\n'
                          '    | (intros; exact?)'}],
 'prelude': 'open Lean Elab Command Meta Term\n'
            'set_option autoImplicit false\n'
            'set_option linter.all false\n'
            'set_option Elab.async false\n'
            'universe u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 v w\n'
            '\n'
            'private partial def p15Rename (expr : Expr) : Expr :=\n'
            '  expr.replace fun\n'
            '    | .forallE n type body bi =>\n'
            '      some (.forallE (Name.mkSimple (n.toString ++ "_p15")) (p15Rename type) '
            '(p15Rename body) bi)\n'
            '    | .lam n type body bi =>\n'
            '      some (.lam (Name.mkSimple (n.toString ++ "_p15")) (p15Rename type) (p15Rename '
            'body) bi)\n'
            '    | _ => none\n'
            '\n'
            '-- Prefer permuting premises, then ordinary arguments. Keep implicit/instance\n'
            '-- binder order and never move an argument before one that its type uses.\n'
            'private def p15Reorder (args : Array Expr) (wantProps : Bool) : MetaM (Option (Array '
            'Expr)) := do\n'
            '  for i in [:args.size - 1] do\n'
            '    let a := args[i]!\n'
            '    let b := args[i + 1]!\n'
            '    let da ← a.fvarId!.getDecl\n'
            '    let db ← b.fvarId!.getDecl\n'
            '    if da.binderInfo.isExplicit && db.binderInfo.isExplicit &&\n'
            '        (← isProp da.type) == wantProps && (← isProp db.type) == wantProps &&\n'
            '        !(db.type.containsFVar a.fvarId!) then\n'
            '      return some ((args.set! i b).set! (i + 1) a)\n'
            '  return none\n'
            '\n'
            'elab "p15_reference% " id:ident : term => do\n'
            '  return (← getConstInfo id.getId).type\n'
            '\n'
            'elab "p15_control% " id:ident : term => do\n'
            '  let refType := (← getConstInfo id.getId).type\n'
            '  forallTelescope refType fun args body => do\n'
            '    let premises ← p15Reorder args true\n'
            '    let reordered ← match premises with\n'
            '      | some xs => pure (some xs)\n'
            '      | none => p15Reorder args false\n'
            '    let control ← mkForallFVars (reordered.getD args) body\n'
            '    let renamed := p15Rename control\n'
            '    if reordered.isSome then\n'
            '      logInfoAt id "P15_PERMUTED"\n'
            '    if (control.find? fun e => e.isForall || e.isLambda).isSome then\n'
            '      logInfoAt id "P15_RENAMED"\n'
            '    return renamed\n'
            '\n'
            '-- Both sides of the implication must be checked at the same universe levels.\n'
            'elab "p15_imp% " source:ident target:ident : term => do\n'
            '  let prop (id : Ident) : TermElabM Expr := do\n'
            '    let name ← realizeGlobalConstNoOverloadWithInfo id\n'
            '    let info ← getConstInfo name\n'
            '    let levels := (List.range info.numLevelParams).map fun i =>\n'
            '      Level.param (Name.mkSimple ("p15_u" ++ toString i))\n'
            '    return mkConst name levels\n'
            '  mkArrow (← prop source) (← prop target)\n'
            '\n'
            'elab "p15_prop " id:ident input:str : command => do\n'
            '  match Parser.runParserCategory (← getEnv) `term input.getString with\n'
            '  | .error msg => throwErrorAt input msg\n'
            '  | .ok parsed =>\n'
            '    let pos := input.raw.getPos?.getD 0\n'
            '    let endPos := input.raw.getTailPos?.getD pos\n'
            '    let proposition : TSyntax `term :=\n'
            '      ⟨parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic pos endPos true)⟩\n'
            '    elabCommand (← `(command| abbrev $id : Prop := $proposition))\n'
            '\n'
            '-- Audit the proof (including dependencies) and restore the environment\n'
            '-- so later tactic searches cannot reuse earlier proofs from this batch.\n'
            'elab "p15_prove " id:ident " : " type:term " := " proof:term : command => withRef id '
            'do\n'
            '  let env ← getEnv\n'
            '  try\n'
            '    elabCommand (← `(command| theorem $id : $type := $proof))\n'
            '    elabCommand (← `(command| #print axioms $id))\n'
            '  finally\n'
            '    setEnv env\n',
 'rows': [{'file': 'Physlib/Mathematics/LeviCivita/Basic.lean',
           'id': 'A-d01-r1-a1',
           'lean_type': '∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up]} {i j : Fin 4}\n'
                        '    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis '
                        '![realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr '
                        'realLorentzTensor.leviCivita b = 0',
           'name': 'leviCivitaSymbol_eq_zero_of_eq',
           'original': '∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j '
                       ': ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0',
           'task_id': 'd01',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Mathematics/LeviCivita/Basic.lean',
           'id': 'A-d01-r1-a3',
           'lean_type': '∀ (b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up])\n'
                        '    (i j : Fin 4) (hij : i ≠ j) (hb : b i = b j), '
                        '((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0',
           'name': 'leviCivitaSymbol_eq_zero_of_eq',
           'original': '∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j '
                       ': ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0',
           'task_id': 'd01',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Mathematics/LeviCivita/Basic.lean',
           'id': 'B-d01-r1-a1',
           'lean_type': '∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up]} {i j : Fin 4}\n'
                        '    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis '
                        '![realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr '
                        'realLorentzTensor.leviCivita b = 0',
           'name': 'leviCivitaSymbol_eq_zero_of_eq',
           'original': '∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j '
                       ': ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0',
           'task_id': 'd01',
           'arm': 'B',
           'reused_from': 'A-d01-r1-a1',
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Mathematics/LeviCivita/Basic.lean',
           'id': 'C-d01-r1-a1',
           'lean_type': '∀ {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up]} {i j : Fin 4}\n'
                        '    (hij : i ≠ j) (hb : b i = b j), (TensorSpecies.Tensor.basis '
                        '![realLorentzTensor.Color.up, realLorentzTensor.Color.up, '
                        'realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr '
                        'realLorentzTensor.leviCivita b = 0',
           'name': 'leviCivitaSymbol_eq_zero_of_eq',
           'original': '∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j '
                       ': ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0',
           'task_id': 'd01',
           'arm': 'C',
           'reused_from': 'A-d01-r1-a1',
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Particles/StandardModel/HiggsBoson/Basic.lean',
           'id': 'A-d02-r1-a2',
           'lean_type': '∀ (v : StandardModel.HiggsVec), v ≠ 0 ↔\n'
                        '      (let M := !![v.ofLp 1 / ↑‖v‖, -v.ofLp 0 / ↑‖v‖; (starRingEnd ((fun '
                        'x => ℂ) 0)) (v.ofLp 0) / ↑‖v‖, (starRingEnd ((fun x => ℂ) 1)) (v.ofLp 1) '
                        '/ ↑‖v‖];\n'
                        '      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0)',
           'name': 'StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2',
           'original': '∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => '
                       '↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}',
           'task_id': 'd02',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': False,
           'p11_equivalent': None},
          {'file': 'Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean',
           'id': 'A-d03-r1-a1',
           'lean_type': '∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n'
                        '    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n'
                        "    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' "
                        'q) p)\n'
                        "    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), "
                        "ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n"
                        '    c * ClassicalMechanics.poissonBracket f g p q',
           'name': 'ClassicalMechanics.poissonBracket_const_mul_right',
           'original': '∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace '
                       'ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n'
                       "  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => "
                       "g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') "
                       'p q = c * ClassicalMechanics.poissonBracket f g p q',
           'task_id': 'd03',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean',
           'id': 'B-d03-r1-a1',
           'lean_type': '∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n'
                        '    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n'
                        "    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' "
                        'q) p)\n'
                        "    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), "
                        "ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n"
                        '    c * ClassicalMechanics.poissonBracket f g p q',
           'name': 'ClassicalMechanics.poissonBracket_const_mul_right',
           'original': '∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace '
                       'ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n'
                       "  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => "
                       "g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') "
                       'p q = c * ClassicalMechanics.poissonBracket f g p q',
           'task_id': 'd03',
           'arm': 'B',
           'reused_from': 'A-d03-r1-a1',
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean',
           'id': 'C-d03-r1-a1',
           'lean_type': '∀ {X : Type u_1} [inst : NormedAddCommGroup X]\n'
                        '    [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ)\n'
                        "    (f g : X → X → ℝ) (p q : X) (h₁ : DifferentiableAt ℝ (fun p' => g p' "
                        'q) p)\n'
                        "    (h₂ : DifferentiableAt ℝ (fun q' => g p q') q), "
                        "ClassicalMechanics.poissonBracket (fun p' q' => c * f p' q') g p q =\n"
                        '    c * ClassicalMechanics.poissonBracket f g p q',
           'name': 'ClassicalMechanics.poissonBracket_const_mul_right',
           'original': '∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace '
                       'ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\n'
                       "  DifferentiableAt ℝ (fun p' => g p' q) p → DifferentiableAt ℝ (fun q' => "
                       "g p q') q → ClassicalMechanics.poissonBracket f (fun p' q' => c * g p' q') "
                       'p q = c * ClassicalMechanics.poissonBracket f g p q',
           'task_id': 'd03',
           'arm': 'C',
           'reused_from': 'A-d03-r1-a1',
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean',
           'id': 'A-d10-r1-a3',
           'lean_type': "∀ {n : ℕ} {S S' : (PureU1 (2 * n.succ)).LinSols} (j : Fin n)\n"
                        '    (hoddshift : ((PureU1.FamilyPermutations (2 * n.succ)).linSolRep '
                        '(Equiv.swap (PureU1.VectorLikeEvenPlane.evenShiftFst j) '
                        "(PureU1.VectorLikeEvenPlane.evenShiftSnd j))) S = S'), S'.val = S.val + "
                        '(S.val (PureU1.VectorLikeEvenPlane.evenShiftSnd j) - S.val '
                        '(PureU1.VectorLikeEvenPlane.evenShiftFst j)) •\n'
                        '      PureU1.VectorLikeEvenPlane.Shifted.basisAsCharges j',
           'name': 'PureU1.VectorLikeOddPlane.Shifted.swap_as_add',
           'original': "∀ {n : ℕ} {S S' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\n"
                       '  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap '
                       '(PureU1.VectorLikeOddPlane.oddShiftFst j) '
                       "(PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S' →\n"
                       "    S'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - "
                       'S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • '
                       'PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j',
           'task_id': 'd10',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean',
           'id': 'A-d12-r1-a1',
           'lean_type': '∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv '
                        'i (k.dual) x = k.val i',
           'name': 'Space.deriv_dual',
           'original': '∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] '
                       '(⇑x.dual) k = x.val i',
           'task_id': 'd12',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean',
           'id': 'B-d12-r1-a1',
           'lean_type': '∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv '
                        'i (k.dual) x = k.val i',
           'name': 'Space.deriv_dual',
           'original': '∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] '
                       '(⇑x.dual) k = x.val i',
           'task_id': 'd12',
           'arm': 'B',
           'reused_from': 'A-d12-r1-a1',
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean',
           'id': 'C-d12-r1-a1',
           'lean_type': '∀ {d : ℕ} (i : Fin d) (k : WaveVectorSpace d) (x : Space d), Space.deriv '
                        'i (k.dual) x = k.val i',
           'name': 'Space.deriv_dual',
           'original': '∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] '
                       '(⇑x.dual) k = x.val i',
           'task_id': 'd12',
           'arm': 'C',
           'reused_from': 'A-d12-r1-a1',
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Relativity/Causality/CausallyFollows.lean',
           'id': 'A-d13-r1-a3',
           'lean_type': '∀ {u : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u), '
                        '‖u.spatialPart‖ ≤ u.timeComponent',
           'name': 'Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows',
           'original': '∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → '
                       '‖u.spatialPart‖ ≤ u.timeComponent',
           'task_id': 'd13',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Relativity/CliffordAlgebra.lean',
           'id': 'A-d18-r1-a2',
           'lean_type': 'Module.finrank ℝ ↥spaceTime.γ.diracAlgebra = 16',
           'name': 'spaceTime.γ.finrank_cliffordAlgebra_diracForm',
           'original': 'Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16',
           'task_id': 'd18',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Relativity/CliffordAlgebra.lean',
           'id': 'A-d18-r1-a3',
           'lean_type': 'Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 2 ^ 4',
           'name': 'spaceTime.γ.finrank_cliffordAlgebra_diracForm',
           'original': 'Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16',
           'task_id': 'd18',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': True},
          {'file': 'Physlib/Relativity/Causality/CausallyFollows.lean',
           'id': 'A-d19-r1-a2',
           'lean_type': '∀ {d : ℕ} {u v : Lorentz.Vector d}\n'
                        '    (hd : d > 0) (hu : Lorentz.Vector.causallyFollows 0 u)\n'
                        '    (hv : Lorentz.Vector.causallyFollows 0 v), '
                        '(Lorentz.Vector.minkowskiProduct u) v = '
                        '√((Lorentz.Vector.minkowskiProduct u) u) * '
                        '√((Lorentz.Vector.minkowskiProduct v) v) ↔\n'
                        '    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)',
           'name': 'Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows',
           'original': '∀ {d : ℕ} {u v : Lorentz.Vector d},\n'
                       '  Lorentz.Vector.causallyFollows 0 u →\n'
                       '    Lorentz.Vector.causallyFollows 0 v →\n'
                       '      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = '
                       '√((Lorentz.Vector.minkowskiProduct u) u) + '
                       '√((Lorentz.Vector.minkowskiProduct v) v) ↔\n'
                       '        (Lorentz.Vector.minkowskiProduct u) v = '
                       '√((Lorentz.Vector.minkowskiProduct u) u) * '
                       '√((Lorentz.Vector.minkowskiProduct v) v))',
           'task_id': 'd19',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False},
          {'file': 'Physlib/Relativity/Causality/CausallyFollows.lean',
           'id': 'A-d19-r1-a3',
           'lean_type': '∀ {u v : Lorentz.Vector 4} (hu : Lorentz.Vector.causallyFollows 0 u)\n'
                        '    (hv : Lorentz.Vector.causallyFollows 0 v), '
                        '(Lorentz.Vector.minkowskiProduct u) v = '
                        '√((Lorentz.Vector.minkowskiProduct u) u) * '
                        '√((Lorentz.Vector.minkowskiProduct v) v) ↔\n'
                        '    ∃ μ, 0 ≤ μ ∧ (v = μ • u ∨ u = μ • v)',
           'name': 'Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows',
           'original': '∀ {d : ℕ} {u v : Lorentz.Vector d},\n'
                       '  Lorentz.Vector.causallyFollows 0 u →\n'
                       '    Lorentz.Vector.causallyFollows 0 v →\n'
                       '      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = '
                       '√((Lorentz.Vector.minkowskiProduct u) u) + '
                       '√((Lorentz.Vector.minkowskiProduct v) v) ↔\n'
                       '        (Lorentz.Vector.minkowskiProduct u) v = '
                       '√((Lorentz.Vector.minkowskiProduct u) u) * '
                       '√((Lorentz.Vector.minkowskiProduct v) v))',
           'task_id': 'd19',
           'arm': 'A',
           'reused_from': None,
           'p11_reference_ok': True,
           'p11_equivalent': False}]}
    kaggle_main(data)
