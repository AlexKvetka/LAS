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


if __name__ == '__main__':
    kaggle_main(json.loads('{"profiles":[{"name":"p11","heartbeats":40000,"tactics":"first\\n    | exact h\\n    | (intros; exact h)\\n    | (intros; apply h <;> assumption)\\n    | (intros; symm; apply h <;> assumption)\\n    | (simpa only using h)\\n    | (intros; apply le_of_lt; apply h <;> assumption)"},{"name":"structural","heartbeats":80000,"tactics":"first\\n    | exact h\\n    | (intros; exact h)\\n    | (intros; apply h <;> assumption)\\n    | (intros; symm; apply h <;> assumption)\\n    | (simpa only using h)\\n    | (intros; apply le_of_lt; apply h <;> assumption)\\n    | (intro x; apply h <;> assumption)\\n    | (intros; simpa only using h)\\n    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))\\n    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))\\n    | (simpa using h)\\n    | (intros; simp_all; done)"},{"name":"aesop","heartbeats":120000,"tactics":"first\\n    | exact h\\n    | (intros; exact h)\\n    | (intros; apply h <;> assumption)\\n    | (intros; symm; apply h <;> assumption)\\n    | (simpa only using h)\\n    | (intros; apply le_of_lt; apply h <;> assumption)\\n    | (intro x; apply h <;> assumption)\\n    | (intros; simpa only using h)\\n    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))\\n    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))\\n    | (simpa using h)\\n    | (intros; simp_all; done)\\n    | (intros; aesop (config := { maxRuleApplications := 60 }))"},{"name":"exact_search","heartbeats":120000,"tactics":"first\\n    | exact h\\n    | (intros; exact h)\\n    | (intros; apply h <;> assumption)\\n    | (intros; symm; apply h <;> assumption)\\n    | (simpa only using h)\\n    | (intros; apply le_of_lt; apply h <;> assumption)\\n    | (intro x; apply h <;> assumption)\\n    | (intros; simpa only using h)\\n    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))\\n    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))\\n    | (simpa using h)\\n    | (intros; simp_all; done)\\n    | (intros; exact?)"}],"rows":[{"name":"leviCivitaSymbol_eq_zero_of_eq","file":"Physlib/Mathematics/LeviCivita/Basic.lean","split":"dev","original":"∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i = g j → leviCivitaSymbol g = 0","mutant":"∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i ≠ g j → leviCivitaSymbol g = 0","mutation":"eq_ne","lean_mutant":"∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {g : ι → ι} {i j : ι}, i ≠ j → g i ≠ g j → leviCivitaSymbol g = 0"},{"name":"StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2","file":"Physlib/Particles/StandardModel/HiggsBoson/Basic.lean","split":"dev","original":"∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 0}","mutant":"∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun v i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 1}","mutation":"const+1","lean_mutant":"∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n (fun (v : HiggsVec) i j => ↑(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) i j) {v | v ≠ 1}"},{"name":"ClassicalMechanics.poissonBracket_const_mul_right","file":"Physlib/ClassicalMechanics/HamiltonianMechanics/PoissonBracket.lean","split":"dev","original":"∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\\n  DifferentiableAt ℝ (fun p\' => g p\' q) p → DifferentiableAt ℝ (fun q\' => g p q\') q → ClassicalMechanics.poissonBracket f (fun p\' q\' => c * g p\' q\') p q = c * ClassicalMechanics.poissonBracket f g p q","mutant":"∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\\n  DifferentiableAt ℝ (fun p\' => g p\' q) p → DifferentiableAt ℝ (fun q\' => g p q\') q → ClassicalMechanics.poissonBracket g (fun p\' q\' => c * g p\' q\') p q = c * ClassicalMechanics.poissonBracket f g p q","mutation":"var_swap","lean_mutant":"∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] (c : ℝ) (f g : X → X → ℝ) (p q : X),\\n  DifferentiableAt ℝ (fun p\' => g p\' q) p → DifferentiableAt ℝ (fun q\' => g p q\') q → ClassicalMechanics.poissonBracket g (fun p\' q\' => c * g p\' q\') p q = c * ClassicalMechanics.poissonBracket f g p q"},{"name":"leviCivitaSymbol_eq_prod_prod_Ioi","file":"Physlib/Mathematics/LeviCivita/Basic.lean","split":"dev","original":"∀ {n : ℕ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1","mutant":"∀ {n : ℤ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1","mutation":"type","lean_mutant":"∀ {n : ℤ} (g : Fin n → Fin n), leviCivitaSymbol g = ∏ i, ∏ j > i, if g i < g j then 1 else if g i = g j then 0 else -1"},{"name":"PositiveRealUnitCore.scale_div","file":"Physlib/Units/PositiveRealUnit.lean","split":"dev","original":"∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 < ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y","mutant":"∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 ≤ ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y","mutation":"rel","lean_mutant":"∀ {U : Type} [inst : PositiveRealUnitCore U] (x y : U) (hr : 0 ≤ ↑(y / x)), PositiveRealUnitCore.scale (↑(y / x)) x hr = y"},{"name":"SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ","file":"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean","split":"dev","original":"∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h + SULieAlgebra.singleℂ q p ⋯)","mutant":"∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h - SULieAlgebra.singleℂ q p ⋯)","mutation":"sign","lean_mutant":"∀ {n : ℕ} {p q : Fin n} (h : p ≠ q), ∃ g, SULieAlgebra.diagDiffℂ p q = (SULieAlgebra.adjointℂ g) (SULieAlgebra.singleℂ p q h - SULieAlgebra.singleℂ q p h.symm)"},{"name":"ClassicalMechanics.ReferenceFrame.Vector.inner_euclidean_if_orthonormal","file":"Physlib/SpaceAndTime/ReferenceFrame.lean","split":"dev","original":"∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w = ∑ i, v.components i * w.components i","mutant":"∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w ≠ ∑ i, v.components i * w.components i","mutation":"eq_ne","lean_mutant":"∀ {d : ℕ} {frame : ClassicalMechanics.ReferenceFrame d} [h : Fact frame.Orthonormal] (v w : frame.Vector), inner ℝ v w ≠ ∑ i, v.components i * w.components i"},{"name":"SULieAlgebra.isIrreducible_adjointℂ","file":"Physlib/Mathematics/Groups/SpecialUnitary/LieAlgebra/Adjoint.lean","split":"dev","original":"∀ {n : ℕ}, 2 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible","mutant":"∀ {n : ℕ}, 4 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible","mutation":"const*2","lean_mutant":"∀ {n : ℕ}, 4 ≤ n → SULieAlgebra.adjointℂ.IsIrreducible"},{"name":"FTheory.SU5.FluxesTen.chiralIndicesOfE_le_three_of_noExotics","file":"Physlib/StringTheory/FTheory/SU5/Fluxes/NoExotics/ChiralIndices.lean","split":"dev","original":"∀ (F : FTheory.SU5.FluxesTen), F.NoExotics → ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3","mutant":"∀ (F : FTheory.SU5.FluxesTen), F.NoExotics ↔ ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3","mutation":"imp_to_iff","lean_mutant":"∀ (F : FTheory.SU5.FluxesTen), F.NoExotics ↔ ∀ ci ∈ F.chiralIndicesOfE, ci ≤ 3"},{"name":"PureU1.VectorLikeOddPlane.Shifted.swap_as_add","file":"Physlib/QFT/QED/AnomalyCancellation/Odd/BasisLinear.lean","split":"dev","original":"∀ {n : ℕ} {S S\' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\\n  ((PureU1.FamilyPermutations (2 * n + 1)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S\' →\\n    S\'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j","mutant":"∀ {n : ℕ} {S S\' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\\n  ((PureU1.FamilyPermutations (2 * n + 0)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S\' →\\n    S\'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j","mutation":"const-1","lean_mutant":"∀ {n : ℕ} {S S\' : (PureU1 (2 * n + 1)).LinSols} (j : Fin n),\\n  ((PureU1.FamilyPermutations (2 * n + 0)).linSolRep (Equiv.swap (PureU1.VectorLikeOddPlane.oddShiftFst j) (PureU1.VectorLikeOddPlane.oddShiftSnd j))) S = S\' →\\n    S\'.val = S.val + (S.val (PureU1.VectorLikeOddPlane.oddShiftSnd j) - S.val (PureU1.VectorLikeOddPlane.oddShiftFst j)) • PureU1.VectorLikeOddPlane.Shifted.basisAsCharges j"},{"name":"SM.toSpecies_sum_invariant","file":"Physlib/Particles/StandardModel/AnomalyCancellation/Permutations.lean","split":"dev","original":"∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\\n  ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i","mutant":"∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\\n  ∑ i, ((fun a =≥ a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i","mutation":"rel","lean_mutant":"∀ {n : ℕ} (m : ℕ) (f : SM.PermGroup n) (S : (SMCharges n).Charges) (j : Fin 5),\\n  ∑ i, ((fun a =≥ a ^ m) ∘ (SMCharges.toSpecies j) ((SM.repCharges f) S)) i = ∑ i, ((fun a => a ^ m) ∘ (SMCharges.toSpecies j) S) i"},{"name":"Space.deriv_dual","file":"Physlib/SpaceAndTime/WaveVectorSpace/DualPairing.lean","split":"dev","original":"∀ {d : ℕ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i","mutant":"∀ {d : ℤ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i","mutation":"type","lean_mutant":"∀ {d : ℤ} (i : Fin d) (x : Space d) (k : WaveVectorSpace d), ∂[i] (⇑x.dual) k = x.val i"},{"name":"Lorentz.Vector.norm_spatialPart_le_timeComponent_of_causallyFollows","file":"Physlib/Relativity/Causality/CausallyFollows.lean","split":"dev","original":"∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u → ‖u.spatialPart‖ ≤ u.timeComponent","mutant":"∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u ↔ ‖u.spatialPart‖ ≤ u.timeComponent","mutation":"imp_to_iff","lean_mutant":"∀ {d : ℕ} {u : Lorentz.Vector d}, Lorentz.Vector.causallyFollows 0 u ↔ ‖u.spatialPart‖ ≤ u.timeComponent"},{"name":"QuantumMechanics.SpaceDHilbertSpace.mulOperator_domain_ge_of_hasTemperateGrowth","file":"Physlib/QuantumMechanics/Operators/Multiplication.lean","split":"dev","original":"∀ {d : ℕ} {f : Space d → ℂ},\\n  Function.HasTemperateGrowth f → ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain","mutant":"∀ {d : ℕ} {f : Space d → ℂ},\\n  Function.HasTemperateGrowth f ↔ ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain","mutation":"imp_to_iff","lean_mutant":"∀ {d : ℕ} {f : Space d → ℂ},\\n  Function.HasTemperateGrowth f ↔ ∀ (μ : MeasureTheory.Measure (Space d)) [inst : μ.HasTemperateGrowth] [μ.IsOpenPosMeasure], QuantumMechanics.SpaceDHilbertSpace.SchwartzSubmodule d μ ≤ (𝓜 μ f).domain"},{"name":"Fermion.DualRightHandedWeyl.eq_smul_contr","file":"Physlib/Relativity/Fermions/Weyl/Contraction.lean","split":"dev","original":"∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\\n  ∃ z, B = z • Fermion.DualRightHandedWeyl.contr","mutant":"∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\\n  ∃ z, B ≠ z • Fermion.DualRightHandedWeyl.contr","mutation":"eq_ne","lean_mutant":"∀ (B : (Fermion.DualRightHandedWeyl.rep.tprod Fermion.RightHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)),\\n  ∃ z, B ≠ z • Fermion.DualRightHandedWeyl.contr"},{"name":"complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod","file":"Physlib/Relativity/Tensors/LeviCivita/Complex.lean","split":"dev","original":"complexLorentzTensor.leviCivita =\\n  complexLorentzTensor.ofGaussianInt fun b =>\\n    ↑(∏ i,\\n        ∏ j > i,\\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -1)","mutant":"complexLorentzTensor.leviCivita =\\n  complexLorentzTensor.ofGaussianInt fun b =>\\n    ↑(∏ i,\\n        ∏ j > i,\\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 1\\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr ⋯) (b j)) then 0 else -0)","mutation":"const-1","lean_mutant":"complexLorentzTensor.leviCivita =\\n  complexLorentzTensor.ofGaussianInt fun b =>\\n    ↑(∏ i,\\n        ∏ j > i,\\n          if finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases i <;> rfl)) (b i)) < finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases j <;> rfl)) (b j)) then 1\\n          else if finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases i <;> rfl)) (b i)) = finSumFinEquiv ((TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) (by fin_cases j <;> rfl)) (b j)) then 0 else -0)"},{"name":"Fermion.LeftHandedWeyl.eq_smul_contr","file":"Physlib/Relativity/Fermions/Weyl/Contraction.lean","split":"dev","original":"∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B = z • Fermion.LeftHandedWeyl.contr","mutant":"∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B ≠ z • Fermion.LeftHandedWeyl.contr","mutation":"eq_ne","lean_mutant":"∀ (B : (Fermion.LeftHandedWeyl.rep.tprod Fermion.DualLeftHandedWeyl.rep).IntertwiningMap (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) ℂ)), ∃ z, B ≠ z • Fermion.LeftHandedWeyl.contr"},{"name":"spaceTime.γ.finrank_cliffordAlgebra_diracForm","file":"Physlib/Relativity/CliffordAlgebra.lean","split":"dev","original":"Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 16","mutant":"Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 17","mutation":"const+1","lean_mutant":"Module.finrank ℝ (CliffordAlgebra spaceTime.γ.diracForm) = 17"},{"name":"Lorentz.Vector.sqrt_add_eq_iff_of_causallyFollows","file":"Physlib/Relativity/Causality/CausallyFollows.lean","split":"dev","original":"∀ {d : ℕ} {u v : Lorentz.Vector d},\\n  Lorentz.Vector.causallyFollows 0 u →\\n    Lorentz.Vector.causallyFollows 0 v →\\n      (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))","mutant":"∀ {d : ℕ} {u v : Lorentz.Vector d},\\n  Lorentz.Vector.causallyFollows 0 u → (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))","mutation":"drop_premise","lean_mutant":"∀ {d : ℕ} {u v : Lorentz.Vector d},\\n  Lorentz.Vector.causallyFollows 0 u → (√((Lorentz.Vector.minkowskiProduct (u + v)) (u + v)) = √((Lorentz.Vector.minkowskiProduct u) u) + √((Lorentz.Vector.minkowskiProduct v) v) ↔\\n        (Lorentz.Vector.minkowskiProduct u) v = √((Lorentz.Vector.minkowskiProduct u) u) * √((Lorentz.Vector.minkowskiProduct v) v))"},{"name":"realLorentzTensor.isContrDualMatching_refl","file":"Physlib/Relativity/Tensors/RealTensor/Basic.lean","split":"dev","original":"∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 1 ⊕ Fin d))","mutant":"∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 0 ⊕ Fin d))","mutation":"const-1","lean_mutant":"∀ {d : ℕ} (c : realLorentzTensor.Color), (realLorentzTensor d).IsContrDualMatching c (Equiv.refl (Fin 0 ⊕ Fin d))"}],"prelude":"open Lean Elab Command Meta Term\\nset_option autoImplicit false\\nset_option linter.all false\\nset_option Elab.async false\\nuniverse u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 v w\\n\\nprivate partial def p15Rename (expr : Expr) : Expr :=\\n  expr.replace fun\\n    | .forallE n type body bi =>\\n      some (.forallE (Name.mkSimple (n.toString ++ \\"_p15\\")) (p15Rename type) (p15Rename body) bi)\\n    | .lam n type body bi =>\\n      some (.lam (Name.mkSimple (n.toString ++ \\"_p15\\")) (p15Rename type) (p15Rename body) bi)\\n    | _ => none\\n\\n-- Prefer permuting premises, then ordinary arguments. Keep implicit/instance\\n-- binder order and never move an argument before one that its type uses.\\nprivate def p15Reorder (args : Array Expr) (wantProps : Bool) : MetaM (Option (Array Expr)) := do\\n  for i in [:args.size - 1] do\\n    let a := args[i]!\\n    let b := args[i + 1]!\\n    let da ← a.fvarId!.getDecl\\n    let db ← b.fvarId!.getDecl\\n    if da.binderInfo.isExplicit && db.binderInfo.isExplicit &&\\n        (← isProp da.type) == wantProps && (← isProp db.type) == wantProps &&\\n        !(db.type.containsFVar a.fvarId!) then\\n      return some ((args.set! i b).set! (i + 1) a)\\n  return none\\n\\nelab \\"p15_reference% \\" id:ident : term => do\\n  return (← getConstInfo id.getId).type\\n\\nelab \\"p15_control% \\" id:ident : term => do\\n  let refType := (← getConstInfo id.getId).type\\n  forallTelescope refType fun args body => do\\n    let premises ← p15Reorder args true\\n    let reordered ← match premises with\\n      | some xs => pure (some xs)\\n      | none => p15Reorder args false\\n    let control ← mkForallFVars (reordered.getD args) body\\n    let renamed := p15Rename control\\n    if reordered.isSome then\\n      logInfoAt id \\"P15_PERMUTED\\"\\n    if (control.find? fun e => e.isForall || e.isLambda).isSome then\\n      logInfoAt id \\"P15_RENAMED\\"\\n    return renamed\\n\\n-- Both sides of the implication must be checked at the same universe levels.\\nelab \\"p15_imp% \\" source:ident target:ident : term => do\\n  let prop (id : Ident) : TermElabM Expr := do\\n    let name ← realizeGlobalConstNoOverloadWithInfo id\\n    let info ← getConstInfo name\\n    let levels := (List.range info.numLevelParams).map fun i =>\\n      Level.param (Name.mkSimple (\\"p15_u\\" ++ toString i))\\n    return mkConst name levels\\n  mkArrow (← prop source) (← prop target)\\n\\nelab \\"p15_prop \\" id:ident input:str : command => do\\n  match Parser.runParserCategory (← getEnv) `term input.getString with\\n  | .error msg => throwErrorAt input msg\\n  | .ok parsed =>\\n    let pos := input.raw.getPos?.getD 0\\n    let endPos := input.raw.getTailPos?.getD pos\\n    let proposition : TSyntax `term :=\\n      ⟨parsed.rewriteBottomUp fun stx => stx.setInfo (.synthetic pos endPos true)⟩\\n    elabCommand (← `(command| abbrev $id : Prop := $proposition))\\n\\n-- Audit the proof (including dependencies) and restore the environment\\n-- so later tactic searches cannot reuse earlier proofs from this batch.\\nelab \\"p15_prove \\" id:ident \\" : \\" type:term \\" := \\" proof:term : command => withRef id do\\n  let env ← getEnv\\n  try\\n    elabCommand (← `(command| theorem $id : $type := $proof))\\n    elabCommand (← `(command| #print axioms $id))\\n  finally\\n    setEnv env\\n"}'))
