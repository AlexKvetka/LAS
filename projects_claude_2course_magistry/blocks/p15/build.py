"""Generate the standalone Kaggle script from the frozen dev pairs and P11 tactics."""
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
STRUCTURAL = """    | (intro x; apply h <;> assumption)
    | (intros; simpa only using h)
    | (intros; apply h <;> solve_by_elim (config := { maxDepth := 4 }))
    | (intros; constructor <;> solve_by_elim (config := { maxDepth := 4 }))
    | (simpa using h)
    | (intros; simp_all; done)"""


def replace(text, old, new, count):
    if text.count(old) != count:
        raise ValueError(f"Unexpected dev text when expanding {old!r}")
    return text.replace(old, new)


def prepare_mutant(row):
    mutant = row["mutant"]
    name = row["name"]
    if name == "SULieAlgebra.exists_diagDiffℂ_eq_adjointℂ_singleℂ_add_singleℂ":
        return replace(mutant, "⋯", "h.symm", 1)
    if name == "complexLorentzTensor.leviCivita_eq_ofGaussianInt_prod":
        for var in ("i", "j"):
            mutant = replace(
                mutant, f"TensorSpecies.basisIdxCongr ⋯) (b {var})",
                f"TensorSpecies.basisIdxCongr (c1 := complexLorentzTensor.Color.up) "
                f"(by fin_cases {var} <;> rfl)) (b {var})", 2)
        return mutant
    if name == "StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2":
        return replace(mutant, "fun v i j =>", "fun (v : HiggsVec) i j =>", 1)
    return mutant


def payload():
    rows = json.loads((HERE / "dev.json").read_text(encoding="utf-8"))
    if len(rows) != 20 or any(row["split"] != "dev" for row in rows):
        raise ValueError("Expected exactly 20 dev pairs")
    if len({row["name"] for row in rows}) != len(rows):
        raise ValueError("Duplicate dev pair")
    for row in rows:
        row["lean_mutant"] = prepare_mutant(row)
    baseline = runpy.run_path(str(HERE.parent / "p11" / "lean_batch.py"))["TACTICS"]
    structural = baseline + "\n" + STRUCTURAL
    profiles = [
        {"name": "p11", "heartbeats": 40000, "tactics": baseline},
        {"name": "structural", "heartbeats": 80000, "tactics": structural},
        {"name": "aesop", "heartbeats": 120000, "tactics": structural +
         "\n    | (intros; aesop (config := { maxRuleApplications := 60 }))"},
        {"name": "exact_search", "heartbeats": 120000, "tactics": structural +
         "\n    | (intros; exact?)"},
    ]
    return {"profiles": profiles, "rows": rows, "prelude": (HERE / "prelude.lean").read_text(encoding="utf-8")}


def main():
    runtime = (HERE / "equiv.py").read_text(encoding="utf-8")
    data = json.dumps(payload(), ensure_ascii=False, separators=(",", ":"))
    kernel = runtime + f"\n\nif __name__ == '__main__':\n    kaggle_main(json.loads({data!r}))\n"
    (HERE / "kaggle" / "kernel_script.py").write_text(kernel, encoding="utf-8")


if __name__ == "__main__":
    main()
