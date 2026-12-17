#!/usr/bin/env python3
"""LAS-057 experiment: numeric matrix/vector oracle on synthetic corruptions + open textsynth2."""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
import las_linalg_exec as L  # noqa: E402

SYNTHETIC = [
    ("T01_inverse_roundtrip", True,
     "∀ (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.det ≠ 0 → E.mulVec (E⁻¹.mulVec η) = η"),
    ("T02_quad_form_comm", True,
     "∀ (k : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → (E.mulVec k) ⬝ᵥ k = k ⬝ᵥ (E.mulVec k)"),
    ("T03_norm_neg", True,
     "∀ (k : Fin 3 → ℝ), nrm (-k) = nrm k"),
    ("T04_smul_dot_hom", True,
     "∀ (k : Fin 3 → ℝ) (c : ℝ), (c • k) ⬝ᵥ (c • k) = c ^ 2 * (k ⬝ᵥ k)"),
    ("T05_linear_solve", True,
     "∀ (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ), (E - u • I3).det ≠ 0 → "
     "(E - u • I3).mulVec (-((E - u • I3)⁻¹.mulVec η)) = -η"),
    ("T06_norm_sq_dot", True,
     "∀ (k : Fin 3 → ℝ), k ⬝ᵥ k = (nrm k) ^ 2"),
    ("T07_bilinear_symm", True,
     "∀ (x y : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → x ⬝ᵥ (E.mulVec y) = y ⬝ᵥ (E.mulVec x)"),
    ("F01_schur_norm_t042", False,
     "∀ (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ), (E - u • I3).det ≠ 0 → ∀ k : Fin 3 → ℝ, "
     "k = -(((E - u • I3)⁻¹).mulVec η) → (k ⬝ᵥ k = 1 ↔ 1 - η ⬝ᵥ (((E - u • I3)⁻¹).mulVec η) = 0)"),
    ("F02_sign_norm_sq", False,
     "∀ (k : Fin 3 → ℝ), k ⬝ᵥ k = -(nrm k) ^ 2"),
    ("F03_sign_solve_rhs", False,
     "∀ (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ), (E - u • I3).det ≠ 0 → "
     "(E - u • I3).mulVec (-((E - u • I3)⁻¹.mulVec η)) = η"),
    ("F04_missing_isSymm", False,
     "∀ (x y : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), x ⬝ᵥ (E.mulVec y) = y ⬝ᵥ (E.mulVec x)"),
    ("F05_unit_norm_zero", False,
     "∀ (k : Fin 3 → ℝ), nrm k = 1 → k ⬝ᵥ k = 0"),
    ("F06_dropped_cross_term", False,
     "∀ (a b : ℝ), (a + b) ^ 2 = a ^ 2 + b ^ 2"),
]


def main():
    results = []
    for cid, expected_valid, stmt in SYNTHETIC:
        r = L.check_linalg(stmt, trials=300)
        detected_false = r["status"] == "counterexample"
        if expected_valid:
            ok = not detected_false
        else:
            ok = detected_false
        results.append({"id": cid, "expected_valid": expected_valid, "oracle": r, "correct_decision": ok})
        print(f"{cid:24s} valid={str(expected_valid):5s} -> {r['status']:18s} tested={r.get('tested')} ok={ok}")

    # Open textsynth2 statements containing Matrix (no private key read)
    ci = json.loads((ROOT / "thesis/agent_formalized_tasks/las_v2/textsynth2/critic_run/critic_input.json").read_text())
    matrix_cases = []
    for x in ci:
        stmt = x.get("lean") or x.get("statement") or ""
        if "Matrix" not in stmt:
            continue
        r = L.check_linalg(stmt, trials=200)
        matrix_cases.append({"step_id": x["step_id"], "oracle": r})
        print(f"textsynth2 {x['step_id']}: {r['status']} ({r.get('reason', 'tested=' + str(r.get('tested')))})")

    tp = sum(r["correct_decision"] for r in results if not r["expected_valid"])
    fp = sum(not r["correct_decision"] for r in results if r["expected_valid"])
    out = {
        "experiment": "LAS-057",
        "seed": 57,
        "trials": 300,
        "synthetic": {
            "n_true": sum(r["expected_valid"] for r in results),
            "n_false": sum(not r["expected_valid"] for r in results),
            "false_positives": fp,
            "detected_false": tp,
            "cases": results,
        },
        "textsynth2_matrix_cases": matrix_cases,
        "caveats": [
            "Numeric counterexample with float tolerance 1e-7 is a refutation candidate, not a Lean proof.",
            "Absence of counterexample never proves validity; sampling is bounded.",
            "Private textsynth2 key and truth.json were not read.",
        ],
    }
    (HERE / "results.json").write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n")
    print(f"\nSUMMARY: true={out['synthetic']['n_true']} false_positives={fp} | false={out['synthetic']['n_false']} detected={tp}")


if __name__ == "__main__":
    main()
