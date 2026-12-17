#!/usr/bin/env python3
"""LAS-063 Day-1 SPIKE generator: 64 verified proof-repair pairs (4 families) + T012_REFUTE.

Split by family BEFORE corruption:
  train families: lin_q (linear over Q), norm_sq (quadratic identity/nonneg over R)
  eval families:  sys2 (2x2 linear systems over Q), int_lin (linear over Z)
Every pair shares the exact same TRUE statement; `good` proves it with only standard
axioms, `bad` injects a deterministic proof error that the Lean compiler rejects.
"""

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "translations.json"


def make_tasks():
    rows = []

    def add_pair(family, split, idx, statement, good_proof, bad_proof):
        base = f"{family}_{split}_{idx:02d}"
        rows.append({"step_id": f"{base}_good", "mode": "prove", "model": "spike_gold",
                     "family": family, "split": split, "statement": statement, "proof": good_proof})
        rows.append({"step_id": f"{base}_bad", "mode": "prove", "model": "spike_corrupt",
                     "family": family, "split": split, "statement": statement, "proof": bad_proof})

    for i in range(16):
        a, b, c = 2 + (i % 4), 1 + (i % 3), 3 + (i % 5)
        st = f"∀ (x y : ℚ) (h : {a} * x + {b} * y = {c}), x = ({c} - {b} * y) / {a}"
        add_pair("lin_q", "train", i, st,
                 "intros x y h\nfield_simp\nlinarith",
                 f"intros x y h\nhave hwrong : {a} * x + {b} * y = {c + 1} := by linarith\nfield_simp\nlinarith")

    for i in range(16):
        k = 1 + (i % 4)
        st = f"∀ (x y : ℝ), (x + {k} * y) ^ 2 = x ^ 2 + {2 * k} * x * y + {k * k} * y ^ 2"
        add_pair("norm_sq", "train", i, st,
                 "intros x y\nring",
                 f"intros x y\nhave hwrong : (x + {k} * y) ^ 2 = x ^ 2 + {2 * k + 1} * x * y + {k * k} * y ^ 2 := by ring\nlinarith")

    for i in range(16):
        # non-singular 2x2 system: x + y = s, x - y = d
        s, d = 2 + (i % 4), 1 + (i % 3)
        st = f"∀ (x y : ℚ) (h1 : x + y = {s}) (h2 : x - y = {d}), x = {s + d}/2 ∧ y = {s - d}/2"
        add_pair("sys2", "eval", i, st,
                 "intros x y h1 h2\nconstructor <;> linarith",
                 f"intros x y h1 h2\nhave hwrong : x + y = {s + 1} := by linarith\nconstructor <;> linarith")

    for i in range(16):
        k = 1 + (i % 5)
        st = f"∀ (a b : ℤ) (h : a - b = {k}), a + 2 * b = {k} + 3 * b"
        add_pair("int_lin", "eval", i, st,
                 "intros a b h\nlinarith",
                 f"intros a b h\nhave hwrong : a - b = {k + 1} := by omega\nlinarith")

    rows.append({
        "step_id": "T012_REFUTE",
        "mode": "prove",
        "model": "las_linalg_exec+k8+k3",
        "family": "refutation",
        "split": "dev",
        "statement": "¬ (∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → "
                     "∃ k0 : Fin 3 → ℝ, Real.sqrt (∑ i : Fin 3, k0 i * k0 i) < 1 ∧ "
                     "IsMinOn (J4 η00 η E) {k | Real.sqrt (∑ i : Fin 3, k i * k i) < 1} k0)",
        "proof": (
            "intro h\n"
            "obtain ⟨k0, hk0, hmin⟩ := h 0 ![1, 0, 0] 0 (by simp)\n"
            "have hJ : ∀ k : Fin 3 → ℝ, J4 0 ![1, 0, 0] 0 k = 2 * k 0 := by\n"
            "  intro k\n"
            "  simp [J4, Matrix.mulVec, Fin.sum_univ_three]\n"
            "have hs : (∑ i : Fin 3, k0 i * k0 i) ≥ 0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (k0 i)\n"
            "have hlt : (∑ i : Fin 3, k0 i * k0 i) < 1 := by\n"
            "  have h2 := Real.sq_sqrt hs\n"
            "  have hnn := Real.sqrt_nonneg (∑ i : Fin 3, k0 i * k0 i)\n"
            "  nlinarith [hk0]\n"
            "simp only [Fin.sum_univ_three] at hlt\n"
            "have hb : -1 < k0 0 ∧ k0 0 < 1 := by\n"
            "  constructor <;> nlinarith [sq_nonneg (k0 1), sq_nonneg (k0 2)]\n"
            "let k1 : Fin 3 → ℝ := ![(k0 0 - 1) / 2, 0, 0]\n"
            "have hk1 : Real.sqrt (∑ i : Fin 3, k1 i * k1 i) < 1 := by\n"
            "  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]\n"
            "  simp only [k1, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]\n"
            "  norm_num\n"
            "  nlinarith [hb.1, hb.2]\n"
            "have hle := hmin hk1\n"
            "rw [hJ, hJ] at hle\n"
            "simp only [k1, Matrix.cons_val_zero] at hle\n"
            "nlinarith [hb.1]"
        ),
    })
    return rows


if __name__ == "__main__":
    tasks = make_tasks()
    OUT.write_text(json.dumps(tasks, ensure_ascii=False, indent=2) + "\n")
    print(f"wrote {len(tasks)} tasks ({sum(t['step_id'].endswith('_good') for t in tasks)} good, "
          f"{sum(t['step_id'].endswith('_bad') for t in tasks)} bad, 1 refutation) -> {OUT}")
