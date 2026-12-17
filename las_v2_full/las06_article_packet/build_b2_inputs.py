#!/usr/bin/env python3
"""LAS-06 B2: воспроизводимая сборка b2_stepfun_inputs_v0.jsonl.

Четыре отложенные цели перевода (b2_eval_agreement.md, утверждены маршрутом
10.12, Q1-Q3 закрыты). Статьи: 1710.05145v2 (Bliokh, натуральные единицы c=1),
1512.08033v1 (Boyer, гауссовы единицы). PDF: b2_sources/, SHA-256 сверены с
article_holdout_2026_12_05/articles.json. Все строки sft_ready=false до
независимой смысловой сверки. b2_zpe_maxwell_hom — statement-only, помечен
format_check=true (аналог D01_stable): не входит в headline-метрику baseline.
"""
import hashlib
import json
from pathlib import Path

OUT = Path(__file__).parent / "b2_stepfun_inputs_v0.jsonl"

PROMPT_PREFIX = (
    "Translate the mathematical statement into a Lean 4 proposition. "
    "Return only the proposition, with no proof.\n\nAvailable context:\nimport Mathlib\n\nStatement:\n"
)

ROWS = [
    {
        "id": "1710.05145v2:b2_evan_k2",
        "split": "b2-eval",
        "source_file": "b2_eval_agreement.md",
        "source_anchor": "§2.2, printed p. 2, eq. (2.5) and the text after it",
        "prompt": PROMPT_PREFIX
        + "An evanescent wave propagating along the z-axis and decaying in the x-direction "
        "has the complex wave vector k = kz ẑ + i·κ·x̂ with real kz, κ. Its squared norm obeys "
        "k² = kz² − κ² = ω², and evanescence means ω² < kz² (equivalently κ ≠ 0). "
        "The paper uses natural units with c = 1. Formalize: for real kz, κ, ω with κ > 0, "
        "if kz² − κ² = ω² then ω² < kz².",
        "target": "∀ (kz κ ω : ℝ), 0 < κ → kz ^ 2 - κ ^ 2 = ω ^ 2 → ω ^ 2 < kz ^ 2",
        "review_status": "source_checked_by_kimi_route",
        "format_check": False,
        "sft_ready": False,
    },
    {
        "id": "1710.05145v2:b2_evan_boost_z",
        "split": "b2-eval",
        "source_file": "b2_eval_agreement.md",
        "source_anchor": "§3.1, printed p. 4–5, eq. (3.1) and the formulas below it",
        "prompt": PROMPT_PREFIX
        + "A longitudinal Lorentz boost with velocity v (|v| < 1, natural units c = 1) along the "
        "propagation z-axis transforms the parameters of the evanescent wave as "
        "kz' = γ·(kz − v·ω), κ' = κ, ω' = γ·(ω − v·kz), where γ = (1 − v²)^(−1/2). "
        "Formalize the invariance of the combination kz² − κ² − ω²: for real kz, κ, ω, v, γ "
        "with γ²·(1 − v²) = 1, show (γ·(kz − v·ω))² − κ² − (γ·(ω − v·kz))² = kz² − κ² − ω². "
        "Use the algebraic hypothesis γ²·(1 − v²) = 1 instead of a square root.",
        "target": "∀ (kz κ ω v γ : ℝ), γ ^ 2 * (1 - v ^ 2) = 1 → "
        "(γ * (kz - v * ω)) ^ 2 - κ ^ 2 - (γ * (ω - v * kz)) ^ 2 = kz ^ 2 - κ ^ 2 - ω ^ 2",
        "review_status": "source_checked_by_kimi_route",
        "format_check": False,
        "sft_ready": False,
    },
    {
        "id": "1512.08033v1:b2_zpe_planewave",
        "split": "b2-eval",
        "source_file": "b2_eval_agreement.md",
        "source_anchor": "§II.1, printed p. 2, eq. (2)",
        "prompt": PROMPT_PREFIX
        + "A plane electromagnetic wave in Gaussian units is written as "
        "E(r,t) = ε̂·E₀·cos(k·r − ωt + θ) and B(r,t) = (k̂ × ε̂)·E₀·cos(k·r − ωt + θ), where ε̂ is a "
        "unit vector orthogonal to the wave vector k, and ω = c·|k|. "
        "Formalize the vector-algebra core of this statement: for real three-vectors k and ε in "
        "EuclideanSpace ℝ (Fin 3), if ε is orthogonal to k, then the cross product k ×₃ ε has norm "
        "|k ×₃ ε| = |k| · |ε|.",
        "target": "∀ (k ε : EuclideanSpace ℝ (Fin 3)), "
        "inner ε k = 0 → ‖k ×₃ ε‖ = ‖k‖ * ‖ε‖",
        "review_status": "source_checked_by_kimi_route",
        "format_check": False,
        "sft_ready": False,
    },
    {
        "id": "1512.08033v1:b2_zpe_maxwell_hom",
        "split": "b2-eval",
        "source_file": "b2_eval_agreement.md",
        "source_anchor": "§I, printed p. 1, eq. (1) at ρ = J = 0",
        "prompt": PROMPT_PREFIX
        + "In Gaussian units, the homogeneous Maxwell equations (sources ρ = 0, J = 0) are the "
        "system: div E = 0, curl E = −(1/c)·∂B/∂t, div B = 0, curl B = (1/c)·∂E/∂t, "
        "over differentiable electromagnetic fields E, B on three-space depending on time. "
        "Formalize this system as a single conjunction of four equations over fields "
        "E B : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) that are differentiable "
        "in space and time. This is a statement-only formalization: no proof is required.",
        "target": "∀ (E B : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ),\n"
        "  (∀ x t, DifferentiableAt ℝ (fun x' => E x' t) x) →\n"
        "  (∀ x t, DifferentiableAt ℝ (fun x' => B x' t) x) →\n"
        "  (∀ x t, DifferentiableAt ℝ (fun t' => E x t') t) →\n"
        "  (∀ x t, DifferentiableAt ℝ (fun t' => B x t') t) →\n"
        "  (∀ x t, ∑ i, (fderiv ℝ (fun x' => E x' t) x) (EuclideanSpace.single i 1) i = 0) ∧\n"
        "  (∀ x t, ∑ i, (fderiv ℝ (fun x' => B x' t) x) (EuclideanSpace.single i 1) i = 0) ∧\n"
        "  (∀ x t, (∑ i, (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) ×₃\n"
        "    fderiv ℝ (fun x' => E x' t) x (EuclideanSpace.single i 1)) =\n"
        "    -(1 / c) • deriv (fun t' => B x t') t) ∧\n"
        "  (∀ x t, (∑ i, (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) ×₃\n"
        "    fderiv ℝ (fun x' => B x' t) x (EuclideanSpace.single i 1)) =\n"
        "    (1 / c) • deriv (fun t' => E x t') t)",
        "review_status": "source_checked_by_kimi_route",
        "format_check": True,
        "sft_ready": False,
    },
]


def main() -> None:
    lines = [json.dumps(r, ensure_ascii=False) for r in ROWS]
    OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    digest = hashlib.sha256(OUT.read_bytes()).hexdigest()
    ids = [r["id"] for r in ROWS]
    assert len(ids) == len(set(ids)), "duplicate ids"
    print(f"wrote {OUT.name}: {len(lines)} rows, sha256 {digest}")


if __name__ == "__main__":
    main()
