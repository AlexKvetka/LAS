"""Apply the LAS-06 source review to the archived StepFun v0 prompts."""

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
REVIEWED_INPUT_SHA256 = "d4c5a34a88c33105e58f1f0094dcd464238af0c87e69907daa4831471615c6f3"
STATEMENT_MARKER = "\n\nStatement:\n"
REVISED_STATEMENTS = {
    "D02b": (
        "Given a finite family of real charges and a reference index j with "
        "nonzero charge, suppose every charge is a rational multiple of the "
        "reference charge. Show that the family is a nonzero real scale times "
        "a rational family."
    ),
    "S03": (
        "For rational vectors p and q of the same finite dimension and rational "
        "a and b, expand Fc(a p + b q). Write the result as a³ Fc(p) + b³ Fc(q) "
        "plus 3ab times the sum of a Σᵢ qᵢ(pᵢ² − (Σⱼ pⱼ)²) "
        "and b Σᵢ pᵢ(qᵢ² − (Σⱼ qⱼ)²)."
    ),
    "S04b": (
        "For rational vectors p and q of the same finite dimension with "
        "Fc(p) = Fc(q) = 0, show that Fc(a p + b q) vanishes for every rational "
        "a and b exactly when both Σᵢ qᵢ(pᵢ² − (Σⱼ pⱼ)²) "
        "and Σᵢ pᵢ(qᵢ² − (Σⱼ qⱼ)²) vanish."
    ),
    "S06": (
        "For a family of one rational charge, the sum of the charges and the sum "
        "of their cubes are both zero exactly when its only charge is zero."
    ),
    "S07": (
        "For a family of two rational charges, the sum of the charges and the sum "
        "of their cubes are both zero exactly when the two charges add to zero."
    ),
    "S08": (
        "For a family of three rational charges, show that the sum of the charges "
        "and the sum of their cubes both vanish exactly when the sum of the "
        "charges vanishes and at least one charge is zero."
    ),
    "S10": (
        "For any rational k₁, k₂, l₁, a₁ and a₂, evaluate the reduced cubic Fc on "
        "a₁(k₁,k₂,−k₁) + a₂(0,l₁,−l₁). Show that the value is "
        "−3(k₁−k₂)l₁a₁a₂((k₁+k₂)a₁+l₁a₂)."
    ),
    "S11": (
        "For any rational k₁, k₂ and l₁, show that the reduced cubic Fc vanishes "
        "on the vector l₁(k₁,k₂,−k₁) − (k₁+k₂)(0,l₁,−l₁)."
    ),
    "S22": (
        "For every rational a and b, the three-coordinate reduced cubic Fc "
        "vanishes on the vector a(1,1,−1) + b(0,1,−1)."
    ),
    "S28": (
        "For each natural number m, define the rational vector d by dᵢ=(−1)ⁱ "
        "for i from 0 to 2m. Show that Fc(d)=0 and that every partial derivative "
        "3dⱼ² − 3(Σᵢ dᵢ)² vanishes at d."
    ),
    "S29": (
        "For each natural number m, let dᵢ=(−1)ⁱ for i from 0 to 2m, let r be "
        "a rational vector on those indices, and let g₁ and g₂ be rational. "
        "Show that Fc(g₁d + g₂r) equals g₂² times the sum of "
        "3g₁ Σᵢ dᵢ(rᵢ² − (Σⱼ rⱼ)²) and g₂ Σᵢ rᵢ(rᵢ² − (Σⱼ rⱼ)²)."
    ),
    "S31": (
        "For each natural number m, let dᵢ=(−1)ⁱ for i from 0 to 2m and let r "
        "be a rational vector on those indices. Show that Fc(g₁d + g₂r) "
        "vanishes for every rational g₁ and g₂ exactly when "
        "Σᵢ dᵢ(rᵢ² − (Σⱼ rⱼ)²) and Σᵢ rᵢ(rᵢ² − (Σⱼ rⱼ)²) both vanish."
    ),
}


def main():
    source = (ROOT / "stepfun_inputs_v0.jsonl").read_bytes()
    if hashlib.sha256(source).hexdigest() != REVIEWED_INPUT_SHA256:
        raise ValueError("StepFun v0 differs from the source-reviewed inputs")

    records = []
    for line in source.decode("utf-8").splitlines():
        row = json.loads(line)
        step = row["id"].rsplit(":", 1)[1]
        context, statement = row["prompt"].split(STATEMENT_MARKER, 1)
        if step == "S06_nec_C":
            context = "\n".join(
                line for line in context.splitlines() if not line.startswith("C(P):")
            )
        row["prompt"] = context + STATEMENT_MARKER + REVISED_STATEMENTS.get(
            step, statement
        )
        row["review_status"] = "source_checked_by_codex"
        if step == "D01_stable":
            row["review_status"] = "definition_in_context_format_check"
        records.append(json.dumps(row, ensure_ascii=False))

    (ROOT / "stepfun_inputs_v1.jsonl").write_text(
        "\n".join(records) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
