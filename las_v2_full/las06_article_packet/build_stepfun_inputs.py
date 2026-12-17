"""Build reviewable translation prompts from the audited LAS-06 seed rows.

This is a data preparation artifact, not an SFT release. The statements below
are reconstructed from the archived goals and require independent source review.
"""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
STATEMENTS = {
    "D02b": "For a finite family of real charges, suppose a nonzero reference charge exists and every charge is a rational multiple of it. Express the family as one nonzero real scale times rational charges.",
    "D03": "For any finite family of rational charges, find a positive common integer denominator and integer charges equal to that denominator times the original charges.",
    "D04": "The two anomaly equations are the vanishing of the sum of charges and of the sum of their cubes. State the degree-one and degree-three scaling identities for a rational scaling factor.",
    "S01": "Let the sum of m+1 rational charges be zero. Eliminate the last charge. Show that the sum of cubes vanishes exactly when the cubic Fc of the first m charges vanishes.",
    "S02": "For Fc(x) = Σ xᵢ³ − (Σ xᵢ)³, show that scaling every rational coordinate by c scales Fc by c³.",
    "S03": "Expand Fc(a p + b q) for two rational points p and q. Separate the a³ Fc(p) and b³ Fc(q) terms and the two mixed cubic sums.",
    "S04b": "Suppose Fc(p)=Fc(q)=0. The entire line a p+b q lies on Fc=0 exactly when both mixed cubic coefficients in the expansion of Fc(a p+b q) vanish.",
    "S06": "For one rational charge, the linear and cubic anomaly equations hold exactly when that charge is zero.",
    "S07": "For two rational charges, the linear and cubic anomaly equations together are equivalent to the sum of the two charges being zero.",
    "S07b": "For one rational coordinate x, the reduced cubic Fc(x)=x³−x³ vanishes identically.",
    "S08": "For three rational charges satisfying the linear anomaly equation, the cubic anomaly equation holds exactly when at least one charge is zero.",
    "S09": "For the three-coordinate reduced cubic Fc, show that the rational vectors (k₁,k₂,−k₁) and (0,l₁,−l₁) both lie on Fc=0.",
    "S10": "Substitute the line a₁(k₁,k₂,−k₁)+a₂(0,l₁,−l₁) into Fc. The resulting factorization is −3(k₁−k₂)l₁a₁a₂((k₁+k₂)a₁+l₁a₂).",
    "S11": "On the line through (k₁,k₂,−k₁) and (0,l₁,−l₁), the point with coefficients a₁=l₁ and a₂=−(k₁+k₂) lies on Fc=0.",
    "S19": "For the five-coordinate reduced cubic Fc, verify that (3,−2,0,−3,2) and (0,1,−1,−1,1) both lie on Fc=0.",
    "S22": "For every rational a and b, the point a(1,1,−1)+b(0,1,−1) lies on the three-coordinate reduced cubic Fc=0.",
    "S28": "For any m, let dᵢ=(−1)ⁱ on 2m+1 rational coordinates. Show Fc(d)=0 and every partial derivative 3dⱼ²−3(Σdᵢ)² vanishes.",
    "S29": "For dᵢ=(−1)ⁱ on 2m+1 coordinates and any rational vector r, expand Fc(g₁d+g₂r) as g₂² times the sum of 3g₁ Σ dᵢ(rᵢ²−(Σr)²) and g₂ Σ rᵢ(rᵢ²−(Σr)²).",
    "S31": "For dᵢ=(−1)ⁱ on 2m+1 coordinates, the whole line g₁d+g₂r lies on Fc=0 exactly when Σdᵢ(rᵢ²−(Σr)²)=0 and Σrᵢ(rᵢ²−(Σr)²)=0.",
    "D01_stable": "Define stability of the two-Higgs potential as existence of a real lower bound valid for every doublet configuration. State the corresponding equivalence for PotentialIsStable.",
    "S06_nec_C": "If the two-Higgs potential is stable, then for each k with squared norm at most one, its reduced quartic term J4 is nonnegative; wherever J4 vanishes, the reduced mass term J2 is nonnegative.",
    "S06a_nec_J4": "If the two-Higgs potential is stable, then its reduced quartic term J4 is nonnegative at every k with squared norm at most one.",
    "S13_strong": "If the reduced quartic term J4 is strictly positive at every k with squared norm at most one, then the two-Higgs potential is stable.",
}


def rows(name):
    with (ROOT / name).open() as source:
        for line in source:
            yield json.loads(line)


def main():
    sources = ("allanach_train_seed.jsonl", "20years_train_seed.jsonl")
    records = []
    for source in sources:
        for row in rows(source):
            step = row["step_id"]
            context = row.get("lean_header") or "\n".join(row["imports"] + row["context"])
            prompt = (
                "Translate the mathematical statement into a Lean 4 proposition. "
                "Return only the proposition, with no proof.\n\n"
                f"Available context:\n{context}\n\n"
                f"Statement:\n{STATEMENTS[step]}"
            )
            records.append({
                "id": f"{row['article']}:{step}",
                "split": row["split"],
                "source_file": source,
                "source_anchor": row.get("source_anchor", row.get("anchor")),
                "prompt": prompt,
                "target": row["lean_target"],
                "review_status": "reconstructed_prompt_needs_independent_semantic_review",
                "sft_ready": False,
            })
    if set(STATEMENTS) != {r["id"].split(":", 1)[1] for r in records}:
        raise ValueError("Statement mapping and seed rows differ")
    with (ROOT / "stepfun_inputs_v0.jsonl").open("w") as out:
        for record in records:
            out.write(json.dumps(record, ensure_ascii=False) + "\n")
    print(f"Wrote {len(records)} review candidates")


if __name__ == "__main__":
    main()
