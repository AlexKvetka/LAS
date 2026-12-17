#!/usr/bin/env python3
"""Convert the blind source audit into an unsealed, rank-free role review."""

import hashlib
import json
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source_cards.json"
AUDIT = HERE / "independent_source_audit_2026_12_06.md"
OUTPUT = HERE / "gold_independent_source_draft.json"
EXACT_ANCHOR = "FluidDynamics.FluidFlow.ClassicalIncompressible"


def main():
    source_bytes = SOURCE.read_bytes()
    source = json.loads(source_bytes)
    audit = AUDIT.read_text()
    findings = {}
    for line in audit.splitlines():
        match = re.match(r"^\| `([a-z_]+)` \| (.*?) \| (.*?) \|$", line)
        if not match:
            continue
        role, candidate_text, verdict = match.groups()
        if verdict.startswith("**Exact semantic condition**"):
            finding = "exact"
        elif verdict.startswith("**Partial"):
            finding = "partial"
        elif verdict.startswith("**Absent"):
            finding = "not_found"
        else:
            raise ValueError(f"Unrecognized finding for {role}: {verdict[:80]}")
        if role in findings:
            raise ValueError(f"Duplicate role: {role}")
        findings[role] = (finding, candidate_text, verdict)

    cards = []
    expected = set()
    for card in source["cards"]:
        roles = []
        for role in card["required_roles"]:
            if role in expected:
                raise ValueError(f"Role name repeated across cards: {role}")
            expected.add(role)
            finding, candidate_text, verdict = findings[role]
            exact = finding == "exact"
            if exact and role != "incompressibility_condition":
                raise ValueError(f"Exact anchor needs manual verification: {role}")
            roles.append({
                "role": role,
                "label": finding if finding != "not_found" else "unknown",
                "source_finding": finding,
                "exact_alternatives": [EXACT_ANCHOR] if exact else [],
                "partial_candidates": [],
                "evidence": [
                    "independent_source_audit_2026_12_06.md: role table and pinned source addendum",
                    candidate_text,
                ],
                "audit_queries": [
                    "blind PDF/source audit; pinned PhysLib 89365c8 blob comparison; no retrieval ranks opened",
                ],
                "reviewer_note": verdict,
            })
        cards.append({"id": card["id"], "roles": roles})
    if set(findings) != expected or len(expected) != 19:
        raise ValueError(f"Audit/source roles disagree: {set(findings) ^ expected}")
    result = {
        "status": "independent_source_draft_unsealed_not_expert_gold",
        "corpus_commit": "89365c8",
        "source_cards_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "source_audit_sha256": hashlib.sha256(AUDIT.read_bytes()).hexdigest(),
        "cards": cards,
    }
    OUTPUT.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(f"Wrote {OUTPUT.name}: {len(cards)} cards, {len(expected)} roles")


if __name__ == "__main__":
    main()
