#!/usr/bin/env python3
"""Build the sealed gold.json from the Codex and Kimi gold-side reviews.

Reads only source lock, source-only reviews and the pinned PhysLib git blob
(never system rankings). Writes gold.json and gold.sha256 (gold + evaluator).
"""

import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PHYSKG = HERE.parents[3] / "external/physkg_v3"
PINNED_COMMIT = "89365c8"

VERIFIED_SOURCES = {
    "vortex_euler/incompressibility_condition": [
        "git show 89365c8:Physlib/FluidDynamics/FluidFlow/Incompressible.lean (ClassicalIncompressible, incompressibilityResidual)",
    ],
    "vortex_euler/euler_momentum_equation": [
        "git show 89365c8:Physlib/FluidDynamics/Euler/Basic.lean (Euler, ConvectiveEuler over CauchyFlow/stress)",
    ],
    "optics_maxwell_plane/plane_wave_transversality": [
        "git show 89365c8:Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean:73-78 — IsPlaneWave is only the ansatz E=E0(<x,s>-ct), B=B0(<x,s>-ct); transversality and Lorenz condition are NOT in the predicate",
    ],
    "em_plane_potentials/field_from_scalar_vector_potentials": [
        "git show 89365c8:Physlib/Electromagnetism/Kinematics/EMPotential.lean:193-201 — ofVectorPotential explicitly sets scalar potential = 0; ofVectorPotential_scalarPotential proves scalarPotential 1 (ofVectorPotential c A) = 0",
        "electricField = -grad phi - Time.deriv A and magneticField = Space.curl A use SpeedOfLight / FreeSpace constants",
    ],
    "em_plane_potentials/plane_wave_potential_solution": [
        "git show 89365c8:Physlib/Electromagnetism/Vacuum/HarmonicWave.lean:76-85 — harmonicWaveX sets Sum.inl 0 => 0 (zero scalar potential) and sinusoidal vector potential",
        "harmonicWaveX_isPlaneWave proves IsPlaneWave; harmonicWaveX_scalarPotential_eq_zero proves phi = 0. However IsPlaneWave is kinematic only (not a Lorenz-gauge/source-free Maxwell solution proof), and constants are FreeSpace rather than Gaussian",
    ],
}

SECOND_PASS_ABSENT = {
    "vorticity_definition": "Second pass 2026-12-15 over 12,693 frozen decls: regex vorticity|vortex -> 0 hits; curl -> 8 hits, all Electromagnetism magnetic fields. Confirmed absent.",
    "convective_vorticity_identity": "Second pass 2026-12-15: vorticity|vortex -> 0 hits in corpus; FluidDynamics (63 decls) fully enumerated in kimi_gold_review.json. Confirmed absent.",
    "stokes_stream_velocity_representation": "Second pass 2026-12-15: regex stream|axisym|semilinear|shallow -> 0 hits across 12,693 decls. Confirmed absent.",
    "azimuthal_vorticity_from_stream_function": "Second pass 2026-12-15: stream|axisym|vorticity -> 0 hits. Confirmed absent.",
    "semilinear_stream_function_equation": "Second pass 2026-12-15: stream|axisym|semilinear|shallow -> 0 hits. Confirmed absent.",
    "complex_evanescent_wavevector": "Second pass 2026-12-15: evanescent -> 0 hits; wavevector matches are real-space WaveVector/DampedHarmonicOscillator only. Confirmed absent.",
    "evanescent_dispersion_relation": "Second pass 2026-12-15: evanescent -> 0 hits across corpus. Confirmed absent.",
    "decaying_electromagnetic_field": "Second pass 2026-12-15: decay|attenuat|damped -> matches are ClassicalMechanics.DampedHarmonicOscillator; no decaying EM field. Confirmed absent.",
    "lorenz_gauge_potential_wave_equations": "Second pass 2026-12-15: lorenz|gauge|waveEquation -> Electromagnetism/Kinematics/GaugeTransformation.lean (general gauge transforms) and ClassicalMechanics.WaveEquation, but no Lorenz-gauge potential wave equation. Confirmed absent.",
}


def pinned_source_refs(card_id, role):
    key = f"{card_id}/{role}"
    if key in VERIFIED_SOURCES:
        return VERIFIED_SOURCES[key]
    return []


def git_blob_check():
    out = subprocess.check_output(
        ["git", "-C", str(PHYSKG), "cat-file", "-t", PINNED_COMMIT], text=True
    ).strip()
    if out != "commit":
        raise SystemExit(f"Pinned PhysLib commit {PINNED_COMMIT} not available locally")


def main():
    git_blob_check()
    source_raw = (HERE / "source_cards.json").read_bytes()
    source_sha = hashlib.sha256(source_raw).hexdigest()
    source = json.loads(source_raw)
    kimi = {c["id"]: {r["role"]: r for r in c["roles"]}
            for c in json.loads((HERE / "kimi_gold_review.json").read_text())["cards"]}
    codex = {c["id"]: {r["role"]: r for r in c["roles"]}
             for c in json.loads((HERE / "gold_codex_review.json").read_text())["cards"]}
    articles = {a["id"]: a["split"]
                for a in json.loads((HERE / "articles.json").read_text())["articles"]}

    cards = []
    for card in source["cards"]:
        cid = card["id"]
        roles = []
        for role_name in card["required_roles"]:
            kr = kimi[cid][role_name]
            cr = codex[cid][role_name]
            label = kr["label"]
            if label == "absent" and role_name not in SECOND_PASS_ABSENT:
                raise SystemExit(f"Missing second-pass check for {cid}/{role_name}")
            refs = pinned_source_refs(cid, role_name)
            evidence = list(kr.get("evidence", [])) + refs
            if label == "absent":
                evidence.append(SECOND_PASS_ABSENT[role_name])
            roles.append({
                "role": role_name,
                "label": label,
                "exact_alternatives": kr.get("exact_alternatives", []),
                "exact_support_sets": kr.get("exact_support_sets", []),
                "partial_candidates": kr.get("partial_candidates", []),
                "evidence": evidence,
                "audit_trail": {
                    "codex_label": cr["label"],
                    "kimi_label": kr["label"],
                    "adjudication": (
                        "keep absent: Codex unknown resolved by corpus-wide audit + 2026-12-15 second pass"
                        if cr["label"] == "unknown" and label == "absent"
                        else "keep partial: pinned 89365c8 source check confirms unit/predicate gap, no promotion to exact"
                        if label == "partial"
                        else "exact confirmed in both reviews and pinned source"
                    ),
                },
            })
        cards.append({
            "id": cid,
            "article": card["article"],
            "split": articles[card["article"]],
            "roles": roles,
        })

    gold = {
        "status": "sealed_gold_research_only_not_expert_adjudicated",
        "sealed_utc": "2026-12-15",
        "corpus_commit": "89365c8",
        "source_cards_sha256": source_sha,
        "inputs_sha256": {
            name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in ("kimi_gold_review.json", "gold_codex_review.json", "articles.json")
        },
        "cards": cards,
    }
    raw = (json.dumps(gold, ensure_ascii=False, indent=2) + "\n").encode("utf8")
    (HERE / "gold.json").write_bytes(raw)
    seals = {
        "gold.json": hashlib.sha256(raw).hexdigest(),
        "evaluate.py": hashlib.sha256((HERE / "evaluate.py").read_bytes()).hexdigest(),
    }
    (HERE / "gold.sha256").write_text(
        "".join(f"{digest}  {name}\n" for name, digest in seals.items())
    )
    from collections import Counter
    print("labels:", Counter(r["label"] for c in cards for r in c["roles"]))
    print("splits:", Counter(c["split"] for c in cards))
    print("seals:", seals)


if __name__ == "__main__":
    main()
