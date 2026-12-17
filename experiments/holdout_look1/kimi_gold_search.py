#!/usr/bin/env python3
"""Candidate search for article_holdout_2026_12_05 gold labeling.

Scores PhysLib 89365c8 declarations against each of the 19 roles using
keyword groups (name/module/docstring/type). Output: candidates JSON for
manual adjudication. No retrieval ranks from the systems under test are
opened — this is the gold-side audit, corpus-wide.
"""

import gzip
import json
import re

DUMP = "/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz"
OUT = "/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/article_holdout_2026_12_05/kimi_gold_candidates.json"

# role -> list of keyword groups; a decl scores if it hits any group.
# Synonyms per role cover naming conventions of PhysLib (Euler/NavierStokes,
# Gaussian vs SI units caveat recorded separately).
ROLE_QUERIES = {
    "vortex_euler": {
        "incompressibility_condition": [
            ["incompressible", "divergence"], ["divergencefree"], ["div", "velocity"],
        ],
        "euler_momentum_equation": [
            ["euler", "momentum"], ["euler", "equation"], ["eulerflow"], ["euler"],
        ],
        "vorticity_definition": [
            ["vorticity", "curl"], ["vorticity", "def"], ["curl", "velocity"], ["vorticity"],
        ],
        "convective_vorticity_identity": [
            ["vorticity", "convect"], ["vorticity", "transport"], ["vorticity", "equation"],
            ["material", "derivative", "vorticity"], ["vortex"],
        ],
    },
    "vortex_stream": {
        "stokes_stream_velocity_representation": [
            ["stream", "function"], ["stokes", "stream"], ["streamfunction"], ["axisymmetric", "stream"],
        ],
        "azimuthal_vorticity_from_stream_function": [
            ["vorticity", "stream"], ["azimuthal", "vorticity"], ["swirl", "vorticity"],
        ],
        "semilinear_stream_function_equation": [
            ["semilinear", "stream"], ["stream", "function", "equation"], ["elliptic", "stream"],
        ],
    },
    "optics_maxwell_plane": {
        "source_free_maxwell_equations": [
            ["maxwell", "equation"], ["maxwell"], ["gauss", "law"], ["ampere", "maxwell"],
        ],
        "plane_wave_transversality": [
            ["plane", "wave", "transverse"], ["transversality"], ["orthogonal", "wavevector"],
            ["plane", "wave"],
        ],
        "plane_wave_curl_relations": [
            ["curl", "plane", "wave"], ["faraday", "plane"], ["plane", "wave", "curl"],
        ],
    },
    "optics_evanescent": {
        "complex_evanescent_wavevector": [
            ["evanescent"], ["complex", "wavevector"], ["wavevector", "complex"],
        ],
        "evanescent_dispersion_relation": [
            ["evanescent", "dispersion"], ["dispersion", "relation"], ["dispersionrelation"],
        ],
        "decaying_electromagnetic_field": [
            ["decay", "field"], ["exponential", "decay"], ["attenuation"], ["decaying"],
        ],
    },
    "em_homogeneous_plane": {
        "homogeneous_maxwell_equations": [
            ["maxwell", "equation"], ["maxwell"], ["homogeneous", "maxwell"],
        ],
        "transverse_plane_wave_fields": [
            ["plane", "wave", "transverse"], ["transverse", "plane"], ["plane", "wave"],
        ],
        "light_dispersion_relation": [
            ["dispersion", "relation"], ["omega", "k"], ["wavenumber", "omega"], ["dispersion"],
        ],
    },
    "em_plane_potentials": {
        "lorenz_gauge_potential_wave_equations": [
            ["lorenz", "gauge"], ["lorenz"], ["gauge", "potential"], ["wave", "equation", "potential"],
        ],
        "field_from_scalar_vector_potentials": [
            ["potential", "field"], ["vector", "potential"], ["scalar", "potential"],
            ["field", "from", "potential"],
        ],
        "plane_wave_potential_solution": [
            ["plane", "wave", "potential"], ["potential", "plane", "wave"], ["sinusoidal", "potential"],
        ],
    },
}


def load_decls():
    decls = []
    with gzip.open(DUMP, "rt") as f:
        for line in f:
            d = json.loads(line)
            for k in ("type_deps", "value_deps"):
                v = d.get(k)
                if isinstance(v, str):
                    try:
                        d[k] = json.loads(v.replace("'", '"'))
                    except Exception:
                        d[k] = []
            decls.append(d)
    return decls


def score_decl(decl, groups):
    name = (decl["name"] or "").lower()
    module = (decl["module"] or "").lower()
    doc = (decl["docstring"] or "").lower()
    typ = (decl["type"] or "").lower()
    best = 0.0
    for group in groups:
        hits = 0
        for kw in group:
            if kw in name:
                hits += 3
            elif kw in module:
                hits += 2
            elif kw in doc:
                hits += 1.5
            elif kw in typ:
                hits += 1
        if hits:
            # group score = hits / len(group) normalized, bonus for full group
            g = hits / (len(group) * 3.0)
            if hits >= len(group) * 3:
                g += 0.25
            best = max(best, g)
    return best


def main():
    decls = load_decls()
    print(f"loaded {len(decls)} decls")
    out = {}
    for card, roles in ROLE_QUERIES.items():
        out[card] = {}
        for role, groups in roles.items():
            scored = []
            for d in decls:
                s = score_decl(d, groups)
                if s > 0.15:
                    scored.append((s, d))
            scored.sort(key=lambda x: -x[0])
            out[card][role] = [
                {
                    "score": round(s, 3),
                    "name": d["name"],
                    "module": d["module"],
                    "file": d["file"],
                    "kind": d["kind"],
                    "is_theorem": d["is_theorem"],
                    "type": d["type"][:200],
                    "docstring": (d["docstring"] or "")[:200],
                }
                for s, d in scored[:12]
            ]
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
