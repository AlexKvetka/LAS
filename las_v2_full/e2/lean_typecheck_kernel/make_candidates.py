#!/usr/bin/env python3
"""Build candidates.json + kernel_script.py (embedded) from inputs.yaml gold (+ optional 2 bad ones for selftest): python3 make_candidates.py [--selftest]"""
import yaml, json, sys, os
H = os.path.dirname(os.path.abspath(__file__))
d = yaml.safe_load(open(f"{H}/../inputs.yaml"))
c = [{"step_id": s["id"], "model": "gold", "lean_statement": s["gold_lean"].strip()} for s in d["steps"]]
if "--selftest" in sys.argv:
    c.append({"step_id": "BAD_name", "model": "bad", "lean_statement": "∀ P : PotentialParameters, PotentialIsStableXYZ P → True"})
    c.append({"step_id": "BAD_type", "model": "bad", "lean_statement": "∀ P : PotentialParameters, ∀ k : EuclideanSpace ℝ (Fin 3), quarticTermReduced k P ≥ 0"})
json.dump(c, open(f"{H}/candidates.json", "w"), ensure_ascii=False, indent=1)
t = open(f"{H}/kernel_template.py").read()
js = json.dumps(c, ensure_ascii=False)
assert "'''" not in js
open(f"{H}/kernel_script.py", "w").write(t.replace("__CANDS__", js))
print(len(c), "candidates -> kernel_script.py")
