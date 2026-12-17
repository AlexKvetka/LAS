#!/usr/bin/env python3
"""Prepare a new, frozen replay candidate from the archived rehearsal sources.

This does not reconstruct the lost out1/out3 tasks.json files. Outputs are
inputs to the existing las_run.py build command; no remote job is started.
"""
import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "external_rehearsal" / "source_snapshot"
IDS = (
    "P05", "P08", "P11a", "P11b", "P12", "P13", "P19", "P20",
    "P25a", "P25b", "P26", "P27", "P28", "P29", "P30", "P31",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def theorem(step):
    proof = step["proofs"][0]
    lines = "\n".join("  " + line for line in proof.splitlines())
    return f"theorem {step['id']} {step['binders']} : {step['body']} := by\n{lines}\n"


def main():
    steps_path = ARCHIVE / "steps.py"
    run4_path = ARCHIVE / "tasks_run4_only.json"
    steps = {step["id"]: step for step in runpy.run_path(str(steps_path))["S"]}
    if len(steps) != 39 or any(sid not in steps for sid in IDS):
        raise ValueError("archived steps changed: expected 39 steps and all 16 replay IDs")
    run4 = {task["id"]: task for task in json.loads(run4_path.read_text())}
    p05 = run4["P05_P0"]
    if p05["statement"] != steps["P05"]["binders"].strip() + " : " + steps["P05"]["body"]:
        raise ValueError("run4 P05 statement differs from archived step")

    items = []
    for sid in IDS:
        step = steps[sid]
        if not step["proofs"] or not step["binders"] or not step["body"]:
            raise ValueError(f"{sid}: missing statement or proof")
        proof = p05["proof"] if sid == "P05" else step["proofs"][0]
        items.append({
            "step_id": sid,
            "statement": step["binders"].strip() + " : " + step["body"],
            "proof": proof,
            "mode": "prove",
        })

    base_header = "import @@MOD@@\nimport Mathlib.NumberTheory.FLT.Three\nopen SMCharges SMACCs\n"
    (HERE / "core15.json").write_text(json.dumps(items[:-1], ensure_ascii=False, indent=2) + "\n")
    (HERE / "p31.json").write_text(json.dumps(items[-1:], ensure_ascii=False, indent=2) + "\n")
    (HERE / "core15.lean").write_text(base_header)
    (HERE / "p31.lean").write_text(base_header + "\n" + theorem(steps["P11a"]) + "\n" + theorem(steps["P11b"]))
    lock = {
        "kind": "new_replay_candidate_not_historical_reconstruction",
        "source_sha256": {"steps.py": digest(steps_path), "tasks_run4_only.json": digest(run4_path)},
        "inputs_sha256": {name: digest(HERE / name) for name in ("core15.json", "p31.json", "core15.lean", "p31.lean")},
        "ids": list(IDS),
        "p05_proof_source": "archived run4 P05_P0",
        "other_proof_source": "archived steps.py current snapshot, not proven historical bytes",
    }
    (HERE / "source_lock.json").write_text(json.dumps(lock, ensure_ascii=False, indent=2) + "\n")
    print("prepared 15 + 1 candidate tasks; source_lock.json written")


if __name__ == "__main__":
    main()
