#!/usr/bin/env python3
"""Freeze a direct-sum proof candidate for the unchanged P08 statement."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    original = next(row for row in json.loads((BASE / "core15.json").read_text())
                    if row["step_id"] == "P08")
    proof = (
        "show (∑ i : Fin 1, (6 * Q S i + 3 * U S i + 3 * D S i + "
        "2 * L S i + E S i)) = 0 ↔ _\n"
        "rw [Fin.sum_univ_one]\n"
        "constructor <;> intro h <;> linarith [h]"
    )
    (HERE / "p08.json").write_text(
        json.dumps([dict(original, proof=proof)], ensure_ascii=False, indent=2) + "\n"
    )
    (HERE / "p08.lean").write_bytes((BASE / "core15.lean").read_bytes())
    lock = {
        "kind": "new_p08_candidate_after_two_failed_tactics",
        "source_sha256": {"core15.json": sha(BASE / "core15.json")},
        "inputs_sha256": {name: sha(HERE / name) for name in ("p08.json", "p08.lean")},
        "proof_source": "direct one-element sum expansion, adapted from successful P05 proof",
    }
    (HERE / "source_lock.json").write_text(json.dumps(lock, ensure_ascii=False, indent=2) + "\n")
    print("prepared direct-sum P08 candidate")


if __name__ == "__main__":
    main()
