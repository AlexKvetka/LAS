#!/usr/bin/env python3
"""Build a frozen P08 repair candidate from the archived generator override."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
SOURCE = BASE.parent / "external_rehearsal" / "source_snapshot" / "gen.py"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    original = next(row for row in json.loads((BASE / "core15.json").read_text())
                    if row["step_id"] == "P08")
    # Exact P08 second override in the archived gen.py, copied without importing
    # that script because its module top level writes unrelated working files.
    proof = ("haveI : Unique (Fin (SMSpecies 1).numberCharges) := "
             "inferInstanceAs (Unique (Fin 1))\n"
             "simp [accGrav, Finset.univ_unique, Fin.default_eq_zero]\n"
             "first | done | (constructor <;> intro h <;> linarith)")
    source = SOURCE.read_text()
    if proof.splitlines()[0] not in source or "'P08':" not in source:
        raise ValueError("archived generator no longer contains the P08 override")
    candidate = dict(original, proof=proof)
    (HERE / "p08.json").write_text(json.dumps([candidate], ensure_ascii=False, indent=2) + "\n")
    (HERE / "p08.lean").write_bytes((BASE / "core15.lean").read_bytes())
    lock = {
        "kind": "new_p08_repair_candidate_not_historical_reconstruction",
        "source_sha256": {"gen.py": sha(SOURCE), "core15.json": sha(BASE / "core15.json")},
        "inputs_sha256": {name: sha(HERE / name) for name in ("p08.json", "p08.lean")},
        "proof_source": "P08 second override in archived source_snapshot/gen.py",
    }
    (HERE / "source_lock.json").write_text(json.dumps(lock, ensure_ascii=False, indent=2) + "\n")
    print("prepared one P08 repair candidate")


if __name__ == "__main__":
    main()
