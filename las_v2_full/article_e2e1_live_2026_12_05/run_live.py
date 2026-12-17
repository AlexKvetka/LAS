#!/usr/bin/env python3
"""Run the frozen S06 proof and its paired negative control under pinned Mathlib.

This is a formal check of two Lean statements, not a semantic review of the paper.
Results are written into a new directory so earlier raw evidence is never replaced.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone


HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
CASES = {
    "positive": ("b4_candidate.lean", "170295fc88da7ba2a56ada3d24f2292a43bdbf564b5225190479e2093e22de4d", "e2e1_s06"),
    "negative": ("negative_control.lean", "4b20ce967ab54e16fbb2a1e01011a7b603ae67ee100bb12a4e586d504a723eca", "e2e1_s06_corrupted"),
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd: list[str], *, cwd: Path, env: dict[str, str], timeout: int = 180) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout, check=False)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-dir", type=Path, required=True, help="Mathlib4 checkout at the pinned commit")
    parser.add_argument("--elan-home", type=Path, required=True, help="Isolated elan home containing Lean v4.35.0")
    parser.add_argument("--out", type=Path, required=True, help="New output directory; existing directories are refused")
    args = parser.parse_args()
    mathlib, elan, out = args.mathlib_dir.resolve(), args.elan_home.resolve(), args.out.resolve()

    actual_hashes = {name: digest(HERE / filename) for name, (filename, _, _) in CASES.items()}
    mismatches = [name for name, (_, expected, _) in CASES.items() if actual_hashes[name] != expected]
    if mismatches:
        parser.error("frozen Lean input changed: " + ", ".join(mismatches))
    if (mathlib / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
        parser.error("Mathlib lean-toolchain differs from " + TOOLCHAIN)
    commit = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if commit != PIN:
        parser.error("Mathlib commit differs from " + PIN)
    lake = elan / "bin/lake"
    if not lake.is_file():
        parser.error("lake missing at " + str(lake))

    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["ELAN_HOME"] = str(elan)
    env["XDG_CACHE_HOME"] = str(elan.parent / "xdg_cache")
    rows: dict[str, dict[str, object]] = {}
    for name, (filename, _, theorem) in CASES.items():
        try:
            result = run([str(lake), "env", "lean", str(HERE / filename)], cwd=mathlib, env=env)
            stdout, stderr, code = result.stdout, result.stderr, result.returncode
        except subprocess.TimeoutExpired as exc:
            stdout = (exc.stdout or b"").decode(errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
            stderr = (exc.stderr or b"").decode(errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
            code = None
        (out / f"{name}.stdout").write_text(stdout, encoding="utf-8")
        (out / f"{name}.stderr").write_text(stderr, encoding="utf-8")
        (out / f"{name}.exit").write_text(str(code if code is not None else "timeout") + "\n", encoding="utf-8")
        combined = stdout + "\n" + stderr
        axioms_match = re.search(r"'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]", combined)
        axioms = [x.strip() for x in axioms_match.group(1).split(",")] if axioms_match else None
        if name == "positive":
            status = "proved" if code == 0 and axioms is not None and "sorryAx" not in axioms else "unknown"
        else:
            # Exit 1 alone could mean infrastructure failure. Require the expected unsolved equality.
            expected_failure = code == 1 and "unsolved goals" in combined and "1 + u - d = u - d" in combined
            status = "rejected_expected_goal" if expected_failure else "unknown"
        rows[name] = {"source": filename, "sha256": actual_hashes[name], "exit": code, "axioms": axioms, "status": status}

    valid = rows["positive"]["status"] == "proved" and rows["negative"]["status"] == "rejected_expected_goal"
    report = {
        "case": "S06_diff_even",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "lean_toolchain": TOOLCHAIN,
        "mathlib_commit": commit,
        "command": "lake env lean <frozen source>",
        "cases": rows,
        "formal_status": "passed_pair" if valid else "unknown",
        "semantic_review": {"status": "unknown", "reviewer": None},
        "article_claim": "abstain",
        "limits": "Handwritten candidate; Mathlib import only; no PhysLib integration or independent semantic judgement.",
    }
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"out": str(out), "formal_status": report["formal_status"], "article_claim": "abstain"}, ensure_ascii=False))
    return 0 if valid else 1


if __name__ == "__main__":
    sys.exit(main())
