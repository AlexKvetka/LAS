"""Compile the pinned PhysLib Euler import closure against cached Mathlib 4.35.0."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
PHYS = ROOT / "external/physkg_v3/physlib"
CACHE = ROOT / "cache/article_lean_v435"
MATH = CACHE / "mathlib4"
OUT = Path(__file__).resolve().parent / "euler_build"
TARGET = "Physlib.FluidDynamics.Euler.Basic"


def closure(module: str) -> list[str]:
    seen: set[str] = set()
    ordered: list[str] = []

    def visit(name: str) -> None:
        if name in seen:
            return
        seen.add(name)
        source = PHYS / (name.replace(".", "/") + ".lean")
        if not source.is_file():
            raise FileNotFoundError(source)
        for dep in re.findall(r"^(?:public )?import\s+([^\s]+)", source.read_text(), re.M):
            if dep.startswith("Physlib."):
                visit(dep)
        ordered.append(name)

    visit(module)
    return ordered


def main() -> None:
    OUT.mkdir(exist_ok=True)
    manifest = json.loads((ROOT / "external/physkg_v3/outputs/run_manifest.json").read_text())
    assert manifest["reference_commit"] == "89365c87643c000fa95262a07a9cf8498afef719"
    assert (PHYS / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
    math_commit = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=MATH, capture_output=True, text=True, check=True
    ).stdout.strip()
    assert math_commit == "56a005855ea17e0b0958f73ec801ae140b0a1679"
    env = os.environ.copy()
    env["ELAN_HOME"] = str(CACHE / "elan")
    lake = CACHE / "elan/bin/lake"
    lean = CACHE / "elan/bin/lean"
    result = subprocess.run(
        [str(lake), "env", "printenv", "LEAN_PATH"],
        cwd=MATH,
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    env["LEAN_PATH"] = str(OUT) + ":" + result.stdout.strip()
    records = []
    for module in closure(TARGET):
        source = PHYS / (module.replace(".", "/") + ".lean")
        output = OUT / (module.replace(".", "/") + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        command = [str(lean), "-o", str(output), str(source)]
        try:
            run = subprocess.run(command, cwd=PHYS, env=env, capture_output=True, text=True, timeout=120)
            record = {
                "module": module,
                "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "exit_code": run.returncode,
                "stdout": run.stdout,
                "stderr": run.stderr,
            }
        except subprocess.TimeoutExpired as exc:
            record = {"module": module, "exit_code": "timeout_120s", "error": str(exc)}
        records.append(record)
        (OUT / "report.json").write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n")
        print(module, record["exit_code"], flush=True)
        if record["exit_code"] != 0:
            break


if __name__ == "__main__":
    main()
