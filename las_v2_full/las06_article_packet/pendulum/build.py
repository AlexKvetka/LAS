"""Reuse the LAS import probe with locally available, commit-verified PhysLib sources."""
import argparse
import hashlib
import runpy
import subprocess
from pathlib import Path

COMMIT = "89365c87643c000fa95262a07a9cf8498afef719"
TARGET = "Physlib.ClassicalMechanics.Pendulum.SimplePendulum.ReleasedFromRest"

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("probe", type=Path, help="Path to probe_euler.py in the LAS project")
parser.add_argument("scratch", type=Path, help="New scratch directory")
args = parser.parse_args()
main = runpy.run_path(str(args.probe.resolve()))["main"]
config = main.__globals__
checkout = config["PHYS"]
config["TARGET"] = TARGET
modules = config["closure"](TARGET)
tree = subprocess.check_output(
    ["git", "-C", str(checkout.parent), "ls-tree", "--full-tree", "-r", COMMIT],
    text=True,
)
blobs = {}
for line in tree.splitlines():
    metadata, path = line.split("\t", 1)
    blobs[path] = metadata.split()[2]

scratch = args.scratch.resolve()
source_root = scratch / "source"
source_root.mkdir(parents=True)
for path in ["lean-toolchain", *(name.replace(".", "/") + ".lean" for name in modules)]:
    raw = (checkout / path).read_bytes()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if blob != blobs.get(path):
        raise SystemExit(f"Local source differs from {COMMIT}: {path}")
    target = source_root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)

config.update(PHYS=source_root, OUT=scratch / "build")
main()
if not (config["OUT"] / (TARGET.replace(".", "/") + ".olean")).is_file():
    raise SystemExit("PhysLib import build failed. See build/report.json.")
