"""Assemble the private Kaggle package for the E1 gold Lean audit.

Produces:
  e1/kaggle/kernel_script.py + kernel-metadata.json  (CPU, offline, base kernel
      [kaggle-user-3]/lean-cache-build for Lean 4.35.0 + Mathlib/Physlib oleans,
      dataset [kaggle-user-3]/e1-gold-inputs for the frozen P49/P11/P30 inputs)
  e1/dataset/                                          (inputs + dataset-metadata.json)
"""

import base64
import hashlib
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
P49 = HERE.parent
BLOCKS = P49.parent
INPUTS = {
    "tasks_v2_main.jsonl": P49 / "tasks_v2_main.jsonl",
    "decls.jsonl.gz": BLOCKS / "p11/corpus/out/decls.jsonl.gz",
    "splits.json": BLOCKS / "p30/splits.json",
}
DATASET_ID = "[kaggle-user-3]/e1-gold-inputs"
KERNEL_ID = "[kaggle-user-3]/e1-gold-audit"
BASE_KERNEL = "[kaggle-user-3]/lean-cache-build"

RUNNER = '''"""E1 gold audit on Kaggle: restore the Lean cache, reproduce gold_e1 frozen
index + selection, run lean on Run.lean, save E1_* evidence for local publish."""

import base64
import io
import json
import os
from pathlib import Path
import subprocess
import sys


def restore_kaggle_cache():
    archives = sorted(p for p in Path("/kaggle/input").rglob("lean_cache.tar.*")
                      if p.suffix in {".gz", ".zst"})
    if len(archives) != 1:
        raise RuntimeError(f"Expected exactly one Lean cache archive, found {archives}")
    flags = ["-xzf"] if archives[0].suffix == ".gz" else ["--zstd", "-xf"]
    subprocess.run(["tar", *flags, str(archives[0]), "-C", "/"], check=True, timeout=3000)


def find_inputs():
    root = Path("/kaggle/input")
    found = {}
    for name in ("tasks_v2_main.jsonl", "decls.jsonl.gz", "splits.json"):
        matches = sorted(p for p in root.rglob(name) if p.is_file())
        if len(matches) != 1:
            raise RuntimeError(f"Expected exactly one {name}, found {matches}")
        found[name] = matches[0]
    return found


def find_lean():
    candidates = sorted(Path.home().glob(".elan/toolchains/*/bin/lean"))
    for lean in candidates:
        try:
            version = subprocess.check_output([str(lean), "--version"], text=True).strip()
        except Exception:
            continue
        if "version 4.35.0," in version:
            return lean, version
    raise RuntimeError(f"No Lean 4.35.0 toolchain among {candidates}")


def find_libraries(project):
    lake = project / ".lake"
    libraries = [lake / "build/lib/lean"]
    libraries += sorted(p / ".lake/build/lib/lean" for p in sorted((lake / "packages").glob("*")))
    libraries = [p for p in libraries if p.is_dir()]
    if not libraries:
        raise RuntimeError(f"No olean directories under {lake}")
    return libraries


def kaggle_main(payload):
    out = Path("/kaggle/working/out")
    out.mkdir(parents=True, exist_ok=True)
    try:
        data = json.load(io.BytesIO(base64.b64decode(payload)))
        restore_kaggle_cache()
        inputs = find_inputs()

        package = Path("/tmp/e1pkg")
        package.mkdir(parents=True, exist_ok=True)
        for name, text in data["sources"].items():
            (package / name).write_text(text, encoding="utf-8")
        sys.path.insert(0, str(package))
        import gold_e1

        for key, name in (("tasks", "tasks_v2_main.jsonl"),
                          ("dump", "decls.jsonl.gz"),
                          ("split", "splits.json")):
            path, digest = gold_e1.INPUTS[key]
            gold_e1.INPUTS[key] = (inputs[name], digest)

        project = Path("/tmp/work/physlib")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=project,
                                         text=True).strip()
        if actual != gold_e1.REV:
            raise RuntimeError(f"Physlib checkout {actual} differs from {gold_e1.REV}")

        index = gold_e1.frozen_index()
        tasks = [json.loads(line) for line in
                 inputs["tasks_v2_main.jsonl"].read_text(encoding="utf-8").splitlines() if line.strip()]
        rows, dependent = gold_e1.select(tasks, index)
        lean, reported = find_lean()
        libraries = find_libraries(project)
        print(f"lean={reported}", flush=True)
        print(f"libraries={libraries}", flush=True)
        version, evidence = gold_e1.lean_audit(tasks, rows, index, lean, libraries)
        (out / "version.txt").write_text(version + "\\n", encoding="utf-8")
        (out / "evidence.json").write_text(
            json.dumps(evidence, ensure_ascii=False, indent=1) + "\\n", encoding="utf-8")
        summary = {
            "lean": version,
            "libraries": [str(p) for p in libraries],
            "tasks": len(tasks),
            "index": len(index),
            "rows": len(rows),
            "objects_selected": sum(len(r["objects"]) for r in rows),
            "dependent_non_targets": len(dependent),
            "e1_target": len(evidence["E1_TARGET"]),
            "e1_alias": len(evidence["E1_ALIAS"]),
            "e1_object": len(evidence["E1_OBJECT"]),
            "e1_object_ok": sum(1 for v in evidence["E1_OBJECT"].values() if v[0] == "ok"),
        }
        (out / "summary.json").write_text(json.dumps(summary, indent=1) + "\\n", encoding="utf-8")
        print(json.dumps(summary, indent=1), flush=True)
    except Exception as exc:
        (out / "error.txt").write_text(str(exc) + "\\n", encoding="utf-8")
        raise


if __name__ == "__main__":
    kaggle_main(__PAYLOAD__)
'''


def publish(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    print(f"wrote {path}")


def main():
    for name, path in INPUTS.items():
        if not path.is_file():
            raise ValueError(f"Missing input {path}")
    dataset = HERE / "dataset"
    if dataset.exists():
        shutil.rmtree(dataset)
    dataset.mkdir(parents=True)
    for name, path in INPUTS.items():
        shutil.copy2(path, dataset / name)
    publish(dataset / "dataset-metadata.json", json.dumps({
        "title": DATASET_ID.split("/")[1],
        "id": DATASET_ID,
        "licenses": [{"name": "other"}],
    }, indent=1) + "\n")

    sources = {
        "gold_e1.py": (P49 / "gold_e1.py").read_text(encoding="utf-8"),
        "rules.py": (P49 / "rules.py").read_text(encoding="utf-8"),
        "AuditGold.lean": (P49 / "AuditGold.lean").read_text(encoding="utf-8"),
    }
    payload = base64.b64encode(json.dumps({"sources": sources}).encode()).decode()
    publish(HERE / "kaggle" / "kernel_script.py", RUNNER.replace("__PAYLOAD__", repr(payload)))
    publish(HERE / "kaggle" / "kernel-metadata.json", json.dumps({
        "id": KERNEL_ID,
        "title": KERNEL_ID.split("/")[1],
        "code_file": "kernel_script.py",
        "language": "python",
        "kernel_type": "script",
        "is_private": True,
        "enable_gpu": False,
        "enable_tpu": False,
        "enable_internet": False,
        "dataset_sources": [DATASET_ID],
        "competition_sources": [],
        "kernel_sources": [BASE_KERNEL],
    }, indent=1) + "\n")
    print("\nnext: push dataset + kernel, then run the kernel; afterwards:\n"
          "  python3 blocks/p49/gold_e1.py blocks/p49/e1 --lean /path/to/lean \\\n"
          "      --evidence <kernel out dir>")


if __name__ == "__main__":
    main()
