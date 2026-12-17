"""Build and run one Lean source file for a whole P11 round."""
import base64
import io
import json
import os
from pathlib import Path
import re
import subprocess


TACTICS = """first
    | exact h
    | (intros; exact h)
    | (intros; apply h <;> assumption)
    | (intros; symm; apply h <;> assumption)
    | (simpa only using h)
    | (intros; apply le_of_lt; apply h <;> assumption)"""

FORBIDDEN = re.compile(r"\b(?:sorry|admit|run_tac|p11_\w*)\b|[`]{2}")
LEAN_NAME = re.compile(r"[\w']+(?:\.[\w']+)*")
OPEN_LINE = re.compile(r"^open (?:scoped )?[^()\n]+$")
SENTINEL = "P11_BATCH_COMPLETE"


def lean_string(s):
    return '"' + (s.replace("\\", "\\\\").replace('"', '\\"')
                  .replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t")) + '"'


def rejection(term):
    if not term.strip():
        return "Rejected: empty Lean term"
    if len(term) > 16000 or any(ord(c) < 32 and c not in "\r\n\t" for c in term):
        return "Rejected: oversized term or invalid control character"
    match = FORBIDDEN.search(term)
    if match:
        return f"Rejected: forbidden Lean token {match[0]!r}"
    return None


def source_opens(project, file):
    root = project.resolve()
    source = (root / file).resolve()
    if not source.is_relative_to(root) or not source.is_file():
        raise ValueError(f"Missing source file in PhysLib checkout: {file}")
    opens = []
    for line in source.read_text(encoding="utf-8").splitlines():
        code = line.split("--", 1)[0].rstrip()
        if OPEN_LINE.fullmatch(code) and not code.endswith(" in"):
            opens.append(code)
    return list(dict.fromkeys(opens))


def build_source(batch, project, prelude, import_module="Physlib"):
    lines = [f"import {import_module}", "import Lean", *prelude.splitlines()]
    locations = {}
    rejected = {}

    def command(key, stage, body):
        for line in body.split("\n"):
            lines.append(line)
            locations[len(lines)] = (key, stage)

    for i, row in enumerate(batch["rows"]):
        key = row["id"]
        if reason := rejection(row["lean_type"]):
            rejected[key] = reason
            continue
        name = row["name"]
        if not LEAN_NAME.fullmatch(name):
            raise ValueError(f"Unsupported reference name: {name!r}")
        ns, _, _ = name.rpartition(".")
        lines.append("noncomputable section")
        if ns:
            lines.append(f"namespace {ns}")
        lines.extend(source_opens(project, row["file"]))
        cand, ref = f"p11_c_{i}", f"p11_r_{i}"
        command(key, "candidate", f"p11_prop {cand} {lean_string(row['lean_type'])}")
        command(key, "reference", f"p11_prop {ref} {lean_string(row['original'])}")
        command(key, "reference", f"theorem p11_rt_{i} : {ref} := @_root_.{name}")
        command(key, "forward", f"theorem p11_fw_{i} (h : {ref}) : {cand} := by\n  {TACTICS}")
        command(key, "backward", f"theorem p11_bw_{i} (h : {cand}) : {ref} := by\n  {TACTICS}")
        if ns:
            lines.append(f"end {ns}")
        lines.append("end")
    lines.append(f'run_cmd Lean.logInfo "{SENTINEL}"')
    return "\n".join(lines) + "\n", locations, rejected, len(lines)


def parse_lean_output(stdout, returncode, locations, rejected, sentinel_line, batch):
    errors = {}
    seen_sentinel = False
    for line in stdout.splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        if not isinstance(msg, dict) or "pos" not in msg:
            continue
        pos = msg["pos"]["line"]
        data = str(msg.get("data", ""))
        if pos == sentinel_line and msg.get("severity") == "information" and data.strip() == SENTINEL:
            seen_sentinel = True
        is_sorry_warning = msg.get("severity") == "warning" and "declaration uses `sorry`" in data
        if msg.get("severity") != "error" and not is_sorry_warning:
            continue
        if pos not in locations:
            raise RuntimeError(f"Lean error outside a check (line {pos}): {data}")
        errors.setdefault(locations[pos], []).append(data)
    if returncode not in (0, 1) or not seen_sentinel or (returncode == 1 and not errors):
        raise RuntimeError(f"Lean did not complete this batch (exit {returncode}). See lean.jsonl.")

    results = []
    for row in batch["rows"]:
        key = row["id"]
        failures = [rejected[key]] if key in rejected else errors.get((key, "candidate"), [])
        accepted = not failures
        reference_ok = accepted and (key, "reference") not in errors
        forward = (key, "forward") not in errors if reference_ok else None
        backward = (key, "backward") not in errors if reference_ok else None
        results.append({
            "id": key, "accepted": accepted, "errors": failures,
            "reference_ok": reference_ok if accepted else None,
            "reference_errors": errors.get((key, "reference"), []) if accepted else [],
            "forward": forward, "backward": backward,
            "equivalent": forward and backward if reference_ok else None,
        })
    return {"batch_id": batch["batch_id"], "results": results}


def run_batch(batch, project, out, prelude, command=("lake", "env", "lean"),
              import_module="Physlib", env=None):
    out.mkdir(parents=True, exist_ok=True)
    source, locations, rejected, sentinel = build_source(batch, project, prelude, import_module)
    source_file = out.resolve() / "Round.lean"
    source_file.write_text(source, encoding="utf-8")
    with (out / "lean.jsonl").open("w", encoding="utf-8") as diagnostics:
        process = subprocess.run([*command, "-DmaxErrors=1000000", "--json", str(source_file)],
                                 cwd=project, env=env, stdout=diagnostics,
                                 stderr=subprocess.STDOUT, timeout=10800)
    return parse_lean_output((out / "lean.jsonl").read_text(encoding="utf-8", errors="replace"),
                             process.returncode, locations, rejected, sentinel, batch)


def check_revision(project, expected):
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=project, text=True).strip()
    if actual != expected:
        raise RuntimeError(f"Lean checkout {actual} differs from pairs revision {expected}")


def restore_kaggle_cache():
    archives = sorted(p for p in Path("/kaggle/input").rglob("lean_cache.tar.*")
                      if p.suffix in {".gz", ".zst"})
    if len(archives) != 1:
        raise RuntimeError(f"Expected exactly one Lean cache archive, found {archives}")
    flags = ["-xzf"] if archives[0].suffix == ".gz" else ["--zstd", "-xf"]
    unpack = ["tar", *flags, str(archives[0]), "-C", "/"]
    subprocess.run(unpack, check=True, timeout=3000)


def kaggle_main(payload):
    out = Path("/kaggle/working/out")
    out.mkdir(parents=True, exist_ok=True)
    try:
        data = json.load(io.BytesIO(base64.b64decode(payload)))
        restore_kaggle_cache()
        project = Path("/tmp/work/physlib")
        check_revision(project, data["batch"]["physlib_commit"])
        env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:" + os.environ["PATH"])
        result = run_batch(data["batch"], project, out, data["prelude"], env=env)
        (out / "results.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                                          encoding="utf-8")
        print(f"Checked {len(result['results'])} attempts", flush=True)
    except Exception as exc:
        (out / "error.txt").write_text(str(exc) + "\n", encoding="utf-8")
        raise
