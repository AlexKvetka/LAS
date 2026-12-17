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

if __name__ == "__main__":
    kaggle_main('eyJiYXRjaCI6IHsiYW5zd2Vyc19zaGEyNTYiOiAiODBmZGFkMWJjODAwMDBlOTI1OTdjMWQwMzMzNTc0YjdiZTJlM2RkNmQwNWVkMGIzOTcyY2E2YjY3NWQxMmNiYyIsICJiYXRjaF9pZCI6ICJlY2JjMmQ2Njk3ODFmZDhmMzE1MmVlYWU4ZWUzZjZlMzc0M2Y4MjY0NzNiMjc0NzZmN2VkNjZjNWQ5ZjYzZDgzIiwgInBoeXNsaWJfY29tbWl0IjogIjYyMzFmYmJhNjcwZmEzMzVlZmFmMjg1YzMyN2NmNTE4Y2RhNTllNDAiLCAicm91bmQiOiAxLCAicm93cyI6IFt7ImZpbGUiOiAiUGh5c2xpYi9NYXRoZW1hdGljcy9MZXZpQ2l2aXRhL0Jhc2ljLmxlYW4iLCAiaWQiOiAiQS1kMDEtcjEtYTEiLCAibGVhbl90eXBlIjogIuKIgCB7YiA6IEZpbiA0IOKGkiBGaW4gNH0gKGkgaiA6IEZpbiA0KSAoaGlqIDogaSDiiaAgailcbiAgICAoaGIgOiBiIGkgPSBiIGopLCBsZWRpQ2l2aXRhU3ltYm9sIGIgPSAwIiwgIm5hbWUiOiAibGV2aUNpdml0YVN5bWJvbF9lcV96ZXJvX29mX2VxIiwgIm9yaWdpbmFsIjogIuKIgCB7zrkgOiBUeXBlfSBbaW5zdCA6IERlY2lkYWJsZUVxIM65XSBbaW5zdF8xIDogRmludHlwZSDOuV0ge2cgOiDOuSDihpIgzrl9IHtpIGogOiDOuX0sIGkg4omgIGog4oaSIGcgaSA9IGcgaiDihpIgbGV2aUNpdml0YVN5bWJvbCBnID0gMCJ9LCB7ImZpbGUiOiAiUGh5c2xpYi9NYXRoZW1hdGljcy9MZXZpQ2l2aXRhL0Jhc2ljLmxlYW4iLCAiaWQiOiAiQS1kMDEtcjEtYTIiLCAibGVhbl90eXBlIjogIuKIgCB7YiA6IEZpbiA0IOKGkiByZWFsTG9yZW50elRlbnNvci5Db2xvci51cH0gKGkgaiA6IEZpbiA0KSAoaGlqIDogaSDiiaAgailcbiAgICAoaGIgOiBiIGkgPSBiIGopLCBUZW5zb3JTcGVjaWVzLlRlbnNvci5iYXNpcyAhW3JlYWxMb3JlbnR6VGVuc29yLkNvbG9yLnVwLCByZWFsTG9yZW50elRlbnNvci5Db2xvci51cCxcbiAgICAgIHJlYWxMb3JlbnR6VGVuc29yLkNvbG9yLnVwLCByZWFsTG9yZW50elRlbnNvci5Db2xvci51cF0ucmVwclxuICAgICAgcmVhbExvcmVudHpUZW5zb3IubGV2aUNpdml0YSBiIGkgaiA9IDAiLCAibmFtZSI6ICJsZXZpQ2l2aXRhU3ltYm9sX2VxX3plcm9fb2ZfZXEiLCAib3JpZ2luYWwiOiAi4oiAIHvOuSA6IFR5cGV9IFtpbnN0IDogRGVjaWRhYmxlRXEgzrldIFtpbnN0XzEgOiBGaW50eXBlIM65XSB7ZyA6IM65IOKGkiDOuX0ge2kgaiA6IM65fSwgaSDiiaAgaiDihpIgZyBpID0gZyBqIOKGkiBsZXZpQ2l2aXRhU3ltYm9sIGcgPSAwIn0sIHsiZmlsZSI6ICJQaHlzbGliL01hdGhlbWF0aWNzL0xldmlDaXZpdGEvQmFzaWMubGVhbiIsICJpZCI6ICJBLWQwMS1yMS1hMyIsICJsZWFuX3R5cGUiOiAi4oiAIChiIDogRmluIDQg4oaSIOKEnSlcbiAgICAoaSBqIDogRmluIDQpXG4gICAgKGhpaiA6IGkg4omgIGopXG4gICAgKGhiIDogYiBpID0gYiBqKSwgKFRlbnNvclNwZWNpZXMuVGVuc29yLmJhc2lzICFbcmVhbExvcmVudHpUZW5zb3IuQ29sb3IudXAsIHJlYWxMb3JlbnR6VGVuc29yLkNvbG9yLnVwLCByZWFsTG9yZW50elRlbnNvci5Db2xvci51cCwgcmVhbExvcmVudHpUZW5zb3IuQ29sb3IudXBdKS5yZXByIHJlYWxMb3JlbnR6VGVuc29yLmxldmlDaXZpdGEgYiA9IDAiLCAibmFtZSI6ICJsZXZpQ2l2aXRhU3ltYm9sX2VxX3plcm9fb2ZfZXEiLCAib3JpZ2luYWwiOiAi4oiAIHvOuSA6IFR5cGV9IFtpbnN0IDogRGVjaWRhYmxlRXEgzrldIFtpbnN0XzEgOiBGaW50eXBlIM65XSB7ZyA6IM65IOKGkiDOuX0ge2kgaiA6IM65fSwgaSDiiaAgaiDihpIgZyBpID0gZyBqIOKGkiBsZXZpQ2l2aXRhU3ltYm9sIGcgPSAwIn0sIHsiZmlsZSI6ICJQaHlzbGliL01hdGhlbWF0aWNzL0xldmlDaXZpdGEvQmFzaWMubGVhbiIsICJpZCI6ICJCLWQwMS1yMS1hMSIsICJsZWFuX3R5cGUiOiAi4oiAIHtpIGogOiBGaW4gNH0ge2IgOiBUZW5zb3JTcGVjaWVzLlRlbnNvci5Db21wb25lbnRJZHggIVtyZWFsTG9yZW50elRlbnNvci5Db2xvci51cCwgcmVhbExvcmVudHpUZW5zb3IuQ29sb3IudXAsIHJlYWxMb3JlbnR6VGVuc29yLkNvbG9yLnVwLCByZWFsTG9yZW50elRlbnNvci5Db2xvci51cF19IChoaSA6IGkg4omgIGopIChoYiA6IGIgaSA9IGIgaiksIHJlYWxMb3JlbnR6VGVuc29yLmxldmlDaXZpdGEgYiA9IDAiLCAibmFtZSI6ICJsZXZpQ2l2aXRhU3ltYm9sX2VxX3plcm9fb2ZfZXEiLCAib3JpZ2luYWwiOiAi4oiAIHvOuSA6IFR5cGV9IFtpbnN0IDogRGVjaWRhYmxlRXEgzrldIFtpbnN0XzEgOiBGaW50eXBlIM65XSB7ZyA6IM65IOKGkiDOuX0ge2kgaiA6IM65fSwgaSDiiaAgaiDihpIgZyBpID0gZyBqIOKGkiBsZXZpQ2l2aXRhU3ltYm9sIGcgPSAwIn0sIHsiZmlsZSI6ICJQaHlzbGliL01hdGhlbWF0aWNzL0xldmlDaXZpdGEvQmFzaWMubGVhbiIsICJpZCI6ICJDLWQwMS1yMS1hMSIsICJsZWFuX3R5cGUiOiAi4oiAIHvOuSA6IFR5cGUqfSBbaW5zdCA6IERlY2lkYWJsZUVxIM65XSBbaW5zdF8xIDogRmludHlwZSDOuV1cbiAgICAoZyA6IM65IOKGkiDOuSkgKGkgaiA6IM65KSAoaGlqIDogaSDiiaAgaikgKGhnIDogZyBpID0gZyBqKSwgbGV2aUNpdml0YSBnID0gMCIsICJuYW1lIjogImxldmlDaXZpdGFTeW1ib2xfZXFfemVyb19vZl9lcSIsICJvcmlnaW5hbCI6ICLiiIAge865IDogVHlwZX0gW2luc3QgOiBEZWNpZGFibGVFcSDOuV0gW2luc3RfMSA6IEZpbnR5cGUgzrldIHtnIDogzrkg4oaSIM65fSB7aSBqIDogzrl9LCBpIOKJoCBqIOKGkiBnIGkgPSBnIGog4oaSIGxldmlDaXZpdGFTeW1ib2wgZyA9IDAifSwgeyJmaWxlIjogIlBoeXNsaWIvUGFydGljbGVzL1N0YW5kYXJkTW9kZWwvSGlnZ3NCb3Nvbi9CYXNpYy5sZWFuIiwgImlkIjogIkEtZDAyLXIxLWExIiwgImxlYW5fdHlwZSI6ICLiiIAgKHYgOiBTdGFuZGFyZE1vZGVsLkhpZ2dzVmVjKSAoTSA6IE1hdHJpeCAoRmluIDIpIChGaW4gMikg4oSCKVxuICAgIChoTSA6IE0gPSBTdGFuZGFyZE1vZGVsLkhpZ2dzVmVjLnRvUmVhbEdyb3VwRWxlbV90b1NVMl9vZl9uZV96ZXJvIHYudG9SZWFsR3JvdXBFbGVtKVxuICAgIChDIDog4oSdKSAobiA6IFdpdGhUb3Ag4oSV4oieKSAoaEMgOiBDID4gMCksICjiiIAgaSBqIDogRmluIDIsIE0gaSBqIOKJoCAwKSDiiKdcbiAgICAo4oiAIGkgaiA6IEZpbiAyLCBNIGkgaiA9IEMgXiBuKSIsICJuYW1lIjogIlN0YW5kYXJkTW9kZWwuSGlnZ3NWZWMuY29udERpZmZPbl90b1JlYWxHcm91cEVsZW1fdG9TVTIiLCAib3JpZ2luYWwiOiAi4oiAIHtuIDogV2l0aFRvcCDihJXiiJ59LCBDb250RGlmZk9uIOKEnSBuIChmdW4gdiBpIGogPT4g4oaRKFN0YW5kYXJkTW9kZWwuR2F1Z2VHcm91cEkudG9TVTIgdi50b1JlYWxHcm91cEVsZW0pIGkgaikge3YgfCB2IOKJoCAwfSJ9XX0sICJwcmVsdWRlIjogIm9wZW4gTGVhbiBFbGFiIENvbW1hbmRcbnNldF9vcHRpb24gYXV0b0ltcGxpY2l0IGZhbHNlXG5zZXRfb3B0aW9uIGxpbnRlci5hbGwgZmFsc2VcbnNldF9vcHRpb24gbWF4SGVhcnRiZWF0cyA0MDAwMFxudW5pdmVyc2UgdSB1XzEgdV8yIHVfMyB1XzQgdV81IHVfNiB1XzcgdV84IHVfOSB1XzEwIHYgd1xuXG4tLSBQYXJzZSBhIG1vZGVsIHJlc3BvbnNlIGFzIG9uZSB0ZXJtLiBSZWJhc2UgaXRzIGxvY2F0aW9ucyBvbnRvIHRoaXMgY29tbWFuZFxuLS0gc28gLS1qc29uIGRpYWdub3N0aWNzIGNhbiBiZSBhdHRyaWJ1dGVkIHRvIHRoZSBjb3JyZWN0IHJvdyBvZiB0aGUgYmF0Y2guXG5lbGFiIFwicDExX3Byb3AgXCIgaWQ6aWRlbnQgaW5wdXQ6c3RyIDogY29tbWFuZCA9PiBkb1xuICBsZXQgZW52IOKGkCBnZXRFbnZcbiAgbGV0IGNvZGUgOj0gaW5wdXQuZ2V0U3RyaW5nXG4gIG1hdGNoIFBhcnNlci5ydW5QYXJzZXJDYXRlZ29yeSBlbnYgYHRlcm0gY29kZSB3aXRoXG4gIHwgLmVycm9yIG1zZyA9PiB0aHJvd0Vycm9yQXQgaW5wdXQgbXNnXG4gIHwgLm9rIHBhcnNlZCA9PlxuICAgIGxldCBwb3MgOj0gaW5wdXQucmF3LmdldFBvcz8uZ2V0RCAwXG4gICAgbGV0IGVuZFBvcyA6PSBpbnB1dC5yYXcuZ2V0VGFpbFBvcz8uZ2V0RCBwb3NcbiAgICBsZXQgcHJvcG9zaXRpb24gOiBUU3ludGF4IGB0ZXJtIDo9XG4gICAgICDin6hwYXJzZWQucmV3cml0ZUJvdHRvbVVwIGZ1biBzdHggPT4gc3R4LnNldEluZm8gKC5zeW50aGV0aWMgcG9zIGVuZFBvcyB0cnVlKeKfqVxuICAgIGVsYWJDb21tYW5kICjihpAgYChjb21tYW5kfCBhYmJyZXYgJGlkIDogUHJvcCA6PSAkcHJvcG9zaXRpb24pKVxuIn0=')
