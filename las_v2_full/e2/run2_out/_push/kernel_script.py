"""Kaggle CPU kernel (E2): typecheck candidate Lean statements against PhysLib TwoHDM with `by sorry`.
Candidates are embedded by run_e2.py (base64 JSON between the markers). Output: /kaggle/working/out/results.json, error.txt."""
import os, subprocess, sys, json, base64, time, traceback
from concurrent.futures import ThreadPoolExecutor
OUT = "/kaggle/working/out"; os.makedirs(OUT, exist_ok=True)
W = "/tmp/work"; os.makedirs(W, exist_ok=True)
HOME = os.path.expanduser("~")
ENV = dict(os.environ); ENV["PATH"] = f"{HOME}/.elan/bin:" + ENV["PATH"]
CANDS_B64 = "W3sic3RlcF9pZCI6ICJEMDFfc3RhYmxlIiwgIm1vZGVsIjogImF0Zi04YiIsICJsZWFuX3N0YXRlbWVudCI6ICIifSwgeyJzdGVwX2lkIjogIkQwM19KIiwgIm1vZGVsIjogImF0Zi04YiIsICJsZWFuX3N0YXRlbWVudCI6ICIoUCA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpKSAoayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpKSBcbiAgKGggOiBcdTIwMTZrXHUyMDE2XjIgXHUyMjY0IDEpIDogXG4gIGxldCBtYXNzVGVybVJlZHVjZWQgOj0gZnVuIFAgayA9PiBzb3JyeSAgLS0gSjIoaylcbiAgbGV0IHF1YXJ0aWNUZXJtUmVkdWNlZCA6PSBmdW4gUCBrID0+IHNvcnJ5ICAtLSBKNChrKVxuICBtYXNzVGVybVJlZHVjZWQgUCBrID0gc29ycnkgXHUyMjI3IHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgPSBzb3JyeSJ9LCB7InN0ZXBfaWQiOiAiUzAyX3JlZHVjZSIsICJtb2RlbCI6ICJhdGYtOGIiLCAibGVhbl9zdGF0ZW1lbnQiOiAiKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSA6IFxuICBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5NCBcbiAgXHUyMjAzIGMgOiBcdTIxMWQsIGMgXHUyMjY0IDAgXHUyMjI3IFxuICBcdTIyMDAgS1x1MjA4MCA6IFx1MjExZCwgS1x1MjA4MCA+IDAgXHUyMTkyIFxuICBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2XjIgXHUyMjY0IDEgXHUyMTkyIFxuICBjIFx1MjI2NCBLXHUyMDgwICogbWFzc1Rlcm1SZWR1Y2VkIFAgayArIEtcdTIwODBeMiAqIHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsifSwgeyJzdGVwX2lkIjogIlMwNl9uZWNfQyIsICJtb2RlbCI6ICJhdGYtOGIiLCAibGVhbl9zdGF0ZW1lbnQiOiAiKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSA6IFxuICBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5MiBcbiAgKFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTZeMiBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayBcdTIyMjcgKHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBtYXNzVGVybVJlZHVjZWQgUCBrKSkifSwgeyJzdGVwX2lkIjogIlMwOF9zdWYiLCAibW9kZWwiOiAiYXRmLThiIiwgImxlYW5fc3RhdGVtZW50IjogIihQIDogUG90ZW50aWFsUGFyYW1ldGVycykgOiBcbiAgKFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTZeMiBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayBcdTIyMjcgXG4gICAocXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA9IDAgXHUyMTkyIDAgXHUyMjY0IG1hc3NUZXJtUmVkdWNlZCBQIGspKSBcdTIxOTIgXG4gIFBvdGVudGlhbElzU3RhYmxlIFAifSwgeyJzdGVwX2lkIjogIlMwNmFfbmVjX0o0IiwgIm1vZGVsIjogImF0Zi04YiIsICJsZWFuX3N0YXRlbWVudCI6ICIoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpIChoIDogUG90ZW50aWFsSXNTdGFibGUgUCkgOlxuICBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2XjIgXHUyMjY0IDEgXHUyMTkyIHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgXHUyMjY1IDAifSwgeyJzdGVwX2lkIjogIlMwNmJfbmVjX0oyIiwgIm1vZGVsIjogImF0Zi04YiIsICJsZWFuX3N0YXRlbWVudCI6ICIoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpIChoX3N0YWJsZSA6IFBvdGVudGlhbElzU3RhYmxlIFApIDpcbiAgXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNl4yIFx1MjI2NCAxIFx1MjE5MiBxdWFydGljVGVybVJlZHVjZWQgUCBrID0gMCBcdTIxOTIgXG4gIG1hc3NUZXJtUmVkdWNlZCBQIGsgXHUyMjY1IDAifSwgeyJzdGVwX2lkIjogIlMxM19zdHJvbmciLCAibW9kZWwiOiAiYXRmLThiIiwgImxlYW5fc3RhdGVtZW50IjogIihQIDogUG90ZW50aWFsUGFyYW1ldGVycykgOlxuICAoXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNl4yIFx1MjI2NCAxIFx1MjE5MiBxdWFydGljVGVybVJlZHVjZWQgUCBrID4gMCkgXHUyMTkyXG4gIFBvdGVudGlhbElzU3RhYmxlIFAifSwgeyJzdGVwX2lkIjogIkQwMV9zdGFibGUiLCAibW9kZWwiOiAic3RlcGZ1bi03YiIsICJsZWFuX3N0YXRlbWVudCI6ICJ7UCA6IFBvdGVudGlhbFBhcmFtZXRlcnN9IChWIDogVHdvSGlnZ3NEb3VibGV0IFx1MjE5MiBUd29IaWdnc0RvdWJsZXQgXHUyMTkyIFx1MjExZClcbiAgICAoaFYgOiBcdTIyMDAgSDEgSDIgOiBUd29IaWdnc0RvdWJsZXQsIFYgSDEgSDIgPSBwb3RlbnRpYWwgUCAoSDEsIEgyKSkgOlxuICAgIFBvdGVudGlhbElzU3RhYmxlIFAgXHUyMTk0IFx1MjIwMyBjIDogXHUyMTFkLCBcdTIyMDAgcGhpMSBwaGkyIDogVHdvSGlnZ3NEb3VibGV0LCBjIFx1MjI2NCBWIHBoaTEgcGhpMiJ9LCB7InN0ZXBfaWQiOiAiRDAzX0oiLCAibW9kZWwiOiAic3RlcGZ1bi03YiIsICJsZWFuX3N0YXRlbWVudCI6ICIoUCA6IFx1MjExZCkgKGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSkgKGhrIDogXHUyMDE2a1x1MjAxNiBeIDIgXHUyMjY0IDEpIDpcbiAgICBcdTIyMDMgKHYxIHYyIDogXHUyMTFkKSwgbWFzc1Rlcm1SZWR1Y2VkIFAgayA9IHYxIFx1MjIyNyBxdWFydGljVGVybVJlZHVjZWQgUCBrID0gdjIifSwgeyJzdGVwX2lkIjogIlMwMl9yZWR1Y2UiLCAibW9kZWwiOiAic3RlcGZ1bi03YiIsICJsZWFuX3N0YXRlbWVudCI6ICIoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpIDpcbiAgICBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5NCBcdTIyMDMgYyBcdTIyNjQgMCwgXHUyMjAwIEswID4gMCwgXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSxcbiAgICAgIFx1MjAxNmtcdTIwMTYgXiAyIFx1MjI2NCAxIFx1MjE5MiBjIFx1MjI2NCBLMCAqIG1hc3NUZXJtUmVkdWNlZCBQIGsgKyBLMCBeIDIgKiBxdWFydGljVGVybVJlZHVjZWQgUCBrIn0sIHsic3RlcF9pZCI6ICJTMDZfbmVjX0MiLCAibW9kZWwiOiAic3RlcGZ1bi03YiIsICJsZWFuX3N0YXRlbWVudCI6ICIoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpIDpcbiAgICBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5NCBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLFxuICAgICAgXHUyMDE2a1x1MjAxNl4yIFx1MjI2NCAxIFx1MjE5MiBxdWFydGljVGVybVJlZHVjZWQgUCBrIFx1MjI2NSAwIFx1MjIyN1xuICAgICAgICAocXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA9IDAgXHUyMTkyIG1hc3NUZXJtUmVkdWNlZCBQIGsgXHUyMjY1IDApIn0sIHsic3RlcF9pZCI6ICJTMDhfc3VmIiwgIm1vZGVsIjogInN0ZXBmdW4tN2IiLCAibGVhbl9zdGF0ZW1lbnQiOiAiKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSA6XG4gICAgKFx1MjIwMCBrLCBcdTIwMTZrXHUyMDE2XjIgXHUyMjY0IDEgXHUyMTkyIDAgXHUyMjY0IHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgXHUyMjI3XG4gICAgICAocXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA9IDAgXHUyMTkyIDAgXHUyMjY0IG1hc3NUZXJtUmVkdWNlZCBQIGspKSBcdTIxOTRcbiAgICBQb3RlbnRpYWxJc1N0YWJsZSBQIn0sIHsic3RlcF9pZCI6ICJTMDZhX25lY19KNCIsICJtb2RlbCI6ICJzdGVwZnVuLTdiIiwgImxlYW5fc3RhdGVtZW50IjogIihQIDogUG90ZW50aWFsUGFyYW1ldGVycylcbihoUCA6IFBvdGVudGlhbElzU3RhYmxlIFApXG46IFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTYgXiAyIFx1MjI2NCAxIFx1MjE5MiBxdWFydGljVGVybVJlZHVjZWQgUCBrIFx1MjI2NSAwIn0sIHsic3RlcF9pZCI6ICJTMDZiX25lY19KMiIsICJtb2RlbCI6ICJzdGVwZnVuLTdiIiwgImxlYW5fc3RhdGVtZW50IjogIihQIDogUG90ZW50aWFsUGFyYW1ldGVycylcbiAgICAoayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpKVxuICAgIChoUCA6IFBvdGVudGlhbElzU3RhYmxlIFApXG4gICAgKEoyIEo0IDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMykgXHUyMTkyIFx1MjExZClcbiAgICAoaEoyIDogSjIgPSBmdW4gayBcdTIxYTYgbWFzc1Rlcm1SZWR1Y2VkIFAgaylcbiAgICAoaEo0IDogSjQgPSBmdW4gayBcdTIxYTYgcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgaykgOlxuICAgIFx1MjAxNmtcdTIwMTYgXHUyMjY0IDEgXHUyMTkyIEo0IGsgPSAwIFx1MjE5MiBKMiBrIFx1MjI2NSAwIn0sIHsic3RlcF9pZCI6ICJTMTNfc3Ryb25nIiwgIm1vZGVsIjogInN0ZXBmdW4tN2IiLCAibGVhbl9zdGF0ZW1lbnQiOiAiKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKVxuICAgIChoUCA6IFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTYgXiAyIFx1MjI2NCAxIFx1MjE5MiBxdWFydGljVGVybVJlZHVjZWQgUCBrID4gMCkgOlxuICAgIFBvdGVudGlhbElzU3RhYmxlIFAifV0="
PHYSLIB_REV = "6231fbba670fa335efaf285c327cf518cda59e40"  # snapshot used by lean_check (Lean v4.35.0)
PRELUDE = "import Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential\nopen TwoHiggsDoublet\n\n"
def sav(n, s): open(f"{OUT}/{n}", "w").write(s)
def fail(reason):
    sav("error.txt", reason); print("REASON:", reason.replace("\n", " ")[:400], flush=True); sys.exit(1)
def run(cmd, cwd=None, timeout=None):
    t = time.time()
    p = subprocess.run(cmd, shell=True, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout)
    s = (p.stdout or "") + (p.stderr or "")
    print(f"$ {cmd[:80]} rc={p.returncode} {time.time()-t:.0f}s tail={s[-200:]!r}", flush=True)
    return p.returncode, s
def check(c, P):
    cid = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in f"{c['step_id']}_{c['model']}")
    st = c["lean_statement"].strip()
    if not st:
        return dict(step_id=c["step_id"], model=c["model"], elaborates=False, errors=["empty statement (extraction failed)"], uses_sorry=False)
    binder = st[0] in "({[\u2983"   # формат ATF/StepFun: параметры до двоеточия -> theorem name <binders> : <type>
    src = PRELUDE + (f"theorem cand_{cid} {st} := by sorry\n" if binder else f"theorem cand_{cid} : {st} := by sorry\n")
    fn = f"cand_{cid}.lean"; open(f"{P}/{fn}", "w").write(src)
    try:
        rc, s = run(f"lake env lean {fn}", cwd=P, timeout=900)
    except subprocess.TimeoutExpired:
        return dict(step_id=c["step_id"], model=c["model"], elaborates=False, errors=["TIMEOUT 900s"], uses_sorry=False)
    lines = s.splitlines()
    errs = [l for l in lines if ": error" in l or l.startswith("error")]
    sorry = any("declaration uses 'sorry'" in l or "declaration uses `sorry`" in l for l in lines)
    ok = rc == 0 and not errs
    # context for errors: first 5 non-empty lines of output that are errors or follow them
    errs_out = [l.strip()[:300] for l in lines if l.strip()][:5] if not ok else []
    return dict(step_id=c["step_id"], model=c["model"], elaborates=ok, errors=errs_out, uses_sorry=sorry, rc=rc)
try:
    if CANDS_B64.startswith("@@"): fail("preflight: candidates not embedded")
    cands = json.loads(base64.b64decode(CANDS_B64).decode())
    assert isinstance(cands, list) and all({"step_id", "model", "lean_statement"} <= set(c) for c in cands)
    rc, s = run("curl -sSfI https://github.com | head -1; df -h /tmp | tail -1; nproc")
    if "HTTP" not in s: fail("preflight: no internet to github")
    rc, s = run("curl -sSfL https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh && sh /tmp/elan-init.sh -y --default-toolchain none")
    if rc: fail("elan install failed: " + s[-300:])
    rc, s = run("git clone https://github.com/leanprover-community/physlib && cd physlib && git checkout " + PHYSLIB_REV, cwd=W)
    if rc: fail("git clone/checkout failed: " + s[-300:])
    P = f"{W}/physlib"
    rc, s = run("lake exe cache get", cwd=P, timeout=3000)
    if rc: print("WARN cache get rc", rc, flush=True)
    rc, s = run("lake build Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential", cwd=P, timeout=5400)
    if rc: fail("lake build Potential failed: " + s[-300:])
    res = []
    n = max(1, min(4, os.cpu_count() or 1))
    with ThreadPoolExecutor(n) as ex:
        res = list(ex.map(lambda c: check(c, P), cands))
    sav("results.json", json.dumps(res, ensure_ascii=False, indent=1))
    print("DONE", sum(r["elaborates"] for r in res), "/", len(res), "elaborate", flush=True)
except SystemExit: raise
except Exception:
    fail("exception: " + traceback.format_exc()[-600:])
