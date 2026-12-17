"""Kaggle CPU kernel (E2): typecheck candidate Lean statements against PhysLib TwoHDM with `by sorry`.
Candidates are embedded by run_e2.py (base64 JSON between the markers). Output: /kaggle/working/out/results.json, error.txt."""
import os, subprocess, sys, json, base64, time, traceback
from concurrent.futures import ThreadPoolExecutor
OUT = "/kaggle/working/out"; os.makedirs(OUT, exist_ok=True)
W = "/tmp/work"; os.makedirs(W, exist_ok=True)
HOME = os.path.expanduser("~")
ENV = dict(os.environ); ENV["PATH"] = f"{HOME}/.elan/bin:" + ENV["PATH"]
CANDS_B64 = "W3sic3RlcF9pZCI6ICJEMDFfc3RhYmxlIiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5NCBcdTIyMDMgYyA6IFx1MjExZCwgXHUyMjAwIEggOiBUd29IaWdnc0RvdWJsZXQsIGMgXHUyMjY0IHBvdGVudGlhbCBQIEgifSwgeyJzdGVwX2lkIjogIkQwM19KIiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIChQIDogUG90ZW50aWFsUGFyYW1ldGVycykgKGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSksIFx1MjAxNmtcdTIwMTYgXiAyIFx1MjI2NCAxIFx1MjE5MiBcdTIyMDMgYSBiIDogXHUyMTFkLCBhID0gbWFzc1Rlcm1SZWR1Y2VkIFAgayBcdTIyMjcgYiA9IHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsifSwgeyJzdGVwX2lkIjogIlMwMl9yZWR1Y2UiLCAibW9kZWwiOiAiY2xhdWRlLXNvbm5ldCIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAgXHUyMTk0IFx1MjIwMyBjIDogXHUyMTFkLCBjIFx1MjI2NCAwIFx1MjIyNyBcdTIyMDAgSzAgOiBcdTIxMWQsIDAgPCBLMCBcdTIxOTIgXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNiBeIDIgXHUyMjY0IDEgXHUyMTkyIGMgXHUyMjY0IEswICogbWFzc1Rlcm1SZWR1Y2VkIFAgayArIEswIF4gMiAqIHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsifSwgeyJzdGVwX2lkIjogIlMwNl9uZWNfQyIsICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0IiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCBQIDogUG90ZW50aWFsUGFyYW1ldGVycywgUG90ZW50aWFsSXNTdGFibGUgUCBcdTIxOTIgXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNiBeIDIgXHUyMjY0IDEgXHUyMTkyIDAgXHUyMjY0IHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgXHUyMjI3IChxdWFydGljVGVybVJlZHVjZWQgUCBrID0gMCBcdTIxOTIgMCBcdTIyNjQgbWFzc1Rlcm1SZWR1Y2VkIFAgaykifSwgeyJzdGVwX2lkIjogIlMwOF9zdWYiLCAibW9kZWwiOiAiY2xhdWRlLXNvbm5ldCIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIChcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2IF4gMiBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayBcdTIyMjcgKHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBtYXNzVGVybVJlZHVjZWQgUCBrKSkgXHUyMTkyIFBvdGVudGlhbElzU3RhYmxlIFAifSwgeyJzdGVwX2lkIjogIlMwNmFfbmVjX0o0IiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5MiBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2IF4gMiBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayJ9LCB7InN0ZXBfaWQiOiAiUzA2Yl9uZWNfSjIiLCAibW9kZWwiOiAiY2xhdWRlLXNvbm5ldCIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAgXHUyMTkyIFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBtYXNzVGVybVJlZHVjZWQgUCBrIn0sIHsic3RlcF9pZCI6ICJTMTNfc3Ryb25nIiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCAoXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNiBeIDIgXHUyMjY0IDEgXHUyMTkyIDAgPCBxdWFydGljVGVybVJlZHVjZWQgUCBrKSBcdTIxOTIgUG90ZW50aWFsSXNTdGFibGUgUCJ9LCB7InN0ZXBfaWQiOiAiRDAxX3N0YWJsZSIsICJtb2RlbCI6ICJjbGF1ZGUtaGFpa3UiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5NCBcdTIyMDMgYyA6IFx1MjExZCwgXHUyMjAwIEggOiBUd29IaWdnc0RvdWJsZXQsIGMgXHUyMjY0IHBvdGVudGlhbCBQIEgifSwgeyJzdGVwX2lkIjogIkQwM19KIiwgIm1vZGVsIjogImNsYXVkZS1oYWlrdSIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSAoayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpKSwgXHUyMDE2a1x1MjAxNiBeIDIgXHUyMjY0IDEgXHUyMTkyIFx1MjIwMyBKMiBKNCA6IFx1MjExZCwgSjIgPSBtYXNzVGVybVJlZHVjZWQgUCBrIFx1MjIyNyBKNCA9IHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsifSwgeyJzdGVwX2lkIjogIlMwMl9yZWR1Y2UiLCAibW9kZWwiOiAiY2xhdWRlLWhhaWt1IiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCBQIDogUG90ZW50aWFsUGFyYW1ldGVycywgUG90ZW50aWFsSXNTdGFibGUgUCBcdTIxOTQgXHUyMjAzIGMgOiBcdTIxMWQsIGMgXHUyMjY0IDAgXHUyMjI3IFx1MjIwMCBLMCA6IFx1MjExZCwgMCA8IEswIFx1MjE5MiBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2IF4gMiBcdTIyNjQgMSBcdTIxOTIgYyBcdTIyNjQgSzAgKiBtYXNzVGVybVJlZHVjZWQgUCBrICsgSzAgXiAyICogcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayJ9LCB7InN0ZXBfaWQiOiAiUzA2X25lY19DIiwgIm1vZGVsIjogImNsYXVkZS1oYWlrdSIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAgXHUyMTkyIFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTYgXiAyIFx1MjI2NCAxIFx1MjE5MiAwIFx1MjI2NCBxdWFydGljVGVybVJlZHVjZWQgUCBrIFx1MjIyNyAocXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA9IDAgXHUyMTkyIDAgXHUyMjY0IG1hc3NUZXJtUmVkdWNlZCBQIGspIn0sIHsic3RlcF9pZCI6ICJTMDhfc3VmIiwgIm1vZGVsIjogImNsYXVkZS1oYWlrdSIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIChcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2IF4gMiBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayBcdTIyMjcgKHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBtYXNzVGVybVJlZHVjZWQgUCBrKSkgXHUyMTkyIFBvdGVudGlhbElzU3RhYmxlIFAifSwgeyJzdGVwX2lkIjogIlMwNmFfbmVjX0o0IiwgIm1vZGVsIjogImNsYXVkZS1oYWlrdSIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAgXHUyMTkyIFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTYgXiAyIFx1MjI2NCAxIFx1MjE5MiAwIFx1MjI2NCBxdWFydGljVGVybVJlZHVjZWQgUCBrIn0sIHsic3RlcF9pZCI6ICJTMDZiX25lY19KMiIsICJtb2RlbCI6ICJjbGF1ZGUtaGFpa3UiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCBQb3RlbnRpYWxJc1N0YWJsZSBQIFx1MjE5MiBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBxdWFydGljVGVybVJlZHVjZWQgUCBrID0gMCBcdTIxOTIgMCBcdTIyNjQgbWFzc1Rlcm1SZWR1Y2VkIFAgayJ9LCB7InN0ZXBfaWQiOiAiUzEzX3N0cm9uZyIsICJtb2RlbCI6ICJjbGF1ZGUtaGFpa3UiLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCAoXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNiBeIDIgXHUyMjY0IDEgXHUyMTkyIDAgPCBxdWFydGljVGVybVJlZHVjZWQgUCBrKSBcdTIxOTIgUG90ZW50aWFsSXNTdGFibGUgUCJ9XQ=="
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
    src = PRELUDE + f"theorem cand_{cid} : {c['lean_statement']} := by sorry\n"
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
