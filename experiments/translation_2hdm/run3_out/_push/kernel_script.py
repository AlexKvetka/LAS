"""Kaggle CPU kernel (E2): typecheck candidate Lean statements against PhysLib TwoHDM with `by sorry`.
Candidates are embedded by run_e2.py (base64 JSON between the markers). Output: /kaggle/working/out/results.json, error.txt."""
import os, subprocess, sys, json, base64, time, traceback
from concurrent.futures import ThreadPoolExecutor
OUT = "/kaggle/working/out"; os.makedirs(OUT, exist_ok=True)
W = "/tmp/work"; os.makedirs(W, exist_ok=True)
HOME = os.path.expanduser("~")
ENV = dict(os.environ); ENV["PATH"] = f"{HOME}/.elan/bin:" + ENV["PATH"]
CANDS_B64 = "W3sic3RlcF9pZCI6ICJEMDFfc3RhYmxlIiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQtbm9wYWNrIiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCAoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpLCBQb3RlbnRpYWxJc0JvdW5kZWQgUCBcdTIxOTQgXHUyMjAzIGMgOiBcdTIxMWQsIFx1MjIwMCBcdTAzYTYxIFx1MDNhNjIgOiBIaWdnc1ZlYywgYyBcdTIyNjQgUC5wb3RlbnRpYWwgXHUwM2E2MSBcdTAzYTYyIn0sIHsic3RlcF9pZCI6ICJEMDNfSiIsICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSAoSzAgOiBcdTIxMWQpIChrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMykpIChcdTAzYTYxIFx1MDNhNjIgOiBIaWdnc1ZlYyksIDAgPCBLMCBcdTIxOTIgXHUyMDE2a1x1MjAxNiBcdTIyNjQgMSBcdTIxOTIgUC5tYXNzVGVybSBcdTAzYTYxIFx1MDNhNjIgPSBLMCAqIFAuSjIgayBcdTIyMjcgUC5xdWFydGljVGVybSBcdTAzYTYxIFx1MDNhNjIgPSBLMF4yICogUC5KNCBrIn0sIHsic3RlcF9pZCI6ICJTMDJfcmVkdWNlIiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQtbm9wYWNrIiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCAoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpLCBQb3RlbnRpYWxJc0JvdW5kZWQgUCBcdTIxOTQgXHUyMjAzIGMgOiBcdTIxMWQsIGMgXHUyMjY0IDAgXHUyMjI3IFx1MjIwMCBLMCA6IFx1MjExZCwgMCA8IEswIFx1MjE5MiBcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2IFx1MjI2NCAxIFx1MjE5MiBjIFx1MjI2NCBLMCAqIFAuSjIgayArIEswXjIgKiBQLko0IGsifSwgeyJzdGVwX2lkIjogIlMwNl9uZWNfQyIsICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSwgUG90ZW50aWFsSXNCb3VuZGVkIFAgXHUyMTkyIFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTYgXHUyMjY0IDEgXHUyMTkyIDAgXHUyMjY0IFAuSjQgayBcdTIyMjcgKFAuSjQgayA9IDAgXHUyMTkyIDAgXHUyMjY0IFAuSjIgaykifSwgeyJzdGVwX2lkIjogIlMwOF9zdWYiLCAibW9kZWwiOiAiY2xhdWRlLXNvbm5ldC1ub3BhY2siLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIChQIDogUG90ZW50aWFsUGFyYW1ldGVycyksIChcdTIyMDAgayA6IEV1Y2xpZGVhblNwYWNlIFx1MjExZCAoRmluIDMpLCBcdTIwMTZrXHUyMDE2IFx1MjI2NCAxIFx1MjE5MiAwIFx1MjI2NCBQLko0IGsgXHUyMjI3IChQLko0IGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBQLkoyIGspKSBcdTIxOTIgUG90ZW50aWFsSXNCb3VuZGVkIFAifSwgeyJzdGVwX2lkIjogIlMwNmFfbmVjX0o0IiwgIm1vZGVsIjogImNsYXVkZS1zb25uZXQtbm9wYWNrIiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCAoUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMpLCBQb3RlbnRpYWxJc0JvdW5kZWQgUCBcdTIxOTIgXHUyMjAwIGsgOiBFdWNsaWRlYW5TcGFjZSBcdTIxMWQgKEZpbiAzKSwgXHUyMDE2a1x1MjAxNiBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgUC5KNCBrIn0sIHsic3RlcF9pZCI6ICJTMDZiX25lY19KMiIsICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSwgUG90ZW50aWFsSXNCb3VuZGVkIFAgXHUyMTkyIFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFAuSjQgayA9IDAgXHUyMTkyIDAgXHUyMjY0IFAuSjIgayJ9LCB7InN0ZXBfaWQiOiAiUzEzX3N0cm9uZyIsICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzKSwgKFx1MjIwMCBrIDogRXVjbGlkZWFuU3BhY2UgXHUyMTFkIChGaW4gMyksIFx1MjAxNmtcdTIwMTYgXHUyMjY0IDEgXHUyMTkyIDAgPCBQLko0IGspIFx1MjE5MiBQb3RlbnRpYWxJc0JvdW5kZWQgUCJ9LCB7InN0ZXBfaWQiOiAiRDAxX3N0YWJsZSIsICJtb2RlbCI6ICJjbGF1ZGUtaGFpa3Utbm9wYWNrIiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCAoViA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIFx1MjE5MiBcdTIxMWQpLCBCZGRCZWxvdyAoU2V0LnJhbmdlIFYpIFx1MjE5NCBcdTIyMDMgYyA6IFx1MjExZCwgXHUyMjAwIFx1MDNjNiA6IFx1MjExZCBcdTAwZDcgXHUyMTFkLCBjIFx1MjI2NCBWIFx1MDNjNiJ9LCB7InN0ZXBfaWQiOiAiRDAzX0oiLCAibW9kZWwiOiAiY2xhdWRlLWhhaWt1LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKEswIGsgSjIgSjQgVjIgVjQgOiBcdTIxMWQpLCBWMiA9IEswICogSjIgXHUyMTkyIFY0ID0gSzAgXiAyICogSjQgXHUyMTkyIFYyICsgVjQgPSBLMCAqIEoyICsgSzAgXiAyICogSjQifSwgeyJzdGVwX2lkIjogIlMwMl9yZWR1Y2UiLCAibW9kZWwiOiAiY2xhdWRlLWhhaWt1LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKEoyIEo0IDogXHUyMTFkIFx1MjE5MiBcdTIxMWQpIChWIDogXHUyMTFkIFx1MDBkNyBcdTIxMWQgXHUyMTkyIFx1MjExZCksIChcdTIyMDAgSzAgayA6IFx1MjExZCwgViAoSzAsIGspID0gSzAgKiBKMiBrICsgSzAgXiAyICogSjQgaykgXHUyMTkyIChCZGRCZWxvdyAoViAnJyB7cCA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIHwgMCA8IHAuMSBcdTIyMjcgfHAuMnwgXHUyMjY0IDF9KSBcdTIxOTQgXHUyMjAzIGMgOiBcdTIxMWQsIGMgXHUyMjY0IDAgXHUyMjI3IFx1MjIwMCBLMCA6IFx1MjExZCwgMCA8IEswIFx1MjE5MiBcdTIyMDAgayA6IFx1MjExZCwgfGt8IFx1MjI2NCAxIFx1MjE5MiBjIFx1MjI2NCBLMCAqIEoyIGsgKyBLMCBeIDIgKiBKNCBrKSJ9LCB7InN0ZXBfaWQiOiAiUzA2X25lY19DIiwgIm1vZGVsIjogImNsYXVkZS1oYWlrdS1ub3BhY2siLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIChKMiBKNCA6IFx1MjExZCBcdTIxOTIgXHUyMTFkKSAoViA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIFx1MjE5MiBcdTIxMWQpLCAoXHUyMjAwIEswIGsgOiBcdTIxMWQsIFYgKEswLCBrKSA9IEswICogSjIgayArIEswIF4gMiAqIEo0IGspIFx1MjE5MiBCZGRCZWxvdyAoViAnJyB7cCA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIHwgMCA8IHAuMSBcdTIyMjcgfHAuMnwgXHUyMjY0IDF9KSBcdTIxOTIgXHUyMjAwIGsgOiBcdTIxMWQsIHxrfCBcdTIyNjQgMSBcdTIxOTIgMCBcdTIyNjQgSjQgayBcdTIyMjcgKEo0IGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBKMiBrKSJ9LCB7InN0ZXBfaWQiOiAiUzA4X3N1ZiIsICJtb2RlbCI6ICJjbGF1ZGUtaGFpa3Utbm9wYWNrIiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCAoSjIgSjQgOiBcdTIxMWQgXHUyMTkyIFx1MjExZCkgKFYgOiBcdTIxMWQgXHUwMGQ3IFx1MjExZCBcdTIxOTIgXHUyMTFkKSwgKFx1MjIwMCBLMCBrIDogXHUyMTFkLCBWIChLMCwgaykgPSBLMCAqIEoyIGsgKyBLMCBeIDIgKiBKNCBrKSBcdTIxOTIgKFx1MjIwMCBrIDogXHUyMTFkLCB8a3wgXHUyMjY0IDEgXHUyMTkyIDAgXHUyMjY0IEo0IGsgXHUyMjI3IChKNCBrID0gMCBcdTIxOTIgMCBcdTIyNjQgSjIgaykpIFx1MjE5MiBCZGRCZWxvdyAoViAnJyB7cCA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIHwgMCA8IHAuMSBcdTIyMjcgfHAuMnwgXHUyMjY0IDF9KSJ9LCB7InN0ZXBfaWQiOiAiUzA2YV9uZWNfSjQiLCAibW9kZWwiOiAiY2xhdWRlLWhhaWt1LW5vcGFjayIsICJsZWFuX3N0YXRlbWVudCI6ICJcdTIyMDAgKEoyIEo0IDogXHUyMTFkIFx1MjE5MiBcdTIxMWQpIChWIDogXHUyMTFkIFx1MDBkNyBcdTIxMWQgXHUyMTkyIFx1MjExZCksIChcdTIyMDAgSzAgayA6IFx1MjExZCwgViAoSzAsIGspID0gSzAgKiBKMiBrICsgSzAgXiAyICogSjQgaykgXHUyMTkyIEJkZEJlbG93IChWICcnIHtwIDogXHUyMTFkIFx1MDBkNyBcdTIxMWQgfCAwIDwgcC4xIFx1MjIyNyB8cC4yfCBcdTIyNjQgMX0pIFx1MjE5MiBcdTIyMDAgayA6IFx1MjExZCwgfGt8IFx1MjI2NCAxIFx1MjE5MiAwIFx1MjI2NCBKNCBrIn0sIHsic3RlcF9pZCI6ICJTMDZiX25lY19KMiIsICJtb2RlbCI6ICJjbGF1ZGUtaGFpa3Utbm9wYWNrIiwgImxlYW5fc3RhdGVtZW50IjogIlx1MjIwMCAoSjIgSjQgOiBcdTIxMWQgXHUyMTkyIFx1MjExZCkgKFYgOiBcdTIxMWQgXHUwMGQ3IFx1MjExZCBcdTIxOTIgXHUyMTFkKSwgKFx1MjIwMCBLMCBrIDogXHUyMTFkLCBWIChLMCwgaykgPSBLMCAqIEoyIGsgKyBLMCBeIDIgKiBKNCBrKSBcdTIxOTIgQmRkQmVsb3cgKFYgJycge3AgOiBcdTIxMWQgXHUwMGQ3IFx1MjExZCB8IDAgPCBwLjEgXHUyMjI3IHxwLjJ8IFx1MjI2NCAxfSkgXHUyMTkyIFx1MjIwMCBrIDogXHUyMTFkLCB8a3wgXHUyMjY0IDEgXHUyMTkyIEo0IGsgPSAwIFx1MjE5MiAwIFx1MjI2NCBKMiBrIn0sIHsic3RlcF9pZCI6ICJTMTNfc3Ryb25nIiwgIm1vZGVsIjogImNsYXVkZS1oYWlrdS1ub3BhY2siLCAibGVhbl9zdGF0ZW1lbnQiOiAiXHUyMjAwIChKMiBKNCA6IFx1MjExZCBcdTIxOTIgXHUyMTFkKSAoViA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIFx1MjE5MiBcdTIxMWQpLCAoXHUyMjAwIEswIGsgOiBcdTIxMWQsIFYgKEswLCBrKSA9IEswICogSjIgayArIEswIF4gMiAqIEo0IGspIFx1MjE5MiAoXHUyMjAwIGsgOiBcdTIxMWQsIHxrfCBcdTIyNjQgMSBcdTIxOTIgMCA8IEo0IGspIFx1MjE5MiBCZGRCZWxvdyAoViAnJyB7cCA6IFx1MjExZCBcdTAwZDcgXHUyMTFkIHwgMCA8IHAuMSBcdTIyMjcgfHAuMnwgXHUyMjY0IDF9KSJ9XQ=="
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
