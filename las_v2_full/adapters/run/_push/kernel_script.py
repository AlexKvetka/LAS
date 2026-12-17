"""Shared helpers for Kaggle kernels (embedded by concatenation at push time). Not imported locally."""
import os, subprocess, sys, shutil, time, traceback, re, json, glob
OUT = "/kaggle/working/out"; os.makedirs(OUT, exist_ok=True)
W = "/tmp/work"; os.makedirs(W, exist_ok=True)
P = f"{W}/physlib"
HOME = os.path.expanduser("~")
ENV = dict(os.environ); ENV["PATH"] = f"{HOME}/.elan/bin:" + ENV["PATH"]
COMMIT = "6231fbba670fa335efaf285c327cf518cda59e40"
T0 = time.time()
def sav(name, s, d=OUT): open(f"{d}/{name}", "w").write(s)
def log(s):
    print(s, flush=True); open(f"{OUT}/run_log.txt", "a").write(f"[{time.time()-T0:.0f}s] {s}\n")
def fail(reason):
    sav("error.txt", reason); print("REASON:", reason.replace("\n", " ")[:300], flush=True); sys.exit(1)
def run(cmd, cwd=None, timeout=None, tailn=300):
    t = time.time()
    try:
        p = subprocess.run(cmd, shell=True, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout, executable="/bin/bash")
        rc, s = p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired as e:
        rc, s = 124, f"TIMEOUT after {timeout}s"
    log(f"$ {cmd[:110]} rc={rc} {time.time()-t:.0f}s tail={s[-tailn:]!r}")
    return rc, s
def find_cache():
    c = sorted(glob.glob("/kaggle/input/**/lean_cache.tar.*", recursive=True))
    return c[0] if c else None
def restore():
    """Warm start: restore ~/.elan and /tmp/work/physlib from kernel_sources archive. Returns seconds."""
    t = time.time(); a = find_cache()
    if not a: fail("preflight: lean_cache archive not found under /kaggle/input: " + run("ls -R /kaggle/input | head -20")[1][:300])
    dec = "zstd -dc -T0" if a.endswith(".zst") else "gzip -dc"
    rc, s = run(f"{dec} {a} | tar -x -C /", timeout=3000)
    if rc: fail("restore failed: " + s[-300:])
    return time.time() - t
def cold_setup():
    rc, s = run("curl -sSfI https://github.com | head -1; df -h /tmp /kaggle/working | tail -2; nproc; free -g | head -2")
    if "HTTP" not in s: fail("preflight: no internet to github")
    rc, s = run("curl -sSfL https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh")
    if rc: fail("cannot download elan-init.sh: " + s[-200:])
    rc, s = run("sh /tmp/elan-init.sh -y --default-toolchain none")
    if rc: fail("elan install failed: " + s[-200:])
    os.makedirs(P, exist_ok=True)
    for c in ["git init -q", "git remote add origin https://github.com/leanprover-community/physlib",
              f"git fetch --depth 1 origin {COMMIT}", "git checkout -q FETCH_HEAD"]:
        rc, s = run(c, cwd=P)
        if rc: fail(f"git step failed ({c}): " + s[-200:])
    rc, s = run("git rev-parse HEAD; cat lean-toolchain", cwd=P); sav("physlib_commit.txt", s)
    if not s.startswith("6231fbb"): fail("wrong commit: " + s[:60])

import base64
from concurrent.futures import ThreadPoolExecutor
MOD = None
HEADER = ""
META = {}
ERR_FULL_MAX = 20000
FORBID = re.compile(r"\b(sorry|admit|axiom|import|elab|macro|run_cmd|unsafe|opaque|initialize|#eval|#print|#exit|native_decide)\b|^\s*end\b", re.M)
STD_AX = {"propext", "Classical.choice", "Quot.sound"}
def safe(s): return re.sub(r"[^A-Za-z0-9_]", "_", s)
def split_binder(st):
    """'(P : T) (h : A) : body' -> (binders, body); для обычного типа ('∀ ...') -> (None, st)."""
    st = st.strip()
    if not st or st[0] not in "({[⦃": return None, st
    d = 0
    for i, ch in enumerate(st):
        if ch in "({[⦃": d += 1
        elif ch in ")}]⦄": d -= 1
        elif ch == ":" and d == 0 and (i + 1 >= len(st) or st[i + 1] in " \n=") and not st[i:i+2] == ":=":
            return st[:i].strip(), st[i + 1:].strip()
    return None, st
def as_type(st):
    b, body = split_binder(st)
    return f"∀ {b}, {body}" if b else st
def build_src(t, name):
    h = t.get("header") or META.get("header") or ""
    HDR = h.replace("@@MOD@@", MOD or "").strip() + "\n\n" if h.strip() else ""
    task = t.get("task", "typecheck")
    st = t["statement"].strip()
    if task == "equiv":
        a, b = as_type(st), as_type(t["ref_statement"].strip())
        tac = "first\n    | exact Iff.rfl\n    | (constructor <;> intro h <;> simpa using h)\n    | aesop\n    | (constructor <;> intro h <;> intros <;> simp_all)"
        return HDR + f"theorem {name} : ({a}) ↔ ({b}) := by\n  {tac}\n"
    b, body = split_binder(st)
    head = f"theorem {name} {st}" if b else f"theorem {name} : {st}"
    if task == "typecheck": return HDR + f"{head} := by sorry\n"
    pr = t["proof"].strip()
    tail = f" := {pr[5:].strip()}\n" if pr.startswith("term:") else f" := by\n" + "\n".join("  " + l for l in pr.splitlines()) + "\n"
    return HDR + head + tail + f"\n#print axioms {name}\n"
def one(i, t):
    task = t.get("task", "typecheck"); name = f"t{i}_{safe(t.get('id', t.get('step_id', 'x')))}"
    r = {"id": t.get("id", t.get("step_id")), "task": task, "model": t.get("model", ""), "ok": False, "errors": [], "axioms": None}
    texts = [t.get("statement", ""), t.get("proof", ""), t.get("ref_statement", "")]
    if not t.get("statement", "").strip(): r["errors"] = ["empty statement"]; return r
    if any(FORBID.search(x) for x in texts): r["errors"] = ["rejected: forbidden token"]; return r
    fn = f"cands/{name}.lean"; open(f"{P}/{fn}", "w").write(build_src(t, name))
    t0 = time.time(); rc, s = run(f"lake env lean {fn}", cwd=P, timeout=600, tailn=120); r["t"] = round(time.time() - t0)
    r["rc"] = rc
    lines = s.splitlines(); errs = [l for l in lines if re.search(r"\berror\b", l)]
    sorry = any("sorry" in l and "declaration" in l for l in lines)
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", s)
    if ax: r["axioms"] = [a.strip() for a in ax.group(1).split(",") if a.strip()]
    if task == "typecheck": r["ok"] = rc == 0 and not errs
    elif task == "equiv": r["ok"] = rc == 0 and not errs and not sorry
    else: r["ok"] = rc == 0 and not errs and not sorry and (r["axioms"] is None or set(r["axioms"]) <= STD_AX)
    if not r["ok"]:
        r["errors"] = [l.strip()[:260] for l in lines if l.strip()][:8]
        r["errors_full"] = s[:ERR_FULL_MAX]
    return r
def safe_one(i, t):
    try: return one(i, t)
    except BaseException:
        return {"id": t.get("id", t.get("step_id")), "task": t.get("task", "typecheck"), "model": t.get("model", ""), "ok": False, "errors": ["kernel exception"], "errors_full": traceback.format_exc()[-4000:], "axioms": None}

global_decl = 0
try:
    DATA = json.loads(base64.b64decode("ewogIm1ldGEiOiB7CiAgImJ1aWxkX3RhcmdldHMiOiBbXSwKICAiaGVhZGVyIjogImltcG9ydCBQaHlzbGliLlBhcnRpY2xlcy5TdGFuZGFyZE1vZGVsLkFub21hbHlDYW5jZWxsYXRpb24uTm9HcmF2Lk9uZS5MZW1tYXNcbm9wZW4gU00gU01DaGFyZ2VzIFNNQUNDc1xuc2V0X29wdGlvbiBiYWNrd2FyZC5pc0RlZkVxLnJlc3BlY3RUcmFuc3BhcmVuY3kgZmFsc2VcblxubmFtZXNwYWNlIFBhcGVyTkdcbm5vbmNvbXB1dGFibGUgZGVmIHEgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcykgOiDihJogOj0gUSBTICgwIDogRmluIDEpXG5ub25jb21wdXRhYmxlIGRlZiBsIChTIDogKFNNTm9HcmF2IDEpLkNoYXJnZXMpIDog4oSaIDo9IEwgUyAoMCA6IEZpbiAxKVxubm9uY29tcHV0YWJsZSBkZWYgdSAoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSA6IOKEmiA6PSAtKFUgUyAoMCA6IEZpbiAxKSlcbm5vbmNvbXB1dGFibGUgZGVmIGQgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcykgOiDihJogOj0gLShEIFMgKDAgOiBGaW4gMSkpXG5ub25jb21wdXRhYmxlIGRlZiB4IChTIDogKFNNTm9HcmF2IDEpLkNoYXJnZXMpIDog4oSaIDo9IC0oRSBTICgwIDogRmluIDEpKVxuZW5kIFBhcGVyTkdcblxubmFtZXNwYWNlIFBhcGVyU01cbm5vbmNvbXB1dGFibGUgZGVmIHEgKFMgOiAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDog4oSaIDo9IFEgUyAoMCA6IEZpbiAxKVxubm9uY29tcHV0YWJsZSBkZWYgbCAoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiDihJogOj0gTCBTICgwIDogRmluIDEpXG5ub25jb21wdXRhYmxlIGRlZiB1IChTIDogKFNNQ2hhcmdlcyAxKS5DaGFyZ2VzKSA6IOKEmiA6PSAtKFUgUyAoMCA6IEZpbiAxKSlcbm5vbmNvbXB1dGFibGUgZGVmIGQgKFMgOiAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDog4oSaIDo9IC0oRCBTICgwIDogRmluIDEpKVxubm9uY29tcHV0YWJsZSBkZWYgeCAoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiDihJogOj0gLShFIFMgKDAgOiBGaW4gMSkpXG5lbmQgUGFwZXJTTVxuIiwKICAiaW5wdXRfc2hhMjU2IjogIjhjNWUwZmIwYjdjMmQ5ZDU5YTg1YzAyM2Y2NjcwODdhNTgwZWFmYmYyYjFmODlkMTQ4MmJjZmNmNjg5MzhiODIiLAogICJtb2R1bGVfZmlsZSI6IG51bGwsCiAgInBhdGhfaGludCI6IG51bGwsCiAgInRhc2tzX3NoYTI1NiI6ICI2ODU2MzliNjkyZGIyMTU1M2JkNTE5YTgzZmY1Mzc1ZmQ3N2E5MmJlMjBlMmU3OGExZTY5MDQwYmZkYjg4NWM3IgogfSwKICJ0YXNrcyI6IFsKICB7CiAgICJpZCI6ICJBX3EiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSA6IFBhcGVyTkcucSBTID0gUSBTICgwIDogRmluIDEpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJBX2wiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSA6IFBhcGVyTkcubCBTID0gTCBTICgwIDogRmluIDEpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJBX3UiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSA6IFBhcGVyTkcudSBTID0gLShVIFMgKDAgOiBGaW4gMSkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJBX2QiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSA6IFBhcGVyTkcuZCBTID0gLShEIFMgKDAgOiBGaW4gMSkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJBX3giLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSA6IFBhcGVyTkcueCBTID0gLShFIFMgKDAgOiBGaW4gMSkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJTTV9BX3EiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiBQYXBlclNNLnEgUyA9IFEgUyAoMCA6IEZpbiAxKSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiU01fQV9sIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAibGFzX2FkYXB0ZXJzIiwKICAgInByb29mIjogInJmbCIsCiAgICJzdGF0ZW1lbnQiOiAiKFMgOiAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDogUGFwZXJTTS5sIFMgPSBMIFMgKDAgOiBGaW4gMSkiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlNNX0FfdSIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogImxhc19hZGFwdGVycyIsCiAgICJwcm9vZiI6ICJyZmwiLAogICAic3RhdGVtZW50IjogIihTIDogKFNNQ2hhcmdlcyAxKS5DaGFyZ2VzKSA6IFBhcGVyU00udSBTID0gLShVIFMgKDAgOiBGaW4gMSkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJTTV9BX2QiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAicmZsIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiBQYXBlclNNLmQgUyA9IC0oRCBTICgwIDogRmluIDEpKSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiU01fQV94IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAibGFzX2FkYXB0ZXJzIiwKICAgInByb29mIjogInJmbCIsCiAgICJzdGF0ZW1lbnQiOiAiKFMgOiAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDogUGFwZXJTTS54IFMgPSAtKEUgUyAoMCA6IEZpbiAxKSkiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIkQwMV9hZHBfX2MyciIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogImxhc19hZGFwdGVycyIsCiAgICJwcm9vZiI6ICJpbnRybyBTIGhcbmhhdmUgaCA6ICgyKihRIFMgKDAgOiBGaW4gMSkpIC0gKC0oVSBTICgwIDogRmluIDEpKSkgLSAoLShEIFMgKDAgOiBGaW4gMSkpKSA9IDAg4oinIDMqKFEgUyAoMCA6IEZpbiAxKSkgKyAoTCBTICgwIDogRmluIDEpKSA9IDApIDo9IGhcbmhhdmUgaFNVMyA6IGFjY1NVMyBTID0gMiAqIFEgUyAoMDpGaW4gMSkgKyBVIFMgKDA6RmluIDEpICsgRCBTICgwOkZpbiAxKSA6PSBieVxuICBmaXJzdFxuICAgIHwgKHNpbXAgb25seSBbYWNjU1UzLCBMaW5lYXJNYXAuY29lX21rLCBBZGRIb20uY29lX21rLCBGaW4uaXNWYWx1ZSwgRmluLnplcm9fZXRhLCBTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBzdW1fU01TcGVjaWVzX251bWJlckNoYXJnZXNfb25lXSA8Oz4gcmluZylcbiAgICB8IChzaW1wIFthY2NTVTMsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHJmbClcbmhhdmUgaFNVMiA6IGFjY1NVMiBTID0gMyAqIFEgUyAoMDpGaW4gMSkgKyBMIFMgKDA6RmluIDEpIDo9IGJ5XG4gIGZpcnN0XG4gICAgfCAoc2ltcCBvbmx5IFthY2NTVTIsIExpbmVhck1hcC5jb2VfbWssIEFkZEhvbS5jb2VfbWssIEZpbi5pc1ZhbHVlLCBGaW4uemVyb19ldGEsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHNpbXAgW2FjY1NVMiwgU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwgc3VtX1NNU3BlY2llc19udW1iZXJDaGFyZ2VzX29uZV0gPDs+IHJpbmcpXG4gICAgfCAocmZsKVxucncgW2hTVTMsIGhTVTJdXG5jb25zdHJ1Y3RvciA8Oz4gbGluYXJpdGggW2guMSwgaC4yXSIsCiAgICJzdGF0ZW1lbnQiOiAi4oiAIChTIDogKFNNTm9HcmF2IDEpLkNoYXJnZXMpLCAoKDIqUGFwZXJORy5xIFMgLSBQYXBlck5HLnUgUyAtIFBhcGVyTkcuZCBTID0gMCDiiKcgMypQYXBlck5HLnEgUyArIFBhcGVyTkcubCBTID0gMCkpIOKGkiAoKGFjY1NVMyBTID0gMCDiiKcgYWNjU1UyIFMgPSAwKSkiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIkQwMV9hZHBfX3IyYyIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogImxhc19hZGFwdGVycyIsCiAgICJwcm9vZiI6ICJpbnRybyBTIGhcbnNob3cgKDIqKFEgUyAoMCA6IEZpbiAxKSkgLSAoLShVIFMgKDAgOiBGaW4gMSkpKSAtICgtKEQgUyAoMCA6IEZpbiAxKSkpID0gMCDiiKcgMyooUSBTICgwIDogRmluIDEpKSArIChMIFMgKDAgOiBGaW4gMSkpID0gMClcbmhhdmUgaFNVMyA6IGFjY1NVMyBTID0gMiAqIFEgUyAoMDpGaW4gMSkgKyBVIFMgKDA6RmluIDEpICsgRCBTICgwOkZpbiAxKSA6PSBieVxuICBmaXJzdFxuICAgIHwgKHNpbXAgb25seSBbYWNjU1UzLCBMaW5lYXJNYXAuY29lX21rLCBBZGRIb20uY29lX21rLCBGaW4uaXNWYWx1ZSwgRmluLnplcm9fZXRhLCBTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBzdW1fU01TcGVjaWVzX251bWJlckNoYXJnZXNfb25lXSA8Oz4gcmluZylcbiAgICB8IChzaW1wIFthY2NTVTMsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHJmbClcbmhhdmUgaFNVMiA6IGFjY1NVMiBTID0gMyAqIFEgUyAoMDpGaW4gMSkgKyBMIFMgKDA6RmluIDEpIDo9IGJ5XG4gIGZpcnN0XG4gICAgfCAoc2ltcCBvbmx5IFthY2NTVTIsIExpbmVhck1hcC5jb2VfbWssIEFkZEhvbS5jb2VfbWssIEZpbi5pc1ZhbHVlLCBGaW4uemVyb19ldGEsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHNpbXAgW2FjY1NVMiwgU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwgc3VtX1NNU3BlY2llc19udW1iZXJDaGFyZ2VzX29uZV0gPDs+IHJpbmcpXG4gICAgfCAocmZsKVxucncgW2hTVTMsIGhTVTJdIGF0IGhcbmNvbnN0cnVjdG9yIDw7PiBsaW5hcml0aCBbaC4xLCBoLjJdIiwKICAgInN0YXRlbWVudCI6ICLiiIAgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcyksICgoYWNjU1UzIFMgPSAwIOKIpyBhY2NTVTIgUyA9IDApKSDihpIgKCgyKlBhcGVyTkcucSBTIC0gUGFwZXJORy51IFMgLSBQYXBlck5HLmQgUyA9IDAg4oinIDMqUGFwZXJORy5xIFMgKyBQYXBlck5HLmwgUyA9IDApKSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiRDAyX2FkcF9fYzJyIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAibGFzX2FkYXB0ZXJzIiwKICAgInByb29mIjogImludHJvIFMgaFxuaGF2ZSBoIDogKDYqKChRIFMgKDAgOiBGaW4gMSkpKV4zKzIqKChMIFMgKDAgOiBGaW4gMSkpKV4zLTMqKCgtKFUgUyAoMCA6IEZpbiAxKSkpKV4zLTMqKCgtKEQgUyAoMCA6IEZpbiAxKSkpKV4zLSgoLShFIFMgKDAgOiBGaW4gMSkpKSleMyA9IDApIDo9IGhcbmhhdmUgaEN1YmUgOiBhY2NDdWJlIFMgPSA2ICogUSBTICgwOkZpbiAxKV4zICsgMyAqIFUgUyAoMDpGaW4gMSleMyArIDMgKiBEIFMgKDA6RmluIDEpXjMgKyAyICogTCBTICgwOkZpbiAxKV4zICsgRSBTICgwOkZpbiAxKV4zIDo9IGJ5XG4gIGZpcnN0XG4gICAgfCAoc2ltcCBvbmx5IFtIb21vZ2VuZW91c0N1YmljLCBhY2NDdWJlLCBjdWJlVHJpTGluLCBUcmlMaW5lYXJTeW1tLnRvQ3ViaWNfYXBwbHksIFRyaUxpbmVhclN5bW0ubWvigoNfdG9GdW5fYXBwbHlfYXBwbHldOyBzaW1wIG9ubHkgW3RvU3BlY2llc19hcHBseV9lcSwgRmluLmlzVmFsdWUsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmUsIEZpbi56ZXJvX2V0YSwgbmVnX211bF07IHJpbmcpXG4gICAgfCAoc2ltcCBbYWNjQ3ViZSwgY3ViZVRyaUxpbiwgVHJpTGluZWFyU3ltbS50b0N1YmljX2FwcGx5LCBUcmlMaW5lYXJTeW1tLm1r4oKDX3RvRnVuX2FwcGx5X2FwcGx5LCBTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBzdW1fU01TcGVjaWVzX251bWJlckNoYXJnZXNfb25lXTsgcmluZylcbnJ3IFtoQ3ViZV1cbmxpbmVhcl9jb21iaW5hdGlvbiBoIiwKICAgInN0YXRlbWVudCI6ICLiiIAgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcyksICgoNiooUGFwZXJORy5xIFMpXjMrMiooUGFwZXJORy5sIFMpXjMtMyooUGFwZXJORy51IFMpXjMtMyooUGFwZXJORy5kIFMpXjMtKFBhcGVyTkcueCBTKV4zID0gMCkpIOKGkiAoKGFjY0N1YmUgUyA9IDApKSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiRDAyX2FkcF9fcjJjIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAibGFzX2FkYXB0ZXJzIiwKICAgInByb29mIjogImludHJvIFMgaFxuc2hvdyAoNiooKFEgUyAoMCA6IEZpbiAxKSkpXjMrMiooKEwgUyAoMCA6IEZpbiAxKSkpXjMtMyooKC0oVSBTICgwIDogRmluIDEpKSkpXjMtMyooKC0oRCBTICgwIDogRmluIDEpKSkpXjMtKCgtKEUgUyAoMCA6IEZpbiAxKSkpKV4zID0gMClcbmhhdmUgaEN1YmUgOiBhY2NDdWJlIFMgPSA2ICogUSBTICgwOkZpbiAxKV4zICsgMyAqIFUgUyAoMDpGaW4gMSleMyArIDMgKiBEIFMgKDA6RmluIDEpXjMgKyAyICogTCBTICgwOkZpbiAxKV4zICsgRSBTICgwOkZpbiAxKV4zIDo9IGJ5XG4gIGZpcnN0XG4gICAgfCAoc2ltcCBvbmx5IFtIb21vZ2VuZW91c0N1YmljLCBhY2NDdWJlLCBjdWJlVHJpTGluLCBUcmlMaW5lYXJTeW1tLnRvQ3ViaWNfYXBwbHksIFRyaUxpbmVhclN5bW0ubWvigoNfdG9GdW5fYXBwbHlfYXBwbHldOyBzaW1wIG9ubHkgW3RvU3BlY2llc19hcHBseV9lcSwgRmluLmlzVmFsdWUsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmUsIEZpbi56ZXJvX2V0YSwgbmVnX211bF07IHJpbmcpXG4gICAgfCAoc2ltcCBbYWNjQ3ViZSwgY3ViZVRyaUxpbiwgVHJpTGluZWFyU3ltbS50b0N1YmljX2FwcGx5LCBUcmlMaW5lYXJTeW1tLm1r4oKDX3RvRnVuX2FwcGx5X2FwcGx5LCBTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBzdW1fU01TcGVjaWVzX251bWJlckNoYXJnZXNfb25lXTsgcmluZylcbnJ3IFtoQ3ViZV0gYXQgaFxubGluZWFyX2NvbWJpbmF0aW9uIGgiLAogICAic3RhdGVtZW50IjogIuKIgCAoUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzKSwgKChhY2NDdWJlIFMgPSAwKSkg4oaSICgoNiooUGFwZXJORy5xIFMpXjMrMiooUGFwZXJORy5sIFMpXjMtMyooUGFwZXJORy51IFMpXjMtMyooUGFwZXJORy5kIFMpXjMtKFBhcGVyTkcueCBTKV4zID0gMCkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJEMDNfYWRwX19jMnIiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAiaW50cm8gUyBoXG5oYXZlIGggOiAoNiooUSBTICgwIDogRmluIDEpKSArIDIqKEwgUyAoMCA6IEZpbiAxKSkgLSAzKigoLShVIFMgKDAgOiBGaW4gMSkpKSsoLShEIFMgKDAgOiBGaW4gMSkpKSkgLSAoLShFIFMgKDAgOiBGaW4gMSkpKSA9IDApIDo9IGhcbmhhdmUgaEdyYXYgOiBhY2NHcmF2IFMgPSA2ICogUSBTICgwOkZpbiAxKSArIDMgKiBVIFMgKDA6RmluIDEpICsgMyAqIEQgUyAoMDpGaW4gMSkgKyAyICogTCBTICgwOkZpbiAxKSArIEUgUyAoMDpGaW4gMSkgOj0gYnlcbiAgZmlyc3RcbiAgICB8IChzaW1wIG9ubHkgW2FjY0dyYXYsIExpbmVhck1hcC5jb2VfbWssIEFkZEhvbS5jb2VfbWssIEZpbi5pc1ZhbHVlLCBGaW4uemVyb19ldGEsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHNpbXAgW2FjY0dyYXYsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHJmbClcbnJ3IFtoR3Jhdl1cbmxpbmFyaXRoIiwKICAgInN0YXRlbWVudCI6ICLiiIAgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcyksICgoNipQYXBlck5HLnEgUyArIDIqUGFwZXJORy5sIFMgLSAzKihQYXBlck5HLnUgUytQYXBlck5HLmQgUykgLSBQYXBlck5HLnggUyA9IDApKSDihpIgKChhY2NHcmF2IFMgPSAwKSkiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIkQwM19hZHBfX3IyYyIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogImxhc19hZGFwdGVycyIsCiAgICJwcm9vZiI6ICJpbnRybyBTIGhcbnNob3cgKDYqKFEgUyAoMCA6IEZpbiAxKSkgKyAyKihMIFMgKDAgOiBGaW4gMSkpIC0gMyooKC0oVSBTICgwIDogRmluIDEpKSkrKC0oRCBTICgwIDogRmluIDEpKSkpIC0gKC0oRSBTICgwIDogRmluIDEpKSkgPSAwKVxuaGF2ZSBoR3JhdiA6IGFjY0dyYXYgUyA9IDYgKiBRIFMgKDA6RmluIDEpICsgMyAqIFUgUyAoMDpGaW4gMSkgKyAzICogRCBTICgwOkZpbiAxKSArIDIgKiBMIFMgKDA6RmluIDEpICsgRSBTICgwOkZpbiAxKSA6PSBieVxuICBmaXJzdFxuICAgIHwgKHNpbXAgb25seSBbYWNjR3JhdiwgTGluZWFyTWFwLmNvZV9taywgQWRkSG9tLmNvZV9taywgRmluLmlzVmFsdWUsIEZpbi56ZXJvX2V0YSwgU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwgc3VtX1NNU3BlY2llc19udW1iZXJDaGFyZ2VzX29uZV0gPDs+IHJpbmcpXG4gICAgfCAoc2ltcCBbYWNjR3JhdiwgU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwgc3VtX1NNU3BlY2llc19udW1iZXJDaGFyZ2VzX29uZV0gPDs+IHJpbmcpXG4gICAgfCAocmZsKVxucncgW2hHcmF2XSBhdCBoXG5saW5hcml0aCIsCiAgICJzdGF0ZW1lbnQiOiAi4oiAIChTIDogKFNNTm9HcmF2IDEpLkNoYXJnZXMpLCAoKGFjY0dyYXYgUyA9IDApKSDihpIgKCg2KlBhcGVyTkcucSBTICsgMipQYXBlck5HLmwgUyAtIDMqKFBhcGVyTkcudSBTK1BhcGVyTkcuZCBTKSAtIFBhcGVyTkcueCBTID0gMCkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMDNfYWRwIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAibGFzX2FkYXB0ZXJzIiwKICAgInByb29mIjogInNob3cgKFNNQ2hhcmdlcyAxKS5DaGFyZ2VzKSA6IGFjY1NVMyBTID0gMCDihpQgMiAqIFEgUyAoMCA6IEZpbiAxKSAtICgtKFUgUyAoMCA6IEZpbiAxKSkpIC0gKC0oRCBTICgwIDogRmluIDEpKSkgPSAwXG5maXJzdFxuICB8IChzaW1wIFthY2NTVTMsIEZpbi5zdW1fdW5pdl9vbmVdOyBjb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbGluYXJpdGgpXG4gIHwgKHVuZm9sZCBhY2NTVTM7IHNpbXAgW0Zpbi5zdW1fdW5pdl9vbmVdOyBjb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbGluYXJpdGgpXG4gIHwgKHNpbXAgb25seSBbYWNjU1UzLCBMaW5lYXJNYXAuY29lX21rLCBBZGRIb20uY29lX21rLCBGaW4uaXNWYWx1ZSwgRmluLnplcm9fZXRhLCBTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBzdW1fU01TcGVjaWVzX251bWJlckNoYXJnZXNfb25lXSA8Oz4gY29uc3RydWN0b3IgPDs+IGludHJvIGggPDs+IGxpbmFyaXRoKSIsCiAgICJzdGF0ZW1lbnQiOiAiKFMgOiAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDogYWNjU1UzIFMgPSAwIOKGlCAyICogKFBhcGVyU00ucSBTKSAtICgoUGFwZXJTTS51IFMpKSAtICgoUGFwZXJTTS5kIFMpKSA9IDAiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAwNV9hZHAiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAic2hvdyAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDogYWNjQ3ViZSBTID0gMCDihpQgNiAqIChRIFMgKDAgOiBGaW4gMSkpXjMgKyAyICogKEwgUyAoMCA6IEZpbiAxKSleMyAtIDMgKiAoLShVIFMgKDAgOiBGaW4gMSkpKV4zIC0gMyAqICgtKEQgUyAoMCA6IEZpbiAxKSkpXjMgLSAoLShFIFMgKDAgOiBGaW4gMSkpKV4zID0gMFxuc2hvdyAo4oiRIGkgOiBGaW4gMSwgKDYgKiAoUSBTIGkgKiBRIFMgaSAqIFEgUyBpKSArIDMgKiAoVSBTIGkgKiBVIFMgaSAqIFUgUyBpKSArIDMgKiAoRCBTIGkgKiBEIFMgaSAqIEQgUyBpKSArIDIgKiAoTCBTIGkgKiBMIFMgaSAqIEwgUyBpKSArIChFIFMgaSAqIEUgUyBpICogRSBTIGkpKSkgPSAwIOKGlCBfXG5ydyBbRmluLnN1bV91bml2X29uZV1cbmNvbnN0cnVjdG9yIDw7PiBpbnRybyBoIDw7PiBubGluYXJpdGggW2hdIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiBhY2NDdWJlIFMgPSAwIOKGlCA2ICogKChQYXBlclNNLnEgUykpXjMgKyAyICogKChQYXBlclNNLmwgUykpXjMgLSAzICogKChQYXBlclNNLnUgUykpXjMgLSAzICogKChQYXBlclNNLmQgUykpXjMgLSAoKFBhcGVyU00ueCBTKSleMyA9IDAiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAwOF9hZHAiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJsYXNfYWRhcHRlcnMiLAogICAicHJvb2YiOiAic2hvdyAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDogYWNjR3JhdiBTID0gMCDihpQgNiAqIFEgUyAoMCA6IEZpbiAxKSArIDIgKiBMIFMgKDAgOiBGaW4gMSkgLSAzICogKCgtKFUgUyAoMCA6IEZpbiAxKSkpICsgKC0oRCBTICgwIDogRmluIDEpKSkpIC0gKC0oRSBTICgwIDogRmluIDEpKSkgPSAwXG5maXJzdFxuIHwgKHNpbXAgW2FjY0dyYXYsIEZpbi5zdW1fdW5pdl9vbmVdOyBjb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbGluYXJpdGgpXG4gfCAoc2ltcCBbYWNjR3JhdiwgRmluLnN1bV91bml2X29uZV07IGRvbmUpXG4gfCAodW5mb2xkIGFjY0dyYXY7IHNpbXAgW0Zpbi5zdW1fdW5pdl9vbmVdOyBjb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbGluYXJpdGgpIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiBhY2NHcmF2IFMgPSAwIOKGlCA2ICogKFBhcGVyU00ucSBTKSArIDIgKiAoUGFwZXJTTS5sIFMpIC0gMyAqICgoKFBhcGVyU00udSBTKSkgKyAoKFBhcGVyU00uZCBTKSkpIC0gKChQYXBlclNNLnggUykpID0gMCIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0KIF0KfQ==").decode())
    META = DATA["meta"]; tasks = DATA["tasks"]
    log(f"tasks={len(tasks)} sha={META.get('tasks_sha256','?')[:12]}")
    trest = restore(); log(f"restored in {trest:.0f}s")
    mf = META.get("module_file")
    if mf:
        _rc, _f = run(f"cd {P} && find . -path ./.lake -prune -o -name {mf} -print" + (f" | grep {META['path_hint']}" if META.get("path_hint") else "") + " | head -3")
        _f = [x for x in _f.splitlines() if x.strip().endswith(mf)]
        if not _f: fail(f"module file {mf} not found in checkout")
        MOD = _f[0].strip().lstrip("./").replace("/", ".")[:-5]
        log("MOD=" + MOD)
    targets = [x.replace("@@MOD@@", MOD or "") for x in META.get("build_targets", [])]
    if targets:
        t = time.time(); rc, s = run("lake build " + " ".join(targets), cwd=P, timeout=3000); tbuild = time.time() - t
        if rc: fail("lake build after restore failed: " + s[-300:])
    else: tbuild = 0
    os.makedirs(f"{P}/cands", exist_ok=True); tc = time.time()
    with ThreadPoolExecutor(max(1, min(4, os.cpu_count() or 1))) as ex: results = list(ex.map(lambda it: safe_one(*it), enumerate(tasks)))
    sav("results.json", json.dumps(results, ensure_ascii=False, indent=1))
    sav("stats.json", json.dumps(dict(t_restore=trest, t_build=tbuild, t_tasks=time.time() - tc, t_total=time.time() - T0, n=len(results), ok=sum(r["ok"] for r in results), tasks_sha256=META.get("tasks_sha256"))))
    log("DONE"); print("DONE", sum(r["ok"] for r in results), "/", len(results), flush=True)
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
