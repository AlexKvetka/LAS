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
    DATA = json.loads(base64.b64decode("ewogIm1ldGEiOiB7CiAgImJ1aWxkX3RhcmdldHMiOiBbXSwKICAiaGVhZGVyIjogImltcG9ydCBAQE1PREBAXG5pbXBvcnQgTWF0aGxpYi5OdW1iZXJUaGVvcnkuRkxULlRocmVlXG5vcGVuIFNNQ2hhcmdlcyBTTUFDQ3NcbiIsCiAgImlucHV0X3NoYTI1NiI6ICIyZjkzMmRkNmFkOTE2OGExMDQxYzY1OTFlNDhjMGMwOTUyYjE3OTlmZGFlMTVjYjNjOWQyODkzYzExZGJiZGRmIiwKICAibW9kdWxlX2ZpbGUiOiAiTGluZWFyUGFyYW1ldGVyaXphdGlvbi5sZWFuIiwKICAicGF0aF9oaW50IjogIk5vR3Jhdi9PbmUiLAogICJ0YXNrc19zaGEyNTYiOiAiMDZmZTVmYjRjODg3ODA4MjM3NDY1YjllOTliZGZkNWU2NzhmZTNhZjQ5YTlkYmZiZmU3NmY1YzI4YTE4ZTNkNiIKIH0sCiAidGFza3MiOiBbCiAgewogICAiaWQiOiAiUDA1IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogInNob3cgKOKIkSBpIDogRmluIDEsICg2ICogKFEgUyBpICogUSBTIGkgKiBRIFMgaSkgKyAzICogKFUgUyBpICogVSBTIGkgKiBVIFMgaSkgKyAzICogKEQgUyBpICogRCBTIGkgKiBEIFMgaSkgKyAyICogKEwgUyBpICogTCBTIGkgKiBMIFMgaSkgKyAoRSBTIGkgKiBFIFMgaSAqIEUgUyBpKSkpID0gMCDihpQgX1xucncgW0Zpbi5zdW1fdW5pdl9vbmVdXG5jb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbmxpbmFyaXRoIFtoXSIsCiAgICJzdGF0ZW1lbnQiOiAiKFMgOiAoU01DaGFyZ2VzIDEpLkNoYXJnZXMpIDogYWNjQ3ViZSBTID0gMCDihpQgNiAqIChRIFMgKDAgOiBGaW4gMSkpXjMgKyAyICogKEwgUyAoMCA6IEZpbiAxKSleMyAtIDMgKiAoLShVIFMgKDAgOiBGaW4gMSkpKV4zIC0gMyAqICgtKEQgUyAoMCA6IEZpbiAxKSkpXjMgLSAoLShFIFMgKDAgOiBGaW4gMSkpKV4zID0gMCIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDA4IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogImZpcnN0XG4gfCAoc2ltcCBbYWNjR3JhdiwgRmluLnN1bV91bml2X29uZV07IGNvbnN0cnVjdG9yIDw7PiBpbnRybyBoIDw7PiBsaW5hcml0aClcbiB8IChzaW1wIFthY2NHcmF2LCBGaW4uc3VtX3VuaXZfb25lXTsgZG9uZSlcbiB8ICh1bmZvbGQgYWNjR3Jhdjsgc2ltcCBbRmluLnN1bV91bml2X29uZV07IGNvbnN0cnVjdG9yIDw7PiBpbnRybyBoIDw7PiBsaW5hcml0aCkiLAogICAic3RhdGVtZW50IjogIihTIDogKFNNQ2hhcmdlcyAxKS5DaGFyZ2VzKSA6IGFjY0dyYXYgUyA9IDAg4oaUIDYgKiBRIFMgKDAgOiBGaW4gMSkgKyAyICogTCBTICgwIDogRmluIDEpIC0gMyAqICgoLShVIFMgKDAgOiBGaW4gMSkpKSArICgtKEQgUyAoMCA6IEZpbiAxKSkpKSAtICgtKEUgUyAoMCA6IEZpbiAxKSkpID0gMCIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDExYSIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogIiIsCiAgICJwcm9vZiI6ICJoYXZlIGhkIDogZCA9IDIqcSAtIHUgOj0gYnkgbGluYXJpdGhcbmhhdmUgaGwgOiBsID0gLTMqcSA6PSBieSBsaW5hcml0aFxuc3Vic3QgaGRcbnN1YnN0IGhsXG5oYXZlIGtleSA6ICh1IC0gcSAtIDMqcSleMyArICgtKHUgLSBxICsgMypxKSleMyA9IHheMyA6PSBieSBsaW5lYXJfY29tYmluYXRpb24gaGNcbmJ5X2Nhc2VzIGhBIDogdSAtIHEgLSAzKnEgPSAwXG7CtyBoYXZlIGh1IDogdSA9IDQqcSA6PSBieSBsaW5hcml0aFxuICBzdWJzdCBodVxuICBoYXZlIGh4MyA6IHheMyA9ICgtNipxKV4zIDo9IGJ5IHJ3IFvihpAga2V5XTsgcmluZ1xuICBoYXZlIGh4IDogeCA9IC02KnEgOj0gKE9kZC5zdHJpY3RNb25vX3BvdyAoYnkgZGVjaWRlIDogT2RkIDMpKS5pbmplY3RpdmUgaHgzXG4gIHJpZ2h0XG4gIHJlZmluZSDin6hieSBsaW5hcml0aCwgYnkgbGluYXJpdGgsIGJ5IGxpbmFyaXRoLCBPci5pbmwgKGJ5IGxpbmFyaXRoKeKfqVxuYnlfY2FzZXMgaEIgOiB1IC0gcSArIDMqcSA9IDBcbsK3IGhhdmUgaHUgOiB1ID0gLTIqcSA6PSBieSBsaW5hcml0aFxuICBzdWJzdCBodVxuICBoYXZlIGh4MyA6IHheMyA9ICgtNipxKV4zIDo9IGJ5IHJ3IFvihpAga2V5XTsgcmluZ1xuICBoYXZlIGh4IDogeCA9IC02KnEgOj0gKE9kZC5zdHJpY3RNb25vX3BvdyAoYnkgZGVjaWRlIDogT2RkIDMpKS5pbmplY3RpdmUgaHgzXG4gIHJpZ2h0XG4gIHJlZmluZSDin6hieSBsaW5hcml0aCwgYnkgbGluYXJpdGgsIGJ5IGxpbmFyaXRoLCBPci5pbnIgKGJ5IGxpbmFyaXRoKeKfqVxuYnlfY2FzZXMgaFggOiB4ID0gMFxuwrcgaGF2ZSBoMyA6ICh1IC0gcSAtIDMqcSleMyA9ICh1ICsgMipxKV4zIDo9IGJ5XG4gICAgaGF2ZSA6ICgtKHUgLSBxICsgMypxKSleMyA9IC0odSsyKnEpXjMgOj0gYnkgcmluZ1xuICAgIHJ3IFtoWF0gYXQga2V5XG4gICAgbGluYXJpdGhcbiAgaGF2ZSBoNCA6IHUgLSBxIC0gMypxID0gdSArIDIqcSA6PSAoT2RkLnN0cmljdE1vbm9fcG93IChieSBkZWNpZGUgOiBPZGQgMykpLmluamVjdGl2ZSBoM1xuICBoYXZlIGhxIDogcSA9IDAgOj0gYnkgbGluYXJpdGhcbiAgc3Vic3QgaHFcbiAgbGVmdFxuICByZWZpbmUg4p+ocmZsLCBieSByaW5nLCBoWCwgYnkgcmluZ+KfqVxuZXhmYWxzb1xuaGF2ZSBGTFQgOiBGZXJtYXRMYXN0VGhlb3JlbVdpdGgg4oSkIDMgOj0gZmVybWF0TGFzdFRoZW9yZW1Gb3JfaWZmX2ludC5tcCBmZXJtYXRMYXN0VGhlb3JlbVRocmVlXG5oYXZlIGhCJyA6IC0odSAtIHEgKyAzKnEpIOKJoCAwIDo9IGJ5XG4gIGludHJvIGhcbiAgYXBwbHkgaEJcbiAgbGluYXJpdGhcbmV4YWN0IEZMVCAodSAtIHEgLSAzKnEpICgtKHUgLSBxICsgMypxKSkgeCBoQSBoQicgaFgga2V5IiwKICAgInN0YXRlbWVudCI6ICIocSBsIHUgZCB4IDog4oSkKSAoaDEgOiAyKnEgLSB1IC0gZCA9IDApIChoMiA6IDMqcSArIGwgPSAwKSAoaGMgOiA2KnFeMyArIDIqbF4zIC0gMyp1XjMgLSAzKmReMyAtIHheMyA9IDApIDogKHEgPSAwIOKIpyBsID0gMCDiiKcgeCA9IDAg4oinIHUgPSAtZCkg4oioICh4ID0gMipsIOKIpyAyKmwgPSAtMyoodStkKSDiiKcgLTMqKHUrZCkgPSAtNipxIOKIpyAodSAtIGQgPSA2KnEg4oioIHUgLSBkID0gLTYqcSkpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMTFiIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogInJjYXNlcyBoIHdpdGgg4p+oaHEsIGhsLCBoeCwgaHVk4p+pIHwg4p+oaDEsIGgyLCBoMywgaDTin6lcbsK3IHN1YnN0IGhxXG4gIHN1YnN0IGhsXG4gIHN1YnN0IGh4XG4gIHN1YnN0IGh1ZFxuICByZWZpbmUg4p+oYnkgcmluZywgYnkgcmluZywgYnkgcmluZ+KfqVxuwrcgaGF2ZSBobCA6IGwgPSAtMypxIDo9IGJ5IGxpbmFyaXRoXG4gIGhhdmUgaHggOiB4ID0gLTYqcSA6PSBieSBsaW5hcml0aFxuICByY2FzZXMgaDQgd2l0aCBoNCB8IGg0XG4gIMK3IGhhdmUgaHUgOiB1ID0gNCpxIDo9IGJ5IGxpbmFyaXRoXG4gICAgaGF2ZSBoZCA6IGQgPSAtMipxIDo9IGJ5IGxpbmFyaXRoXG4gICAgc3Vic3QgaHVcbiAgICBzdWJzdCBoZFxuICAgIHN1YnN0IGhsXG4gICAgc3Vic3QgaHhcbiAgICByZWZpbmUg4p+oYnkgcmluZywgYnkgcmluZywgYnkgcmluZ+KfqVxuICDCtyBoYXZlIGh1IDogdSA9IC0yKnEgOj0gYnkgbGluYXJpdGhcbiAgICBoYXZlIGhkIDogZCA9IDQqcSA6PSBieSBsaW5hcml0aFxuICAgIHN1YnN0IGh1XG4gICAgc3Vic3QgaGRcbiAgICBzdWJzdCBobFxuICAgIHN1YnN0IGh4XG4gICAgcmVmaW5lIOKfqGJ5IHJpbmcsIGJ5IHJpbmcsIGJ5IHJpbmfin6kiLAogICAic3RhdGVtZW50IjogIihxIGwgdSBkIHggOiDihKQpIChoIDogKHEgPSAwIOKIpyBsID0gMCDiiKcgeCA9IDAg4oinIHUgPSAtZCkg4oioICh4ID0gMipsIOKIpyAyKmwgPSAtMyoodStkKSDiiKcgLTMqKHUrZCkgPSAtNipxIOKIpyAodSAtIGQgPSA2KnEg4oioIHUgLSBkID0gLTYqcSkpKSA6IDIqcSAtIHUgLSBkID0gMCDiiKcgMypxICsgbCA9IDAg4oinIDYqcV4zICsgMipsXjMgLSAzKnVeMyAtIDMqZF4zIC0geF4zID0gMCIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDEyIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogInJjYXNlcyBoIHdpdGgg4p+oaHEsIGhsLCBoeCwgaHVk4p+pIHwg4p+oaDEsIGgyLCBoMywgaDTin6lcbsK3IGxpbmFyaXRoXG7CtyBsaW5hcml0aCIsCiAgICJzdGF0ZW1lbnQiOiAiKHEgbCB1IGQgeCA6IOKEpCkgKGggOiAocSA9IDAg4oinIGwgPSAwIOKIpyB4ID0gMCDiiKcgdSA9IC1kKSDiiKggKHggPSAyKmwg4oinIDIqbCA9IC0zKih1K2QpIOKIpyAtMyoodStkKSA9IC02KnEg4oinICh1IC0gZCA9IDYqcSDiiKggdSAtIGQgPSAtNipxKSkpIDogNipxICsgMipsIC0gMyoodStkKSAtIHggPSAwIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMTMiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICIiLAogICAicHJvb2YiOiAiaGF2ZSBoZCA6IGQgPSAyKnEgLSB1IDo9IGJ5IGxpbmFyaXRoXG5oYXZlIGhsIDogbCA9IC0zKnEgOj0gYnkgbGluYXJpdGhcbnN1YnN0IGhkXG5zdWJzdCBobFxuaGF2ZSBrZXkgOiAodSAtIHEgLSAzKnEpXjMgKyAoLSh1IC0gcSArIDMqcSkpXjMgPSB4XjMgOj0gYnkgbGluZWFyX2NvbWJpbmF0aW9uIGhjXG5ieV9jYXNlcyBoQSA6IHUgLSBxIC0gMypxID0gMFxuwrcgaGF2ZSBodSA6IHUgPSA0KnEgOj0gYnkgbGluYXJpdGhcbiAgc3Vic3QgaHVcbiAgaGF2ZSBoeDMgOiB4XjMgPSAoLTYqcSleMyA6PSBieSBydyBb4oaQIGtleV07IHJpbmdcbiAgaGF2ZSBoeCA6IHggPSAtNipxIDo9IChPZGQuc3RyaWN0TW9ub19wb3cgKGJ5IGRlY2lkZSA6IE9kZCAzKSkuaW5qZWN0aXZlIGh4M1xuICBsaW5hcml0aFxuYnlfY2FzZXMgaEIgOiB1IC0gcSArIDMqcSA9IDBcbsK3IGhhdmUgaHUgOiB1ID0gLTIqcSA6PSBieSBsaW5hcml0aFxuICBzdWJzdCBodVxuICBoYXZlIGh4MyA6IHheMyA9ICgtNipxKV4zIDo9IGJ5IHJ3IFvihpAga2V5XTsgcmluZ1xuICBoYXZlIGh4IDogeCA9IC02KnEgOj0gKE9kZC5zdHJpY3RNb25vX3BvdyAoYnkgZGVjaWRlIDogT2RkIDMpKS5pbmplY3RpdmUgaHgzXG4gIGxpbmFyaXRoXG5ieV9jYXNlcyBoWCA6IHggPSAwXG7CtyBoYXZlIGgzIDogKHUgLSBxIC0gMypxKV4zID0gKHUgKyAyKnEpXjMgOj0gYnlcbiAgICBoYXZlIDogKC0odSAtIHEgKyAzKnEpKV4zID0gLSh1KzIqcSleMyA6PSBieSByaW5nXG4gICAgcncgW2hYXSBhdCBrZXlcbiAgICBsaW5hcml0aFxuICBoYXZlIGg0IDogdSAtIHEgLSAzKnEgPSB1ICsgMipxIDo9IChPZGQuc3RyaWN0TW9ub19wb3cgKGJ5IGRlY2lkZSA6IE9kZCAzKSkuaW5qZWN0aXZlIGgzXG4gIGhhdmUgaHEgOiBxID0gMCA6PSBieSBsaW5hcml0aFxuICBzdWJzdCBocVxuICBsaW5hcml0aFxuZXhmYWxzb1xuaGF2ZSBGTFQgOiBGZXJtYXRMYXN0VGhlb3JlbVdpdGgg4oSkIDMgOj0gZmVybWF0TGFzdFRoZW9yZW1Gb3JfaWZmX2ludC5tcCBmZXJtYXRMYXN0VGhlb3JlbVRocmVlXG5oYXZlIGhCJyA6IC0odSAtIHEgKyAzKnEpIOKJoCAwIDo9IGJ5XG4gIGludHJvIGhcbiAgYXBwbHkgaEJcbiAgbGluYXJpdGhcbmV4YWN0IEZMVCAodSAtIHEgLSAzKnEpICgtKHUgLSBxICsgMypxKSkgeCBoQSBoQicgaFgga2V5IiwKICAgInN0YXRlbWVudCI6ICIocSBsIHUgZCB4IDog4oSkKSAoaDEgOiAyKnEgLSB1IC0gZCA9IDApIChoMiA6IDMqcSArIGwgPSAwKSAoaGMgOiA2KnFeMyArIDIqbF4zIC0gMyp1XjMgLSAzKmReMyAtIHheMyA9IDApIDogNipxICsgMipsIC0gMyoodStkKSAtIHggPSAwIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMTkiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICIiLAogICAicHJvb2YiOiAiaGF2ZSBoZCA6IGQgPSAyKnEgLSB1IDo9IGJ5IGxpbmFyaXRoXG5oYXZlIGhsIDogbCA9IC0zKnEgOj0gYnkgbGluYXJpdGhcbmhhdmUgaHknIDogeSA9IHUgLSBxIDo9IGJ5IGxpbmFyaXRoXG5zdWJzdCBoZFxuc3Vic3QgaGxcbnN1YnN0IGh5J1xubGluZWFyX2NvbWJpbmF0aW9uICgtMTrihKQpICogaGMiLAogICAic3RhdGVtZW50IjogIihxIGwgdSBkIHggOiDihKQpICh5IDog4oSkKSAoaDEgOiAyKnEgLSB1IC0gZCA9IDApIChoMiA6IDMqcSArIGwgPSAwKSAoaHkgOiB1IC0gZCA9IDIqeSkgKGhjIDogNipxXjMgKyAyKmxeMyAtIDMqdV4zIC0gMypkXjMgLSB4XjMgPSAwKSA6IHheMyArIDE4KnEqeV4yICsgNTQqcV4zID0gMCIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDIwIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogImhhdmUgaGQgOiBkID0gMipxIC0gdSA6PSBieSBsaW5hcml0aFxuaGF2ZSBobCA6IGwgPSAtMypxIDo9IGJ5IGxpbmFyaXRoXG5oYXZlIGh5JyA6IHkgPSB1IC0gcSA6PSBieSBsaW5hcml0aFxuc3Vic3QgaGRcbnN1YnN0IGhsXG5zdWJzdCBoeSdcbmxpbmVhcl9jb21iaW5hdGlvbiAoLTE64oSkKSAqIGg2IiwKICAgInN0YXRlbWVudCI6ICIocSBsIHUgZCB4IDog4oSkKSAoeSA6IOKEpCkgKGgxIDogMipxIC0gdSAtIGQgPSAwKSAoaDIgOiAzKnEgKyBsID0gMCkgKGh5IDogdSAtIGQgPSAyKnkpIChoNiA6IHheMyArIDE4KnEqeV4yICsgNTQqcV4zID0gMCkgOiA2KnFeMyArIDIqbF4zIC0gMyp1XjMgLSAzKmReMyAtIHheMyA9IDAiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAyNWEiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICIiLAogICAicHJvb2YiOiAiaGF2ZSBrZXkgOiB4XjMgKyAxOCp5XjIgKyA1NCA9IDIxNioodl4zICsgd14zIC0gMSkvKHYrdyleMyA6PSBieVxuICBzdWJzdCBoeFxuICBzdWJzdCBoeVxuICBmaWVsZF9zaW1wXG4gIHJpbmdcbnJ3IFtrZXksIGhdXG5zaW1wIiwKICAgInN0YXRlbWVudCI6ICIodiB3IHggeSA6IOKEmikgKGh2dyA6IHYgKyB3IOKJoCAwKSAoaHggOiB4ID0gLTYvKHYrdykpIChoeSA6IHkgPSAzKih2LXcpLyh2K3cpKSAoaCA6IHZeMyArIHdeMyA9IDEpIDogeF4zICsgMTgqeV4yICsgNTQgPSAwIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMjViIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogImhhdmUga2V5IDogeF4zICsgMTgqeV4yICsgNTQgPSAyMTYqKHZeMyArIHdeMyAtIDEpLyh2K3cpXjMgOj0gYnlcbiAgc3Vic3QgaHhcbiAgc3Vic3QgaHlcbiAgZmllbGRfc2ltcFxuICByaW5nXG5ydyBbaF0gYXQga2V5XG5oYXZlIGhuZSA6ICh2K3cpXjMg4omgIDAgOj0gcG93X25lX3plcm8gMyBodndcbmhhdmUgaDAgOiAyMTYqKHZeMyArIHdeMyAtIDEpID0gMCA6PSBieVxuICBoYXZlIDo9IGtleVxuICBmaWVsZF9zaW1wIGF0IHRoaXNcbiAgbGluYXJpdGhcbmxpbmFyaXRoIiwKICAgInN0YXRlbWVudCI6ICIodiB3IHggeSA6IOKEmikgKGh2dyA6IHYgKyB3IOKJoCAwKSAoaHggOiB4ID0gLTYvKHYrdykpIChoeSA6IHkgPSAzKih2LXcpLyh2K3cpKSAoaCA6IHheMyArIDE4KnleMiArIDU0ID0gMCkgOiB2XjMgKyB3XjMgPSAxIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMjYiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICIiLAogICAicHJvb2YiOiAiaGF2ZSBoeDAgOiB4IOKJoCAwIDo9IGJ5XG4gIHJpbnRybyByZmxcbiAgbmxpbmFyaXRoIFtzcV9ub25uZWcgeV1cbmhhdmUgaHMgOiAtKDMreSkveCArICh5LTMpL3ggPSAtNi94IDo9IGJ5IHJpbmdcbmhhdmUgaGQgOiAtKDMreSkveCAtICh5LTMpL3ggPSAtMip5L3ggOj0gYnkgcmluZ1xucmVmaW5lIOKfqC0oMyt5KS94LCAoeS0zKS94LCA/XywgP18sID9f4p+pXG7CtyBydyBbaHNdXG4gIGV4YWN0IGRpdl9uZV96ZXJvIChieSBub3JtX251bSkgaHgwXG7CtyBydyBbaHNdXG4gIGZpZWxkX3NpbXBcbsK3IHJ3IFtocywgaGRdXG4gIGZpZWxkX3NpbXBcbiAgcmluZyIsCiAgICJzdGF0ZW1lbnQiOiAiKHggeSA6IOKEmikgKGggOiB4XjMgKyAxOCp5XjIgKyA1NCA9IDApIDog4oiDIHYgdyA6IOKEmiwgdiArIHcg4omgIDAg4oinIHggPSAtNi8odit3KSDiiKcgeSA9IDMqKHYtdykvKHYrdykiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAyNyIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogIiIsCiAgICJwcm9vZiI6ICJoYXZlIGhkdiA6ICh2LmRlbiA6IOKEmikg4omgIDAgOj0gYnkgZXhhY3RfbW9kX2Nhc3Qgdi5kZW5fbnpcbmhhdmUgaGR3IDogKHcuZGVuIDog4oSaKSDiiaAgMCA6PSBieSBleGFjdF9tb2RfY2FzdCB3LmRlbl9uelxuaGF2ZSBlMSA6ICh2Lm51bSA6IOKEmikgPSB2ICogdi5kZW4gOj0gKFJhdC5tdWxfZGVuX2VxX251bSB2KS5zeW1tXG5oYXZlIGUyIDogKHcubnVtIDog4oSaKSA9IHcgKiB3LmRlbiA6PSAoUmF0Lm11bF9kZW5fZXFfbnVtIHcpLnN5bW1cbnJlZmluZSDin6h2Lm51bSAqIHcuZGVuLCB3Lm51bSAqIHYuZGVuLCAodi5kZW4gOiDihKQpICogdy5kZW4sID9fLCA/XywgP18sID9f4p+pXG7CtyBleGFjdCBtdWxfbmVfemVybyAoUmF0Lm51bV9uZV96ZXJvLm1wciBodikgKGJ5IGV4YWN0X21vZF9jYXN0IHcuZGVuX256KVxuwrcgZXhhY3QgbXVsX25lX3plcm8gKFJhdC5udW1fbmVfemVyby5tcHIgaHcpIChieSBleGFjdF9tb2RfY2FzdCB2LmRlbl9ueilcbsK3IGV4YWN0IG11bF9uZV96ZXJvIChieSBleGFjdF9tb2RfY2FzdCB2LmRlbl9ueikgKGJ5IGV4YWN0X21vZF9jYXN0IHcuZGVuX256KVxuwrcgaGF2ZSBrZXkgOiAoKCh2Lm51bSAqIHcuZGVuIDog4oSkKSkgOiDihJopXjMgKyAoKCh3Lm51bSAqIHYuZGVuIDog4oSkKSkgOiDihJopXjMgPSAoKCgodi5kZW4gOiDihKQpICogdy5kZW4gOiDihKQpKSA6IOKEmileMyA6PSBieVxuICAgIHB1c2hfY2FzdFxuICAgIHJ3IFtlMSwgZTJdXG4gICAgbGluZWFyX2NvbWJpbmF0aW9uICgodi5kZW4gOiDihJopICogdy5kZW4pXjMgKiBoXG4gIGV4YWN0X21vZF9jYXN0IGtleSIsCiAgICJzdGF0ZW1lbnQiOiAiKHYgdyA6IOKEmikgKGh2IDogdiDiiaAgMCkgKGh3IDogdyDiiaAgMCkgKGggOiB2XjMgKyB3XjMgPSAxKSA6IOKIgyBhIGIgYyA6IOKEpCwgYSDiiaAgMCDiiKcgYiDiiaAgMCDiiKcgYyDiiaAgMCDiiKcgYV4zICsgYl4zID0gY14zIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMjgiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICIiLAogICAicHJvb2YiOiAiZXhhY3QgKGZlcm1hdExhc3RUaGVvcmVtRm9yX2lmZl9pbnQubXAgZmVybWF0TGFzdFRoZW9yZW1UaHJlZSkgYSBiIGMgaGEgaGIgaGMiLAogICAic3RhdGVtZW50IjogIihhIGIgYyA6IOKEpCkgKGhhIDogYSDiiaAgMCkgKGhiIDogYiDiiaAgMCkgKGhjIDogYyDiiaAgMCkgOiBhXjMgKyBiXjMg4omgIGNeMyIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDI5IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogInJjYXNlcyBodncgd2l0aCByZmwgfCByZmxcbsK3IHJpZ2h0XG4gIGhhdmUgaDMgOiB3XjMgPSAxXjMgOj0gYnkgbGluYXJpdGhcbiAgZXhhY3Qg4p+ocmZsLCAoT2RkLnN0cmljdE1vbm9fcG93IChieSBkZWNpZGUgOiBPZGQgMykpLmluamVjdGl2ZSBoM+KfqVxuwrcgbGVmdFxuICBoYXZlIGgzIDogdl4zID0gMV4zIDo9IGJ5IGxpbmFyaXRoXG4gIGV4YWN0IOKfqChPZGQuc3RyaWN0TW9ub19wb3cgKGJ5IGRlY2lkZSA6IE9kZCAzKSkuaW5qZWN0aXZlIGgzLCByZmzin6kiLAogICAic3RhdGVtZW50IjogIih2IHcgOiDihJopIChoIDogdl4zICsgd14zID0gMSkgKGh2dyA6IHYgPSAwIOKIqCB3ID0gMCkgOiAodiA9IDEg4oinIHcgPSAwKSDiiKggKHYgPSAwIOKIpyB3ID0gMSkiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAzMCIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogIiIsCiAgICJwcm9vZiI6ICJyY2FzZXMgaCB3aXRoIOKfqHJmbCwgcmZs4p+pIHwg4p+ocmZsLCByZmzin6lcbsK3IHN1YnN0IGh4XG4gIHN1YnN0IGh5XG4gIG5vcm1fbnVtXG7CtyBzdWJzdCBoeFxuICBzdWJzdCBoeVxuICBub3JtX251bSIsCiAgICJzdGF0ZW1lbnQiOiAiKHYgdyB4IHkgOiDihJopIChodncgOiB2ICsgdyDiiaAgMCkgKGh4IDogeCA9IC02Lyh2K3cpKSAoaHkgOiB5ID0gMyoodi13KS8odit3KSkgKGggOiAodiA9IDEg4oinIHcgPSAwKSDiiKggKHYgPSAwIOKIpyB3ID0gMSkpIDogeCA9IC02KjEg4oinICgyKnkgPSA2KjEg4oioIDIqeSA9IC02KjEpIiwKICAgInRhc2siOiAicHJvdmUiCiAgfQogXQp9").decode())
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
