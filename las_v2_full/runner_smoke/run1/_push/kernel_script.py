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
    DATA = json.loads(base64.b64decode("ewogIm1ldGEiOiB7CiAgImJ1aWxkX3RhcmdldHMiOiBbCiAgICJAQE1PREBAIiwKICAgIk1hdGhsaWIuTnVtYmVyVGhlb3J5LkZMVC5UaHJlZSIKICBdLAogICJoZWFkZXIiOiAiaW1wb3J0IEBATU9EQEBcbmltcG9ydCBNYXRobGliLk51bWJlclRoZW9yeS5GTFQuVGhyZWVcbm9wZW4gU01DaGFyZ2VzIFNNQUNDc1xuIiwKICAiaW5wdXRfc2hhMjU2IjogImQ5MTc0ODY1YzU3MjAzZjQ4MzM4MzQ0M2RmYjYzOTY1NTZiYTU5YzhiMTZjYTNkMDcyZTIxYWMxMGI5ZGZkZjMiLAogICJtb2R1bGVfZmlsZSI6ICJMaW5lYXJQYXJhbWV0ZXJpemF0aW9uLmxlYW4iLAogICJwYXRoX2hpbnQiOiAiTm9HcmF2L09uZSIsCiAgInRhc2tzX3NoYTI1NiI6ICJkMjI4Nzg2ZjMxY2FiM2NkMGZjMmUwOGEzMTQwMjZkZGIyZDEwYzg1NDUxN2I4Mjc5ZTcxNDYwZmZmZWZjMTRlIgogfSwKICJ0YXNrcyI6IFsKICB7CiAgICJpZCI6ICJQMDMiLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJzbW9rZSIsCiAgICJwcm9vZiI6ICJmaXJzdFxuIHwgKHNpbXAgW2FjY1NVMywgRmluLnN1bV91bml2X29uZV07IGRvbmUpXG4gfCAoc2ltcCBbYWNjU1UzLCBGaW4uc3VtX3VuaXZfb25lXTsgY29uc3RydWN0b3IgPDs+IGludHJvIGggPDs+IGxpbmFyaXRoKVxuIHwgKHVuZm9sZCBhY2NTVTM7IHNpbXAgW0Zpbi5zdW1fdW5pdl9vbmVdOyBjb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbGluYXJpdGgpXG4gfCAoc2hvdyAo4oiRIGkgOiBGaW4gMSwgKDIgKiBRIFMgaSArIFUgUyBpICsgRCBTIGkpKSA9IDAg4oaUIF9cbiAgICBydyBbRmluLnN1bV91bml2X29uZV1cbiAgICBjb25zdHJ1Y3RvciA8Oz4gaW50cm8gaCA8Oz4gbGluYXJpdGgpIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiBhY2NTVTMgUyA9IDAg4oaUIDIgKiBRIFMgKDAgOiBGaW4gMSkgLSAoLShVIFMgKDAgOiBGaW4gMSkpKSAtICgtKEQgUyAoMCA6IEZpbiAxKSkpID0gMCIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDE1IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAic21va2UiLAogICAicHJvb2YiOiAibm9ybV9udW0iLAogICAic3RhdGVtZW50IjogIigxOuKEpCleMyArIDEyXjMgPSA5XjMgKyAxMF4zIOKIpyAoMTrihKQpXjMgKyAxMl4zID0gMTcyOSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDE2IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAic21va2UiLAogICAicHJvb2YiOiAiZXhhY3Qg4p+ocSwgYnkgbGluYXJpdGjin6kiLAogICAic3RhdGVtZW50IjogIihxIHUgZCA6IOKEpCkgKGgxIDogMipxIC0gdSAtIGQgPSAwKSA6IOKIgyBrIDog4oSkLCB1ICsgZCA9IDIqayIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDE3IiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAic21va2UiLAogICAicHJvb2YiOiAiZXhhY3Qg4p+odSAtIHEsIGJ5IGxpbmFyaXRo4p+pIiwKICAgInN0YXRlbWVudCI6ICIocSB1IGQgOiDihKQpIChoMSA6IDIqcSAtIHUgLSBkID0gMCkgOiDiiIMgeSA6IOKEpCwgdSAtIGQgPSAyKnkiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAxOCIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogInNtb2tlIiwKICAgInByb29mIjogImxpbmFyaXRoIiwKICAgInN0YXRlbWVudCI6ICIocSBsIDog4oSkKSAoaDIgOiAzKnEgKyBsID0gMCkgOiBsID0gLTMqcSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDIxIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAic21va2UiLAogICAicHJvb2YiOiAiZXhhY3Qg4p+oaHEsIGJ5IGxpbmFyaXRoLCBoeCwgYnkgbGluYXJpdGjin6kiLAogICAic3RhdGVtZW50IjogIihxIGwgdSBkIHggOiDihKQpIChoMSA6IDIqcSAtIHUgLSBkID0gMCkgKGgyIDogMypxICsgbCA9IDApIChoeCA6IHggPSAwKSAoaHEgOiBxID0gMCkgOiAocSA9IDAg4oinIGwgPSAwIOKIpyB4ID0gMCDiiKcgdSA9IC1kKSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDIyIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAic21va2UiLAogICAicHJvb2YiOiAiaW50cm8gaHFcbmFwcGx5IGhuXG5yZWZpbmUg4p+oP18sIGhx4p+pXG5zdWJzdCBocVxuaGF2ZSBoIDogeF4zID0gMCA6PSBieSBsaW5hcml0aFxuZXhhY3QgcG93X2VxX3plcm9faWZmIChieSBub3JtX251bSkgfD4ubXAgaCIsCiAgICJzdGF0ZW1lbnQiOiAiKHggcSB5IDog4oSkKSAoaDYgOiB4XjMgKyAxOCpxKnleMiArIDU0KnFeMyA9IDApIChobiA6IMKsICh4ID0gMCDiiKcgcSA9IDApKSA6IHEg4omgIDAiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAyMyIsCiAgICJtb2RlIjogInByb3ZlIiwKICAgIm1vZGVsIjogInNtb2tlIiwKICAgInByb29mIjogImhhdmUgZSA6ICh4L3EpXjMgKyAxOCooeS9xKV4yICsgNTQgPSAoeF4zICsgMTgqcSp5XjIgKyA1NCpxXjMpIC8gcV4zIDo9IGJ5XG4gIGZpZWxkX3NpbXBcbnJ3IFtlLCBoNl1cbnNpbXAiLAogICAic3RhdGVtZW50IjogIih4IHEgeSA6IOKEmikgKGhxIDogcSDiiaAgMCkgKGg2IDogeF4zICsgMTgqcSp5XjIgKyA1NCpxXjMgPSAwKSA6ICh4L3EpXjMgKyAxOCooeS9xKV4yICsgNTQgPSAwIiwKICAgInRhc2siOiAicHJvdmUiCiAgfSwKICB7CiAgICJpZCI6ICJQMThfV1JPTkciLAogICAibW9kZSI6ICJwcm92ZSIsCiAgICJtb2RlbCI6ICJzbW9rZSIsCiAgICJwcm9vZiI6ICJsaW5hcml0aCIsCiAgICJzdGF0ZW1lbnQiOiAiKHEgbCA6IOKEpCkgKGgyIDogMypxICsgbCA9IDApIDogbCA9IDMqcSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0sCiAgewogICAiaWQiOiAiUDE2X1dST05HIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAic21va2UiLAogICAicHJvb2YiOiAiZXhhY3Qg4p+ocSwgYnkgbGluYXJpdGjin6kiLAogICAic3RhdGVtZW50IjogIihxIHUgZCA6IOKEpCkgKGgxIDogMipxIC0gdSAtIGQgPSAwKSA6IOKIgyBrIDog4oSkLCB1ICsgZCA9IDIqayArIDEiLAogICAidGFzayI6ICJwcm92ZSIKICB9LAogIHsKICAgImlkIjogIlAwOF9UIiwKICAgIm1vZGUiOiAidHlwZWNoZWNrIiwKICAgIm1vZGVsIjogInNtb2tlIiwKICAgInN0YXRlbWVudCI6ICIoUyA6IChTTUNoYXJnZXMgMSkuQ2hhcmdlcykgOiBhY2NHcmF2IFMgPSAwIOKGlCA2ICogUSBTICgwIDogRmluIDEpICsgMiAqIEwgUyAoMCA6IEZpbiAxKSAtIDMgKiAoKC0oVSBTICgwIDogRmluIDEpKSkgKyAoLShEIFMgKDAgOiBGaW4gMSkpKSkgLSAoLShFIFMgKDAgOiBGaW4gMSkpKSA9IDAiLAogICAidGFzayI6ICJ0eXBlY2hlY2siCiAgfQogXQp9").decode())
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
