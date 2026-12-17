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
    DATA = json.loads(base64.b64decode("ewogIm1ldGEiOiB7CiAgImJ1aWxkX3RhcmdldHMiOiBbXSwKICAiaGVhZGVyIjogImltcG9ydCBAQE1PREBAXG5pbXBvcnQgTWF0aGxpYi5OdW1iZXJUaGVvcnkuRkxULlRocmVlXG5vcGVuIFNNQ2hhcmdlcyBTTUFDQ3NcblxudGhlb3JlbSBQMTFhIChxIGwgdSBkIHggOiDihKQpIChoMSA6IDIqcSAtIHUgLSBkID0gMCkgKGgyIDogMypxICsgbCA9IDApIChoYyA6IDYqcV4zICsgMipsXjMgLSAzKnVeMyAtIDMqZF4zIC0geF4zID0gMCkgOiAocSA9IDAg4oinIGwgPSAwIOKIpyB4ID0gMCDiiKcgdSA9IC1kKSDiiKggKHggPSAyKmwg4oinIDIqbCA9IC0zKih1K2QpIOKIpyAtMyoodStkKSA9IC02KnEg4oinICh1IC0gZCA9IDYqcSDiiKggdSAtIGQgPSAtNipxKSkgOj0gYnlcbiAgaGF2ZSBoZCA6IGQgPSAyKnEgLSB1IDo9IGJ5IGxpbmFyaXRoXG4gIGhhdmUgaGwgOiBsID0gLTMqcSA6PSBieSBsaW5hcml0aFxuICBzdWJzdCBoZFxuICBzdWJzdCBobFxuICBoYXZlIGtleSA6ICh1IC0gcSAtIDMqcSleMyArICgtKHUgLSBxICsgMypxKSleMyA9IHheMyA6PSBieSBsaW5lYXJfY29tYmluYXRpb24gaGNcbiAgYnlfY2FzZXMgaEEgOiB1IC0gcSAtIDMqcSA9IDBcbiAgwrcgaGF2ZSBodSA6IHUgPSA0KnEgOj0gYnkgbGluYXJpdGhcbiAgICBzdWJzdCBodVxuICAgIGhhdmUgaHgzIDogeF4zID0gKC02KnEpXjMgOj0gYnkgcncgW+KGkCBrZXldOyByaW5nXG4gICAgaGF2ZSBoeCA6IHggPSAtNipxIDo9IChPZGQuc3RyaWN0TW9ub19wb3cgKGJ5IGRlY2lkZSA6IE9kZCAzKSkuaW5qZWN0aXZlIGh4M1xuICAgIHJpZ2h0XG4gICAgcmVmaW5lIOKfqGJ5IGxpbmFyaXRoLCBieSBsaW5hcml0aCwgYnkgbGluYXJpdGgsIE9yLmlubCAoYnkgbGluYXJpdGgp4p+pXG4gIGJ5X2Nhc2VzIGhCIDogdSAtIHEgKyAzKnEgPSAwXG4gIMK3IGhhdmUgaHUgOiB1ID0gLTIqcSA6PSBieSBsaW5hcml0aFxuICAgIHN1YnN0IGh1XG4gICAgaGF2ZSBoeDMgOiB4XjMgPSAoLTYqcSleMyA6PSBieSBydyBb4oaQIGtleV07IHJpbmdcbiAgICBoYXZlIGh4IDogeCA9IC02KnEgOj0gKE9kZC5zdHJpY3RNb25vX3BvdyAoYnkgZGVjaWRlIDogT2RkIDMpKS5pbmplY3RpdmUgaHgzXG4gICAgcmlnaHRcbiAgICByZWZpbmUg4p+oYnkgbGluYXJpdGgsIGJ5IGxpbmFyaXRoLCBieSBsaW5hcml0aCwgT3IuaW5yIChieSBsaW5hcml0aCnin6lcbiAgYnlfY2FzZXMgaFggOiB4ID0gMFxuICDCtyBoYXZlIGgzIDogKHUgLSBxIC0gMypxKV4zID0gKHUgKyAyKnEpXjMgOj0gYnlcbiAgICAgIGhhdmUgOiAoLSh1IC0gcSArIDMqcSkpXjMgPSAtKHUrMipxKV4zIDo9IGJ5IHJpbmdcbiAgICAgIHJ3IFtoWF0gYXQga2V5XG4gICAgICBsaW5hcml0aFxuICAgIGhhdmUgaDQgOiB1IC0gcSAtIDMqcSA9IHUgKyAyKnEgOj0gKE9kZC5zdHJpY3RNb25vX3BvdyAoYnkgZGVjaWRlIDogT2RkIDMpKS5pbmplY3RpdmUgaDNcbiAgICBoYXZlIGhxIDogcSA9IDAgOj0gYnkgbGluYXJpdGhcbiAgICBzdWJzdCBocVxuICAgIGxlZnRcbiAgICByZWZpbmUg4p+ocmZsLCBieSByaW5nLCBoWCwgYnkgcmluZ+KfqVxuICBleGZhbHNvXG4gIGhhdmUgRkxUIDogRmVybWF0TGFzdFRoZW9yZW1XaXRoIOKEpCAzIDo9IGZlcm1hdExhc3RUaGVvcmVtRm9yX2lmZl9pbnQubXAgZmVybWF0TGFzdFRoZW9yZW1UaHJlZVxuICBoYXZlIGhCJyA6IC0odSAtIHEgKyAzKnEpIOKJoCAwIDo9IGJ5XG4gICAgaW50cm8gaFxuICAgIGFwcGx5IGhCXG4gICAgbGluYXJpdGhcbiAgZXhhY3QgRkxUICh1IC0gcSAtIDMqcSkgKC0odSAtIHEgKyAzKnEpKSB4IGhBIGhCJyBoWCBrZXlcblxudGhlb3JlbSBQMTFiIChxIGwgdSBkIHggOiDihKQpIChoIDogKHEgPSAwIOKIpyBsID0gMCDiiKcgeCA9IDAg4oinIHUgPSAtZCkg4oioICh4ID0gMipsIOKIpyAyKmwgPSAtMyoodStkKSDiiKcgLTMqKHUrZCkgPSAtNipxIOKIpyAodSAtIGQgPSA2KnEg4oioIHUgLSBkID0gLTYqcSkpKSA6IDIqcSAtIHUgLSBkID0gMCDiiKcgMypxICsgbCA9IDAg4oinIDYqcV4zICsgMipsXjMgLSAzKnVeMyAtIDMqZF4zIC0geF4zID0gMCA6PSBieVxuICByY2FzZXMgaCB3aXRoIOKfqGhxLCBobCwgaHgsIGh1ZOKfqSB8IOKfqGgxLCBoMiwgaDMsIGg04p+pXG4gIMK3IHN1YnN0IGhxXG4gICAgc3Vic3QgaGxcbiAgICBzdWJzdCBoeFxuICAgIHN1YnN0IGh1ZFxuICAgIHJlZmluZSDin6hieSByaW5nLCBieSByaW5nLCBieSByaW5n4p+pXG4gIMK3IGhhdmUgaGwgOiBsID0gLTMqcSA6PSBieSBsaW5hcml0aFxuICAgIGhhdmUgaHggOiB4ID0gLTYqcSA6PSBieSBsaW5hcml0aFxuICAgIHJjYXNlcyBoNCB3aXRoIGg0IHwgaDRcbiAgICDCtyBoYXZlIGh1IDogdSA9IDQqcSA6PSBieSBsaW5hcml0aFxuICAgICAgaGF2ZSBoZCA6IGQgPSAtMipxIDo9IGJ5IGxpbmFyaXRoXG4gICAgICBzdWJzdCBodVxuICAgICAgc3Vic3QgaGRcbiAgICAgIHN1YnN0IGhsXG4gICAgICBzdWJzdCBoeFxuICAgICAgcmVmaW5lIOKfqGJ5IHJpbmcsIGJ5IHJpbmcsIGJ5IHJpbmfin6lcbiAgICDCtyBoYXZlIGh1IDogdSA9IC0yKnEgOj0gYnkgbGluYXJpdGhcbiAgICAgIGhhdmUgaGQgOiBkID0gNCpxIDo9IGJ5IGxpbmFyaXRoXG4gICAgICBzdWJzdCBodVxuICAgICAgc3Vic3QgaGRcbiAgICAgIHN1YnN0IGhsXG4gICAgICBzdWJzdCBoeFxuICAgICAgcmVmaW5lIOKfqGJ5IHJpbmcsIGJ5IHJpbmcsIGJ5IHJpbmfin6lcbiIsCiAgImlucHV0X3NoYTI1NiI6ICI0MDQyNjMyMWQyODVmY2U1YjY0YjFkMzEyMDUxM2E0OWZkNWRmNDU1MWRhYmJmOTM0OGFkOTBmMDFhMzkxODAxIiwKICAibW9kdWxlX2ZpbGUiOiAiTGluZWFyUGFyYW1ldGVyaXphdGlvbi5sZWFuIiwKICAicGF0aF9oaW50IjogIk5vR3Jhdi9PbmUiLAogICJ0YXNrc19zaGEyNTYiOiAiZjU4NzIwNzRlOTNlYTYwMTNmNzM1NGE1NTkxN2Y2YzMzYmU2MDI1MDY3NTI2NjE2NTI2OGZiMmVlMTZiZTMyOCIKIH0sCiAidGFza3MiOiBbCiAgewogICAiaWQiOiAiUDMxIiwKICAgIm1vZGUiOiAicHJvdmUiLAogICAibW9kZWwiOiAiIiwKICAgInByb29mIjogImNvbnN0cnVjdG9yXG7CtyByaW50cm8g4p+oaDEsIGgyLCBoY+KfqVxuICBleGFjdCBQMTFhIHEgbCB1IGQgeCBoMSBoMiBoY1xuwrcgaW50cm8gaFxuICBleGFjdCBQMTFiIHEgbCB1IGQgeCBoIiwKICAgInN0YXRlbWVudCI6ICIocSBsIHUgZCB4IDog4oSkKSA6ICgyKnEgLSB1IC0gZCA9IDAg4oinIDMqcSArIGwgPSAwIOKIpyA2KnFeMyArIDIqbF4zIC0gMyp1XjMgLSAzKmReMyAtIHheMyA9IDApIOKGlCAoKHEgPSAwIOKIpyBsID0gMCDiiKcgeCA9IDAg4oinIHUgPSAtZCkg4oioICh4ID0gMipsIOKIpyAyKmwgPSAtMyoodStkKSDiiKcgLTMqKHUrZCkgPSAtNipxIOKIpyAodSAtIGQgPSA2KnEg4oioIHUgLSBkID0gLTYqcSkpKSIsCiAgICJ0YXNrIjogInByb3ZlIgogIH0KIF0KfQ==").decode())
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
