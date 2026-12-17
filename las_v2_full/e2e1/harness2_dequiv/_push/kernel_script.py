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
MOD = "Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas"
HEADER = f"import {MOD}\nopen SM SMCharges SMACCs\n\n"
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
    HEADER = t["header"].strip() + "\n\n" if t.get("header") else globals()["HEADER"]
    task = t.get("task", "typecheck")
    st = t["statement"].strip()
    if task == "equiv":
        a, b = as_type(st), as_type(t["ref_statement"].strip())
        tac = "first\n    | exact Iff.rfl\n    | (constructor <;> intro h <;> simpa using h)\n    | aesop\n    | (constructor <;> intro h <;> intros <;> simp_all)"
        return HEADER + f"theorem {name} : ({a}) ↔ ({b}) := by\n  {tac}\n"
    b, body = split_binder(st)
    head = f"theorem {name} {st}" if b else f"theorem {name} : {st}"
    if task == "typecheck": return HEADER + f"{head} := by sorry\n"
    pr = t["proof"].strip()
    tail = f" := {pr[5:].strip()}\n" if pr.startswith("term:") else f" := by\n" + "\n".join("  " + l for l in pr.splitlines()) + "\n"
    return HEADER + head + tail + f"\n#print axioms {name}\n"
def one(i, t):
    task = t.get("task", "typecheck"); name = f"t{i}_{safe(t.get('id', t.get('step_id', 'x')))}"
    r = {"id": t.get("id", t.get("step_id")), "task": task, "model": t.get("model", ""), "ok": False, "errors": [], "axioms": None}
    texts = [t.get("statement", ""), t.get("proof", ""), t.get("ref_statement", "")]
    if not t.get("statement", "").strip(): r["errors"] = ["empty statement"]; return r
    if any(FORBID.search(x) for x in texts): r["errors"] = ["rejected: forbidden token"]; return r
    fn = f"cands/{name}.lean"; open(f"{P}/{fn}", "w").write(build_src(t, name))
    t0 = time.time(); rc, s = run(f"lake env lean {fn}", cwd=P, timeout=600, tailn=120); r["t"] = round(time.time() - t0)
    lines = s.splitlines(); errs = [l for l in lines if re.search(r"\berror\b", l)]
    sorry = any("sorry" in l and "declaration" in l for l in lines)
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", s)
    if ax: r["axioms"] = [a.strip() for a in ax.group(1).split(",") if a.strip()]
    if task == "typecheck": r["ok"] = rc == 0 and not errs
    elif task == "equiv": r["ok"] = rc == 0 and not errs and not sorry
    else: r["ok"] = rc == 0 and not errs and not sorry and (r["axioms"] is None or set(r["axioms"]) <= STD_AX)
    if not r["ok"]: r["errors"] = [l.strip()[:260] for l in lines if l.strip()][:30]
    return r
try:
    tasks = json.loads(base64.b64decode("WwogewogICJ0YXNrIjogInByb3ZlIiwKICAiaWQiOiAiTjAxX2xpdF9uZWciLAogICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0IiwKICAiaGVhZGVyIjogImltcG9ydCBQaHlzbGliLlBhcnRpY2xlcy5TdGFuZGFyZE1vZGVsLkFub21hbHlDYW5jZWxsYXRpb24uTm9HcmF2Lk9uZS5MZW1tYXNcbm9wZW4gU00gU01DaGFyZ2VzIFNNQUNDc1xuc2V0X29wdGlvbiBiYWNrd2FyZC5pc0RlZkVxLnJlc3BlY3RUcmFuc3BhcmVuY3kgZmFsc2VcblxuIiwKICAic3RhdGVtZW50IjogIsKsICjiiIAgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcyksIChhY2NTVTMgUyA9IDAg4oinIGFjY1NVMiBTID0gMCkg4oaUICgyKlEgUyAoMDpGaW4gMSkgLSAoVSBTICgwOkZpbiAxKSkgLSAoRCBTICgwOkZpbiAxKSkgPSAwIOKIpyAzKlEgUyAoMDpGaW4gMSkgKyBMIFMgKDA6RmluIDEpID0gMCkpIiwKICAicHJvb2YiOiAiaW50cm8gaFxuaGF2ZSBoZXggOiDiiIAgYSBiIGMgZSBmIDog4oSaLCDiiIMgUyA6IChTTU5vR3JhdiAxKS5DaGFyZ2VzLCBRIFMgKDA6RmluIDEpID0gYSDiiKcgVSBTICgwOkZpbiAxKSA9IGIg4oinIEQgUyAoMDpGaW4gMSkgPSBjIOKIpyBMIFMgKDA6RmluIDEpID0gZSDiiKcgRSBTICgwOkZpbiAxKSA9IGYgOj0gYnlcbiAgaW50cm8gYSBiIGMgZSBmXG4gIHJlZmluZSDin6godG9TcGVjaWVzRXF1aXYgKG4gOj0gMSkpLnN5bW0gKGZ1biBzIF8gPT4gIVthLCBiLCBjLCBlLCBmXSBzKSwgP1/in6lcbiAgaGF2ZSBrZXkgOj0gRXF1aXYuYXBwbHlfc3ltbV9hcHBseSAodG9TcGVjaWVzRXF1aXYgKG4gOj0gMSkpIChmdW4gcyBfID0+ICFbYSwgYiwgYywgZSwgZl0gcylcbiAgc2ltcCBvbmx5IFtTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBrZXldXG4gIHNpbXBcbm9idGFpbiDin6hTLCBoMSwgaDIsIGgzLCBoNCwgaDXin6kgOj0gaGV4IDEgKC0yKSAwICgtMykgMFxuaGF2ZSBoU1UzIDogYWNjU1UzIFMgPSAyICogUSBTICgwOkZpbiAxKSArIFUgUyAoMDpGaW4gMSkgKyBEIFMgKDA6RmluIDEpIDo9IGJ5XG4gIGZpcnN0XG4gICAgfCAoc2ltcCBvbmx5IFthY2NTVTMsIExpbmVhck1hcC5jb2VfbWssIEFkZEhvbS5jb2VfbWssIEZpbi5pc1ZhbHVlLCBGaW4uemVyb19ldGEsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHNpbXAgW2FjY1NVMywgU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwgc3VtX1NNU3BlY2llc19udW1iZXJDaGFyZ2VzX29uZV0gPDs+IHJpbmcpXG4gICAgfCAocmZsKVxuaGF2ZSBoU1UyIDogYWNjU1UyIFMgPSAzICogUSBTICgwOkZpbiAxKSArIEwgUyAoMDpGaW4gMSkgOj0gYnlcbiAgZmlyc3RcbiAgICB8IChzaW1wIG9ubHkgW2FjY1NVMiwgTGluZWFyTWFwLmNvZV9taywgQWRkSG9tLmNvZV9taywgRmluLmlzVmFsdWUsIEZpbi56ZXJvX2V0YSwgU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwgc3VtX1NNU3BlY2llc19udW1iZXJDaGFyZ2VzX29uZV0gPDs+IHJpbmcpXG4gICAgfCAoc2ltcCBbYWNjU1UyLCBTTUNoYXJnZXMudG9TcGVjaWVzX2FwcGx5X2VxLCBzdW1fU01TcGVjaWVzX251bWJlckNoYXJnZXNfb25lXSA8Oz4gcmluZylcbiAgICB8IChyZmwpXG5oYXZlIDo9IChoIFMpLm1wIChieSBydyBbaFNVMywgaFNVMiwgaDEsIGgyLCBoMywgaDRdOyBub3JtX251bSlcbnJ3IFtoMSwgaDIsIGgzXSBhdCB0aGlzXG5ub3JtX251bSBhdCB0aGlzIgogfSwKIHsKICAidGFzayI6ICJwcm92ZSIsCiAgImlkIjogIk4wMl9saXRfbmVnX2dyYXYiLAogICJtb2RlbCI6ICJjbGF1ZGUtc29ubmV0IiwKICAiaGVhZGVyIjogImltcG9ydCBQaHlzbGliLlBhcnRpY2xlcy5TdGFuZGFyZE1vZGVsLkFub21hbHlDYW5jZWxsYXRpb24uTm9HcmF2Lk9uZS5MZW1tYXNcbm9wZW4gU00gU01DaGFyZ2VzIFNNQUNDc1xuc2V0X29wdGlvbiBiYWNrd2FyZC5pc0RlZkVxLnJlc3BlY3RUcmFuc3BhcmVuY3kgZmFsc2VcblxuIiwKICAic3RhdGVtZW50IjogIsKsICjiiIAgKFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcyksIGFjY0dyYXYgUyA9IDAg4oaUIDYqUSBTICgwOkZpbiAxKSArIDIqTCBTICgwOkZpbiAxKSAtIDMqKChVIFMgKDA6RmluIDEpKSArIChEIFMgKDA6RmluIDEpKSkgLSAoRSBTICgwOkZpbiAxKSkgPSAwKSIsCiAgInByb29mIjogImludHJvIGhcbmhhdmUgaGV4IDog4oiAIGEgYiBjIGUgZiA6IOKEmiwg4oiDIFMgOiAoU01Ob0dyYXYgMSkuQ2hhcmdlcywgUSBTICgwOkZpbiAxKSA9IGEg4oinIFUgUyAoMDpGaW4gMSkgPSBiIOKIpyBEIFMgKDA6RmluIDEpID0gYyDiiKcgTCBTICgwOkZpbiAxKSA9IGUg4oinIEUgUyAoMDpGaW4gMSkgPSBmIDo9IGJ5XG4gIGludHJvIGEgYiBjIGUgZlxuICByZWZpbmUg4p+oKHRvU3BlY2llc0VxdWl2IChuIDo9IDEpKS5zeW1tIChmdW4gcyBfID0+ICFbYSwgYiwgYywgZSwgZl0gcyksID9f4p+pXG4gIGhhdmUga2V5IDo9IEVxdWl2LmFwcGx5X3N5bW1fYXBwbHkgKHRvU3BlY2llc0VxdWl2IChuIDo9IDEpKSAoZnVuIHMgXyA9PiAhW2EsIGIsIGMsIGUsIGZdIHMpXG4gIHNpbXAgb25seSBbU01DaGFyZ2VzLnRvU3BlY2llc19hcHBseV9lcSwga2V5XVxuICBzaW1wXG5vYnRhaW4g4p+oUywgaDEsIGgyLCBoMywgaDQsIGg14p+pIDo9IGhleCAxICgtMikgMCAwIDBcbmhhdmUgaEdyYXYgOiBhY2NHcmF2IFMgPSA2ICogUSBTICgwOkZpbiAxKSArIDMgKiBVIFMgKDA6RmluIDEpICsgMyAqIEQgUyAoMDpGaW4gMSkgKyAyICogTCBTICgwOkZpbiAxKSArIEUgUyAoMDpGaW4gMSkgOj0gYnlcbiAgZmlyc3RcbiAgICB8IChzaW1wIG9ubHkgW2FjY0dyYXYsIExpbmVhck1hcC5jb2VfbWssIEFkZEhvbS5jb2VfbWssIEZpbi5pc1ZhbHVlLCBGaW4uemVyb19ldGEsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHNpbXAgW2FjY0dyYXYsIFNNQ2hhcmdlcy50b1NwZWNpZXNfYXBwbHlfZXEsIHN1bV9TTVNwZWNpZXNfbnVtYmVyQ2hhcmdlc19vbmVdIDw7PiByaW5nKVxuICAgIHwgKHJmbClcbmhhdmUgOj0gKGggUykubXAgKGJ5IHJ3IFtoR3JhdiwgaDEsIGgyLCBoMywgaDQsIGg1XTsgbm9ybV9udW0pXG5ydyBbaDEsIGgyLCBoMywgaDQsIGg1XSBhdCB0aGlzXG5ub3JtX251bSBhdCB0aGlzIgogfQpd").decode())
    trest = restore(); log(f"restored in {trest:.0f}s")
    t = time.time(); rc, s = run(f"lake build {MOD}", cwd=P, timeout=3000); tbuild = time.time() - t
    if rc: fail("lake build after restore failed: " + s[-300:])
    os.makedirs(f"{P}/cands", exist_ok=True); tc = time.time()
    with ThreadPoolExecutor(max(1, min(4, os.cpu_count() or 1))) as ex: results = list(ex.map(lambda it: one(*it), enumerate(tasks)))
    sav("results.json", json.dumps(results, ensure_ascii=False, indent=1))
    sav("stats.json", json.dumps(dict(t_restore=trest, t_build_noop=tbuild, t_tasks=time.time() - tc, t_total=time.time() - T0, n=len(results), ok=sum(r["ok"] for r in results))))
    log("DONE"); print("DONE", sum(r["ok"] for r in results), "/", len(results), flush=True)
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
