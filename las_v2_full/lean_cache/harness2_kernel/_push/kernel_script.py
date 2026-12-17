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
MOD = "Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential"
HEADER = f"import {MOD}\nopen TwoHiggsDoublet\n\n"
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
    if not r["ok"]: r["errors"] = [l.strip()[:260] for l in lines if l.strip()][:8]
    return r
try:
    tasks = json.loads(base64.b64decode("WwogewogICJ0YXNrIjogInByb3ZlIiwKICAiaWQiOiAiQjQyX1MwNl92MSIsCiAgIm1vZGVsIjogInNvbm5ldCIsCiAgInN0YXRlbWVudCI6ICLiiIAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAg4oaUIOKIgyBjIDog4oSdLCDiiIAgdCA6IOKEnSwgMCA8IHQg4oaSIOKIgCBrIDogRXVjbGlkZWFuU3BhY2Ug4oSdIChGaW4gMyksIOKAlmvigJYg4omkIDEg4oaSIGMg4omkIHReMiAqIHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgKyB0ICogbWFzc1Rlcm1SZWR1Y2VkIFAgayIsCiAgInByb29mIjogImludHJvIFBcbmhhdmUgczA0IDog4oiAIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCDiiIAgSCA6IFR3b0hpZ2dzRG91YmxldCwgMCA8IEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSDihpIg4oiAIGsgOiBFdWNsaWRlYW5TcGFjZSDihJ0gKEZpbiAzKSwgKOKIgCBhLCBrIGEgPSBILmdyYW1WZWN0b3IgKFN1bS5pbnIgYSkgLyBILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkpIOKGkiBtYXNzVGVybSBQIEggPSBILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkgKiBtYXNzVGVybVJlZHVjZWQgUCBrIOKIpyBxdWFydGljVGVybSBQIEggPSAoSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApKV4yICogcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA6PSBieVxuICBpbnRybyBQIEggaDAgayBoa1xuICBoYXZlIGgwbmUgOiBILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkg4omgIDAgOj0gaDAubmUnXG4gIGhhdmUgaGcgOiDiiIAgYSwgSC5ncmFtVmVjdG9yIChTdW0uaW5yIGEpID0gSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApICogayBhIDo9IGJ5XG4gICAgaW50cm8gYVxuICAgIHJ3IFtoayBhXVxuICAgIGZpZWxkX3NpbXBcbiAgaGF2ZSBoMDEgOiBQLs63IChTdW0uaW5yIDApIChTdW0uaW5sIDApID0gUC7OtyAoU3VtLmlubCAwKSAoU3VtLmluciAwKSA6PSBQLs63X3N5bW0gXyBfXG4gIGhhdmUgaDExIDogUC7OtyAoU3VtLmluciAxKSAoU3VtLmlubCAwKSA9IFAuzrcgKFN1bS5pbmwgMCkgKFN1bS5pbnIgMSkgOj0gUC7Ot19zeW1tIF8gX1xuICBoYXZlIGgyMSA6IFAuzrcgKFN1bS5pbnIgMikgKFN1bS5pbmwgMCkgPSBQLs63IChTdW0uaW5sIDApIChTdW0uaW5yIDIpIDo9IFAuzrdfc3ltbSBfIF9cbiAgY29uc3RydWN0b3JcbiAgwrcgcncgW21hc3NUZXJtX2VxX2dyYW1WZWN0b3JdXG4gICAgc2ltcCBbbWFzc1Rlcm1SZWR1Y2VkLCBGaW50eXBlLnN1bV9zdW1fdHlwZSwgRmluLnN1bV91bml2X3RocmVlLCBoZ10gPDs+IHJpbmdcbiAgwrcgcncgW3F1YXJ0aWNUZXJtX2VxX2dyYW1WZWN0b3JdXG4gICAgc2ltcCBbcXVhcnRpY1Rlcm1SZWR1Y2VkLCBGaW50eXBlLnN1bV9zdW1fdHlwZSwgRmluLnN1bV91bml2X3RocmVlLCBoZywgaDAxLCBoMTEsIGgyMV0gPDs+IHJpbmdcblxuaGF2ZSBta2sgOiDiiIAgSCA6IFR3b0hpZ2dzRG91YmxldCwgMCA8IEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSDihpIg4oiDIGsgOiBFdWNsaWRlYW5TcGFjZSDihJ0gKEZpbiAzKSwg4oCWa+KAliDiiaQgMSDiiKcg4oiAIGEsIGsgYSA9IEguZ3JhbVZlY3RvciAoU3VtLmluciBhKSAvIEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSA6PSBieVxuICBpbnRybyBIIGgwXG4gIGhhdmUgaHN1bSA6PSBncmFtVmVjdG9yX2lucl9zdW1fc3FfbGVfaW5sIEhcbiAgcncgW0Zpbi5zdW1fdW5pdl90aHJlZV0gYXQgaHN1bVxuICBzZXQgayA6IEV1Y2xpZGVhblNwYWNlIOKEnSAoRmluIDMpIDo9IFdpdGhMcC50b0xwIDIgKGZ1biBhID0+IEguZ3JhbVZlY3RvciAoU3VtLmluciBhKSAvIEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSkgd2l0aCBoa2RlZlxuICByZWZpbmUg4p+oaywgP18sIGZ1biBhID0+IHJmbOKfqVxuICBoYXZlIGgyIDog4oCWa+KAliBeIDIg4omkIDEgOj0gYnlcbiAgICBydyBbUGlMcC5ub3JtX3NxX2VxX29mX0wyLCBGaW4uc3VtX3VuaXZfdGhyZWVdXG4gICAgaGF2ZSBlIDog4oiAIGkgOiBGaW4gMywg4oCWayBp4oCWIF4gMiA9IChILmdyYW1WZWN0b3IgKFN1bS5pbnIgaSkpIF4gMiAvIChILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkpIF4gMiA6PSBieVxuICAgICAgaW50cm8gaVxuICAgICAgcncgW1JlYWwubm9ybV9lcV9hYnMsIHNxX2Fic11cbiAgICAgIHNob3cgKEguZ3JhbVZlY3RvciAoU3VtLmluciBpKSAvIEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSkgXiAyID0gX1xuICAgICAgcncgW2Rpdl9wb3ddXG4gICAgcncgW2UsIGUsIGUsIOKGkCBhZGRfZGl2LCDihpAgYWRkX2RpdiwgZGl2X2xlX29uZSAocG93X3BvcyBoMCAyKV1cbiAgICBleGFjdCBoc3VtXG4gIG5saW5hcml0aCBbbm9ybV9ub25uZWcga11cbmNvbnN0cnVjdG9yXG7CtyBpbnRybyBoUFxuICBvYnRhaW4g4p+oYywgaGPin6kgOj0gaFBcbiAgcmVmaW5lIOKfqGMsIGZ1biB0IGh0IGsgaGsgPT4gP1/in6lcbiAgaGF2ZSBodG5lIDogdCDiiaAgMCA6PSBodC5uZSdcbiAgaGF2ZSBoazIgOiDigJZr4oCWIF4gMiDiiaQgMSA6PSBieSBubGluYXJpdGggW25vcm1fbm9ubmVnIGtdXG4gIGhhdmUgaHNxIDog4oiRIGEgOiBGaW4gMywgKHQgKiBrIGEpIF4gMiDiiaQgdCBeIDIgOj0gYnlcbiAgICBoYXZlIGggOj0gaGsyXG4gICAgcncgW1BpTHAubm9ybV9zcV9lcV9vZl9MMl0gYXQgaFxuICAgIHNpbXAgb25seSBbUmVhbC5ub3JtX2VxX2Ficywgc3FfYWJzXSBhdCBoXG4gICAgY2FsYyDiiJEgYSA6IEZpbiAzLCAodCAqIGsgYSkgXiAyID0gdCBeIDIgKiDiiJEgYSA6IEZpbiAzLCAoayBhKSBeIDIgOj0gYnlcbiAgICAgICAgICBydyBbRmluc2V0Lm11bF9zdW1dXG4gICAgICAgICAgZXhhY3QgRmluc2V0LnN1bV9jb25nciByZmwgKGZ1biBhIF8gPT4gYnkgcmluZylcbiAgICAgIF8g4omkIHQgXiAyICogMSA6PSBtdWxfbGVfbXVsX29mX25vbm5lZ19sZWZ0IGggKHNxX25vbm5lZyB0KVxuICAgICAgXyA9IHQgXiAyIDo9IG11bF9vbmUgX1xuICBvYnRhaW4g4p+oSCwgaEjin6kgOj0gZ3JhbVZlY3Rvcl9zdXJqZWN0aXZlIChTdW0uZWxpbSAoZnVuIF8gPT4gdCkgKGZ1biBhID0+IHQgKiBrIGEpKSAoYnkgc2ltcGEgdXNpbmcgaHQubGUpIChieSBzaW1wYSB1c2luZyBoc3EpXG4gIGhhdmUgaGcwIDogSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApID0gdCA6PSBieSBydyBbaEhdOyBzaW1wXG4gIGhhdmUgaGdhIDog4oiAIGEsIEguZ3JhbVZlY3RvciAoU3VtLmluciBhKSA9IHQgKiBrIGEgOj0gYnkgaW50cm8gYTsgcncgW2hIXTsgc2ltcFxuICBoYXZlIGgwIDogMCA8IEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSA6PSBieSBydyBbaGcwXTsgZXhhY3QgaHRcbiAgaGF2ZSBzIDo9IHMwNCBQIEggaDAgayAoZnVuIGEgPT4gYnkgcncgW2hnYSBhLCBoZzBdOyBmaWVsZF9zaW1wKVxuICBoYXZlIGggOj0gaGMgSFxuICB1bmZvbGQgcG90ZW50aWFsIGF0IGhcbiAgcncgW3MuMSwgcy4yLCBoZzBdIGF0IGhcbiAgZmlyc3QgfCBsaW5hcml0aCB8IG5saW5hcml0aCBbaF1cbsK3IHJpbnRybyDin6hjLCBoY+KfqVxuICByZWZpbmUg4p+obWluIGMgMCwgZnVuIEggPT4gP1/in6lcbiAgcmNhc2VzIChncmFtVmVjdG9yX2lubF9ub25uZWcgSCkuZXFfb3JfbHQgd2l0aCBoMCB8IGgwXG4gIMK3IGhhdmUgaHMgOj0gZ3JhbVZlY3Rvcl9pbmxfemVyb19lcSBIXG4gICAgaGF2ZSBoMSA6IOKAlkguzqYx4oCWIF4gMiA9IDAgOj0gYnkgbmxpbmFyaXRoIFtzcV9ub25uZWcg4oCWSC7OpjHigJYsIHNxX25vbm5lZyDigJZILs6mMuKAll1cbiAgICBoYXZlIGgyIDog4oCWSC7OpjLigJYgXiAyID0gMCA6PSBieSBubGluYXJpdGggW3NxX25vbm5lZyDigJZILs6mMeKAliwgc3Ffbm9ubmVnIOKAlkguzqYy4oCWXVxuICAgIGhhdmUgZTEgOiBILs6mMSA9IDAgOj0gYnkgc2ltcGEgdXNpbmcgaDFcbiAgICBoYXZlIGUyIDogSC7OpjIgPSAwIDo9IGJ5IHNpbXBhIHVzaW5nIGgyXG4gICAgaGF2ZSBoeiA6IHBvdGVudGlhbCBQIEggPSAwIDo9IGJ5XG4gICAgICBzaW1wIFtwb3RlbnRpYWwsIG1hc3NUZXJtLCBxdWFydGljVGVybSwgZTEsIGUyXVxuICAgIHJ3IFtoel1cbiAgICBleGFjdCBtaW5fbGVfcmlnaHQgXyBfXG4gIMK3IG9idGFpbiDin6hrLCBoazEsIGhr4p+pIDo9IG1rayBIIGgwXG4gICAgaGF2ZSBzIDo9IHMwNCBQIEggaDAgayBoa1xuICAgIGhhdmUgaCA6PSBoYyBfIGgwIGsgaGsxXG4gICAgdW5mb2xkIHBvdGVudGlhbFxuICAgIHJ3IFtzLjEsIHMuMl1cbiAgICBoYXZlIGhtIDo9IG1pbl9sZV9sZWZ0IGMgMFxuICAgIGZpcnN0IHwgbGluYXJpdGggfCBubGluYXJpdGggW2gsIGhtXSIKIH0sCiB7CiAgInRhc2siOiAicHJvdmUiLAogICJpZCI6ICJCNDJfUzA3X2dlbiIsCiAgIm1vZGVsIjogInNvbm5ldCIsCiAgInN0YXRlbWVudCI6ICLiiIAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAg4oaSIOKIgCBrIDogRXVjbGlkZWFuU3BhY2Ug4oSdIChGaW4gMyksIOKAlmvigJYg4omkIDEg4oaSIDAgPCBxdWFydGljVGVybVJlZHVjZWQgUCBrIOKIqCAocXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA9IDAg4oinIDAg4omkIG1hc3NUZXJtUmVkdWNlZCBQIGspIiwKICAicHJvb2YiOiAiaGF2ZSBmd2QgOiDiiIAgUCA6IFBvdGVudGlhbFBhcmFtZXRlcnMsIFBvdGVudGlhbElzU3RhYmxlIFAg4oaSIOKIgyBjIDog4oSdLCDiiIAgdCA6IOKEnSwgMCA8IHQg4oaSIOKIgCBrIDogRXVjbGlkZWFuU3BhY2Ug4oSdIChGaW4gMyksIOKAlmvigJYg4omkIDEg4oaSIGMg4omkIHReMiAqIHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGsgKyB0ICogbWFzc1Rlcm1SZWR1Y2VkIFAgayA6PSBieVxuICBpbnRybyBQIGhQXG4gIGhhdmUgczA0IDog4oiAIFAgOiBQb3RlbnRpYWxQYXJhbWV0ZXJzLCDiiIAgSCA6IFR3b0hpZ2dzRG91YmxldCwgMCA8IEguZ3JhbVZlY3RvciAoU3VtLmlubCAwKSDihpIg4oiAIGsgOiBFdWNsaWRlYW5TcGFjZSDihJ0gKEZpbiAzKSwgKOKIgCBhLCBrIGEgPSBILmdyYW1WZWN0b3IgKFN1bS5pbnIgYSkgLyBILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkpIOKGkiBtYXNzVGVybSBQIEggPSBILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkgKiBtYXNzVGVybVJlZHVjZWQgUCBrIOKIpyBxdWFydGljVGVybSBQIEggPSAoSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApKV4yICogcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayA6PSBieVxuICAgIGludHJvIFAgSCBoMCBrIGhrXG4gICAgaGF2ZSBoMG5lIDogSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApIOKJoCAwIDo9IGgwLm5lJ1xuICAgIGhhdmUgaGcgOiDiiIAgYSwgSC5ncmFtVmVjdG9yIChTdW0uaW5yIGEpID0gSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApICogayBhIDo9IGJ5XG4gICAgICBpbnRybyBhXG4gICAgICBydyBbaGsgYV1cbiAgICAgIGZpZWxkX3NpbXBcbiAgICBoYXZlIGgwMSA6IFAuzrcgKFN1bS5pbnIgMCkgKFN1bS5pbmwgMCkgPSBQLs63IChTdW0uaW5sIDApIChTdW0uaW5yIDApIDo9IFAuzrdfc3ltbSBfIF9cbiAgICBoYXZlIGgxMSA6IFAuzrcgKFN1bS5pbnIgMSkgKFN1bS5pbmwgMCkgPSBQLs63IChTdW0uaW5sIDApIChTdW0uaW5yIDEpIDo9IFAuzrdfc3ltbSBfIF9cbiAgICBoYXZlIGgyMSA6IFAuzrcgKFN1bS5pbnIgMikgKFN1bS5pbmwgMCkgPSBQLs63IChTdW0uaW5sIDApIChTdW0uaW5yIDIpIDo9IFAuzrdfc3ltbSBfIF9cbiAgICBjb25zdHJ1Y3RvclxuICAgIMK3IHJ3IFttYXNzVGVybV9lcV9ncmFtVmVjdG9yXVxuICAgICAgc2ltcCBbbWFzc1Rlcm1SZWR1Y2VkLCBGaW50eXBlLnN1bV9zdW1fdHlwZSwgRmluLnN1bV91bml2X3RocmVlLCBoZ10gPDs+IHJpbmdcbiAgICDCtyBydyBbcXVhcnRpY1Rlcm1fZXFfZ3JhbVZlY3Rvcl1cbiAgICAgIHNpbXAgW3F1YXJ0aWNUZXJtUmVkdWNlZCwgRmludHlwZS5zdW1fc3VtX3R5cGUsIEZpbi5zdW1fdW5pdl90aHJlZSwgaGcsIGgwMSwgaDExLCBoMjFdIDw7PiByaW5nXG4gIG9idGFpbiDin6hjLCBoY+KfqSA6PSBoUFxuICByZWZpbmUg4p+oYywgZnVuIHQgaHQgayBoayA9PiA/X+KfqVxuICBoYXZlIGh0bmUgOiB0IOKJoCAwIDo9IGh0Lm5lJ1xuICBoYXZlIGhrMiA6IOKAlmvigJYgXiAyIOKJpCAxIDo9IGJ5IG5saW5hcml0aCBbbm9ybV9ub25uZWcga11cbiAgaGF2ZSBoc3EgOiDiiJEgYSA6IEZpbiAzLCAodCAqIGsgYSkgXiAyIOKJpCB0IF4gMiA6PSBieVxuICAgIGhhdmUgaCA6PSBoazJcbiAgICBydyBbUGlMcC5ub3JtX3NxX2VxX29mX0wyXSBhdCBoXG4gICAgc2ltcCBvbmx5IFtSZWFsLm5vcm1fZXFfYWJzLCBzcV9hYnNdIGF0IGhcbiAgICBjYWxjIOKIkSBhIDogRmluIDMsICh0ICogayBhKSBeIDIgPSB0IF4gMiAqIOKIkSBhIDogRmluIDMsIChrIGEpIF4gMiA6PSBieVxuICAgICAgICAgIHJ3IFtGaW5zZXQubXVsX3N1bV1cbiAgICAgICAgICBleGFjdCBGaW5zZXQuc3VtX2NvbmdyIHJmbCAoZnVuIGEgXyA9PiBieSByaW5nKVxuICAgICAgXyDiiaQgdCBeIDIgKiAxIDo9IG11bF9sZV9tdWxfb2Zfbm9ubmVnX2xlZnQgaCAoc3Ffbm9ubmVnIHQpXG4gICAgICBfID0gdCBeIDIgOj0gbXVsX29uZSBfXG4gIG9idGFpbiDin6hILCBoSOKfqSA6PSBncmFtVmVjdG9yX3N1cmplY3RpdmUgKFN1bS5lbGltIChmdW4gXyA9PiB0KSAoZnVuIGEgPT4gdCAqIGsgYSkpIChieSBzaW1wYSB1c2luZyBodC5sZSkgKGJ5IHNpbXBhIHVzaW5nIGhzcSlcbiAgaGF2ZSBoZzAgOiBILmdyYW1WZWN0b3IgKFN1bS5pbmwgMCkgPSB0IDo9IGJ5IHJ3IFtoSF07IHNpbXBcbiAgaGF2ZSBoZ2EgOiDiiIAgYSwgSC5ncmFtVmVjdG9yIChTdW0uaW5yIGEpID0gdCAqIGsgYSA6PSBieSBpbnRybyBhOyBydyBbaEhdOyBzaW1wXG4gIGhhdmUgaDAgOiAwIDwgSC5ncmFtVmVjdG9yIChTdW0uaW5sIDApIDo9IGJ5IHJ3IFtoZzBdOyBleGFjdCBodFxuICBoYXZlIHMgOj0gczA0IFAgSCBoMCBrIChmdW4gYSA9PiBieSBydyBbaGdhIGEsIGhnMF07IGZpZWxkX3NpbXApXG4gIGhhdmUgaCA6PSBoYyBIXG4gIHVuZm9sZCBwb3RlbnRpYWwgYXQgaFxuICBydyBbcy4xLCBzLjIsIGhnMF0gYXQgaFxuICBmaXJzdCB8IGxpbmFyaXRoIHwgbmxpbmFyaXRoIFtoXVxuXG5pbnRybyBQIGhQIGsgaGtcbm9idGFpbiDin6hjLCBoY+KfqSA6PSBmd2QgUCBoUFxucmNhc2VzIGx0X3RyaWNob3RvbXkgKHF1YXJ0aWNUZXJtUmVkdWNlZCBQIGspIDAgd2l0aCBocSB8IGhxIHwgaHFcbsK3IGV4ZmFsc29cbiAgc2V0IHEgOj0gcXVhcnRpY1Rlcm1SZWR1Y2VkIFAgayB3aXRoIGhxZFxuICBzZXQgbSA6PSBtYXNzVGVybVJlZHVjZWQgUCBrIHdpdGggaG1kXG4gIGhhdmUgaHMgOiAwIDwgLXEgOj0gYnkgbGluYXJpdGhcbiAgc2V0IHQgOiDihJ0gOj0gKHxjfCArIHxtfCArIDEpIC8gKC1xKSArIDEgd2l0aCBodGRcbiAgaGF2ZSBodDEgOiAxIOKJpCB0IDo9IGJ5XG4gICAgaGF2ZSA6IDAg4omkICh8Y3wgKyB8bXwgKyAxKSAvICgtcSkgOj0gYnkgcG9zaXRpdml0eVxuICAgIGxpbmFyaXRoXG4gIGhhdmUgaHQwIDogMCA8IHQgOj0gYnkgbGluYXJpdGhcbiAgaGF2ZSBoc25lIDogLXEg4omgIDAgOj0gaHMubmUnXG4gIGhhdmUgaHRzIDogdCAqICgtcSkgPSB8Y3wgKyB8bXwgKyAxICsgKC1xKSA6PSBieVxuICAgIHJ3IFtodGQsIGFkZF9tdWwsIGRpdl9tdWxfY2FuY2Vs4oKAIF8gaHNuZSwgb25lX211bF1cbiAgaGF2ZSBodyA6IG0gLSB8bXwgLSB8Y3wgLSAxIC0gKC1xKSDiiaQgMCA6PSBieVxuICAgIG5saW5hcml0aCBbbGVfYWJzX3NlbGYgbSwgYWJzX25vbm5lZyBjLCBhYnNfbm9ubmVnIG1dXG4gIGhhdmUgaCA6PSBoYyB0IGh0MCBrIGhrXG4gIGhhdmUgZSA6IHQgXiAyICogcSArIHQgKiBtID0gdCAqIChtIC0gfG18IC0gfGN8IC0gMSAtICgtcSkpIDo9IGJ5IG5saW5hcml0aCBbaHRzXVxuICBoYXZlIGhsZSA6IHQgKiAobSAtIHxtfCAtIHxjfCAtIDEgLSAoLXEpKSDiiaQgKG0gLSB8bXwgLSB8Y3wgLSAxIC0gKC1xKSkgOj0gYnlcbiAgICBubGluYXJpdGggW211bF9ub25uZWcgKHN1Yl9ub25uZWcuMiBodDEpIChuZWdfbm9ubmVnLjIgaHcpXVxuICBubGluYXJpdGggW25lZ19hYnNfbGUgYywgbGVfYWJzX3NlbGYgYywgYWJzX25vbm5lZyBjLCBhYnNfbm9ubmVnIG0sIGxlX2Fic19zZWxmIG1dXG7CtyBieV9jYXNlcyBobSA6IDAg4omkIG1hc3NUZXJtUmVkdWNlZCBQIGtcbiAgwrcgcmlnaHQ7IGV4YWN0IOKfqGhxLCBobeKfqVxuICDCtyBleGZhbHNvXG4gICAgcHVzaF9uZWcgYXQgaG1cbiAgICBzZXQgbSA6PSBtYXNzVGVybVJlZHVjZWQgUCBrIHdpdGggaG1kXG4gICAgaGF2ZSBocyA6IDAgPCAtbSA6PSBieSBsaW5hcml0aFxuICAgIHNldCB0IDog4oSdIDo9ICh8Y3wgKyAxKSAvICgtbSkgd2l0aCBodGRcbiAgICBoYXZlIGh0MCA6IDAgPCB0IDo9IGJ5IHBvc2l0aXZpdHlcbiAgICBoYXZlIGhzbmUgOiAtbSDiiaAgMCA6PSBocy5uZSdcbiAgICBoYXZlIGh0cyA6IHQgKiAoLW0pID0gfGN8ICsgMSA6PSBieSBydyBbaHRkLCBkaXZfbXVsX2NhbmNlbOKCgCBfIGhzbmVdXG4gICAgaGF2ZSBoIDo9IGhjIHQgaHQwIGsgaGtcbiAgICBydyBbaHFdIGF0IGhcbiAgICBubGluYXJpdGggW25lZ19hYnNfbGUgYywgbGVfYWJzX3NlbGYgYywgYWJzX25vbm5lZyBjXVxuwrcgbGVmdDsgZXhhY3QgaHEiCiB9Cl0=").decode())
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
