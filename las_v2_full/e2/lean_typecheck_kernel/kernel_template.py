"""Kaggle CPU kernel (LAS E2): typecheck candidate Lean statements against PhysLib TwoHDM.
Input: candidates embedded at push time by make_candidates.py (script kernels get only the code file): [{step_id, model, lean_statement}].
Output (/kaggle/working/out): results.json [{step_id, model, elaborates, errors[<=5], uses_sorry}], error.txt on fatal, run_log.txt.
Fail-fast: preflight, try/except, error.txt + one-line `REASON:`. Whole PhysLib setup is rebuilt per run (no cross-run olean cache, see README)."""
import os, subprocess, sys, shutil, time, traceback, re, json
OUT = "/kaggle/working/out"; os.makedirs(OUT, exist_ok=True)
W = "/tmp/work"; os.makedirs(W, exist_ok=True)
HOME = os.path.expanduser("~")
ENV = dict(os.environ); ENV["PATH"] = f"{HOME}/.elan/bin:" + ENV["PATH"]
HERE = os.path.dirname(os.path.abspath(__file__))
MOD = "Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential"
HEADER = f"import {MOD}\nopen TwoHiggsDoublet\n\n"
FORBID = re.compile(r"\b(sorry|admit|axiom|import|elab|macro|run_cmd|unsafe|opaque|initialize|#eval|#print|#exit)\b|^\s*end\b", re.M)
T0 = time.time()
def sav(name, s): open(f"{OUT}/{name}", "w").write(s)
def log(s):
    print(s, flush=True); open(f"{OUT}/run_log.txt", "a").write(f"[{time.time()-T0:.0f}s] {s}\n")
def fail(reason):
    sav("error.txt", reason); print("REASON:", reason.replace("\n", " ")[:300], flush=True); sys.exit(1)
def run(cmd, cwd=None, timeout=None):
    t = time.time()
    try:
        p = subprocess.run(cmd, shell=True, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout)
        rc, s = p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired as e:
        rc, s = 124, f"TIMEOUT after {timeout}s\n" + ((e.stdout or b"").decode(errors="ignore") if isinstance(e.stdout, bytes) else (e.stdout or ""))
    log(f"$ {cmd[:100]} rc={rc} {time.time()-t:.0f}s tail={s[-200:]!r}")
    return rc, s
def safe(s): return re.sub(r"[^A-Za-z0-9_]", "_", s)
try:
    try:
        cands = json.loads(r'''__CANDS__''')
        assert isinstance(cands, list) and all({"step_id", "model", "lean_statement"} <= set(c) for c in cands)
    except Exception as e:
        fail(f"bad candidates.json: {e}")
    rc, s = run("curl -sSfI https://github.com | head -1; df -h /tmp | tail -1; nproc")
    if "HTTP" not in s: fail("preflight: no internet to github")
    rc, s = run("curl -sSfL https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh")
    if rc: fail("cannot download elan-init.sh: " + s[-200:])
    rc, s = run("sh /tmp/elan-init.sh -y --default-toolchain none")
    if rc: fail("elan install failed: " + s[-200:])
    rc, s = run("git clone --depth 1 https://github.com/leanprover-community/physlib", cwd=W)
    if rc: fail("git clone failed: " + s[-200:])
    P = f"{W}/physlib"
    rc, s = run("git rev-parse HEAD; cat lean-toolchain", cwd=P); sav("physlib_commit.txt", s)
    # targeted cache (only the import closure of Potential); fall back to full cache; `lake build` below is the safety net
    rc, s = run("lake exe cache get Physlib/Particles/BeyondTheStandardModel/TwoHDM/Potential.lean", cwd=P, timeout=1500)
    if rc:
        log("targeted cache get failed -> full cache get")
        rc, s = run("lake exe cache get", cwd=P, timeout=3000)
    rc, s = run(f"lake build {MOD}", cwd=P, timeout=5400)
    sav("build_tail.txt", "\n".join(s.splitlines()[-30:]))
    if rc: fail("lake build failed: " + s[-300:])
    os.makedirs(f"{P}/cands", exist_ok=True)
    results = []
    for i, c in enumerate(cands):
        stmt = c["lean_statement"].strip()
        r = {"step_id": c["step_id"], "model": c["model"], "elaborates": False, "errors": [], "uses_sorry": True}
        m = FORBID.search(stmt)
        if not stmt: r["errors"] = ["rejected: empty statement"]
        elif m: r["errors"] = [f"rejected by harness: forbidden token {m.group(0).strip()!r} in statement"]
        else:
            name = f"cand_{safe(c['step_id'])}"
            body = HEADER + f"theorem {name} : {stmt} := by sorry\n"
            fn = f"cands/c{i}_{safe(c['step_id'])}_{safe(c['model'])}.lean"
            open(f"{P}/{fn}", "w").write(body)
            rc, s = run(f"lake env lean {fn}", cwd=P, timeout=600)
            errs = [l for l in s.splitlines() if re.search(r"\berror\b", l) or l.startswith("TIMEOUT")]
            if rc == 124: r["errors"] = errs[:5] or ["TIMEOUT"]
            elif errs or rc != 0:
                r["errors"] = (errs or s.splitlines())[:5]
            else: r["elaborates"] = True
        results.append(r); sav("results.json", json.dumps(results, ensure_ascii=False, indent=1))
    log(f"DONE {sum(r['elaborates'] for r in results)}/{len(results)} elaborate")
except SystemExit: raise
except Exception:
    fail("exception: " + traceback.format_exc()[-500:])
