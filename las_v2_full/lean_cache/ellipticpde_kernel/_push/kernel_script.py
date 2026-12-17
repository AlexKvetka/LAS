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

# LAS-018: build EllipticPdes (lake package in <repo>/lean) over the cached Mathlib of PhysLib (identical Mathlib rev).
EP_COMMIT = "d25bc25df4289edc13cb4fa6b79a7d88cbe5b12b"
EP = "/tmp/work/ellipticpde"; EPL = f"{EP}/lean"
try:
    stats = {}
    trest = restore(); stats["t_restore"] = trest; log(f"restored in {trest:.0f}s")
    rc, s = run("lean --version; lake --version; df -h /tmp /kaggle/working | tail -2; nproc; free -g | head -2; ls /tmp/work/physlib/.lake/packages")
    if rc: fail("preflight: toolchain missing after restore: " + s[-300:])
    rc, s = run("curl -sSfI https://github.com | head -1")
    if "HTTP" not in s: fail("preflight: no internet to github")
    shutil.rmtree(EP, ignore_errors=True); os.makedirs(EP)
    for c in ["git init -q", "git remote add origin https://github.com/alejandro-soto-franco/EllipticPDE.git",
              f"git fetch --depth 1 origin {EP_COMMIT}", "git checkout -q FETCH_HEAD"]:
        rc, s = run(c, cwd=EP)
        if rc: fail(f"git step failed ({c}): " + s[-200:])
    rc, s = run("git rev-parse HEAD", cwd=EP)
    if not s.startswith("d25bc25"): fail("wrong commit: " + s[:60])
    # manifest comparison (proof of identical Mathlib)
    def pk(p): return {x["name"]: (x.get("rev"), x.get("url")) for x in json.load(open(p))["packages"]}
    a, b = pk(f"{EPL}/lake-manifest.json"), pk(f"{P}/lake-manifest.json")
    diff = {k: (a.get(k), b.get(k)) for k in set(a) | set(b) if a.get(k) != b.get(k)}
    stats["manifest_diff"] = diff; log(f"manifest diff: {diff}")
    os.makedirs(f"{EPL}/.lake", exist_ok=True)
    os.symlink(f"{P}/.lake/packages", f"{EPL}/.lake/packages")
    # fetch any Mathlib oleans that do not match (no-op if identical); non-fatal
    t = time.time(); rc, s = run("lake exe cache get", cwd=EPL, timeout=3000); stats["t_cache_get"] = time.time() - t; stats["cache_get_rc"] = rc
    t = time.time(); rc, s = run("lake build EllipticPdes", cwd=EPL, timeout=30000, tailn=800); stats["t_build"] = time.time() - t; stats["build_rc"] = rc
    sav("build_tail.txt", s[-4000:])
    if rc: fail("lake build EllipticPdes failed: " + s[-500:])
    # no-op rebuild check + selftest
    rc, s = run("lake build EllipticPdes", cwd=EPL, timeout=600); stats["noop_rc"] = rc
    open(f"{EPL}/SelfTest.lean", "w").write("import EllipticPdes\n\nexample : (1:ℕ)+1=2 := rfl\n#check (1:ℕ)+1=2\n")
    rc, s = run("lake env lean SelfTest.lean", cwd=EPL, timeout=600); stats["selftest_rc"] = rc; stats["selftest_out"] = s[-300:]
    os.remove(f"{EPL}/SelfTest.lean")
    rc, s = run("du -sh .lake/build; du -sh .; ls .lake", cwd=EPL); sav("du.txt", s)
    arch = "/kaggle/working/ellipticpde_pkg.tar.gz"; t = time.time()
    rc, s = run(f"tar -c -C / --exclude=tmp/work/ellipticpde/lean/.lake/packages tmp/work/ellipticpde | gzip -1 > {arch}", timeout=5000)
    if rc: fail("archive failed: " + s[-300:])
    stats["t_archive"] = time.time() - t
    rc, s = run(f"ls -l {arch}; sha256sum {arch}"); sav("archive_info.txt", s)
    stats["t_total"] = time.time() - T0
    sav("stats.json", json.dumps(stats, ensure_ascii=False, indent=1))
    if stats["selftest_rc"]: fail("selftest failed: " + stats["selftest_out"])
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
