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

# LAS-019: build QuantumInfo.ResourceTheory.SteinsLemma (lean_lib of the same PhysLib 6231fbb) over the cached Mathlib.
TGT = "QuantumInfo.ResourceTheory.SteinsLemma"
try:
    stats = {}
    trest = restore(); stats["t_restore"] = trest; log(f"restored in {trest:.0f}s")
    rc, s = run("lean --version; lake --version; df -h /tmp /kaggle/working | tail -2; nproc; free -g | head -2; ls /tmp/work/physlib/.lake/packages; ls /tmp/work/physlib/QuantumInfo | head -30")
    if rc: fail("preflight: toolchain missing after restore: " + s[-300:])
    rc, s = run("du -sh .lake/build 2>&1; ls .lake/build/lib/lean 2>&1 | head; grep -n -i 'quantuminfo' lakefile.* | head", cwd=P); sav("pre_build_state.txt", s)
    t = time.time(); rc, s = run("lake exe cache get", cwd=P, timeout=3000); stats["t_cache_get"] = time.time() - t; stats["cache_get_rc"] = rc
    t = time.time(); rc, s = run(f"lake build {TGT}", cwd=P, timeout=30000, tailn=800); stats["t_build"] = time.time() - t; stats["build_rc"] = rc
    sav("build_tail.txt", s[-4000:])
    if rc: fail(f"lake build {TGT} failed: " + s[-500:])
    rc, s = run(f"lake build {TGT}", cwd=P, timeout=600); stats["noop_rc"] = rc
    open(f"{P}/SelfTestQI.lean", "w").write(f"import {TGT}\n\nexample : (1:ℕ)+1=2 := rfl\n#check (1:ℕ)+1=2\n")
    rc, s = run("lake env lean SelfTestQI.lean", cwd=P, timeout=600); stats["selftest_rc"] = rc; stats["selftest_out"] = s[-300:]
    os.remove(f"{P}/SelfTestQI.lean")
    rc, s = run("du -sh .lake/build; find .lake/build -name 'QuantumInfo*' -maxdepth 4 | head -20; find .lake/build -path '*QuantumInfo*' | wc -l", cwd=P); sav("du.txt", s)
    arch = "/kaggle/working/quantuminfo_pkg.tar.gz"; t = time.time()
    # QuantumInfo build artifacts only (olean/ilean/ir/trace/hash/c), relative to /
    rc, s = run(f"cd / && find tmp/work/physlib/.lake/build -path '*QuantumInfo*' > /tmp/qi_files.txt; wc -l /tmp/qi_files.txt; tar --no-recursion -T /tmp/qi_files.txt -cf - | gzip -1 > {arch}", timeout=5000)
    if rc: fail("archive failed: " + s[-300:])
    stats["t_archive"] = time.time() - t
    rc, s = run(f"ls -l {arch}; sha256sum {arch}"); sav("archive_info.txt", s)
    stats["t_total"] = time.time() - T0
    sav("stats.json", json.dumps(stats, ensure_ascii=False, indent=1))
    if stats["selftest_rc"]: fail("selftest failed: " + stats["selftest_out"])
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
