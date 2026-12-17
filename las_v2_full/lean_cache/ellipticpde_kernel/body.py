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
