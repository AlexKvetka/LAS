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
