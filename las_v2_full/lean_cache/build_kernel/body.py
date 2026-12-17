MOD = "Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential"
try:
    cold_setup(); t_setup = time.time() - T0
    t = time.time(); rc, s = run("lake exe cache get", cwd=P, timeout=3000); t_cache = time.time() - t
    if rc: fail("cache get failed: " + s[-300:])
    t = time.time(); rc, s = run(f"lake build {MOD}", cwd=P, timeout=5400); t_build = time.time() - t
    if rc: fail("lake build failed: " + s[-300:])
    # extra: try to build everything cached (Physlib root) so dump can import it; non-fatal
    t = time.time(); rc2, s2 = run("lake build Physlib", cwd=P, timeout=3600); t_full = time.time() - t
    rc, s = run("du -sh ~/.elan .lake .lake/packages/* .lake/build 2>/dev/null; ls", cwd=P); sav("du.txt", s)
    ok, _ = run("zstd --version"); 
    ext = "zst" if ok == 0 else "gz"
    comp = "zstd -T0 -3" if ext == "zst" else "gzip -1"
    arch = f"/kaggle/working/lean_cache.tar.{ext}"
    t = time.time()
    rc, s = run(f"tar -c -C / {HOME[1:]}/.elan tmp/work/physlib | {comp} > {arch}", timeout=5000)
    if rc: fail("archive failed: " + s[-300:])
    t_arch = time.time() - t
    rc, s = run(f"ls -l {arch}; sha256sum {arch}; df -h /kaggle/working | tail -1"); sav("archive_info.txt", s)
    open("/kaggle/working/stats.json", "w").write(json.dumps(dict(t_setup=t_setup, t_cache=t_cache, t_build_potential=t_build, t_build_full=t_full, full_rc=rc2, full_tail=s2[-300:], t_archive=t_arch, ext=ext, home=HOME)))
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
