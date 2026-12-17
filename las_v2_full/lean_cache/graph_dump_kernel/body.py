import base64
COMMIT = "89365c87643c000fa95262a07a9cf8498afef719"  # коммит графа PhysKG
try:
    cold_setup()
    rc, s = run("lake exe cache get", cwd=P, timeout=3000)
    if rc: fail("cache get failed: " + s[-300:])
    rc, s = run("lake build Physlib", cwd=P, timeout=4 * 3600, tailn=1500); sav("build_tail.txt", f"rc={rc}\n" + s[-20000:])
    if rc: fail("lake build Physlib failed: " + s[-300:])
    open(f"{P}/DumpPhyslib.lean", "wb").write(base64.b64decode("@@FILE:DumpPhyslib.lean@@"))
    rc, s = run(f"DUMP_OUT={OUT}/decls.jsonl lake env lean DumpPhyslib.lean", cwd=P, timeout=3 * 3600, tailn=1500); sav("dump_stdout.txt", s[-20000:])
    if rc: fail("dump failed: " + s[-300:])
    run(f"gzip -6 {OUT}/decls.jsonl; ls -l {OUT}")
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
