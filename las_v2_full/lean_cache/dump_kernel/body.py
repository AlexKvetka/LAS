import base64, gzip
try:
    t = time.time(); trest = restore(); log(f"restored in {trest:.0f}s")
    rc, s = run("git rev-parse HEAD; lake --version", cwd=P); log(s)
    open(f"{P}/Dump.lean", "wb").write(base64.b64decode("@@FILE:Dump.lean@@"))
    env_extra = f"DUMP_OUT={OUT}/decls.jsonl DUMP_LIMIT=" + os.environ.get("DUMP_LIMIT_X", "")
    t = time.time(); rc, s = run(f"{env_extra} lake env lean Dump.lean", cwd=P, timeout=3 * 3600, tailn=1500); tdump = time.time() - t
    sav("dump_stdout.txt", s[-20000:])
    if not os.path.exists(f"{OUT}/decls.jsonl"): fail("dump produced no file; lean rc=%s tail=%s" % (rc, s[-400:]))
    lrc = rc; rc, s = run(f"gzip -6 {OUT}/decls.jsonl; ls -l {OUT}")
    from collections import Counter
    c = Counter(); n = 0
    with gzip.open(f"{OUT}/decls.jsonl.gz", "rt") as f:
        for l in f:
            j = json.loads(l); n += 1; c[(j["module"].split(".")[0], j["kind"])] += 1
    sav("stats.json", json.dumps(dict(total=n, by=[[a, b, v] for (a, b), v in sorted(c.items())], t_restore=trest, t_dump=tdump, size=os.path.getsize(f"{OUT}/decls.jsonl.gz"), lean_rc=lrc)))
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
