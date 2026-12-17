import base64
MOD = "Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential"
HEADER = f"import {MOD}\nopen TwoHiggsDoublet\n\n"
FORBID = re.compile(r"\b(sorry|admit|axiom|import|elab|macro|run_cmd|unsafe|opaque|initialize|#eval|#print|#exit)\b|^\s*end\b", re.M)
def safe(s): return re.sub(r"[^A-Za-z0-9_]", "_", s)
try:
    cands = json.loads(base64.b64decode("@@FILE:../e2/selftest_candidates.json@@").decode())
    trest = restore(); log(f"restored in {trest:.0f}s")
    t = time.time(); rc, s = run(f"lake build {MOD}", cwd=P, timeout=3000); tbuild = time.time() - t
    sav("build_tail.txt", s[-1500:])
    if rc: fail("lake build after restore failed: " + s[-300:])
    os.makedirs(f"{P}/cands", exist_ok=True); results = []; tc = time.time()
    for i, c in enumerate(cands):
        stmt = c["lean_statement"].strip(); r = {"step_id": c["step_id"], "model": c["model"], "elaborates": False, "errors": [], "uses_sorry": True}
        if not stmt or FORBID.search(stmt): r["errors"] = ["rejected"]
        else:
            fn = f"cands/c{i}_{safe(c['step_id'])}_{safe(c['model'])}.lean"
            open(f"{P}/{fn}", "w").write(HEADER + f"theorem cand_{safe(c['step_id'])} : {stmt} := by sorry\n")
            rc, s = run(f"lake env lean {fn}", cwd=P, timeout=600)
            errs = [l for l in s.splitlines() if re.search(r"\berror\b", l)]
            if errs or rc != 0: r["errors"] = (errs or s.splitlines())[:5]
            else: r["elaborates"] = True
        results.append(r)
    sav("results.json", json.dumps(results, ensure_ascii=False, indent=1))
    sav("stats.json", json.dumps(dict(t_restore=trest, t_build_noop=tbuild, t_candidates=time.time() - tc, t_total=time.time() - T0, n=len(results), ok=sum(r["elaborates"] for r in results))))
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
