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
    if not s.startswith(COMMIT[:7]): fail("wrong commit: " + s[:60])

import base64
COMMIT = "89365c87643c000fa95262a07a9cf8498afef719"  # коммит графа PhysKG
try:
    cold_setup()
    rc, s = run("lake exe cache get", cwd=P, timeout=3000)
    if rc: fail("cache get failed: " + s[-300:])
    rc, s = run("lake build Physlib", cwd=P, timeout=4 * 3600, tailn=1500); sav("build_tail.txt", f"rc={rc}\n" + s[-20000:])
    if rc: fail("lake build Physlib failed: " + s[-300:])
    open(f"{P}/DumpPhyslib.lean", "wb").write(base64.b64decode("aW1wb3J0IExlYW4KCmltcG9ydCBQaHlzbGliCm9wZW4gTGVhbiBNZXRhIEVsYWIKCmRlZiBva1ByZWZpeCAobSA6IE5hbWUpIDogQm9vbCA6PSBtLmdldFJvb3QgPT0gYFBoeXNsaWIKCmRlZiBza2lwTmFtZSAoZW52IDogRW52aXJvbm1lbnQpIChuIDogTmFtZSkgOiBCb29sIDo9CiAgbi5pc0ludGVybmFsRGV0YWlsIHx8IGlzQXV4UmVjdXJzb3IgZW52IG4gfHwgaXNOb0NvbmZ1c2lvbiBlbnYgbiB8fCBNZXRhLmlzTWF0Y2hlckNvcmUgZW52IG4KICB8fCAobWF0Y2ggbiB3aXRoCiAgICAgIHwgLnN0ciBfIHMgPT4gcyA9PSAiaW5qRXEiIHx8IHMgPT0gInNpemVPZl9zcGVjIiB8fCBzID09ICJlcV9kZWYiIHx8IHMgPT0gImluaiIgfHwgcyA9PSAibm9Db25mdXNpb25UeXBlIgogICAgICAgICAgICAgICAgICAgIHx8IHMgPT0gInJlYyIgfHwgcyA9PSAicmVjT24iIHx8IHMgPT0gImNhc2VzT24iIHx8IHMgPT0gImJyZWNPbiIgfHwgcyA9PSAiYmVsb3ciIHx8IHMgPT0gImliZWxvdyIKICAgICAgICAgICAgICAgICAgICB8fCBzID09ICJiaW5kdWN0aW9uT24iIHx8IHMgPT0gIm5kcmVjIiB8fCBzID09ICJuZHJlY09uIiB8fCBzID09ICJzaXplT2ZfZXEiCiAgICAgICAgICAgICAgICAgICAgfHwgKHMuc3RhcnRzV2l0aCAiZXFfIiAmJiAocy5kcm9wIDMpLmFsbCBDaGFyLmlzRGlnaXQpCiAgICAgICAgICAgICAgICAgICAgfHwgKHMuc3RhcnRzV2l0aCAibWF0Y2hfIiApIHx8IChzLnN0YXJ0c1dpdGggInByb29mXyIpCiAgICAgIHwgXyA9PiBmYWxzZSkKCmRlZiBraW5kT2YgKGVudiA6IEVudmlyb25tZW50KSAobiA6IE5hbWUpIChjaSA6IENvbnN0YW50SW5mbykgOiBNZXRhTSBTdHJpbmcgOj0gZG8KICBtYXRjaCBjaSB3aXRoCiAgfCAudGhtSW5mbyBfID0+IHJldHVybiAidGhlb3JlbSIKICB8IC5kZWZuSW5mbyBfID0+IHJldHVybiAoaWYgKOKGkCBpc0luc3RhbmNlIG4pIHRoZW4gImluc3RhbmNlIiBlbHNlICJkZWYiKQogIHwgLmF4aW9tSW5mbyBfID0+IHJldHVybiAiYXhpb20iCiAgfCAub3BhcXVlSW5mbyBfID0+IHJldHVybiAib3BhcXVlIgogIHwgLmluZHVjdEluZm8gXyA9PiByZXR1cm4gKGlmIGlzU3RydWN0dXJlIGVudiBuIHRoZW4gInN0cnVjdHVyZSIgZWxzZSAiaW5kdWN0aXZlIikKICB8IC5jdG9ySW5mbyBfID0+IHJldHVybiAiY29uc3RydWN0b3IiCiAgfCAucXVvdEluZm8gXyA9PiByZXR1cm4gInF1b3QiCiAgfCAucmVjSW5mbyBfID0+IHJldHVybiAicmVjdXJzb3IiCgpkZWYgbmFtZXNKc29uIChlIDogRXhwcikgOiBKc29uIDo9IEpzb24uYXJyIChlLmdldFVzZWRDb25zdGFudHMubWFwIChmdW4gbiA9PiBKc29uLnN0ciBuLnRvU3RyaW5nKSkKCnNldF9vcHRpb24gbWF4SGVhcnRiZWF0cyAwIGluCiNldmFsIHNob3cgTWV0YU0gVW5pdCBmcm9tIGRvCiAgbGV0IGVudiDihpAgZ2V0RW52CiAgbGV0IG91dFBhdGggOj0gKOKGkCBJTy5nZXRFbnYgIkRVTVBfT1VUIikuZ2V0RCAiL2thZ2dsZS93b3JraW5nL291dC9kZWNscy5qc29ubCIKICBsZXQgbGltaXQgOj0gKCjihpAgSU8uZ2V0RW52ICJEVU1QX0xJTUlUIikuYmluZCBTdHJpbmcudG9OYXQ/KS5nZXREIDAKICBsZXQgaCDihpAgSU8uRlMuSGFuZGxlLm1rIG91dFBhdGggLndyaXRlCiAgbGV0IG11dCBjbnQgOj0gMAogIGxldCBtdXQgZXJycyA6PSAwCiAgbGV0IG1vZHMgOj0gZW52LmhlYWRlci5tb2R1bGVOYW1lcwogIGZvciAobiwgY2kpIGluIGVudi5jb25zdGFudHMubWFw4oKBLnRvTGlzdCBkbwogICAgbGV0IHNvbWUgaWR4IDo9IGVudi5nZXRNb2R1bGVJZHhGb3I/IG4gfCBjb250aW51ZQogICAgbGV0IG0gOj0gbW9kc1tpZHgudG9OYXRdIQogICAgdW5sZXNzIG9rUHJlZml4IG0gZG8gY29udGludWUKICAgIGlmIHNraXBOYW1lIGVudiBuIHRoZW4gY29udGludWUKICAgIGlmIGxpbWl0ID4gMCAmJiBjbnQg4omlIGxpbWl0IHRoZW4gYnJlYWsKICAgIHRyeQogICAgICBsZXQga2luZCDihpAga2luZE9mIGVudiBuIGNpCiAgICAgIGxldCB0eSDihpAgcHBFeHByIGNpLnR5cGUKICAgICAgbGV0IHBvcyDihpAgdHJ5IGZpbmREZWNsYXJhdGlvblJhbmdlcz8gbiBjYXRjaCBfID0+IHB1cmUgbm9uZQogICAgICBsZXQgbGluZSA6PSBwb3MubWFwIChmdW4gciA9PiByLnJhbmdlLnBvcy5saW5lKQogICAgICBsZXQgZG9jIOKGkCB0cnkgZmluZERvY1N0cmluZz8gZW52IG4gY2F0Y2ggXyA9PiBwdXJlIG5vbmUKICAgICAgbGV0IHZhbCA6PSBjaS52YWx1ZT8gKGFsbG93T3BhcXVlIDo9IHRydWUpCiAgICAgIGxldCBqIDo9IEpzb24ubWtPYmogWwogICAgICAgICgibmFtZSIsIG4udG9TdHJpbmcpLCAoImtpbmQiLCBraW5kKSwgKCJtb2R1bGUiLCBtLnRvU3RyaW5nKSwKICAgICAgICAoImZpbGUiLCAobS50b1N0cmluZy5yZXBsYWNlICIuIiAiLyIpICsrICIubGVhbiIpLAogICAgICAgICgibGluZSIsIG1hdGNoIGxpbmUgd2l0aCB8IHNvbWUgbCA9PiB0b0pzb24gbCB8IG5vbmUgPT4gSnNvbi5udWxsKSwKICAgICAgICAoInR5cGUiLCAodHkucHJldHR5IDIwMCkpLAogICAgICAgICgiZG9jc3RyaW5nIiwgbWF0Y2ggZG9jIHdpdGggfCBzb21lIGQgPT4gSnNvbi5zdHIgZCB8IG5vbmUgPT4gSnNvbi5udWxsKSwKICAgICAgICAoInR5cGVfZGVwcyIsIG5hbWVzSnNvbiBjaS50eXBlKSwKICAgICAgICAoInZhbHVlX2RlcHMiLCBtYXRjaCB2YWwgd2l0aCB8IHNvbWUgdiA9PiBuYW1lc0pzb24gdiB8IG5vbmUgPT4gSnNvbi5hcnIgI1tdKSwKICAgICAgICAoImlzX3RoZW9yZW0iLCBKc29uLmJvb2wgKG1hdGNoIGNpIHdpdGggfCAudGhtSW5mbyBfID0+IHRydWUgfCBfID0+IGZhbHNlKSldCiAgICAgIGgucHV0U3RyTG4gai5jb21wcmVzcwogICAgICBjbnQgOj0gY250ICsgMQogICAgICBpZiBjbnQgJSAyMDAwMCA9PSAwIHRoZW4gSU8uZXByaW50bG4gcyEiZHVtcGVkIHtjbnR9IgogICAgY2F0Y2ggXyA9PiBlcnJzIDo9IGVycnMgKyAxCiAgaC5mbHVzaAogIElPLmVwcmludGxuIHMhIkRPTkUgZHVtcGVkPXtjbnR9IGVycm9ycz17ZXJyc30iCg=="))
    rc, s = run(f"DUMP_OUT={OUT}/decls.jsonl lake env lean DumpPhyslib.lean", cwd=P, timeout=3 * 3600, tailn=1500); sav("dump_stdout.txt", s[-20000:])
    if rc: fail("dump failed: " + s[-300:])
    run(f"gzip -6 {OUT}/decls.jsonl; ls -l {OUT}")
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
