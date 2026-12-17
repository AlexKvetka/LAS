#!/usr/bin/env python3
"""Usage: run_e2.py candidates.json outdir  -- embeds candidates, pushes kernel to [kaggle-user-3] (CPU), ONE blocking wait, pulls output.
Fail-fast: prints a single REASON line on failure and writes error.txt in outdir."""
import json, base64, os, subprocess, sys, time, shutil, pathlib
HERE = pathlib.Path(__file__).resolve().parent
KB = os.path.expanduser("~/.venvs/kaggle-cli/bin/kaggle")
def _tok():  # token of account [kaggle-user-3] ("[kaggle-user-1]" in ~/.env); never printed. ~/.kaggle_[kaggle-user-1] dir is NOT used: it resolves to [kaggle-user-2].
    for l in open(os.path.expanduser("~/.env")):
        if l.startswith("api_token_[kaggle-user-1]_kaggle="): return l.split("=", 1)[1].strip().strip("'\"")
    sys.exit("REASON: preflight: api_token_[kaggle-user-1]_kaggle not in ~/.env")
ENV = dict(os.environ, KAGGLE_API_TOKEN=_tok()); ENV.pop("KAGGLE_CONFIG_DIR", None)
REF = "[kaggle-user-3]/e2-lean-typecheck"
def die(msg, out):
    pathlib.Path(out).mkdir(parents=True, exist_ok=True); (pathlib.Path(out)/"error.txt").write_text(msg)
    print("REASON:", msg.replace("\n", " ")[:400]); sys.exit(1)
def sh(args, **kw): return subprocess.run(args, env=ENV, capture_output=True, text=True, **kw)
def main(cj, out):
    try:
        cands = json.load(open(cj)); assert isinstance(cands, list) and cands
        for c in cands: assert {"step_id", "model", "lean_statement"} <= set(c)
    except Exception as e: die(f"preflight: bad candidates.json: {e}", out)
    r = sh([KB, "kernels", "list", "--mine", "--page-size", "3"])
    if r.returncode: die("preflight: kaggle auth/API failed: " + (r.stdout+r.stderr)[-200:], out)
    if "[kaggle-user-3]" not in r.stdout: die("preflight: token is not account [kaggle-user-3]", out)
    r = sh([KB, "kernels", "status", REF])
    if "RUNNING" in r.stdout or "QUEUED" in r.stdout: die("preflight: previous e2 kernel still running on account", out)
    build = pathlib.Path(out) / "_push"; shutil.rmtree(build, ignore_errors=True); build.mkdir(parents=True)
    src = (HERE/"kernel_script.py").read_text().replace("@@CANDS_B64@@", base64.b64encode(json.dumps(cands).encode()).decode())
    (build/"kernel_script.py").write_text(src); shutil.copy(HERE/"kernel-metadata.json", build/"kernel-metadata.json")
    r = sh([KB, "kernels", "push", "-p", str(build)])
    if r.returncode: die("push failed: " + (r.stdout+r.stderr)[-300:], out)
    # single blocking wait (sleep loop with long period; no output polling)
    t0 = time.time()
    while time.time()-t0 < 5400:
        time.sleep(120)
        st = sh([KB, "kernels", "status", REF]).stdout
        if any(k in st for k in ("COMPLETE", "ERROR", "CANCEL")): break
    else: die("timeout waiting for kernel", out)
    sh([KB, "kernels", "output", REF, "-p", out])
    res = next(pathlib.Path(out).rglob("results.json"), pathlib.Path(out)/"results.json")
    if res.exists(): print("OK", res); return
    # parse Kaggle log (JSON array of {stream_name,time,data}) for REASON
    reason = "no results.json; status=" + st.strip()[:100]
    for lg in pathlib.Path(out).glob("*.log"):
        try:
            arr = json.loads(lg.read_text()); txt = "".join(x.get("data", "") for x in arr)
            for l in txt.splitlines():
                if l.startswith("REASON:"): reason = l; break
        except Exception: pass
    die(reason, out)
if __name__ == "__main__": main(sys.argv[1], sys.argv[2])
