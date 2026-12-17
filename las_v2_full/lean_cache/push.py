#!/usr/bin/env python3
"""push.py <kernel_dir> <outdir> <file-pattern>: concat common.py+body.py -> kernel_script.py, push to [kaggle-user-3], ONE blocking wait, pull output files matching pattern. Prints one REASON line on failure."""
import re, os, subprocess, sys, time, json, pathlib, shutil
H = pathlib.Path(__file__).resolve().parent
KB = os.path.expanduser("~/.venvs/kaggle-cli/bin/kaggle")
def tok():
    for l in open(os.path.expanduser("~/.env")):
        if l.startswith("api_token_[kaggle-user-1]_kaggle="): return l.split("=",1)[1].strip().strip("'\"")
    sys.exit("REASON: no token")
ENV = dict(os.environ, KAGGLE_API_TOKEN=tok()); ENV.pop("KAGGLE_CONFIG_DIR", None)
def sh(a): return subprocess.run(a, env=ENV, capture_output=True, text=True)
kd, out, pat = pathlib.Path(sys.argv[1]).resolve(), sys.argv[2], sys.argv[3]
meta = json.load(open(kd/"kernel-metadata.json")); ref = meta["id"]
r = sh([KB,"kernels","list","--mine","--page-size","3"])
if "[kaggle-user-3]" not in r.stdout: sys.exit("REASON: token is not [kaggle-user-3]: "+(r.stdout+r.stderr)[-150:])
for k in ("e2-lean-typecheck","lean-cache-build","lean-cache-dump","lean-cache-warm","las-harness2","ellipticpde-build","quantuminfo-build"):
    st = sh([KB,"kernels","status","[kaggle-user-3]/"+k]).stdout
    if "RUNNING" in st or "QUEUED" in st: sys.exit(f"REASON: {k} still running")
b = kd/"_push"; shutil.rmtree(b, ignore_errors=True); b.mkdir()
import base64
src=(H/"common.py").read_text()+"\n"+(kd/"body.py").read_text()
src=re.sub(r"@@FILE:([^@]+)@@", lambda m: base64.b64encode((H/m.group(1)).read_bytes()).decode(), src)
(b/"kernel_script.py").write_text(src)
shutil.copy(kd/"kernel-metadata.json", b/"kernel-metadata.json")
r = sh([KB,"kernels","push","-p",str(b)])
print(r.stdout[-200:], r.stderr[-200:])
if r.returncode: sys.exit("REASON: push failed")
t0=time.time()
while time.time()-t0 < 3*3600:
    time.sleep(150)
    st = sh([KB,"kernels","status",ref]).stdout
    if any(k in st for k in ("COMPLETE","ERROR","CANCEL")): break
print("status", st.strip()[:120], f"elapsed {time.time()-t0:.0f}s")
os.makedirs(out, exist_ok=True)
r = sh([KB,"kernels","output",ref,"-p",out,"--file-pattern",pat])
print((r.stdout+r.stderr)[-300:])
