# typecheck переводов опыта context_exp: каждый в своём файле; sorry разрешён, ошибки = не прошёл.
import base64
from concurrent.futures import ThreadPoolExecutor
T = json.loads(base64.b64decode("@@FILE:../context_exp/data/tc_tasks.json@@"))
def one(i_t):
    i, t = i_t; src = t["lean"].replace("\r", "")
    body = "\n".join(l for l in src.split("\n") if not l.startswith("import "))
    fn = f"LasCtx{i}.lean"
    open(f"{P}/{fn}", "w").write("import Mathlib\nimport Physlib\nset_option autoImplicit false\n" + body + "\n")
    p = subprocess.run(f"lake env lean {fn}", shell=True, cwd=P, env=ENV, capture_output=True, text=True, timeout=1800, executable="/bin/bash")
    out = (p.stdout or "") + (p.stderr or "")
    bad = [w for w in ("def ", "axiom ", "structure ") if re.search(r"(^|\n)\s*(noncomputable\s+)?" + w, body)]
    log(f"{t['id']} rc={p.returncode}")
    return {"id": t["id"], "ok": p.returncode == 0 and not bad, "rc": p.returncode, "forbidden": bad, "out": out[:800]}
try:
    t = restore(); log(f"restored in {t:.0f}s")
    rc, s = run("git rev-parse HEAD", cwd=P); log(s)
    with ThreadPoolExecutor(3) as ex: res = list(ex.map(one, enumerate(T)))
    sav("results.json", json.dumps(res, ensure_ascii=False)); log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-800:])
