import base64
from concurrent.futures import ThreadPoolExecutor
MOD = None
HEADER = ""
META = {}
ERR_FULL_MAX = 20000
FORBID = re.compile(r"\b(sorry|admit|axiom|import|elab|macro|run_cmd|unsafe|opaque|initialize|#eval|#print|#exit|native_decide)\b|^\s*end\b", re.M)
STD_AX = {"propext", "Classical.choice", "Quot.sound"}
def safe(s): return re.sub(r"[^A-Za-z0-9_]", "_", s)
def split_binder(st):
    """'(P : T) (h : A) : body' -> (binders, body); для обычного типа ('∀ ...') -> (None, st)."""
    st = st.strip()
    if not st or st[0] not in "({[⦃": return None, st
    d = 0
    for i, ch in enumerate(st):
        if ch in "({[⦃": d += 1
        elif ch in ")}]⦄": d -= 1
        elif ch == ":" and d == 0 and (i + 1 >= len(st) or st[i + 1] in " \n=") and not st[i:i+2] == ":=":
            return st[:i].strip(), st[i + 1:].strip()
    return None, st
def as_type(st):
    b, body = split_binder(st)
    return f"∀ {b}, {body}" if b else st
def build_src(t, name):
    h = t.get("header") or META.get("header") or ""
    HDR = h.replace("@@MOD@@", MOD or "").strip() + "\n\n" if h.strip() else ""
    task = t.get("task", "typecheck")
    st = t["statement"].strip()
    if task == "equiv":
        a, b = as_type(st), as_type(t["ref_statement"].strip())
        tac = "first\n    | exact Iff.rfl\n    | (constructor <;> intro h <;> simpa using h)\n    | aesop\n    | (constructor <;> intro h <;> intros <;> simp_all)"
        return HDR + f"theorem {name} : ({a}) ↔ ({b}) := by\n  {tac}\n"
    b, body = split_binder(st)
    head = f"theorem {name} {st}" if b else f"theorem {name} : {st}"
    if task == "typecheck": return HDR + f"{head} := by sorry\n"
    pr = t["proof"].strip()
    tail = f" := {pr[5:].strip()}\n" if pr.startswith("term:") else f" := by\n" + "\n".join("  " + l for l in pr.splitlines()) + "\n"
    return HDR + head + tail + f"\n#print axioms {name}\n"
def one(i, t):
    task = t.get("task", "typecheck"); name = f"t{i}_{safe(t.get('id', t.get('step_id', 'x')))}"
    r = {"id": t.get("id", t.get("step_id")), "task": task, "model": t.get("model", ""), "ok": False, "errors": [], "axioms": None}
    texts = [t.get("statement", ""), t.get("proof", ""), t.get("ref_statement", "")]
    if not t.get("statement", "").strip(): r["errors"] = ["empty statement"]; return r
    if any(FORBID.search(x) for x in texts): r["errors"] = ["rejected: forbidden token"]; return r
    fn = f"cands/{name}.lean"; open(f"{P}/{fn}", "w").write(build_src(t, name))
    t0 = time.time(); rc, s = run(f"lake env lean {fn}", cwd=P, timeout=600, tailn=120); r["t"] = round(time.time() - t0)
    r["rc"] = rc
    lines = s.splitlines(); errs = [l for l in lines if re.search(r"\berror\b", l)]
    sorry = any("sorry" in l and "declaration" in l for l in lines)
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", s)
    if ax: r["axioms"] = [a.strip() for a in ax.group(1).split(",") if a.strip()]
    if task == "typecheck": r["ok"] = rc == 0 and not errs
    elif task == "equiv": r["ok"] = rc == 0 and not errs and not sorry
    else: r["ok"] = rc == 0 and not errs and not sorry and (r["axioms"] is None or set(r["axioms"]) <= STD_AX)
    if not r["ok"]:
        r["errors"] = [l.strip()[:260] for l in lines if l.strip()][:8]
        r["errors_full"] = s[:ERR_FULL_MAX]
    return r
def safe_one(i, t):
    try: return one(i, t)
    except BaseException:
        return {"id": t.get("id", t.get("step_id")), "task": t.get("task", "typecheck"), "model": t.get("model", ""), "ok": False, "errors": ["kernel exception"], "errors_full": traceback.format_exc()[-4000:], "axioms": None}

global_decl = 0
try:
    DATA = json.loads(base64.b64decode("@@FILE:../provenance/replay_16/repair_p08/direct_sum/run_p08/tasks.json@@").decode())
    META = DATA["meta"]; tasks = DATA["tasks"]
    log(f"tasks={len(tasks)} sha={META.get('tasks_sha256','?')[:12]}")
    trest = restore(); log(f"restored in {trest:.0f}s")
    mf = META.get("module_file")
    if mf:
        _rc, _f = run(f"cd {P} && find . -path ./.lake -prune -o -name {mf} -print" + (f" | grep {META['path_hint']}" if META.get("path_hint") else "") + " | head -3")
        _f = [x for x in _f.splitlines() if x.strip().endswith(mf)]
        if not _f: fail(f"module file {mf} not found in checkout")
        MOD = _f[0].strip().lstrip("./").replace("/", ".")[:-5]
        log("MOD=" + MOD)
    targets = [x.replace("@@MOD@@", MOD or "") for x in META.get("build_targets", [])]
    if targets:
        t = time.time(); rc, s = run("lake build " + " ".join(targets), cwd=P, timeout=3000); tbuild = time.time() - t
        if rc: fail("lake build after restore failed: " + s[-300:])
    else: tbuild = 0
    os.makedirs(f"{P}/cands", exist_ok=True); tc = time.time()
    with ThreadPoolExecutor(max(1, min(4, os.cpu_count() or 1))) as ex: results = list(ex.map(lambda it: safe_one(*it), enumerate(tasks)))
    sav("results.json", json.dumps(results, ensure_ascii=False, indent=1))
    sav("stats.json", json.dumps(dict(t_restore=trest, t_build=tbuild, t_tasks=time.time() - tc, t_total=time.time() - T0, n=len(results), ok=sum(r["ok"] for r in results), tasks_sha256=META.get("tasks_sha256"))))
    log("DONE"); print("DONE", sum(r["ok"] for r in results), "/", len(results), flush=True)
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-500:])
