# D3/D4: round-trip типов PhysLib, порчи, typecheck порч и проверка «смысл не изменился» (h:orig ⊢ mut и обратно).
import base64, gzip, random
from concurrent.futures import ThreadPoolExecutor
A = "/tmp/w1/w2/w3/w4/w5"; os.makedirs(A, exist_ok=True)
for n, b in (("pairs.py", "@@FILE:../article_plan_2026_12/pairs.py@@"), ("las_oracles.py", "@@FILE:../../../../tools/las_oracles.py@@")):
    open(f"{A}/{n}", "wb").write(base64.b64decode(b))
C = json.loads(gzip.decompress(base64.b64decode("@@FILE:../article_plan_2026_12/data/candidates.json.gz@@")))
PP = '''import Lean
import Physlib
open Lean Meta
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option pp.numericTypes true
set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let names := (← IO.FS.readFile "las_names.txt").splitOn "\\n"
  let env ← getEnv
  let h ← IO.FS.Handle.mk "las_pp2.jsonl" .write
  for s in names do
    match env.find? s.toName with
    | some ci =>
      let t ← ppExpr ci.type
      h.putStrLn (Json.mkObj [("name", Json.str s), ("type", Json.str (t.pretty 100))]).compress
    | none => pure ()
  h.flush
'''

def opens(file):
    try: s = open(f"{P}/{file}", encoding="utf-8").read()
    except OSError: return []
    return [l.strip() for l in s.splitlines() if re.match(r"^open (scoped )?[^\n(]*$", l) and not l.rstrip().endswith(" in")]

def block(c, decls):
    """-> (строки, [(номер строки начала, конца, ключ)]) относительно начала блока."""
    ns = c["name"].rsplit(".", 1)[0] if "." in c["name"] else None
    L = ["noncomputable section"] + ([f"namespace {ns}"] if ns else []) + opens(c["file"])
    spans = []
    for key, text in decls:
        d = ["set_option autoImplicit false in", "set_option maxHeartbeats 40000 in"] + text.split("\n")
        spans.append((len(L), len(L) + len(d), key)); L += d
    L += ([f"end {ns}"] if ns else []) + ["end"]
    return L, spans

def check_file(idx, blocks):
    lines = ["import Physlib", "set_option linter.all false", "universe u u_1 u_2 u_3 u_4 u_5 v w"]; spans = []
    for b, sp in blocks:
        off = len(lines) + 1
        spans += [(off + a, off + z - 1, k) for a, z, k in sp]; lines += b
    sentinel = len(lines) + 1; lines.append("theorem las_sentinel_x : False := trivial")
    fn = f"LasChk{idx}.lean"
    open(f"{P}/{fn}", "w").write("\n".join(lines) + "\n")
    p = subprocess.run(f"lake env lean -DmaxErrors=1000000 --json {fn} > las_{idx}.out 2>&1", shell=True, cwd=P, env=ENV, timeout=3 * 3600, executable="/bin/bash")
    errs = {}; seen_json = 0; saw = False
    for l in open(f"{P}/las_{idx}.out", encoding="utf-8", errors="replace"):
        try: m = json.loads(l)
        except ValueError: continue
        seen_json += 1
        if m.get("severity") != "error": continue
        ln = m["pos"]["line"]
        saw = saw or ln == sentinel
        for a, z, k in spans:
            if a <= ln <= z: errs.setdefault(k, str(m.get("data"))[:160])
    if not saw: fail(f"chunk {idx}: sentinel error missing (message cap or crash), messages={seen_json}: " + open(f"{P}/las_{idx}.out").read()[-500:])
    log(f"chunk {idx} rc={p.returncode} decls={len(spans)} messages={seen_json} failed={len(errs)}")
    if p.returncode not in (0, 1) or (p.returncode == 1 and not seen_json): fail(f"lean crashed on chunk {idx} rc={p.returncode}: " + open(f"{P}/las_{idx}.out").read()[-400:])
    return {k: errs.get(k) for _, _, k in spans}

def check_all(tag, blocks, size):
    chunks = [blocks[i:i + size] for i in range(0, len(blocks), size)]
    res = {}
    with ThreadPoolExecutor(3) as ex:
        for r in ex.map(lambda t: check_file(f"{tag}{t[0]}", t[1]), enumerate(chunks)): res.update(r)
    return res

TAC = ("first\n    | exact h\n    | (intros; exact h)\n    | (intros; apply h <;> assumption)\n"
       "    | (intros; symm; apply h <;> assumption)\n    | (simpa only using h)\n    | (intros; apply le_of_lt; apply h <;> assumption)")
try:
    t = restore(); log(f"restored in {t:.0f}s")
    rc, s = run("git rev-parse HEAD", cwd=P); log(s)
    if os.environ.get("LAS_LIMIT"): C = C[:int(os.environ["LAS_LIMIT"])]
    open(f"{P}/las_names.txt", "w").write("\n".join(c["name"] for c in C))
    open(f"{P}/LasPP.lean", "w").write(PP)
    rc, s = run("lake env lean LasPP.lean", cwd=P, timeout=3600, tailn=1500)
    pp2 = {}
    if os.path.exists(f"{P}/las_pp2.jsonl"):
        pp2 = {j["name"]: j["type"] for j in map(json.loads, open(f"{P}/las_pp2.jsonl"))}
    log(f"pp2 {len(pp2)}; rc={rc}")
    # проход A: какая запись типа элаборируется обратно в тот же тип
    blocks = []
    for i, c in enumerate(C):
        vs = [("a", c["type"])] + ([("b", pp2[c["name"]])] if c["name"] in pp2 else [])
        blocks.append(block(c, [(f"rt|{i}|{v}", f"theorem las_rt_{i}_{v} : {t} := @_root_.{c['name']}") for v, t in vs]))
    ra = check_all("A", blocks, 250)
    good = {}
    for i, c in enumerate(C):
        for v in ("a", "b"):
            k = f"rt|{i}|{v}"
            if k in ra and ra[k] is None:
                good[i] = c["type"] if v == "a" else pp2[c["name"]]; break
    log(f"roundtrip ok {len(good)}/{len(C)}")
    sav("roundtrip.json", json.dumps({"ok": len(good), "n": len(C), "variant_b_only": sum(ra.get(f'rt|{i}|a') is not None for i in good),
        "sample_errors": [e for e in ra.values() if e][:40]}, ensure_ascii=False))
    sys.path.insert(0, A); os.chdir(A); import pairs as PM
    ids = sorted(good); random.Random(20261203).shuffle(ids); ids = ids[:700]
    muts = {}; blocks = []
    for i in ids:
        c, orig = C[i], good[i]
        ms = PM.mutants(orig); r = random.Random(i); r.shuffle(ms)
        seen = set(); pick = []
        for m in sorted(ms, key=lambda m: m["kind"]):
            if m["kind"] not in seen: seen.add(m["kind"]); pick.append(m)
        pick = r.sample(pick, min(6, len(pick))); muts[i] = pick
        decls = []
        for k, m in enumerate(pick):
            mt = m["mutant"]
            decls += [(f"tc|{i}|{k}", f"def las_tc_{i}_{k} : Prop :=\n  {mt}"),
                      (f"fw|{i}|{k}", f"theorem las_fw_{i}_{k} (h : {orig}) :\n    {mt} := by\n  {TAC}"),
                      (f"bw|{i}|{k}", f"theorem las_bw_{i}_{k} (h : {mt}) :\n    {orig} := by\n  {TAC}"),
                      (f"ng|{i}|{k}", f"theorem las_ng_{i}_{k} :\n    ¬ ({mt}) := by\n  first\n    | (intro h; simp at h)\n    | (intro h; norm_num at h)\n    | (simp; done)")]
        if decls: blocks.append(block(c, decls))
    rb = check_all("B", blocks, 60)
    out = []
    for i in ids:
        rows = [dict(m, typechecks=rb.get(f"tc|{i}|{k}") is None, orig_implies_mut=rb.get(f"fw|{i}|{k}") is None,
                     mut_implies_orig=rb.get(f"bw|{i}|{k}") is None, refuted=rb.get(f"ng|{i}|{k}") is None,
                     tc_error=rb.get(f"tc|{i}|{k}")) for k, m in enumerate(muts[i])]
        out.append({"name": C[i]["name"], "file": C[i]["file"], "docstring": C[i]["docstring"], "original": good[i], "mutants": rows})
    sav("results.json", json.dumps(out, ensure_ascii=False))
    M = [m for p in out for m in p["mutants"]]
    sav("stats.json", json.dumps({"theorems": len(out), "mutants": len(M), "typechecks": sum(m["typechecks"] for m in M),
        "equivalent": sum(m["typechecks"] and m["orig_implies_mut"] and m["mut_implies_orig"] for m in M),
        "refuted": sum(m["typechecks"] and m["refuted"] for m in M)}))
    log("DONE")
except SystemExit: raise
except Exception: fail("exception: " + traceback.format_exc()[-800:])
