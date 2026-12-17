#!/usr/bin/env python3
"""B0: один запрос к Sonnet «соответствует ли Lean-утверждение тексту». Кэш по хэшу промпта, остановка по квоте.
python3 judge.py <items.json> <out.jsonl>   items: [{id, text, header, lean}] — метки судье не передаются."""
import sys, json, hashlib, subprocess, tempfile, time, pathlib
from concurrent.futures import ThreadPoolExecutor
SYSTEM = """You check whether a Lean 4 statement faithfully formalizes a natural-language statement.
"yes": the Lean statement expresses the same claim (differences of notation or equivalent reformulation are fine; extra assumptions that the text leaves implicit but are standard are fine).
"no": the meaning differs: a lost or added condition, weaker or stronger conclusion, wrong sign, constant, index, type, quantifier or connective.
"unsure": you cannot decide from the given material.
You see only the text and the Lean statement; do not assume the Lean statement is correct because it looks plausible. The Lean statement may be wrong even though it type-checks.
Reply with JSON only: {"verdict":"yes|no|unsure","reason":"<one sentence>"}"""
MODEL = "sonnet"; STOP_5H = 50

def prompt(it):
    h = f"Lean header:\n{it['header'][:1500]}\n\n" if it.get("header") else ""
    return f"Natural-language statement:\n{it['text'][:3000]}\n\n{h}Lean statement:\n{it['lean'][:3000]}"

def quota():
    try: return json.load(open("/tmp/statusline_debug.json"))["rate_limits"]["five_hour"]["used_percentage"]
    except Exception: return None

def call(system, user, cwd):
    p = subprocess.run(["claude", "-p", "--model", MODEL, "--tools", "", "--setting-sources", "", "--strict-mcp-config",
                        "--no-session-persistence", "--system-prompt", system, "--output-format", "json"],
                       input=user, capture_output=True, text=True, timeout=240, cwd=cwd)
    j = json.loads(p.stdout)
    if j.get("is_error"): raise RuntimeError(str(j.get("result"))[:200])
    return j["result"], j.get("usage", {}), j.get("total_cost_usd"), list(j.get("modelUsage", {}))

def parse(s):
    try: v = json.loads(s[s.index("{"):s.rindex("}") + 1])["verdict"]
    except Exception: return "parse_error"
    return v if v in ("yes", "no", "unsure") else "parse_error"

def run(items, out, system=SYSTEM, workers=4):
    out = pathlib.Path(out); done = {}
    if out.exists(): done = {r["key"]: r for r in map(json.loads, out.read_text().splitlines())}
    key = lambda it: hashlib.sha256((MODEL + system + prompt(it)).encode()).hexdigest()[:20]
    todo = [it for it in items if key(it) not in done]
    cwd = tempfile.mkdtemp(); errors = []
    def one(it):
        q = quota()
        if q is not None and q >= STOP_5H: return None
        try: res, usage, cost, models = call(system, prompt(it), cwd)
        except Exception as e: errors.append(str(e)[:200]); return None
        return {"key": key(it), "id": it["id"], "verdict": parse(res), "raw": res[:600], "usage": usage, "cost_usd_list": cost, "models": models}
    with out.open("a") as f, ThreadPoolExecutor(workers) as ex:
        for r in ex.map(one, todo):
            if r: f.write(json.dumps(r, ensure_ascii=False) + "\n"); f.flush(); done[r["key"]] = r
    res = {it["id"]: done[key(it)] for it in items if key(it) in done}
    print(f"items {len(items)} done {len(res)} errors {len(errors)} {errors[:2]} 5h={quota()}")
    return res

if __name__ == "__main__":
    run(json.load(open(sys.argv[1])), sys.argv[2])
