#!/usr/bin/env python3
"""Кэш (tools/las_cache.py) -> только промахи в Kaggle (lean_cache/push.py, один блокирующий запуск) -> results_all.json."""
import json, subprocess, sys, pathlib, tempfile, hashlib
H = pathlib.Path("/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2"); S = H/"synth"
CACHE = "/home/arapus/claude_2course_magistry/tools/las_cache.py"
tasks = json.load(open(S/"tasks_all.json")); res = {}; miss = []
def key(t):
    f = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False); f.write(json.dumps({k: t.get(k) for k in ("task","statement","proof","header","ref_statement")}, ensure_ascii=False, sort_keys=True)); f.close()
    return subprocess.check_output(["python3", CACHE, "key", "--stage", "synth-lean", "--input-file", f.name, "--model", "claude", "--prompt-v", "synth1", "--env", "physlib6231fbb+lean-cache-build"], text=True).strip()
for t in tasks:
    t["_key"] = key(t); r = subprocess.run(["python3", CACHE, "get", t["_key"]], capture_output=True, text=True)
    if r.returncode == 0: res[t["id"]] = json.loads(r.stdout)
    else: miss.append(t)
print("cache hits", len(res), "misses", len(miss))
if miss:
    json.dump([{k: v for k, v in t.items() if k != "_key"} for t in miss], open(S/"harness_synth/tasks_run.json", "w"), ensure_ascii=False)
    out = S/"out_run"; 
    r = subprocess.run(["python3", str(H/"lean_cache/push.py"), str(S/"harness_synth"), str(out), "results.json"], capture_output=True, text=True)
    print((r.stdout + r.stderr)[-600:])
    rf = next(out.rglob("results.json"), None)
    if not rf: sys.exit("REASON: no results.json: " + (r.stdout + r.stderr)[-300:])
    for x in json.load(open(rf)):
        t = next(t for t in miss if t["id"] == x["id"]); res[x["id"]] = x
        tf = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False); json.dump(x, tf, ensure_ascii=False); tf.close()
        subprocess.run(["python3", CACHE, "put", t["_key"], "--result-file", tf.name, "--meta", json.dumps({"stage": "synth", "id": x["id"]})], check=True)
json.dump(res, open(S/"results_all.json", "w"), ensure_ascii=False, indent=1)
print("saved", len(res))
