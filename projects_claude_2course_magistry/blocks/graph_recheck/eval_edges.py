#!/usr/bin/env python3
"""Лексические рёбра PhysKG v3 против зависимостей элаборированного Lean (дамп того же коммита 89365c8). Только stdlib.
Эталон: константы в типе (type_deps) и в теле (value_deps). Это «что упомянуто после элаборации», не «математически необходимо»."""
import json, gzip, random, collections, pathlib
H = pathlib.Path(__file__).resolve().parent; V = pathlib.Path('/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2')
G = json.load(open(V.parents[2] / "external/physkg_v3/out/graph.json"))
D = [json.loads(l) for l in gzip.open(V / "dataset/decls_physlib_89365c8.jsonl.gz", "rt")]
by_name = {d["name"]: d for d in D}; by_pos = collections.defaultdict(list)
for d in D: by_pos[(d["module"], d.get("line"))].append(d["name"])
match = {}
for n in G["nodes"]:
    full = f"{n['namespace']}.{n['name']}" if n["namespace"] else n["name"]
    d = by_name.get(full)
    if d and d["module"] == n["module"]: match[n["id"]] = full
    else:
        c = [x for x in by_pos.get((n["module"], n["line"]), []) if x == n["name"] or x.endswith("." + n["name"])]
        if len(c) == 1: match[n["id"]] = c[0]
S = set(match.values())
inst = {d["name"] for d in D if d["kind"] == "instance"}
lex = collections.defaultdict(set)
for e in G["edges"]:
    if e["src"] in match and e["dst"] in match and match[e["src"]] != match[e["dst"]]: lex[(match[e["src"]], e["role"])].add(match[e["dst"]])
ROLE = {"usesInType": "type_deps", "usesInValue": "value_deps"}
def score(role, drop_inst=False):
    per = collections.defaultdict(lambda: [0, 0, 0])  # по модулям: tp, lex, lean
    for s in S:
        gold = {x for x in (by_name[s].get(ROLE[role]) or []) if x in S and x != s}
        pred = lex.get((s, role), set())
        if drop_inst: gold -= inst; pred = pred - inst
        c = per[by_name[s]["module"]]; c[0] += len(gold & pred); c[1] += len(pred); c[2] += len(gold)
    rows = list(per.values()); rng = random.Random(20261204)
    def pr(rs):
        tp, p, g = map(sum, zip(*rs)); return tp / p, tp / g
    boots = [pr([rng.choice(rows) for _ in rows]) for _ in range(500)]
    ci = lambda i: [round(sorted(b[i] for b in boots)[k], 3) for k in (12, 487)]
    tp, p, g = map(sum, zip(*rows)); P, R = tp / p, tp / g
    return {"tp": tp, "lexical_edges": p, "lean_edges": g, "precision": round(P, 3), "precision_ci95": ci(0), "recall": round(R, 3), "recall_ci95": ci(1), "f1": round(2 * P * R / (P + R), 3)}
# «любая роль»: подтверждено ли лексическое ребро зависимостью хоть где-то
tp_any = tot = 0
for (s, role), ts in lex.items():
    gold = set(by_name[s].get("type_deps") or []) | set(by_name[s].get("value_deps") or [])
    tp_any += len(ts & gold); tot += len(ts)
all_deps = in_graph = 0; roots = collections.Counter()
for s in S:
    for x in set(by_name[s].get("type_deps") or []) | set(by_name[s].get("value_deps") or []):
        if x == s: continue
        all_deps += 1; in_graph += x in S
out = {"graph_nodes": len(G["nodes"]), "graph_edges": len(G["edges"]), "matched_nodes": len(match), "dump_decls": len(D),
       "usesInType": score("usesInType"), "usesInValue": score("usesInValue"),
       "usesInType_no_instances": score("usesInType", True), "usesInValue_no_instances": score("usesInValue", True),
       "precision_any_role": round(tp_any / tot, 3), "lean_deps_total": all_deps, "share_of_lean_deps_pointing_to_graph_nodes": round(in_graph / all_deps, 3)}
# контрольный пример из ответа автора графа
t = "ClassicalMechanics.HarmonicOscillator.energy_conservation_of_equationOfMotion"
if t in S:
    gold = set(by_name[t]["type_deps"]) | set(by_name[t]["value_deps"]); pred = lex.get((t, "usesInType"), set()) | lex.get((t, "usesInValue"), set())
    out["control"] = {"lexical": sorted(pred), "lean_total": len(gold), "lean_in_graph": len(gold & S), "missed_in_graph": sorted((gold & S) - pred)[:20], "unconfirmed": sorted(pred - gold)}
(H / "edges_results.json").write_text(json.dumps(out, ensure_ascii=False, indent=1)); print(json.dumps(out, ensure_ascii=False, indent=1))
