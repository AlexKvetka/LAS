#!/usr/bin/env python3
"""Метрики P-test: B0, обвинитель, M1; по видам порч; примеры. -> out/results_P.json"""
import json, collections, pathlib, metrics as M, m1
H = pathlib.Path(__file__).resolve().parent
key = json.load(open(H / "data/p_test_key.json")); meta = [p for p in json.load(open(H / "data/p_meta.json"))["pairs"] if p["split"] == "test"]
def load(f): return {r["id"]: r for r in map(json.loads, open(H / f))}
b0 = load("runs/p_test_b0.jsonl"); pr = load("runs/p_test_prosecutor.jsonl")
assert set(b0) == set(pr) == set(key)
V = {"B0": {i: r["verdict"] for i, r in b0.items()}, "prosecutor": {i: r["verdict"] for i, r in pr.items()}}
V["M1"] = {i: m1.combine(V["B0"][i], V["prosecutor"][i]) for i in key}
out = {"summary": {k: M.summary(v, key) for k, v in V.items()}, "paired_B0_M1": M.paired(V["B0"], V["M1"], key), "by_kind": {}}
for j, p in enumerate(meta):
    i = f"test-{j}-m"; d = out["by_kind"].setdefault(p["kind"], collections.Counter()); d["n"] += 1
    for k in V: d[k + "_accepted"] += V[k][i] == "yes"
cor = [i for i in key if not key[i]]
out["pairs_both_right"] = {k: sum(v[f"test-{j}-o"] == "yes" and v[f"test-{j}-m"] == "no" for j in range(len(meta))) for k, v in V.items()}
out["tokens"] = {"output": sum(r["usage"].get("output_tokens", 0) for d in (b0, pr) for r in d.values()),
                 "list_usd": round(sum(r["cost_usd_list"] or 0 for d in (b0, pr) for r in d.values()), 2),
                 "models": sorted({m for d in (b0, pr) for r in d.values() for m in r["models"]})}
(H / "out/results_P.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
print(json.dumps(out, ensure_ascii=False))
print("--- ложные принятия B0")
for j, p in enumerate(meta):
    i = f"test-{j}-m"
    if V["B0"][i] == "yes": print(p["kind"], "|", p["name"], "|", b0[i]["raw"].replace("\n", " ")[:170])
print("--- ложные отказы B0 (первые 8)")
n = 0
for j, p in enumerate(meta):
    i = f"test-{j}-o"
    if V["B0"][i] == "no" and n < 8: n += 1; print(p["name"], "|", b0[i]["raw"].replace("\n", " ")[:230])
