#!/usr/bin/env python3
"""build_set.py <results.json из ядра las-judge-tc> -> data/p_{dev,test}_{items,key}.json, data/p_meta.json (DECISIONS п.1-2)."""
import sys, json, random, collections, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import pairs as P
def build(results, n_test=100, n_dev=20, seed=20261203):
    rng = random.Random(seed); res = sorted(results, key=lambda r: r["name"]); rng.shuffle(res)
    used = collections.Counter(); per_file = collections.Counter(); out = []; need = {"test": n_test, "dev": n_dev}
    for r in res:
        sp = P.split_of(r["file"])
        ok = [m for m in r["mutants"] if m["typechecks"] and not (m["orig_implies_mut"] and m["mut_implies_orig"])]
        if not need[sp] or per_file[r["file"]] >= 3 or not ok: continue
        k = min(sorted({m["kind"] for m in ok}), key=lambda k: (used[(sp, k)], rng.random()))
        m = rng.choice([m for m in ok if m["kind"] == k])
        used[(sp, k)] += 1; per_file[r["file"]] += 1; need[sp] -= 1
        out.append({"split": sp, "name": r["name"], "file": r["file"], "text": r["docstring"].strip(), "original": r["original"], "mutant": m["mutant"], "kind": m["kind"]})
    return out, need
if __name__ == "__main__":
    H = pathlib.Path(__file__).resolve().parent
    out, need = build(json.load(open(sys.argv[1])))
    for sp in ("dev", "test"):
        items, key = [], {}
        for j, p in enumerate(x for x in out if x["split"] == sp):
            for lab, lean in ((True, p["original"]), (False, p["mutant"])):
                i = f"{sp}-{j}-{'o' if lab else 'm'}"; items.append({"id": i, "text": p["text"], "lean": lean}); key[i] = lab
        random.Random(1).shuffle(items)
        json.dump(items, open(H / f"data/p_{sp}_items.json", "w"), ensure_ascii=False); json.dump(key, open(H / f"data/p_{sp}_key.json", "w"))
    json.dump({"shortfall": need, "pairs": out}, open(H / "data/p_meta.json", "w"), ensure_ascii=False, indent=1)
    print(need, {sp: dict(collections.Counter(p["kind"] for p in out if p["split"] == sp)) for sp in ("dev", "test")})
