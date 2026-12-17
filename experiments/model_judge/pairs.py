#!/usr/bin/env python3
"""B1-подготовка: пары «docstring ↔ тип теоремы PhysLib» и порчи кодом. Без LLM и Lean.
build: python3 pairs.py <дамп Mathlib+PhysLib ([kaggle-user-3]/lean-cache-dump, PhysLib 6231fbb)> -> out/pairs.json
Порчи НЕ проверены: часть не пройдёт typecheck или не изменит смысл; для замены хранятся все кандидаты."""
import sys, gzip, json, re, random, hashlib, pathlib, collections
H = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(H.parents[3] / "tools"))
import las_oracles as O
SEED = 20261203
BAD = re.compile(r"todo|auxiliary|helper|lemma for|used (in|to)|see ", re.I)

def keep(d):
    doc = d.get("docstring") or ""
    return bool(d["module"].startswith("Physlib") and d["is_theorem"] and len(doc.split()) >= 12 and len(d["type"]) <= 400 and not BAD.search(doc))

def split_of(file):
    """деление по ФАЙЛАМ: ~20 % файлов в dev, остальные test; не зависит от выборки."""
    return "dev" if int(hashlib.sha256(file.encode()).hexdigest(), 16) % 5 == 0 else "test"

def extra_mutants(s):
    """iff -> →, → -> iff (последняя стрелка верхнего уровня), отбрасывание конъюнкта, удаление посылки-биндера."""
    out = []
    btxt, body, _ = O.split_binders(s); head = s[:len(s) - len(body)]
    for sym, new, kind in (("↔", "→", "iff_to_imp"), ("→", "↔", "imp_to_iff"), ("∧", None, "drop_conjunct")):
        parts = O.split_top(body, sym)
        if kind == "iff_to_imp" and len(parts) == 2: out.append((head + f"{parts[0].strip()} → {parts[1].strip()}", kind))
        if kind == "imp_to_iff" and len(parts) == 2 and "↔" not in body: out.append((head + f"{parts[0].strip()} ↔ {parts[1].strip()}", kind))
        if kind == "drop_conjunct" and len(parts) >= 2 and len(O.split_top(body, "→")) == 1 and len(O.split_top(body, "↔")) == 1:
            out.append((head + parts[0].strip(), kind))
    for m in re.finditer(r"\((h[\w'₀-₉]*) : ((?:[^()]|\((?:[^()]|\([^()]*\))*\))+)\) ?", s):
        rest = s[:m.start()] + s[m.end():]
        if not re.search(rf"(?<![\w']){re.escape(m.group(1))}(?![\w'])", rest):
            out.append((re.sub(r"∀ ?, ", "", rest), "drop_binder_hyp"))
    return [{"mutant": t, "kind": k} for t, k in out if t != s]

def mutants(s):
    seen, res = {s}, []
    for m in extra_mutants(s) + [{"mutant": m["mutant"], "kind": m["kind"]} for m in O.mutate(s)]:
        if m["mutant"] not in seen: seen.add(m["mutant"]); res.append(m)
    return res

def select(decls, n_test=100, n_dev=20):
    rng = random.Random(SEED)
    pool = sorted((d for d in decls if keep(d)), key=lambda d: d["name"]); rng.shuffle(pool)
    used = collections.Counter(); per_file = collections.Counter(); out = []; need = {"test": n_test, "dev": n_dev}
    for d in pool:
        sp = split_of(d["file"])
        if need[sp] == 0 or per_file[d["file"]] >= 3: continue
        ms = mutants(d["type"])
        if not ms: continue
        kinds = sorted(sorted({m["kind"] for m in ms}), key=lambda k: (used[(sp, k)], rng.random()))
        ch = rng.choice([m for m in ms if m["kind"] == kinds[0]])
        used[(sp, ch["kind"])] += 1; per_file[d["file"]] += 1; need[sp] -= 1
        out.append({"name": d["name"], "file": d["file"], "split": sp, "docstring": d["docstring"].strip(), "original": d["type"],
                    "mutant": ch["mutant"], "mutation": ch["kind"], "spare": [m for m in ms if m != ch]})
    return out, need

if __name__ == "__main__":
    out, need = select([json.loads(l) for l in gzip.open(sys.argv[1], "rt")])
    meta = {"seed": SEED, "dump_sha256": hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest(), "shortfall": need,
            "counts": {sp: dict(collections.Counter(p["mutation"] for p in out if p["split"] == sp)) for sp in ("dev", "test")}}
    (H / "out/pairs.json").write_text(json.dumps({"meta": meta, "pairs": out}, ensure_ascii=False, indent=1))
    print(len(out), need, meta["counts"])
