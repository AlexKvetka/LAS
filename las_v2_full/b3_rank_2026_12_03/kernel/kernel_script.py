"""B3: BM25 / эмбеддинги / RRF / reranker на корпусе Mathlib+PhysLib. LAS_STUB=1 — локальная проверка без моделей."""
import os, glob, gzip, json, math, re, collections, time
STUB = os.environ.get("LAS_STUB") == "1"
IN = os.environ.get("LAS_IN") or os.path.dirname(glob.glob("/kaggle/input/**/queries.json", recursive=True)[0])
OUT = os.environ.get("LAS_OUT", "/kaggle/working")
EMB, RER = "Qwen/Qwen3-Embedding-0.6B", "Qwen/Qwen3-Reranker-0.6B"
TOP = 200
t0 = time.time(); log = lambda m: print(f"[{time.time()-t0:.0f}s] {m}", flush=True)
cp = glob.glob(IN + "/corpus.jsonl*")[0]
op = gzip.open if cp.endswith(".gz") else open
C = [json.loads(l) for l in op(cp, "rt", encoding="utf-8")]
Q = json.load(open(IN + "/queries.json"))
names = [c["n"] for c in C]; N = len(C); log(f"corpus {N} queries {len(Q)}")
text = [f'{c["n"]}\n{c["d"]}\n{c["t"]}' for c in C]

def toks(s):  # как tools/las_search.py
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", s or "")
    return [t for t in re.split(r"[^A-Za-z0-9Ͱ-Ͽ∀-⋿]+", s.lower()) if t and len(t) > 1 or t in "φψ"]
qterms = {t for q in Q for t in toks(q["q"])}
post = collections.defaultdict(list); dl = [0] * N
for i, c in enumerate(C):
    w = collections.Counter()
    for t in toks(c["n"]): w[t] += 3
    for t in toks(c["d"]): w[t] += 1
    for t in toks(c["t"]): w[t] += 1
    dl[i] = sum(w.values())
    for t, f in w.items():
        if t in qterms: post[t].append((i, f))
avg = sum(dl) / N
def bm25(q):
    s = collections.defaultdict(float)
    for t in set(toks(q)):
        p = post.get(t)
        if not p: continue
        idf = math.log(1 + (N - len(p) + .5) / (len(p) + .5))
        for i, f in p: s[i] += idf * f * 2.5 / (f + 1.5 * (.25 + .75 * dl[i] / avg))
    return [i for i, _ in sorted(s.items(), key=lambda x: -x[1])[:1000]]
B = [bm25(q["q"]) for q in Q]; log("bm25 done")

INSTR = "Given a description of a mathematical or physics statement, retrieve the Lean 4 declarations needed to state or prove it"
qtext = [f"Instruct: {INSTR}\nQuery:{q['q']}" for q in Q]
if STUB:
    D = [b[:1000] for b in B]
    def rerank(pairs): return [-len(d) for _, d in pairs]
else:
    import torch, numpy as np
    from transformers import AutoModel, AutoModelForCausalLM, AutoTokenizer
    ng = torch.cuda.device_count(); log(f"gpus {ng} {torch.cuda.get_device_name(0)}")
    tok = AutoTokenizer.from_pretrained(EMB, padding_side="left")
    m = AutoModel.from_pretrained(EMB, torch_dtype=torch.float16).cuda().eval()
    class Pool(torch.nn.Module):
        def __init__(s, m): super().__init__(); s.m = m
        def forward(s, input_ids, attention_mask):
            h = s.m(input_ids=input_ids, attention_mask=attention_mask, use_cache=False).last_hidden_state[:, -1]
            return torch.nn.functional.normalize(h.float(), dim=-1)
    p = torch.nn.DataParallel(Pool(m)) if ng > 1 else Pool(m)
    @torch.inference_mode()
    def embed(xs, bs):
        order = sorted(range(len(xs)), key=lambda i: len(xs[i])); out = np.zeros((len(xs), m.config.hidden_size), dtype=np.float16)
        for k in range(0, len(xs), bs):
            ids = order[k:k + bs]
            e = tok([xs[i] for i in ids], padding=True, truncation=True, max_length=256, return_tensors="pt").to("cuda")
            out[ids] = p(e["input_ids"], e["attention_mask"]).cpu().numpy()
            if (k // bs) % 200 == 0: log(f"embedded {k}/{len(xs)}")
        return out
    E_ = embed(text, 128 * max(1, ng)); E_q = embed(qtext, 64); log("embeddings done")
    Et = torch.from_numpy(E_).cuda().half(); D = []
    for k in range(0, len(Q), 64):
        sim = torch.from_numpy(E_q[k:k + 64]).cuda().half() @ Et.T
        D += sim.float().topk(1000, dim=1).indices.cpu().tolist()
    del Et, E_, m, p; torch.cuda.empty_cache()
    rt = AutoTokenizer.from_pretrained(RER, padding_side="left")
    rm = AutoModelForCausalLM.from_pretrained(RER, torch_dtype=torch.float16).cuda().eval()
    yes, no = rt.convert_tokens_to_ids("yes"), rt.convert_tokens_to_ids("no")
    pre = rt.encode('<|im_start|>system\nJudge whether the Document meets the requirements based on the Query and the Instruct provided. Note that the answer can only be "yes" or "no".<|im_end|>\n<|im_start|>user\n', add_special_tokens=False)
    suf = rt.encode("<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n", add_special_tokens=False)
    @torch.inference_mode()
    def rerank(pairs, bs=64):
        out = []
        for k in range(0, len(pairs), bs):
            s = [f"<Instruct>: {INSTR}\n<Query>: {q[:1500]}\n<Document>: {d}" for q, d in pairs[k:k + bs]]
            ids = [pre + x + suf for x in rt(s, truncation=True, max_length=512, add_special_tokens=False)["input_ids"]]
            e = rt.pad({"input_ids": ids}, padding=True, return_tensors="pt").to("cuda")
            z = rm(**e, use_cache=False, logits_to_keep=1).logits[:, -1]
            out += (z[:, yes] - z[:, no]).float().cpu().tolist()
        return out

def rrf(a, b):
    s = collections.defaultdict(float)
    for L in (a, b):
        for r, i in enumerate(L): s[i] += 1 / (60 + r + 1)
    return [i for i, _ in sorted(s.items(), key=lambda x: (-x[1], x[0]))]
runs = []
for k, q in enumerate(Q):
    drop = lambda L: [i for i in L if names[i] != q["drop"]]
    r = {"bm25": drop(B[k]), "dense": drop(D[k])}
    r["rrf"] = rrf(r["bm25"], r["dense"])
    head = r["rrf"][:TOP]
    sc = rerank([(q["q"], text[i]) for i in head])
    r["rerank"] = [i for _, i in sorted(zip(sc, head), key=lambda x: -x[0])]
    runs.append(r)
    if k % 50 == 0: log(f"reranked {k}/{len(Q)}")

rows, detail = collections.defaultdict(lambda: collections.defaultdict(list)), []
for q, r in zip(Q, runs):
    d = {"set": q["set"], "q": q["q"], "gold": q["gold"], "methods": {}}
    for meth, L in r.items():
        pos = {names[i]: n + 1 for n, i in enumerate(L)}
        ranks = [pos.get(g) for g in q["gold"]]
        for k in (10, 50, 200):
            hit = sum(1 for x in ranks if x and x <= k)
            rows[(q["set"], meth)][f"recall@{k}"].append(hit / len(ranks)); rows[(q["set"], meth)][f"all@{k}"].append(hit == len(ranks))
        d["methods"][meth] = {"gold_ranks": ranks, "top10": [names[i] for i in L[:10]]}
    detail.append(d)
summary = [{"set": s, "method": m, "n": len(v["recall@10"]), **{k: round(sum(x) / len(x), 3) for k, x in v.items()}} for (s, m), v in rows.items()]
json.dump({"corpus": N, "models": None if STUB else [EMB, RER], "rerank_pool": TOP, "summary": summary}, open(OUT + "/summary.json", "w"), indent=1)
json.dump(detail, open(OUT + "/detail.json", "w"), ensure_ascii=False)
log("DONE")
