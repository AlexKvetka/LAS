import os, sys, json, time, re, traceback, subprocess, hashlib, datetime
OUT = "/kaggle/working"
os.makedirs(OUT, exist_ok=True)
INPUTS = json.loads(r'''@@INPUTS@@''')
T0 = time.time()
def log(*a):
    print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)
def fail(reason, tb=""):
    open(f"{OUT}/error.txt", "w").write(reason + "\n" + tb)
    print("REASON:", reason, flush=True)

try:
    import torch, transformers
    info = {"torch": torch.__version__, "transformers": transformers.__version__,
            "cuda": torch.version.cuda, "n_gpu": torch.cuda.device_count(),
            "gpus": [torch.cuda.get_device_name(i) for i in range(torch.cuda.device_count())],
            "cap": [torch.cuda.get_device_capability(i) for i in range(torch.cuda.device_count())]}
    log("PREFLIGHT", json.dumps(info))
    if info["n_gpu"] == 0: raise RuntimeError("no GPU")
    x = torch.randn(64, 64, device="cuda", dtype=torch.float16); (x @ x).sum().item()
    log("matmul ok", subprocess.run("nvidia-smi --query-gpu=name,memory.total --format=csv,noheader", shell=True, capture_output=True, text=True).stdout)
    json.dump(info, open(f"{OUT}/preflight.json", "w"))
except Exception as e:
    fail("preflight failed: " + repr(e)[:200], traceback.format_exc()); sys.exit(0)

from transformers import AutoTokenizer, AutoModelForCausalLM
from huggingface_hub import snapshot_download
meta, ctxs, steps = INPUTS["meta"], INPUTS["meta"]["contexts"], INPUTS["steps"]

def nl_problem(s):
    parts = [f"Paper statement: {s['paper_quote']}", f"Claim to formalize: {s['claim']}"]
    if s.get("contexts"):
        parts.append("Definitions and notation (already available in the environment):")
        parts += ["- " + ctxs[c] for c in s["contexts"]]
    return "\n".join(parts)

def extract(raw):
    t = raw.split("</think>")[-1] if "</think>" in raw else raw
    if "\n" not in t and "\\n" in t:
        t = t.replace("\\n", "\n").replace('\\"', '"')
    idx = [m.start() for m in re.finditer(r"theorem\s+my_favorite_theorem", t)]
    if not idx: return ""
    seg = t[idx[-1]:]
    seg = re.sub(r"^theorem\s+my_favorite_theorem", "", seg).lstrip()
    m = re.search(r":=\s*(by\b|sorry)", seg)
    if m: seg = seg[:m.start()]
    seg = seg.strip()
    if seg.startswith(":"): seg = seg[1:].strip()
    return seg

def user_prompt(problem):
    return ("Please autoformalize the following problem in Lean 4 with a header. "
            "Use the following theorem names: my_favorite_theorem.\n\n" + problem)

ATF_SYS = '''
You are an expert in mathematics and Lean 4. Your task is to convert natural language problems into valid Lean 4 formal statements (Compatible with Lean 4 v4.9).

Your code must begin with:

import Mathlib
import Aesop


You MUST use the provided tools to verify your Lean 4 statements:

- syntax_check: Verifies Lean 4 statement syntax
- consistency_check: Verifies that syntax-valid statements match the original problem

Verification workflow:

- Analyze the problem and create initial Lean 4 statement
- Call syntax_check to verify compilation
- If syntax check passes, call consistency_check
- If any check fails, analyze errors, modify code and restart verification
- Repeat until BOTH checks pass
'''.strip()
SF_SYS = "You are an expert in mathematics and Lean 4."

CACHE = {}
for _p in ["/kaggle/input/las-generations-cache/generations_cache.jsonl"]:
    if os.path.exists(_p):
        for _l in open(_p):
            if _l.strip():
                _r = json.loads(_l); CACHE[_r["cache_key"]] = _r
log("cache entries loaded:", len(CACHE))
NEW = []
TEMPLATE_VERSION = "e2-v1: HF-card prompt (get_formal_statement_prompt) + our NL problem; ATF system prompt verbatim, enable_thinking=False; StepFun system 'You are an expert in mathematics and Lean 4.' + header=prelude + '<think>' suffix"

def run_model(key, repo, out_name, max_new, build):
    res = []
    try:
        from huggingface_hub import HfApi
        revision = HfApi().model_info(repo).sha
        log(key, "revision", revision)
        gp = {"temperature": 0.0, "do_sample": False, "max_new_tokens": max_new, "dtype": "float16", "quantization": None, "seed": None, "device_map": "auto"}
        log(key, "download")
        path = snapshot_download(repo, local_dir=f"/kaggle/temp/{key}", allow_patterns=["*.json", "*.safetensors", "*.txt", "*.model", "*.jinja"])
        log(key, "load")
        tok = AutoTokenizer.from_pretrained(path); tok.padding_side = "left"
        model = AutoModelForCausalLM.from_pretrained(path, torch_dtype=torch.float16, device_map="auto",
                    max_memory={i: "13GiB" for i in range(torch.cuda.device_count())})
        model.eval()
        mem = [torch.cuda.memory_allocated(i)/2**30 for i in range(torch.cuda.device_count())]
        log(key, "loaded; GiB per gpu", mem)
        prompts = [build(tok, s) for s in steps]
        for s, p in zip(steps, prompts):
            t1 = time.time()
            ih = hashlib.sha256(p.encode()).hexdigest()
            ck = hashlib.sha256((repo + revision + ih + json.dumps(gp, sort_keys=True)).encode()).hexdigest()
            if ck in CACHE:
                res.append(CACHE[ck]); log(key, s["id"], "cache hit"); continue
            ids = tok(p, return_tensors="pt", add_special_tokens=False).to("cuda:0")
            with torch.no_grad():
                o = model.generate(**ids, max_new_tokens=max_new, do_sample=False, temperature=None, top_p=None, top_k=None)
            raw = tok.decode(o[0, ids["input_ids"].shape[1]:], skip_special_tokens=True)
            r = {"step_id": s["id"], "model": key, "lean_statement": extract(raw), "raw_output": raw,
                 "model_id": repo, "model_revision": revision, "prompt_template_version": TEMPLATE_VERSION,
                 "prompt_text": p, "input_hash": ih, "generation_params": gp,
                 "library_versions": {"transformers": transformers.__version__, "torch": torch.__version__},
                 "accelerator": info["gpus"], "timestamp": datetime.datetime.utcnow().isoformat() + "Z",
                 "cache_key": ck, "gen_tokens": int(o.shape[1]-ids["input_ids"].shape[1]), "secs": round(time.time()-t1,1)}
            res.append(r); NEW.append(r)
            json.dump(res, open(f"{OUT}/{out_name}", "w"), ensure_ascii=False, indent=1)
            with open(f"{OUT}/generations_cache.jsonl", "a") as f: f.write(json.dumps(r, ensure_ascii=False) + "\n")
            log(key, s["id"], "tokens", r["gen_tokens"], "ok" if r["lean_statement"] else "EMPTY")
        peak = [torch.cuda.max_memory_allocated(i)/2**30 for i in range(torch.cuda.device_count())]
        log(key, "peak GiB", peak)
        json.dump({"alloc_after_load": mem, "peak": peak}, open(f"{OUT}/mem_{key}.json", "w"))
    except Exception as e:
        open(f"{OUT}/error_{key}.txt", "w").write(traceback.format_exc())
        print("REASON:", key, repr(e)[:200], flush=True)
    finally:
        try:
            del model
        except Exception: pass
        import gc, shutil; gc.collect(); torch.cuda.empty_cache()
        shutil.rmtree(f"/kaggle/temp/{key}", ignore_errors=True)

def atf_build(tok, s):
    msgs = [{"role": "system", "content": ATF_SYS}, {"role": "user", "content": user_prompt(nl_problem(s))}]
    return tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False)

HEADER = "\n".join(meta["prelude"]) + "\n"
def sf_build(tok, s):
    up = user_prompt(nl_problem(s)) + f"\n\nYour code should start with:\n```Lean4\n{HEADER}\n```\n"
    msgs = [{"role": "system", "content": SF_SYS}, {"role": "user", "content": up}]
    return tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True) + "<think>"

run_model("atf-8b", "Buchilaguo/ATF-8B", "candidates_atf.json", 1536, atf_build)
run_model("stepfun-7b", "stepfun-ai/StepFun-Formalizer-7B", "candidates_stepfun.json", 6144, sf_build)
log("DONE")
