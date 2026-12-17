#!/usr/bin/env python3
"""Измерение частоты физических идиом (LAS-047) на dev: шаги и исходные тексты. Только stdlib+yaml, без LLM.
Запуск: python3 -I thesis/agent_formalized_tasks/las_v2/idioms_eval.py --out idioms_eval_result.json [--textbooks DIR_WITH_TXT]"""
import argparse, collections, json, re, sys
from pathlib import Path
H = Path(__file__).resolve().parent
sys.path.insert(0, str(H.parents[2] / "tools"))
import las_idioms as I
import yaml

def corpora():
    C = {}
    C["case1b_rehearsal_LohitsiriTong"] = [(s["id"], s["text"]) for s in json.load(open(H / "rehearsal/pred_steps.json"))]
    C["case1_20years_Maniatis"] = [(s["id"], s["text_span"]) for s in yaml.safe_load(open(H / "e1_splitter/blind_steps.yaml"))["steps"]]
    C["case3_Allanach_desc"] = [(s["step_id"], s["desc"]) for s in json.load(open(H / "e2e2/steps.json"))]
    C["textsynth2_blind"] = [(s["id"], s["text"]) for s in json.load(open(H / "textsynth2/input/blind_steps.json"))]
    return C

def sentences(t):
    t = re.sub(r"\s+", " ", t)
    return [s for s in re.split(r"(?<=[.!?])\s+(?=[A-Z])", t) if len(s) > 25]

def stat(items, tier=None):
    cnt, n = collections.Counter(), 0
    for _, t in items:
        f = I.detect(t, tier)
        n += bool(f)
        for x in f: cnt[x["id"]] += 1
    return {"n": len(items), "with_idiom": n, "top": cnt.most_common(10)}

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--out"); ap.add_argument("--texts", nargs="*", default=[])
    a = ap.parse_args(); res = {"steps": {}, "source_sentences": {}, "textbooks_per_10k_words": {}}
    for k, v in corpora().items():
        res["steps"][k] = {"all": stat(v), "physics": stat(v, "physics")}
    tot = collections.Counter(); N = W = 0
    for k, v in corpora().items():
        for _, t in v:
            f = I.detect(t); N += 1; W += bool(f)
            for x in f: tot[x["id"]] += 1
    res["steps_pooled"] = {"n": N, "with_idiom": W, "top": tot.most_common(10)}
    for name, p in [("rehearsal_paper_text", "/home/arapus/las_rehearsal/paper_text.txt")] + [(Path(x).stem, x) for x in a.texts]:
        S = sentences(Path(p).read_text(errors="ignore"))
        res["source_sentences"][name] = {"all": stat([(i, s) for i, s in enumerate(S)]), "physics": stat([(i, s) for i, s in enumerate(S)], "physics")}
    return res if not a.out else Path(a.out).write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf8")

if __name__ == "__main__":
    r = main()
    if r: print(json.dumps(r, ensure_ascii=False, indent=1))
