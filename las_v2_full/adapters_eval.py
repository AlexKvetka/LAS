#!/usr/bin/env python3
"""LAS-046: измерение G11 на dev. Запуск: python3 -I thesis/agent_formalized_tasks/las_v2/adapters_eval.py
Корпус: D01-D03 в 4 формах (inline lit/sgn; raw naive/correct), P03/P05/P08 (перевод репетиции, raw, верны), textsynth2 case2 (T-*, truth.json).
truth.json читается (разрешено, как в G9_G10_eval); SEALED_*, ~/.las_private, тестовые статьи не читаются."""
import json, os, re, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools"))
import las_guards as G, las_adapters as A, las_guards_mutation as M
NG = A.load_spec(f"{HERE}/adapters/adapters_ng.json")
BIND = "(S : (SMNoGrav 1).Charges) (q l u d x : ℚ) (hq : q = Q S (0 : Fin 1)) (hl : l = L S (0 : Fin 1)) (hu : u = {s}U S (0 : Fin 1)) (hd : d = {s}D S (0 : Fin 1)) (hx : x = {s}E S (0 : Fin 1))"
PW = {"D01": ("(accSU3 S = 0 ∧ accSU2 S = 0)", "(2*q - u - d = 0 ∧ 3*q + l = 0)"),
      "D02": ("accCube S = 0", "6*q^3+2*l^3-3*u^3-3*d^3-x^3=0"),
      "D03": ("accGrav S = 0", "6*q + 2*l - 3*(u+d) - x = 0")}
def raw_body(sid, sg):
    i = lambda s: f"{sg}({s} S (0 : Fin 1))" if sg else f"{s} S (0 : Fin 1)"
    Q, L, U, D, E = (f"{k} S (0 : Fin 1)" for k in "QLUDE")
    nu, nd, ne = i("U"), i("D"), i("E")
    if sid == "D01": return f"(accSU3 S = 0 ∧ accSU2 S = 0) ↔ (2*({Q}) - ({nu}) - ({nd}) = 0 ∧ 3*({Q}) + ({L}) = 0)"
    if sid == "D02": return f"accCube S = 0 ↔ 6*({Q})^3 + 2*({L})^3 - 3*({nu})^3 - 3*({nd})^3 - ({ne})^3 = 0"
    return f"accGrav S = 0 ↔ 6*({Q}) + 2*({L}) - 3*(({nu}) + ({nd})) - ({ne}) = 0"
corpus = []  # {id, group, truth, stmt, evidence}
for sid, (r, c) in PW.items():
    for tag, s, truth, ev in (("lit", "", "incorrect", "kernel: D_lit не доказывается, N01/N02 опровергнуты (e2e1/D_equiv_report.md)"),
                              ("sgn", "-", "correct", "kernel: D_sgn доказаны (e2e1/D_equiv_report.md, direction/case2)")):
        corpus.append({"id": f"{sid}_inline_{tag}", "group": f"D inline {tag}", "truth": truth, "evidence": ev,
                       "stmt": f"{BIND.format(s=s)} : {r} ↔ {c}"})
    corpus.append({"id": f"{sid}_raw_naive", "group": "D raw naive", "truth": "incorrect",
                   "evidence": "kernel (N01/N02) для D01, D03; D02 по аналогии, не опровергалось отдельно" if sid != "D02" else "по аналогии с N01/N02 (не проверялось в ядре)",
                   "stmt": f"(S : (SMNoGrav 1).Charges) : {raw_body(sid, '')}"})
    corpus.append({"id": f"{sid}_raw_correct", "group": "D raw correct", "truth": "correct", "evidence": "то же утверждение, что D_sgn после подстановки; P05/P08 в такой форме доказаны",
                   "stmt": f"(S : (SMNoGrav 1).Charges) : {raw_body(sid, '-')}"})
reh = {x["step_id"]: x for x in json.load(open(f"{HERE}/rehearsal/translations.json"))}
for sid in ("P03", "P05", "P08"):
    corpus.append({"id": sid, "group": "P raw correct", "truth": "correct", "evidence": "Lean ok в репетиции (rehearsal_verdicts.json); знаки u=-U, d=-D подтверждены", "stmt": reh[sid]["statement"]})
tr, steps = M.load()
st_full = json.load(open(f"{M.BASE}/input/blind_steps.json", encoding="utf-8"))
case = {e["id"]: e["case"] for e in st_full}
truth = json.load(open(f"{M.BASE}/run/truth.json", encoding="utf-8"))
for i in sorted(tr):
    if case[i] == "case2":
        corpus.append({"id": i, "group": "T case2", "truth": truth[i], "evidence": "textsynth2 truth.json", "stmt": tr[i]})
def g11(stmt): return [f for f in G.g11_adapters(stmt, NG)]
rows = []
for c in corpus:
    fs = g11(c["stmt"])
    c = dict(c, errors=[f["code"] for f in fs if f["severity"] == "error"], warns=[f["code"] for f in fs if f["severity"] == "warn"])
    ad = A.to_adapter_form(c["stmt"], NG) if c["group"].startswith(("D raw", "P")) else None
    if ad is not None:
        c["after_rewrite_errors"] = len([f for f in g11(ad) if f["severity"] == "error"])
        c["after_rewrite_warns"] = len([f for f in g11(ad) if f["severity"] == "warn"])
    c["stmt"] = c["stmt"][:160]
    rows.append(c)
agg = collections.defaultdict(lambda: collections.Counter())
for r in rows:
    for k in (r["group"], "ALL " + r["truth"]):
        a = agg[k]; a["n"] += 1
        a["error"] += bool(r["errors"]); a["warn_only"] += (not r["errors"] and bool(r["warns"])); a["clean"] += (not r["errors"] and not r["warns"])
# строгая метрика ловли: только «ошибка знака конвенции» (в формах, где конвенция вообще участвует, т.е. есть raw/inline нарушения хотя бы у одного)
summary = {k: dict(v) for k, v in sorted(agg.items())}
# мутанты: sign-ошибки в формах переходников
mut = collections.Counter(); mut_rows = []
for r in rows:
    if r["truth"] != "correct" or "after_rewrite_errors" not in r: continue
    src = next(c for c in corpus if c["id"] == r["id"])["stmt"]
    ad = A.to_adapter_form(src, NG)
    for e in NG["symbols"]:
        name = f"{A.adapter_name(NG, e)} S"
        n = len(re.findall(re.escape(name) + r"(?![\w'])", ad))
        for k in range(n):
            pos = [m.start() for m in re.finditer(re.escape(name) + r"(?![\w'])", ad)][k]
            # A: синтаксический откат на сырой символ библиотеки без знака (наивный перевод u=U)
            mA = ad[:pos] + f"{e['lib']} S {NG['index']}" + ad[pos + len(name):]
            mB = ad[:pos] + f"(-({name}))" + ad[pos + len(name):]
            if e["sign"] < 0:
                mut["A_naive_raw_sign_sites"] += 1
                mut["A_caught_by_G11_error"] += any(f["severity"] == "error" for f in g11(mA))
            mut["B_flip_via_adapter_sites"] += 1
            mut["B_caught_by_G11_error"] += any(f["severity"] == "error" for f in g11(mB))
raw_sites = sum(len([v for v in A.find_violations(next(c for c in corpus if c["id"] == r["id"])["stmt"], NG) if v["kind"] == "raw"]) for r in rows if "after_rewrite_errors" in r)
inline_sites = sum(len([v for v in A.find_violations(c["stmt"], NG) if v["kind"] == "inline"]) for c in corpus)
# разрез по содержательности: «конвенция участвует» = у перевода есть raw/inline-следы
def part(truth, f):
    rs = [r for r in rows if r["truth"] == truth and f(r)]
    return {"n": len(rs), "G11_error": sum(bool(r["errors"]) for r in rs), "inline_wrong_sign": sum("G11.inline_convention_wrong" in r["errors"] for r in rs)}
conv = lambda r: r["group"] != "T case2" or r["id"] in ("T001", "T035")  # T-* с конвенцией: только T001, T035 (ручная разметка по содержимому: подстановки q,l,u,d,x)
split = {"incorrect_with_convention": part("incorrect", conv), "incorrect_without_convention(T)": part("incorrect", lambda r: not conv(r)),
         "correct_with_convention": part("correct", conv), "correct_without_convention(T)": part("correct", lambda r: not conv(r)),
         "correct_inline_forms(D inline sgn)": part("correct", lambda r: r["group"] == "D inline sgn"),
         "incorrect_inline_forms(D inline lit,T001,T035)": part("incorrect", lambda r: r["group"] == "D inline lit" or r["id"] in ("T001", "T035"))}
rewrite_ok = {r["id"]: (r["after_rewrite_errors"], r["after_rewrite_warns"]) for r in rows if "after_rewrite_errors" in r}
out = {"split": split, "after_rewrite(errors,warns)": rewrite_ok, "summary": summary, "mutants": dict(mut), "raw_sign_decision_sites_in_raw_forms": raw_sites, "inline_convention_sites": inline_sites,
       "n_corpus": len(corpus), "rows": rows}
json.dump(out, open(f"{HERE}/adapters_eval_result.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps({k: v for k, v in out.items() if k != "rows"}, ensure_ascii=False, indent=1))
for r in rows:
    if r["group"] == "T case2": print(r["id"], r["truth"], r["errors"], r["warns"])
