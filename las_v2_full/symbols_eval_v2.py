#!/usr/bin/env python3
"""v2: тот же эталон (28+7 шагов), но (1) модуль берётся из $LAS_SYMBOLS_DIR (по умолчанию tools/), (2) сопоставление через канонизацию
(R_i = Ri, nu = ν), (3) эталон R для T028/T039 уточнён до R_i (в статье это Ri := ...; в оригинале сравнение 'R' == 'Ri' не срабатывало),
(4) дополнительно считается число шагов, где ВСЕ нужные символы/метки найдены строго через context_for_step. Результат -> WORKDIR/eval_v2.json.
Измерение las_symbols на dev-шагах (причины a и d из ABSTAIN_CAUSES.md). Только dev-статьи; тестовые не используются.
Запуск: python3 -I symbols_eval.py WORKDIR   (в WORKDIR лежат T_<paper>.json, построенные las_symbols build)
Эталон «нужный объект» назначен вручную по столбцу «Что отсутствует» ABSTAIN_CAUSES.md (один оценщик)."""
import json, sys, yaml, re
from pathlib import Path
import os
sys.path.insert(0, os.environ.get("LAS_SYMBOLS_DIR", "/home/[user]/claude_2course_magistry/tools"))
import las_symbols as LS

W = Path(sys.argv[1]); HERE = Path(__file__).parent
T = {n: json.load(open(W / f"T_{n}.json")) for n in ("maniatis", "allanach", "rehearsal")}
reh = {x["id"]: x["text"] for x in json.load(open(HERE / "rehearsal/pred_steps.json"))}
ts = {x["id"]: (x["case"], x["text"]) for x in json.load(open(HERE / "textsynth2/input/blind_steps.json"))}
e1 = {s["id"]: s["text_span"] + " " + s["claim"] for s in yaml.safe_load(open(HERE / "e1_splitter/blind_steps.yaml"))["steps"]}
e2 = {x["step_id"]: x["desc"] for x in json.load(open(HERE / "e2e2/steps.json"))}
CASE = {"case1": "maniatis", "case2": "rehearsal", "case3": "allanach"}

# (источник, id, paper, текст, эталон: список объектов — метки уравнений «#...» или символы)
A = []
for i, g in [("P06", ["#1", "#2"]), ("P10", ["#4", "#5"]), ("P24", ["#7"]), ("P33", ["ν"]), ("P34", ["#8", "ν"]),
             ("P35", ["#8"]), ("P36", ["#3"])]:
    A.append(("rehearsal", i, "rehearsal", reh[i], g))
for i, g in [("T002", ["#1", "#2", "#4", "#5"]), ("T004", ["#2.7"]), ("T005", ["#4.34", "#4.35"]), ("T011", ["#4.14"]),
             ("T013", ["#4.14", "#4.15", "#4.16"]), ("T014", ["#8"]), ("T015", ["A", "B"]), ("T020", ["#2.7"]),
             ("T021", ["#7"]), ("T023", ["#4.36"]), ("T028", ["Ri"]), ("T039", ["Ri"])]:
    A.append(("textsynth2", i, CASE[ts[i][0]], ts[i][1], g))
for i, g in [("S01", ["#3.8", "#3.9", "#3.10", "#3.19"]), ("S02", ["#3.12"]), ("S25", ["f", "I"]), ("S26", ["f", "I"]),
             ("S32", ["#4.41", "#4.42", "g", "f", "I"]), ("S33", ["g", "f", "I"]), ("S34", ["g", "f", "I"]), ("S35", ["I"])]:
    A.append(("e2e case1", i, "maniatis", e1[i], g))
A.append(("e2e2 case3", "S24", "allanach", e2["S24"], ["#2.10", "#2.11"]))

def has(table, key):
    for e in table["entries"]:
        if key.startswith("#"):
            if e["kind"] == "equation" and e["term"] == key[1:]: return True
        else:
            k = e.get("symbol") or e["term"]
            if LS._canon(re.sub(r"\(.*\)$", "", k)) == LS._canon(key) and e["kind"] != "equation": return True
    return False

rows = []
for src, i, p, txt, gold in A:
    found = [g for g in gold if has(T[p], g)]
    # то же, но только если шаг и сам «видит» запись через context_for_step
    ctx = LS.context_for_step(T[p], txt)
    seen = [g for g in gold if any((g[1:] == e["term"] if g.startswith("#") else LS._canon(re.sub(r"\(.*\)$", "", e.get("symbol") or e["term"])) == LS._canon(g)) for e in ctx["entries"])]
    rows.append(dict(src=src, id=i, paper=p, gold=gold, in_table=found, via_context=seen))
n = len(rows)
strict = sum(len(r["in_table"]) == len(r["gold"]) for r in rows)
lenient = sum(len(r["in_table"]) > 0 for r in rows)
ctx_strict = sum(len(r["via_context"]) == len(r["gold"]) for r in rows)
ctx_len = sum(len(r["via_context"]) > 0 for r in rows)
objs = sum(len(r["gold"]) for r in rows); objf = sum(len(r["in_table"]) for r in rows)

# ---- (ii) причины d
D = [("rehearsal", "P01", "rehearsal", reh["P01"], "GaugeGroup"), ("rehearsal", "P02", "rehearsal", reh["P02"], "SMCharges"),
     ("rehearsal", "P07", "rehearsal", reh["P07"], "Irrational"), ("rehearsal", "P32", "rehearsal", reh["P32"], "SMRHN"),
     ("rehearsal", "P37", "rehearsal", reh["P37"], "BL"),
     ("e2e2 case3", "S26", "allanach", e2["S26"], "LineInCubicPerm"), ("e2e2 case3", "S27", "allanach", e2["S27"], "LineInCubicPerm")]
drows = []
for src, i, p, txt, gold in D:
    ctx = LS.context_for_step(T[p], txt, max_entries=12)
    linked = LS.link_concepts(dict(entries=ctx["entries"]))
    cand_t = [c["name"] for l in linked["links"] for c in l["candidates"]]
    # маршрут B: запрос по ключевым фразам шага (глоссарий + латинские слова), без таблицы
    q = " | ".join(LS.step_concept_queries(txt))
    cand_s = [c["name"] for c in LS.link_step(txt)]
    ok = lambda cs: any(gold in c.split(".") or (gold == "GaugeGroup" and any(x in ("GaugeGroupI", "GaugeGroupQuot", "GaugeGroupI") for x in c.split("."))) for c in cs)
    drows.append(dict(src=src, id=i, gold=gold, n_entries_linked=len(linked["links"]), table_route=ok(cand_t), step_route=ok(cand_s),
                      top_table=cand_t[:5], top_step=cand_s[:5], query=q))

out = dict(a=dict(N=n, strict=strict, lenient=lenient, ctx_strict=ctx_strict, ctx_lenient=ctx_len, objects=objs, objects_found=objf, rows=rows),
           d=dict(N=len(drows), table_route=sum(r["table_route"] for r in drows), step_route=sum(r["step_route"] for r in drows),
                  union=sum(r["table_route"] or r["step_route"] for r in drows), rows=drows))
json.dump(out, open(W / "eval_v2.json", "w"), ensure_ascii=False, indent=1)
print(f"(i) a: strict {strict}/{n}, lenient {lenient}/{n}, via context strict {ctx_strict}/{n} lenient {ctx_len}/{n}; objects {objf}/{objs}")
print(f"(ii) d: table_route {out['d']['table_route']}/{len(drows)}, step_route {out['d']['step_route']}/{len(drows)}, union {out['d']['union']}/{len(drows)}")
for r in rows: print(r["id"], r["gold"], "table:", r["in_table"], "ctx:", r["via_context"])
for r in drows: print(r["id"], r["gold"], r["table_route"], r["step_route"], r["n_entries_linked"], r["top_step"][:3])
