"""Реконструкция R1-задач E2E-2 (первых переводов) из R3 tasks.json + 5 известных дефектов (отчёт E2E-2 §4 п.1).
R1 как файл не сохранён (git: один коммит), поэтому это РЕКОНСТРУКЦИЯ; метка 'reconstructed'."""
import json, re, pathlib
H = pathlib.Path(__file__).resolve().parent
t = json.load(open(H / "tasks_r3.json"))
BASE_HDR = next(x for x in t if x["id"] == "D01a_accGrav")["header"]
out = []
for x in t:
    x = dict(x)
    if x["id"] == "S28_alt_sum": continue            # добавлена в R3
    if x["id"] == "D02b_commensurate": x["header"] = BASE_HDR   # без import Mathlib
    if x["id"] in ("S29_line_through_double", "S30_second_point", "S31_line_in_X_B"):
        x["statement"] = x["statement"].replace("∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ)", "∑ i, (-1 : ℚ) ^ (i : ℕ)")
    if x["id"] == "S20b_n6_example_shift":           # многострочные блоки в alt(...) склеены через '; '
        pr = "constructor\n· intro i\n  fin_cases i <;> simp <;> norm_num\n· simp [Fc, Fin.sum_univ_five] <;> norm_num"
        x["proof"] = "first\n  | (" + pr.replace("\n", "; ") + ")"
    x["reconstructed_r1"] = x["id"] in ("D02b_commensurate","S20b_n6_example_shift","S29_line_through_double","S30_second_point","S31_line_in_X_B")
    out.append(x)
json.dump(out, open(H / "tasks_r1.json", "w"), ensure_ascii=False, indent=1)
print(len(out))
