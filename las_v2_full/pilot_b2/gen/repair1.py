"""Итерация ремонта 1 (ремонтник видит: коды ошибок Lean/страховок из R1 + текст шага + пакет; не видит оценок).
Вход: tasks_r1.json (+ ошибки out1). Выход: tasks_c1.json (5 задач) + repair_log.json."""
import json, pathlib
H = pathlib.Path(__file__).resolve().parent
t = {x["id"]: x for x in json.load(open(H / "tasks_r1.json"))}
r3 = {x["id"]: x for x in json.load(open(H / "tasks_r3.json"))}
log, new = [], []
def rep(i, field, old, newv, reason, evidence):
    x = dict(t[i]); old_v = x[field]; x[field] = newv; x["repair"] = reason
    log.append({"iter": 1, "task": i, "field": field, "evidence": evidence, "reason": reason,
                "kind": "statement-equivalence-preserving" if field in ("header", "statement") else "proof-only",
                "changes_meaning": False, "old": old_v[-300:] if field != "header" else old_v[:120], "new": newv[-300:] if field != "header" else newv[:120]})
    new.append(x)
# D02b: synthInstanceFailed OfNat ℝ 0 -> не хватает import Mathlib (ℝ-арифметика); смысл утверждения не меняется
rep("D02b_commensurate", "header", None, "import Mathlib\n" + t["D02b_commensurate"]["header"],
    "в заголовке нет import Mathlib: ℝ не получает OfNat/числовых инстансов", "lean.synthInstanceFailed: OfNat ℝ 0; Type mismatch q")
# S20b: 'No goals to be solved' + 'unsolved goals case right': блоки склеены в одну строку; даём прямую тактику
rep("S20b_n6_example_shift", "proof", None,
    "constructor\n· intro i\n  fin_cases i <;> simp <;> norm_num\n· simp [Fc, Fin.sum_univ_five] <;> norm_num",
    "доказательство обёрнуто в first|(…; …), маркеры · склеились; убираем обёртку (утверждение не трогаем)", "error: No goals to be solved; unsolved goals case right ⊢ Fc 5 ![...] = 0")
# S29-31: Application type mismatch: i : ℕ expected Fin -> (i:ℕ) зафиксировал i как ℕ; задаём тип индекса суммы
for i in ("S29_line_through_double", "S30_second_point", "S31_line_in_X_B"):
    st = t[i]["statement"]
    ns = st.replace("∑ i, (-1 : ℚ) ^ (i : ℕ)", "∑ i : Fin (2 * m + 1), (-1 : ℚ) ^ (i : ℕ)")
    rep(i, "statement", None, ns, "тип индекса суммы не указан: (i : ℕ) фиксирует i : ℕ; указываем Fin (2*m+1) (тот же смысл, что в тексте: сумма по координатам)",
        "error: Application type mismatch: argument i has type ℕ but expected Fin (2*m+1) in r i" + ("; G2.index_cast_nat" ))
# S29-31 proofs в реконструкции уже содержат ссылку на L_S28_alt_sum (заголовок из R3)
for x in new: x.pop("reconstructed_r1", None)
json.dump(new, open(H / "tasks_c1.json", "w"), ensure_ascii=False, indent=1)
json.dump(log, open(H.parent / "repair_log_iter1.json", "w"), ensure_ascii=False, indent=1)
print(len(new), [x["id"] for x in new])
