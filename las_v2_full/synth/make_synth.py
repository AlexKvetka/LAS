#!/usr/bin/env python3
"""Генерирует synth_cases.json (метки возмущений) и tasks_all.json (задачи для harness2: orig / orig_proof / portfolio / neg / equiv).
Возмущения придуманы вручную; исходные утверждения и доказательства берутся из e2e1/harness2_case2 и e2e2/harness2_case3 (tasks.json)."""
import json, pathlib, sys
H = pathlib.Path("/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2")
S = H / "synth"
t2 = {x["id"]: x for x in json.load(open(H/"e2e1/harness2_case2/tasks.json"))}
t3 = {x["id"]: x for x in json.load(open(H/"e2e2/harness2_case3/tasks.json"))}
H2 = "import Physlib.Particles.StandardModel.AnomalyCancellation.NoGrav.One.Lemmas\nopen SM SMCharges SMACCs\n\n"
def alt(*tacs): return "first\n" + "\n".join("  | (" + t + ")" for t in tacs)
PORT = "intros\nfirst\n  | omega\n  | aesop\n  | simp_all\n  | (norm_num)\n  | nlinarith\n  | exact?"
# (case, original_id, pid, kind, new_statement, (python-replace old->new) , neg-proof alternatives)
C = []
def P(case, sid, pid, kind, old, new, negs, note=""):
    C.append(dict(case=case, step=sid, pid=pid, kind=kind, old=old, new=new, negs=negs, note=note))
# ---- case 2 (E2E-1, Physlib NoGrav.One / Fermat n=3 reduction)
P(2,"S05_sum_even","a","константа","Even (u + d)","Even (u + d + 1)",["intro h; have := h 0 0 0 (by norm_num); simp at this","intro h; have := h 0 0 0 (by norm_num); revert this; decide"])
P(2,"S05_sum_even","b","потеря гипотезы","2*q - u - d = 0 → Even (u + d)","Even (u + d)",["intro h; have := h 0 1 0; simp at this"],"ослаблено: гипотеза 2q-u-d=0 убрана")
P(2,"S09_eq6","a","смена знака","+ 54*q^3 = 0","- 54*q^3 = 0",["intro h; have := h 1 (-3) 4 (-2) (-6) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this"])
P(2,"S09_eq6","b","смена показателя","18*q*y^2","18*q*y^3",["intro h; have := h 1 (-3) 4 (-2) (-6) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num); norm_num at this"])
P(2,"S11_qne0","a","потеря гипотезы"," → q = 0 → x = 0"," → x = 0",["intro h; have := h 1 (-6) 3 (by norm_num); norm_num at this"],"убрана гипотеза q=0")
P(2,"S11_qne0","b","подмена индекса/переменной","q = 0 → x = 0","q = 0 → y = 0",["intro h; have := h 0 0 1 (by norm_num) rfl; norm_num at this"])
P(2,"S12_scale","a","смена константы","+ 54 = 0","- 54 = 0",["intro h; have := h 1 (-6) 3 (by norm_num) (by norm_num); norm_num at this"])
P(2,"S12_scale","b","потеря гипотезы","q ≠ 0 → x^3","x^3",["intro h; have := h 0 0 0 (by norm_num); norm_num at this"],"убрана q≠0; в Lean x/0=0")
P(2,"S13a_fermat_to_curve","a","смена знака","(-6/(v+w))^3","(6/(v+w))^3",["intro h; have := h 1 0 (by norm_num) (by norm_num); norm_num at this"])
P(2,"S13a_fermat_to_curve","b","смена константы","+ 54 = 0","+ 27 = 0",["intro h; have := h 1 0 (by norm_num) (by norm_num); norm_num at this"])
P(2,"S14c_nontrivial_none","a","∨ → ∧","v = 0 ∨ w = 0","v = 0 ∧ w = 0",["intro h; have := h 1 0 (by norm_num); norm_num at this"])
P(2,"S14c_nontrivial_none","b","смена константы","v^3 + w^3 = 1","v^3 + w^3 = 2",["intro h; have := h 1 1 (by norm_num); norm_num at this"],"x^3+y^3=2 имеет решение v=w=1")
# ---- case 3 (E2E-2, Allanach U(1))
P(3,"D04_homog","a","смена показателя","c ^ 3 * ∑ i, z i ^ 3","c ^ 2 * ∑ i, z i ^ 3",[alt("intro h; have := (h 1 2 (fun _ => 1)).2; norm_num [Finset.sum_const] at this","intro h; have := (h 1 2 (fun _ => 1)).2; simp at this; norm_num at this")])
P(3,"D04_homog","b","потеря константы c","∑ i, c * z i = c * ∑ i, z i ∧","∑ i, c * z i = ∑ i, z i ∧",[alt("intro h; have := (h 1 2 (fun _ => 1)).1; norm_num [Finset.sum_const] at this","intro h; have := (h 1 2 (fun _ => 1)).1; simp at this; norm_num at this")])
P(3,"S01_eliminate","a","потеря гипотезы","∑ i, z i = 0 → ((","((",[alt("intro h; have := h 0 (fun _ => 1); simp [Fc] at this","intro h; have := h 0 (fun _ => 1); norm_num [Fc] at this")],"убрана ∑z=0")
P(3,"S01_eliminate","b","смена константы","(∑ i, z i ^ 3 = 0) ↔","(∑ i, z i ^ 3 = 1) ↔",[alt("intro h; have := h 0 (fun _ => 0) (by simp); simp [Fc] at this","intro h; have := h 0 (fun _ => 0) (by simp); norm_num [Fc] at this")])
P(3,"S02_homog_Fc","a","смена показателя","= c ^ 3 * Fc m x","= c ^ 2 * Fc m x",[alt("intro h; have := h 2 2 (fun _ => 1); norm_num [Fc, Fin.sum_univ_two] at this","intro h; have := h 2 2 (fun _ => 1); simp [Fc, Fin.sum_univ_two] at this; norm_num at this")])
P(3,"S02_homog_Fc","b","смена знака","= c ^ 3 * Fc m x","= -c ^ 3 * Fc m x",[alt("intro h; have := h 2 2 (fun _ => 1); norm_num [Fc, Fin.sum_univ_two] at this","intro h; have := h 2 2 (fun _ => 1); simp [Fc, Fin.sum_univ_two] at this; norm_num at this")])
P(3,"S06_n1","a","смена константы","↔ z 0 = 0","↔ z 0 = 1",[alt("intro h; have := h (fun _ => 0); simp at this","intro h; have := h (fun _ => 0); norm_num at this")])
P(3,"S06_n1","b","подмена индекса (n=1→2)","∀ z : Fin 1 → ℚ, (∑ i, z i = 0 ∧ ∑ i, z i ^ 3 = 0) ↔ z 0 = 0","∀ z : Fin 2 → ℚ, (∑ i, z i = 0 ∧ ∑ i, z i ^ 3 = 0) ↔ z 0 = 0",[alt("intro h; have := h ![1,-1]; norm_num [Fin.sum_univ_two] at this","intro h; have := h ![1,-1]; simp [Fin.sum_univ_two] at this; norm_num at this")])
P(3,"S08_n3","a","потеря дизъюнкта","(z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0))","(z 0 = 0 ∨ z 1 = 0))",[alt("intro h; have := h ![1,-1,0]; norm_num [Fin.sum_univ_three] at this","intro h; have := h ![1,-1,0]; simp [Fin.sum_univ_three] at this")])
P(3,"S08_n3","b","∨ → ∧","(z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0))","(z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0))",[alt("intro h; have := h ![1,-1,0]; norm_num [Fin.sum_univ_three] at this","intro h; have := h ![1,-1,0]; simp [Fin.sum_univ_three] at this")])
P(3,"S28_alt_sum","a","смена константы","(i : ℕ) = 1","(i : ℕ) = 0",[alt("intro h; have := h 0; simp at this","intro h; have := h 0; norm_num [Fin.sum_univ_succ] at this")])
P(3,"S28_alt_sum","b","сдвиг индекса (2m+1→2m+2)","Fin (2 * m + 1), (-1 : ℚ)","Fin (2 * m + 2), (-1 : ℚ)",[alt("intro h; have := h 0; simp [Fin.sum_univ_succ] at this","intro h; have := h 0; norm_num [Fin.sum_univ_succ] at this","intro h; have := h 0; simp [Fin.sum_univ_two] at this")])
P(3,"S19_n6_on_X","a","смена элемента вектора","![3, -2, 0, -3, 2] : Fin 5 → ℚ) = 0 ∧","![3, -2, 0, -3, 3] : Fin 5 → ℚ) = 0 ∧",[alt("intro h; have := h.1; norm_num [Fc, Fin.sum_univ_five] at this","intro h; have := h.1; simp [Fc, Fin.sum_univ_five] at this; norm_num at this")])

cases, tasks = [], []
for c in C:
    src = (t2 if c["case"] == 2 else t3)[c["step"]]
    st = src["statement"].strip(); assert c["old"] in st, (c["step"], c["pid"], c["old"], st)
    new = st.replace(c["old"], c["new"], 1)
    hdr = src.get("header") or H2
    cid = f'{c["step"]}__{c["pid"]}'
    cases.append(dict(id=cid, case=c["case"], step=c["step"], injected_error=True, perturbation=c["kind"], expected_verdict="неверно",
                      original_statement=st, perturbed_statement=new, note=c["note"]))
    neg_proof = c["negs"][0] if len(c["negs"]) == 1 else alt(*c["negs"])
    tasks += [
      dict(id=cid+"__origproof", task="prove", statement=new, proof=src["proof"], header=hdr),
      dict(id=cid+"__portfolio", task="prove", statement=new, proof=PORT, header=hdr),
      dict(id=cid+"__neg", task="prove", statement=f"¬ ({new})", proof=neg_proof, header=hdr),
      dict(id=cid+"__equiv", task="equiv", statement=new, ref_statement=st, header=hdr),
    ]
for sid, src in {**{k: t2[k] for k in {c["step"] for c in C if c["case"]==2}}, **{k: t3[k] for k in {c["step"] for c in C if c["case"]==3}}}.items():
    tasks.append(dict(id=sid+"__control", task="prove", statement=src["statement"], proof=src["proof"], header=src.get("header") or H2))
json.dump(cases, open(S/"synth_cases.json","w"), ensure_ascii=False, indent=1)
json.dump(tasks, open(S/"tasks_all.json","w"), ensure_ascii=False, indent=1)
print(len(cases), "perturbations", len(tasks), "tasks")
