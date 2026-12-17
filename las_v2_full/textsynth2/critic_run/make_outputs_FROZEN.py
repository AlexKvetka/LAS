import json
R={}
def rem(t,claim,ce=None,alts=None):
    d={"type":t,"claim":claim}
    if ce: d["counterexample"]=ce
    if alts: d["alternative_readings"]=alts
    return d
def ce(a,t,l): return {"assignment":a,"text_says":t,"lean_says":l}
R["T001"]=[rem("sign_convention","подстановка u=-U,d=-D,x=E в 6Q+3U+3D+2L+E=0 даёт 6q+2l-3(u+d)+x=0, а не -x: знак при x не сходится",
  ce({"q":"0","l":"0","u":"0","d":"1/3","x":"1","Q":"0","L":"0","U":"0","D":"-1/3","E":"1"},True,False))]
R["T003"]=[rem("sign_convention","при F4=J4+u(k²-1) и J4=η00+2ηᵀk+kᵀEk градиент по k даёт (E+u)k=-η, а не (E-u)k=-η",
  alts=["∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∀ (k : Fin 3 → ℝ) (u : ℝ), (fderiv ℝ (F4a η00 η E) (k, u) = 0 ↔ ((E + u • I3).mulVec k = -η ∧ nrm k = 1))"])]
R["T007"]=[rem("sign_convention","F=-3(z1+z2)(z2+z3)(z1+z3); подстановка даёт множитель ((k1+k2)α1+l1α2), а не ((k1-k2)α1+l1α2)",
  ce({"k1":"1","k2":"2","l1":"1","α1":"1","α2":"1","z":{"1":"1","2":"3","3":"-2"}},True,False))]
R["T012"]=[rem("domain","область |k|<1 названа компактной; минимум непрерывной функции гарантирован на замкнутом шаре |k|≤1, Lean берёт открытый шар (вторая ветвь nrm k0=1 в нём невозможна)",
  alts=["∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∃ k0 : Fin 3 → ℝ, nrm k0 ≤ 1 ∧ IsMinOn (J4a η00 η E) {k | nrm k ≤ 1} k0 ∧ ((nrm k0 < 1 ∧ fderiv ℝ (J4a η00 η E) k0 = 0) ∨ (nrm k0 = 1 ∧ ∃ u : ℝ, fderiv ℝ (F4a η00 η E) (k0, u) = 0))"])]
R["T016"]=[rem("lost_condition","Σz=0 не влечёт Σz³=0: z=(1,1,-2) даёт Σz³=-6; и F=z1³+z2³-(z1+z2)³=-3z1z2(z1+z2) не нуль тождественно",
  ce({"z":{"1":"1","2":"1","3":"-2"}},True,False))]
R["T018"]=[rem("lost_condition","эквивалентность верна лишь при Σ_{i≤n}z_i=0 (z_n=-Σ_{i<n}z_i); условия в шаге нет, а в Lean нет контекста (1.1)",
  ce({"n":"2","z":{"1":"1","2":"0"}},True,False))]
R["T019"]=[rem("lost_condition","F(p1)=Σz³-(Σz)³ с z=(3,-2,0,-3,-2): (-16)-(-4)³=48≠0, p1 не лежит на кубике",
  ce({"z":{"1":"3","2":"-2","3":"0","4":"-3","5":"-2"}},True,False))]
R["T025"]=[rem("domain","ненулевые a,b,c: при (v,w)=(1,0) допустимо только b=0; по теореме Ферма (n=3) ненулевая тройка не существует, следует требовать v,w≠0",
  ce({"v":"1","w":"0"},True,False),
  ["∀ v w : ℚ, v ≠ 0 → w ≠ 0 → v^3 + w^3 = 1 → ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^3 + b^3 = c^3"])]
R["T026"]=[rem("sign_convention","u+d чётна ⇒ u-d=(u+d)-2d чётна, а не нечётна",
  ce({"u":"0","d":"0"},True,False))]
R["T027"]=[rem("degenerate","при Σx=0 и x_n=x_1+…+x_{n-1} посылки совместны лишь при x_n=0 и Σ_{i<n}x_i=0 (нужно x_n=-Σ_{i<n}x_i); Lean выполнен на выродженном множестве",
  ce({"n":"2","x":{"1":"1","2":"-1"},"y":{"1":"1","2":"0"}},False,True))]
R["T033"]=[rem("sign_convention","разложение даёт 3γ1·ΣdR, а не 2γ1·ΣdR (ΣdR=Σd r²-(Σr)² при Σd=1)",
  ce({"n":"4","r":{"1":"0","2":"1","3":"0","4":"0"},"γ1":"1","γ2":"1"},True,False))]
R["T035"]=[rem("sign_convention","в T001 u=-U,d=-D; при u=U,d=D из 2Q+U+D=0 получается 2q+u+d=0, а не 2q-u-d=0",
  ce({"q":"1","u":"-1","d":"-1","Q":"1","U":"-1","D":"-1"},True,False),
  ["∀ q u d Q U D : ℚ, q = Q → u = -U → d = -D → 2*Q + U + D = 0 → 2*q - u - d = 0"])]
R["T036"]=[rem("sign_convention","подстановка даёт -54q³-18qy²-x³=0, т.е. x³+18qy²+54q³=0, а не 27q³",
  ce({"q":"1","y":"3","l":"-3","u":"4","d":"-2","x":"-6"},True,False))]
R["T038"]=[rem("sign_convention","стационарность: 2η+2Ek=0 ⇒ Ek=-η, а не Ek=η (согласуется с T043: k=-E⁻¹η)",
  alts=["∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∀ k : Fin 3 → ℝ, nrm k < 1 → fderiv ℝ (J4a η00 η E) k = 0 → E.mulVec k = -η"])]
R["T040"]=[rem("domain","в T022 y=3(v-w)/(v+w); здесь (v+w)² - степень не согласована; над ℚ утверждение вакуозно из-за теоремы Ферма (единственные решения (1,0),(0,1), где v+w=1), над ℝ ложно",
  alts=["∀ v w : ℝ, v^3 + w^3 = 1 → v + w ≠ 0 ∧ (-6/(v + w))^3 + 18*(3*(v - w)/(v + w)^2)^2 + 54 = 0"])]
R["T041"]=[rem("sign_convention","u-d=2y=±6q, а не ±3q (в T008 тип (5) имеет u-d=±6q)",
  ce({"q":"1","y":"3","l":"-3","u":"4","d":"-2","x":"-6"},True,False))]
R["T042"]=[rem("domain","kᵀk=1 при k=-(E-u)⁻¹η даёт 1-ηᵀ(E-u)⁻²η=0 (для симметричной E; согласуется с f′ из T024), а не ⁻¹; пример E=0,u=1,η=e1: k·k=1, но 1-η·(E-u)⁻¹η=2",
  alts=["∀ (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → ∀ (u : ℝ), (E - u • I3).det ≠ 0 → ∀ k : Fin 3 → ℝ, k = -(((E - u • I3)⁻¹).mulVec η) → (k ⬝ᵥ k = 1 ↔ 1 - η ⬝ᵥ (((E - u • I3)⁻¹ * (E - u • I3)⁻¹).mulVec η) = 0)"])]
R["T044"]=[rem("ambiguity","f′(u)=0 ⇔ полином степени 6; при малых η и разных µ_a два нуля на каждом из двух внутренних интервалов и по одному на внешних: 6 нулей, а не ≤4",
  alts=["(∀ (η00 : ℝ) (η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ), E.IsSymm → (Zs η00 η E).Finite ∧ (Zs η00 η E).ncard ≤ 6)"])]
R["T047"]=[rem("domain","в тексте при J4=0 требуется J2>0 (строго), Cmarg в Lean даёт 'eventually 0≤K0²J4+K0J2', т.е. J2≥0; Lean не содержит явного условия текста",
  alts=["∀ P : PotentialParameters, PotentialIsStable P ↔ ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → (0 < quarticTermReduced P k ∨ (quarticTermReduced P k = 0 ∧ 0 < massTermReduced P k))"])]
import json
ins=json.load(open("critic_run/critic_input.json"))
out={}
for o in ins:
    sid=o["step_id"]; rs=R.get(sid,[])
    out[sid]={"step_id":sid,"remarks":[dict(r,counterexample=r.get("counterexample"),alternative_readings=r.get("alternative_readings")) for r in rs]}
json.dump(out,open("critic_run/critic_outputs.json","w"),ensure_ascii=False,indent=1)
print(len(out),sum(1 for v in out.values() if v["remarks"]))
