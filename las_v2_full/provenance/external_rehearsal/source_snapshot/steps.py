# source of truth for steps (blind worker). Builds pred_steps.json, translations.json, tasks.
Q,L,U,D,E="Q S (0 : Fin 1)","L S (0 : Fin 1)","(-(U S (0 : Fin 1)))","(-(D S (0 : Fin 1)))","(-(E S (0 : Fin 1)))"
CUB="6*q^3 + 2*l^3 - 3*u^3 - 3*d^3 - x^3 = 0"
R4="(q = 0 ∧ l = 0 ∧ x = 0 ∧ u = -d)"
R5="(x = 2*l ∧ 2*l = -3*(u+d) ∧ -3*(u+d) = -6*q ∧ (u - d = 6*q ∨ u - d = -6*q))"
FIVE="(q l u d x : ℤ)"
S=[]
def st(id,text,typ,deps,status0,binders=None,body=None,proofs=None,header=None,implicit=False,note=""):
    S.append(dict(id=id,text=text,type=typ,deps=deps,implicit=implicit,status0=status0,binders=binders,body=body,proofs=proofs or [],header=header,note=note))
NF="not_formalized"
st("P01","Gauge group G = R x SU(2) x SU(3); R means no quantisation condition on hypercharge","definition",[],NF,note="gauge groups absent from pack")
st("P02","One generation of fermions qL:(2,3)_q, lL:(2,1)_l, uR:(1,3)_u, dR:(1,3)_d, eR:(1,1)_x with arbitrary real hypercharges q,l,u,d,x","definition",["P01"],NF,note="reps absent; pack charges are over Q not R")
P03="first\n | (simp [accSU3, Fin.sum_univ_one]; done)\n | (simp [accSU3, Fin.sum_univ_one]; constructor <;> intro h <;> linarith)\n | (unfold accSU3; simp [Fin.sum_univ_one]; constructor <;> intro h <;> linarith)\n | (show (∑ i : Fin 1, (2 * Q S i + U S i + D S i)) = 0 ↔ _\n    rw [Fin.sum_univ_one]\n    constructor <;> intro h <;> linarith)"
st("P03","SU(3)-mixed anomaly linear condition (1a): 2q - u - d = 0 (u,d are the paper's hypercharges; pack species U,D carry the opposite sign)","claim",["P02"],"translated_ok",
   "(S : (SMCharges 1).Charges)","accSU3 S = 0 ↔ 2 * Q S (0 : Fin 1) - (-(U S (0 : Fin 1))) - (-(D S (0 : Fin 1))) = 0",[P03])
P04=P03.replace("accSU3","accSU2").replace("2 * Q S i + U S i + D S i","3 * Q S i + L S i")
st("P04","SU(2)-mixed anomaly linear condition (1b): 3q + l = 0","claim",["P02"],"translated_ok",
   "(S : (SMCharges 1).Charges)","accSU2 S = 0 ↔ 3 * Q S (0 : Fin 1) + L S (0 : Fin 1) = 0",[P04])
P05="first\n | (simp [accCube, cubeTriLin, TriLinearSymm.toCubic, TriLinearSymm.mk₃, Fin.sum_univ_one]; done)\n | (simp [accCube, cubeTriLin, TriLinearSymm.toCubic, TriLinearSymm.mk₃, Fin.sum_univ_one]; constructor <;> intro h <;> nlinarith [h])\n | (simp [accCube, cubeTriLin, Fin.sum_univ_one]; constructor <;> intro h <;> nlinarith [h])"
st("P05","Cubic U(1)^3 anomaly (2): 6q^3 + 2l^3 - 3u^3 - 3d^3 - x^3 = 0","claim",["P02"],"translated_ok",
   "(S : (SMCharges 1).Charges)","accCube S = 0 ↔ 6 * (Q S (0 : Fin 1))^3 + 2 * (L S (0 : Fin 1))^3 - 3 * (-(U S (0 : Fin 1)))^3 - 3 * (-(D S (0 : Fin 1)))^3 - (-(E S (0 : Fin 1)))^3 = 0",[P05])
st("P06","With real hypercharges there are infinitely many solutions of (1),(2)","claim",["P03","P04","P05"],NF,note="real-valued, cardinality; pack is over Q")
st("P07","There are infinitely many solutions with x/q irrational, so anomaly cancellation does not impose charge quantisation over R","claim",["P06"],NF,note="irrationality over R")
P08="first\n | (simp [accGrav, Fin.sum_univ_one]; constructor <;> intro h <;> linarith)\n | (simp [accGrav, Fin.sum_univ_one]; done)\n | (unfold accGrav; simp [Fin.sum_univ_one]; constructor <;> intro h <;> linarith)"
st("P08","Mixed gauge-gravitational anomaly (3): 6q + 2l - 3(u+d) - x = 0","claim",["P02"],"translated_ok",
   "(S : (SMCharges 1).Charges)","accGrav S = 0 ↔ 6 * Q S (0 : Fin 1) + 2 * L S (0 : Fin 1) - 3 * ((-(U S (0 : Fin 1))) + (-(D S (0 : Fin 1)))) - (-(E S (0 : Fin 1))) = 0",[P08])
st("P09","Well known [7-10]: solutions of (1),(2),(3) are exactly (4) q=l=x=0,u=-d and (5) x=2l=-3(u+d)=-6q, u-d=±6q","imported_premise",["P03","P04","P05","P08"],"imported_premise",note="literature citation, no proof in paper")
st("P10","Both solutions have rational ratios of charges, so gauge+gravity anomaly cancellation implies charge quantisation","claim",["P09"],NF,note="'ratios rational' not in pack; follows from P09")
H=FIVE
st("P11a","Claim (->): every integer solution of (1),(2) is (4) or (5)","claim",["P03","P04","P05"],"translated_ok",
   FIVE+" (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hc : "+CUB+")", R4+" ∨ "+R5,
   ["""have hd : d = 2*q - u := by linarith
have hl : l = -3*q := by linarith
subst hd
subst hl
have key : (u - q - 3*q)^3 + (-(u - q + 3*q))^3 = x^3 := by linear_combination hc
by_cases hA : u - q - 3*q = 0
· have hu : u = 4*q := by linarith
  subst hu
  have hx3 : x^3 = (-6*q)^3 := by rw [← key]; ring
  have hx : x = -6*q := (Odd.strictMono_pow (by decide : Odd 3)).injective hx3
  right
  refine ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
by_cases hB : u - q + 3*q = 0
· have hu : u = -2*q := by linarith
  subst hu
  have hx3 : x^3 = (-6*q)^3 := by rw [← key]; ring
  have hx : x = -6*q := (Odd.strictMono_pow (by decide : Odd 3)).injective hx3
  right
  refine ⟨by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
by_cases hX : x = 0
· have h3 : (u - q - 3*q)^3 = (u + 2*q)^3 := by
    have : (-(u - q + 3*q))^3 = -(u+2*q)^3 := by ring
    rw [hX] at key
    linarith
  have h4 : u - q - 3*q = u + 2*q := (Odd.strictMono_pow (by decide : Odd 3)).injective h3
  have hq : q = 0 := by linarith
  subst hq
  left
  refine ⟨rfl, by ring, hX, by ring⟩
exfalso
have FLT : FermatLastTheoremWith ℤ 3 := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
have hB' : -(u - q + 3*q) ≠ 0 := by
  intro h
  apply hB
  linarith
exact FLT (u - q - 3*q) (-(u - q + 3*q)) x hA hB' hX key"""])
st("P11b","Claim (<-): (4) and (5) solve (1) and (2) (and are integer when q,u,d are)","claim",["P03","P04","P05"],"translated_ok",
   FIVE+" (h : "+R4+" ∨ "+R5+")","2*q - u - d = 0 ∧ 3*q + l = 0 ∧ "+CUB,
   ["""rcases h with ⟨hq, hl, hx, hud⟩ | ⟨h1, h2, h3, h4⟩
· subst hq
  subst hl
  subst hx
  subst hud
  refine ⟨by ring, by ring, by ring⟩
· have hl : l = -3*q := by linarith
  have hx : x = -6*q := by linarith
  rcases h4 with h4 | h4
  · have hu : u = 4*q := by linarith
    have hd : d = -2*q := by linarith
    subst hu
    subst hd
    subst hl
    subst hx
    refine ⟨by ring, by ring, by ring⟩
  · have hu : u = -2*q := by linarith
    have hd : d = 4*q := by linarith
    subst hu
    subst hd
    subst hl
    subst hx
    refine ⟨by ring, by ring, by ring⟩"""])
st("P12","Each of the solutions (4),(5) automatically satisfies (3)","claim",["P08","P11b"],"translated_ok",
   FIVE+" (h : "+R4+" ∨ "+R5+")","6*q + 2*l - 3*(u+d) - x = 0",
   ["""rcases h with ⟨hq, hl, hx, hud⟩ | ⟨h1, h2, h3, h4⟩
· linarith
· linarith"""])
HDR_P11a=None
st("P13","Hence every integer solution of (1),(2) satisfies the gravitational condition (3): U(1) (integer charges) is sufficient for consistency with gravity","claim",["P11a","P12"],"translated_ok",
   FIVE+" (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hc : "+CUB+")","6*q + 2*l - 3*(u+d) - x = 0",
   ["""have hd : d = 2*q - u := by linarith
have hl : l = -3*q := by linarith
subst hd
subst hl
have key : (u - q - 3*q)^3 + (-(u - q + 3*q))^3 = x^3 := by linear_combination hc
by_cases hA : u - q - 3*q = 0
· have hu : u = 4*q := by linarith
  subst hu
  have hx3 : x^3 = (-6*q)^3 := by rw [← key]; ring
  have hx : x = -6*q := (Odd.strictMono_pow (by decide : Odd 3)).injective hx3
  linarith
by_cases hB : u - q + 3*q = 0
· have hu : u = -2*q := by linarith
  subst hu
  have hx3 : x^3 = (-6*q)^3 := by rw [← key]; ring
  have hx : x = -6*q := (Odd.strictMono_pow (by decide : Odd 3)).injective hx3
  linarith
by_cases hX : x = 0
· have h3 : (u - q - 3*q)^3 = (u + 2*q)^3 := by
    have : (-(u - q + 3*q))^3 = -(u+2*q)^3 := by ring
    rw [hX] at key
    linarith
  have h4 : u - q - 3*q = u + 2*q := (Odd.strictMono_pow (by decide : Odd 3)).injective h3
  have hq : q = 0 := by linarith
  subst hq
  linarith
exfalso
have FLT : FermatLastTheoremWith ℤ 3 := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
have hB' : -(u - q + 3*q) ≠ 0 := by
  intro h
  apply hB
  linarith
exact FLT (u - q - 3*q) (-(u - q + 3*q)) x hA hB' hX key"""])
st("P14","Ramanujan constructed the first consistent 4d chiral gauge theory from his hospital bed in Putney, with a mixed gauge-gravitational anomaly [18]","claim",[],NF,note="historical remark; no formal content")
st("P15","Footnote [18]: 1729 = 1^3+12^3 = 9^3+10^3","claim",[],"translated_ok","","(1:ℤ)^3 + 12^3 = 9^3 + 10^3 ∧ (1:ℤ)^3 + 12^3 = 1729",["norm_num"],note="arithmetic aside")
st("P16","From the first equation of (1), u + d is even","claim",["P03"],"translated_ok","(q u d : ℤ) (h1 : 2*q - u - d = 0)","∃ k : ℤ, u + d = 2*k",["exact ⟨q, by linarith⟩"])
st("P17","Therefore u - d is even and we can write u - d = 2y","transfer",["P16"],"translated_ok","(q u d : ℤ) (h1 : 2*q - u - d = 0)","∃ y : ℤ, u - d = 2*y",["exact ⟨u - q, by linarith⟩"])
st("P18","The second equation of (1) sets l = -3q","claim",["P04"],"translated_ok","(q l : ℤ) (h2 : 3*q + l = 0)","l = -3*q",["linarith"])
st("P19","Substituting into (2), the cubic becomes (6): x^3 + 18 q y^2 + 54 q^3 = 0","claim",["P05","P17","P18"],"translated_ok",
   FIVE+" (y : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hy : u - d = 2*y) (hc : "+CUB+")","x^3 + 18*q*y^2 + 54*q^3 = 0",
   ["""have hd : d = 2*q - u := by linarith
have hl : l = -3*q := by linarith
have hy' : y = u - q := by linarith
subst hd
subst hl
subst hy'
linear_combination (-1:ℤ) * hc"""])
st("P20","(converse, implicit) (6) together with the linear relations gives back the cubic (2)","claim",["P19"],"translated_ok",
   FIVE+" (y : ℤ) (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hy : u - d = 2*y) (h6 : x^3 + 18*q*y^2 + 54*q^3 = 0)",CUB,
   ["""have hd : d = 2*q - u := by linarith
have hl : l = -3*q := by linarith
have hy' : y = u - q := by linarith
subst hd
subst hl
subst hy'
linear_combination (-1:ℤ) * h6"""],implicit=True)
st("P21","The trivial solution x = q = 0 corresponds to (4)","claim",["P19"],"translated_ok",
   FIVE+" (h1 : 2*q - u - d = 0) (h2 : 3*q + l = 0) (hx : x = 0) (hq : q = 0)",R4,
   ["exact ⟨hq, by linarith, hx, by linarith⟩"])
st("P22","Any further solution necessarily has q != 0","claim",["P19"],"translated_ok","(x q y : ℤ) (h6 : x^3 + 18*q*y^2 + 54*q^3 = 0) (hn : ¬ (x = 0 ∧ q = 0))","q ≠ 0",
   ["""intro hq
apply hn
refine ⟨?_, hq⟩
subst hq
have h : x^3 = 0 := by linarith
exact pow_eq_zero_iff (by norm_num) |>.mp h"""])
st("P23","Since (6) is homogeneous, w.l.o.g. rescale q = 1 and look for rational solutions of (7): x^3 + 18y^2 + 54 = 0","transfer",["P22"],"translated_ok",
   "(x q y : ℚ) (hq : q ≠ 0) (h6 : x^3 + 18*q*y^2 + 54*q^3 = 0)","(x/q)^3 + 18*(y/q)^2 + 54 = 0",
   ["""have e : (x/q)^3 + 18*(y/q)^2 + 54 = (x^3 + 18*q*y^2 + 54*q^3) / q^3 := by
  field_simp
rw [e, h6]
simp"""])
st("P24","(7) is a 'rather special' elliptic curve","claim",["P23"],NF,note="elliptic curves / vague 'special' absent from pack")
CV="(v w x y : ℚ) (hvw : v + w ≠ 0) (hx : x = -6/(v+w)) (hy : y = 3*(v-w)/(v+w))"
KEY="""have key : x^3 + 18*y^2 + 54 = 216*(v^3 + w^3 - 1)/(v+w)^3 := by
  subst hx
  subst hy
  field_simp
  ring"""
st("P25a","Coordinates x=-6/(v+w), y=3(v-w)/(v+w): a solution of (8) v^3+w^3=1 gives a solution of (7)","claim",["P23"],"translated_ok",
   CV+" (h : v^3 + w^3 = 1)","x^3 + 18*y^2 + 54 = 0",[KEY+"\nrw [key, h]\nsimp"])
st("P25b","Coordinates change (converse): a solution of (7) gives a solution of (8) v^3+w^3=1","claim",["P23"],"translated_ok",
   CV+" (h : x^3 + 18*y^2 + 54 = 0)","v^3 + w^3 = 1",
   [KEY+"""
rw [h] at key
have hne : (v+w)^3 ≠ 0 := pow_ne_zero 3 hvw
have h0 : 216*(v^3 + w^3 - 1) = 0 := by
  have := key
  field_simp at this
  linarith
linarith"""])
st("P26","(implicit) every rational solution (x,y) of (7) is of the form above for some rational v,w with v+w != 0","claim",["P25a"],"translated_ok",
   "(x y : ℚ) (h : x^3 + 18*y^2 + 54 = 0)","∃ v w : ℚ, v + w ≠ 0 ∧ x = -6/(v+w) ∧ y = 3*(v-w)/(v+w)",
   ["""have hx0 : x ≠ 0 := by
  rintro rfl
  nlinarith [sq_nonneg y]
have hs : -(3+y)/x + (y-3)/x = -6/x := by ring
have hd : -(3+y)/x - (y-3)/x = -2*y/x := by ring
refine ⟨-(3+y)/x, (y-3)/x, ?_, ?_, ?_⟩
· rw [hs]
  exact div_ne_zero (by norm_num) hx0
· rw [hs]
  field_simp
· rw [hs, hd]
  field_simp
  ring"""],implicit=True)
st("P27","A non-trivial rational solution of (8) would imply a non-trivial integer solution of v^3 + w^3 = z^3","transfer",["P25b"],"translated_ok",
   "(v w : ℚ) (hv : v ≠ 0) (hw : w ≠ 0) (h : v^3 + w^3 = 1)","∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a^3 + b^3 = c^3",
   ["""have hdv : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
have hdw : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_nz
have e1 : (v.num : ℚ) = v * v.den := (Rat.mul_den_eq_num v).symm
have e2 : (w.num : ℚ) = w * w.den := (Rat.mul_den_eq_num w).symm
refine ⟨v.num * w.den, w.num * v.den, (v.den : ℤ) * w.den, ?_, ?_, ?_, ?_⟩
· exact mul_ne_zero (Rat.num_ne_zero.mpr hv) (by exact_mod_cast w.den_nz)
· exact mul_ne_zero (Rat.num_ne_zero.mpr hw) (by exact_mod_cast v.den_nz)
· exact mul_ne_zero (by exact_mod_cast v.den_nz) (by exact_mod_cast w.den_nz)
· have key : (((v.num * w.den : ℤ)) : ℚ)^3 + (((w.num * v.den : ℤ)) : ℚ)^3 = ((((v.den : ℤ) * w.den : ℤ)) : ℚ)^3 := by
    push_cast
    rw [e1, e2]
    linear_combination ((v.den : ℚ) * w.den)^3 * h
  exact_mod_cast key"""],note="clearing denominators")
st("P28","There are no non-trivial integer solutions of v^3 + w^3 = z^3 (Euler [19], Fermat n=3)","imported_premise",[],"closed_by_library","(a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)","a^3 + b^3 ≠ c^3",
   ["exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) a b c ha hb hc"],note="Mathlib fermatLastTheoremThree")
st("P29","The trivial solutions of (8) are v=1,w=0 and v=0,w=1","claim",["P28"],"translated_ok","(v w : ℚ) (h : v^3 + w^3 = 1) (hvw : v = 0 ∨ w = 0)","(v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 1)",
   ["""rcases hvw with rfl | rfl
· right
  have h3 : w^3 = 1^3 := by linarith
  exact ⟨rfl, (Odd.strictMono_pow (by decide : Odd 3)).injective h3⟩
· left
  have h3 : v^3 = 1^3 := by linarith
  exact ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective h3, rfl⟩"""])
st("P30","These trivial solutions reproduce the hypercharge assignments (5) (q=1: x=-6, u-d=2y=±6)","claim",["P29","P25a"],"translated_ok",
   CV+" (h : (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 1))","x = -6*1 ∧ (2*y = 6*1 ∨ 2*y = -6*1)",
   ["""rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
· subst hx
  subst hy
  norm_num
· subst hx
  subst hy
  norm_num"""])
st("P31","Main claim: there are precisely two integer solutions to (1),(2), namely (4) and (5) (both directions: P11a, P11b)","claim",["P11a","P11b"],"translated_ok",
   FIVE+" ","(2*q - u - d = 0 ∧ 3*q + l = 0 ∧ "+CUB+") ↔ ("+R4+" ∨ "+R5+")",
   ["""constructor
· rintro ⟨h1, h2, hc⟩
  exact P11a q l u d x h1 h2 hc
· intro h
  exact P11b q l u d x h"""],header="LEMMAS",note="uses P11a,P11b as context lemmas (R7)")
st("P32","With a right-handed neutrino and a Majorana mass, the RHN cannot carry hypercharge and all results are unchanged","claim",[],NF,note="RHN, Majorana mass absent from pack")
st("P33","Without Majorana mass, RHN hypercharge nu; with gauge group R the combined gauge+gravitational anomalies no longer impose quantisation","claim",[],NF,note="RHN absent")
st("P34","With gauge group U(1), (8) is replaced by the Fermat surface v^3+w^3+t^3=1 with nu=6t/(v+w)","claim",["P25a"],NF,note="RHN absent from pack")
st("P35","The surface has many non-trivial rational solutions, including taxicab numbers","claim",["P34"],NF,note="depends on P34 objects")
st("P36","Gravitational anomaly cancels only for the trivial solutions in which two of the numbers coincide","claim",["P34"],NF,note="depends on P34")
st("P37","These trivial solutions form a 2-parameter family of rational linear combinations of SM hypercharge and B-L","claim",["P36"],NF,note="B-L not in pack")
