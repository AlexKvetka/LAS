import json, textwrap, sys
C = {x['step_id']: x['lean_statement'] for x in json.load(open('../e2e/candidates_e2e0.json')) if x['step_id'] in 'S03 S04 S06 S07 S09 S10 S27 S46'.split()}
ind = lambda s, n: textwrap.indent(s.strip('\n'), ' ' * n)
P = {}  # variants: id -> (step, proof)

P['S03_v1'] = ('S03', r'''
intro P H
refine ⟨?_, gramVector_inr_sum_sq_le_inl H, ?_⟩
· rw [gramVector_inl_zero_eq]
  constructor
  · intro h
    have h1 : ‖H.Φ1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖]
    have h2 : ‖H.Φ2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖]
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]
· simp [potential, massTerm, quarticTerm]
''')

S04 = r'''
intro P H h0 k hk
have h0ne : H.gramVector (Sum.inl 0) ≠ 0 := h0.ne'
have hg : ∀ a, H.gramVector (Sum.inr a) = H.gramVector (Sum.inl 0) * k a := by
  intro a
  rw [hk a]
  field_simp
have h01 : P.η (Sum.inr 0) (Sum.inl 0) = P.η (Sum.inl 0) (Sum.inr 0) := P.η_symm _ _
have h11 : P.η (Sum.inr 1) (Sum.inl 0) = P.η (Sum.inl 0) (Sum.inr 1) := P.η_symm _ _
have h21 : P.η (Sum.inr 2) (Sum.inl 0) = P.η (Sum.inl 0) (Sum.inr 2) := P.η_symm _ _
constructor
· rw [massTerm_eq_gramVector]
  simp [massTermReduced, Fintype.sum_sum_type, Fin.sum_univ_three, hg] <;> ring
· rw [quarticTerm_eq_gramVector]
  simp [quarticTermReduced, Fintype.sum_sum_type, Fin.sum_univ_three, hg, h01, h11, h21] <;> ring
'''
P['S04_v1'] = ('S04', S04)
S04T = C['S04']
HAVE04 = "have s04 : " + S04T + " := by\n" + ind(S04, 2) + "\n"
MKK = r'''
have mkk : ∀ H : TwoHiggsDoublet, 0 < H.gramVector (Sum.inl 0) → ∃ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 ∧ ∀ a, k a = H.gramVector (Sum.inr a) / H.gramVector (Sum.inl 0) := by
  intro H h0
  have hsum := gramVector_inr_sum_sq_le_inl H
  rw [Fin.sum_univ_three] at hsum
  set k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun a => H.gramVector (Sum.inr a) / H.gramVector (Sum.inl 0)) with hkdef
  refine ⟨k, ?_, fun a => rfl⟩
  have h2 : ‖k‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have e : ∀ i : Fin 3, ‖k i‖ ^ 2 = (H.gramVector (Sum.inr i)) ^ 2 / (H.gramVector (Sum.inl 0)) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      show (H.gramVector (Sum.inr i) / H.gramVector (Sum.inl 0)) ^ 2 = _
      rw [div_pow]
    rw [e, e, e, ← add_div, ← add_div, div_le_one (pow_pos h0 2)]
    exact hsum
  nlinarith [norm_nonneg k]
'''
FWD = r'''
obtain ⟨c, hc⟩ := hP
refine ⟨c, fun t ht k hk => ?_⟩
have htne : t ≠ 0 := ht.ne'
have hk2 : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
have hsq : ∑ a : Fin 3, (t * k a) ^ 2 ≤ t ^ 2 := by
  have h := hk2
  rw [PiLp.norm_sq_eq_of_L2] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  calc ∑ a : Fin 3, (t * k a) ^ 2 = t ^ 2 * ∑ a : Fin 3, (k a) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by ring)
    _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    _ = t ^ 2 := mul_one _
obtain ⟨H, hH⟩ := gramVector_surjective (Sum.elim (fun _ => t) (fun a => t * k a)) (by simpa using ht.le) (by simpa using hsq)
have hg0 : H.gramVector (Sum.inl 0) = t := by rw [hH]; simp
have hga : ∀ a, H.gramVector (Sum.inr a) = t * k a := by intro a; rw [hH]; simp
have h0 : 0 < H.gramVector (Sum.inl 0) := by rw [hg0]; exact ht
have s := s04 P H h0 k (fun a => by rw [hga a, hg0]; field_simp)
have h := hc H
unfold potential at h
rw [s.1, s.2, hg0] at h
first | linarith | nlinarith [h]
'''
BWD = r'''
rintro ⟨c, hc⟩
refine ⟨min c 0, fun H => ?_⟩
rcases (gramVector_inl_nonneg H).eq_or_lt with h0 | h0
· have hs := gramVector_inl_zero_eq H
  have h1 : ‖H.Φ1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖]
  have h2 : ‖H.Φ2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H.Φ1‖, sq_nonneg ‖H.Φ2‖]
  have e1 : H.Φ1 = 0 := by simpa using h1
  have e2 : H.Φ2 = 0 := by simpa using h2
  have hz : potential P H = 0 := by
    simp [potential, massTerm, quarticTerm, e1, e2]
  rw [hz]
  exact min_le_right _ _
· obtain ⟨k, hk1, hk⟩ := mkk H h0
  have s := s04 P H h0 k hk
  have h := hc _ h0 k hk1
  unfold potential
  rw [s.1, s.2]
  have hm := min_le_left c 0
  first | linarith | nlinarith [h, hm]
'''
S06 = "intro P\n" + HAVE04 + MKK + "constructor\n· intro hP\n" + ind(FWD, 2) + "\n· " + ind(BWD, 2).lstrip() + "\n"
P['S06_v1'] = ('S06', S06)
# forward part as reusable have (stable -> bound), for S07
FWDSTAT = "have fwd : ∀ P : PotentialParameters, PotentialIsStable P → ∃ c : ℝ, ∀ t : ℝ, 0 < t → ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → c ≤ t^2 * quarticTermReduced P k + t * massTermReduced P k := by\n  intro P hP\n" + ind(HAVE04, 2) + "\n" + ind(FWD, 2) + "\n"
S07LIB = r'''
intro P hP k hk
have hk2 : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
have hq := quarticTermReduced_nonneg_of_potentialIsStable P hP k hk2
rcases hq.eq_or_lt with h | h
· right
  exact ⟨h.symm, massTermReduced_pos_of_quarticTermReduced_zero_potentialIsStable P hP k hk2 h.symm⟩
· left; exact h
'''
P['S07_lib'] = ('S07', S07LIB)
S07GEN = FWDSTAT + r'''
intro P hP k hk
obtain ⟨c, hc⟩ := fwd P hP
rcases lt_trichotomy (quarticTermReduced P k) 0 with hq | hq | hq
· exfalso
  set q := quarticTermReduced P k with hqd
  set m := massTermReduced P k with hmd
  have hs : 0 < -q := by linarith
  set t : ℝ := (|c| + |m| + 1) / (-q) + 1 with htd
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (|c| + |m| + 1) / (-q) := by positivity
    linarith
  have ht0 : 0 < t := by linarith
  have hsne : -q ≠ 0 := hs.ne'
  have hts : t * (-q) = |c| + |m| + 1 + (-q) := by
    rw [htd, add_mul, div_mul_cancel₀ _ hsne, one_mul]
  have hw : m - |m| - |c| - 1 - (-q) ≤ 0 := by
    nlinarith [le_abs_self m, abs_nonneg c, abs_nonneg m]
  have h := hc t ht0 k hk
  have e : t ^ 2 * q + t * m = t * (m - |m| - |c| - 1 - (-q)) := by nlinarith [hts]
  have hle : t * (m - |m| - |c| - 1 - (-q)) ≤ (m - |m| - |c| - 1 - (-q)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 hw)]
  nlinarith [neg_abs_le c, le_abs_self c, abs_nonneg c, abs_nonneg m, le_abs_self m]
· by_cases hm : 0 ≤ massTermReduced P k
  · right; exact ⟨hq, hm⟩
  · exfalso
    push_neg at hm
    set m := massTermReduced P k with hmd
    have hs : 0 < -m := by linarith
    set t : ℝ := (|c| + 1) / (-m) with htd
    have ht0 : 0 < t := by positivity
    have hsne : -m ≠ 0 := hs.ne'
    have hts : t * (-m) = |c| + 1 := by rw [htd, div_mul_cancel₀ _ hsne]
    have h := hc t ht0 k hk
    rw [hq] at h
    nlinarith [neg_abs_le c, le_abs_self c, abs_nonneg c]
· left; exact hq
'''
P['S07_gen'] = ('S07', S07GEN)
S09 = "intro P h\n" + HAVE04 + MKK + r'''
refine ⟨fun k hk => Or.inl (h k hk), ?_⟩
intro M
have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_closedBall _ _
have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty := ⟨0, by simp⟩
have hq : Continuous (quarticTermReduced P) := by unfold quarticTermReduced; fun_prop
have hm : Continuous (massTermReduced P) := by unfold massTermReduced; fun_prop
obtain ⟨k1, hk1, hmin1⟩ := hK.exists_isMinOn hne hq.continuousOn
obtain ⟨k2, hk2, hmin2⟩ := hK.exists_isMinOn hne hm.continuousOn
have key : ∃ a b : ℝ, 0 < a ∧ (∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → a ≤ quarticTermReduced P k) ∧ (∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → b ≤ massTermReduced P k) := by
  refine ⟨quarticTermReduced P k1, massTermReduced P k2, h k1 (by simpa using hk1), ?_, ?_⟩
  · intro k hk
    exact isMinOn_iff.mp hmin1 k (by simpa using hk)
  · intro k hk
    exact isMinOn_iff.mp hmin2 k (by simpa using hk)
obtain ⟨a, b, ha, hqa, hmb⟩ := key
refine ⟨1 + (|M| + |b|) / a, fun H hH => ?_⟩
have hx : 0 ≤ (|M| + |b|) / a := by positivity
have hR : 0 < 1 + (|M| + |b|) / a := by linarith
have h0 : 0 < H.gramVector (Sum.inl 0) := lt_of_lt_of_le hR hH
obtain ⟨k, hk1, hk⟩ := mkk H h0
have s := s04 P H h0 k hk
unfold potential
rw [s.1, s.2]
have h1 := hqa k hk1
have h2 := hmb k hk1
generalize H.gramVector (Sum.inl 0) = t at *
have ht1 : 1 ≤ t := by linarith
have hdiv : (|M| + |b|) / a * a = |M| + |b| := div_mul_cancel₀ _ ha.ne'
have hta : a + |M| + |b| ≤ t * a := by nlinarith [mul_le_mul_of_nonneg_right hH ha.le]
have hm' : t * b ≤ t * massTermReduced P k := mul_le_mul_of_nonneg_left h2 h0.le
have hq' : t ^ 2 * a ≤ t ^ 2 * quarticTermReduced P k := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
have h3 : t * (a + |M| + |b|) ≤ t * (t * a) := mul_le_mul_of_nonneg_left hta h0.le
have h4 : -(t * |b|) ≤ t * b := by nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le b) h0.le]
have h5 : |M| ≤ t * |M| := by nlinarith [mul_le_mul_of_nonneg_right ht1 (abs_nonneg M)]
nlinarith [le_abs_self M, mul_pos h0 ha]
'''
P['S09_v1'] = ('S09', S09)
P['S46_v1'] = ('S46', r'''
intro P k hk
have h2 : ‖k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg k]
have h3 : ∑ a : Fin 3, k a ^ 2 ≤ 1 := by
  rw [PiLp.norm_sq_eq_of_L2] at h2
  simpa using h2
obtain ⟨H, hH⟩ := gramVector_surjective (Sum.elim (fun _ => (1 : ℝ)) (fun a => k a)) (by simp) (by simpa using h3)
refine ⟨H, ?_, ?_⟩
· rw [hH]; simp
· intro a
  rw [hH]; simp
''')
tasks = []
for i, (st, pr) in P.items():
    stmt = C[st]
    tasks.append({'task': 'prove', 'id': 'B42_' + i, 'model': 'sonnet', 'statement': stmt, 'proof': pr.strip('\n')})
# S27 refutation
tasks.append({'task': 'prove', 'id': 'B42_S27_refute_v1', 'model': 'sonnet', 'statement': '¬ (' + C['S27'] + ')', 'proof': r'''
intro h
obtain ⟨P, hP, hc⟩ := forall_reduced_exists_not_potentialIsStable
apply hP
refine (h P (fun k hk => (hc k (by nlinarith [norm_nonneg k])).1)).mpr (fun k hk hq => (hc k (by nlinarith [norm_nonneg k])).2 hq)
'''.strip('\n')})
json.dump(tasks, open(sys.argv[1], 'w'), ensure_ascii=False, indent=1)
print(len(tasks))
