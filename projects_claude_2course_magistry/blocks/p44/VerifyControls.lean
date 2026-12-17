import Mathlib
universe u_1 u_2 u_3
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Nat.maxPrimeFac_le [78d13ed751ba3549]
example : ∀ {n : ℕ}, n.maxPrimeFac ≤ n := @_root_.Nat.maxPrimeFac_le
example : ¬(∀ {x : ℕ}, x.maxPrimeFac < x) := by
  intro h
  have bad := @h 2
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Real.nat_sqrt_le_real_sqrt [2a064793ed96d371]
example : ∀ {a : ℕ}, ↑a.sqrt ≤ √↑a := @_root_.Real.nat_sqrt_le_real_sqrt
example : ¬(∀ {x : ℕ}, ↑x.sqrt < √↑x) := by
  intro h
  have bad := @h 0
  norm_num at bad

-- Fin.succAbove_of_castSucc_lt [0b9fa77f0c4b69f3]
example : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n), i.castSucc < p → p.succAbove i = i.castSucc := @_root_.Fin.succAbove_of_castSucc_lt
example : ¬(∀ {x : ℕ} (p : Fin (x + 1)) (i : Fin x), i.castSucc ≤ p → p.succAbove i = i.castSucc) := by
  intro h
  have bad := @h 1 0 0 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Fin.val_fin_lt [e9dff594e99722b2]
example : ∀ {n : ℕ} {a b : Fin n}, ↑a < ↑b ↔ a < b := @_root_.Fin.val_fin_lt
example : ¬(∀ {x : ℕ} {a b : Fin x}, ↑a ≤ ↑b ↔ a < b) := by
  intro h
  have bad := @h 1 0 0
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.smoothNumbers_compl [c74035d91940f1dc]
example : ∀ (N : ℕ), N.smoothNumbersᶜ \ {0} ⊆ {n | N ≤ n} := @_root_.Nat.smoothNumbers_compl
example : ¬(∀ (x : ℕ), x.smoothNumbersᶜ \ {0} ⊆ {n | x < n}) := by
  intro h
  have bad := @h 2 2
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.add_two_le_nth_prime [2e38cf3a6fe0c2a1]
example : ∀ (n : ℕ), n + 2 ≤ Nat.nth Nat.Prime n := @_root_.Nat.add_two_le_nth_prime
example : ¬(∀ (x : ℕ), x + 2 < Nat.nth Nat.Prime x) := by
  intro h
  have bad := h 0
  rw [Nat.nth_prime_zero_eq_two] at bad
  omega

-- Nat.le_maxPrimeFac [56833f0a39ed6293]
example : ∀ {n p : ℕ}, n ≠ 0 → Nat.Prime p → p ∣ n → p ≤ n.maxPrimeFac := @_root_.Nat.le_maxPrimeFac
example : ¬(∀ {x p : ℕ}, x ≠ 0 → Nat.Prime p → p ∣ x → p < x.maxPrimeFac) := by
  intro h
  have bad := @h 2 2 (by decide) (by decide) (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.pow_nthRoot_le_iff [7de3868dee1c0cc9]
example : ∀ {n a : ℕ}, n.nthRoot a ^ n ≤ a ↔ n ≠ 0 ∨ a ≠ 0 := @_root_.Nat.pow_nthRoot_le_iff
example : ¬(∀ {x a : ℕ}, x.nthRoot a ^ x < a ↔ x ≠ 0 ∨ a ≠ 0) := by
  intro h
  have bad := @h 1 1
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.choose_le_middle [b02707600b66ae29]
example : ∀ (r n : ℕ), n.choose r ≤ n.choose (n / 2) := @_root_.Nat.choose_le_middle
example : ¬(∀ (x n : ℕ), n.choose x < n.choose (n / 2)) := by
  intro h
  have bad := @h 0 0
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Fin.castSucc_pos' [a83e6f7711abf2c6]
example : ∀ {n : ℕ} [inst : NeZero n] {i : Fin n}, 0 < i → 0 < i.castSucc := @_root_.Fin.castSucc_pos'
example : ¬(∀ {x : ℕ} [inst : NeZero x] {i : Fin x}, 0 ≤ i → 0 < i.castSucc) := by
  intro h
  have bad := @h 1 (by infer_instance) 0 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.fib_add_two [75c4df3e4bfc4c4c]
example : ∀ {n : ℕ}, Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := @_root_.Nat.fib_add_two
example : ¬(∀ {x : ℕ}, Nat.fib (x + 3) = Nat.fib x + Nat.fib (x + 1)) := by
  intro h
  have bad := @h 0
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.odd_totient_iff [8a719e25f8d15328]
example : ∀ {n : ℕ}, Odd n.totient ↔ n = 1 ∨ n = 2 := @_root_.Nat.odd_totient_iff
example : ¬(∀ {x : ℕ}, Odd x.totient ↔ x = 1 ∨ x = 3) := by
  intro h
  have bad := @h 3
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.Prime.mod_two_eq_one_iff_ne_two [59f91f04570421fe]
example : ∀ {p : ℕ}, Nat.Prime p → (p % 2 = 1 ↔ p ≠ 2) := @_root_.Nat.Prime.mod_two_eq_one_iff_ne_two
example : ¬(∀ {x : ℕ}, Nat.Prime x → (x % 3 = 1 ↔ x ≠ 2)) := by
  intro h
  have bad := @h 3 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.digits_lt_base' [e47a9f67c87088b6]
example : ∀ {b m d : ℕ}, d ∈ (b + 2).digits m → d < b + 2 := @_root_.Nat.digits_lt_base'
example : ¬(∀ {x m d : ℕ}, d ∈ (x + 2).digits m → d < x + 1) := by
  intro h
  have bad := @h 0 1 1 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.factorization_eq_zero_iff' [dc6be4730e36d902]
example : ∀ (n : ℕ), n.factorization = 0 ↔ n = 0 ∨ n = 1 := @_root_.Nat.factorization_eq_zero_iff'
example : ¬(∀ (x : ℕ), x.factorization = 0 ↔ x = 0 ∨ x = 2) := by
  intro h
  exact (by decide : ¬ ((1 : ℕ) = 0 ∨ 1 = 2)) ((@h 1).mp (by simp))

-- List.Nat.length_antidiagonal [770e6dedfe4b0e8d]
example : ∀ (n : ℕ), (List.Nat.antidiagonal n).length = n + 1 := @_root_.List.Nat.length_antidiagonal
example : ¬(∀ (x : ℕ), (List.Nat.antidiagonal x).length = x + 2) := by
  intro h
  have bad := @h 0
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.totient_prime_pow_succ [8c4792191152ff4e]
example : ∀ {p : ℕ}, Nat.Prime p → ∀ (n : ℕ), (p ^ (n + 1)).totient = p ^ n * (p - 1) := @_root_.Nat.totient_prime_pow_succ
example : ¬(∀ {x : ℕ}, Nat.Prime x → ∀ (n : ℕ), (x ^ (n + 2)).totient = x ^ n * (x - 1)) := by
  intro h
  have bad := @h 2 (by decide) 0
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.nthRoot_eq_of_le_of_lt [84120de0f5bc977d]
example : ∀ {n a b : ℕ}, a ^ n ≤ b → b < (a + 1) ^ n → n.nthRoot b = a := @_root_.Nat.nthRoot_eq_of_le_of_lt
example : ¬(∀ {x a b : ℕ}, a ^ x ≤ b → b < (a + 2) ^ x → x.nthRoot b = a) := by
  intro h
  have bad := @h 1 1 2 (by decide) (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.ofDigits_lt_base_pow_length' [1d6fac0f0759158c]
example : ∀ {b : ℕ} {l : List ℕ}, (∀ x ∈ l, x < b + 2) → Nat.ofDigits (b + 2) l < (b + 2) ^ l.length := @_root_.Nat.ofDigits_lt_base_pow_length'
example : ¬(∀ {y : ℕ} {l : List ℕ}, (∀ x ∈ l, x < y + 2) → Nat.ofDigits (y + 2) l < (y + 1) ^ l.length) := by
  intro h
  have bad := @h 0 [1] (by simp)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.factorial_mul_ascFactorial [098a3d7b8d87f2a3]
example : ∀ (n k : ℕ), n.factorial * (n + 1).ascFactorial k = (n + k).factorial := @_root_.Nat.factorial_mul_ascFactorial
example : ¬(∀ (x k : ℕ), x.factorial * (x + 2).ascFactorial k = (x + k).factorial) := by
  intro h
  have bad := @h 1 1
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.factorization_mul [0ad1a584e8ffa9f7]
example : ∀ {a b : ℕ}, (h : a ≠ 0) → b ≠ 0 → (a * b).factorization = a.factorization + b.factorization := @_root_.Nat.factorization_mul
example : (∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → (a * b).factorization = a.factorization + b.factorization) = (∀ {a b : ℕ}, (h : a ≠ 0) → b ≠ 0 → (a * b).factorization = a.factorization + b.factorization) := rfl
example : ¬(∀ {x b : ℕ}, b ≠ 0 → (x * b).factorization = x.factorization + b.factorization) := by
  intro h
  have bad := congrArg (fun f : ℕ →₀ ℕ => f 2) (@h 0 2 (by decide))
  norm_num [Nat.Prime.factorization_self Nat.prime_two] at bad

-- Nat.coprime_of_fermatPsp [6f54ab3bba2d6746]
example : ∀ {n b : ℕ}, (h : n.FermatPsp b) → 1 ≤ b → n.Coprime b := @_root_.Nat.coprime_of_fermatPsp
example : (∀ {n b : ℕ}, n.FermatPsp b → 1 ≤ b → n.Coprime b) = (∀ {n b : ℕ}, (h : n.FermatPsp b) → 1 ≤ b → n.Coprime b) := rfl
example : ¬(∀ {x b : ℕ}, 1 ≤ b → x.Coprime b) := by
  intro h
  have bad := @h 2 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.maxPrimeFac_mul [dfd95cc982eb6614]
example : ∀ {m n : ℕ}, (h : m ≠ 0) → n ≠ 0 → (m * n).maxPrimeFac = max m.maxPrimeFac n.maxPrimeFac := @_root_.Nat.maxPrimeFac_mul
example : (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → (m * n).maxPrimeFac = max m.maxPrimeFac n.maxPrimeFac) = (∀ {m n : ℕ}, (h : m ≠ 0) → n ≠ 0 → (m * n).maxPrimeFac = max m.maxPrimeFac n.maxPrimeFac) := rfl
example : ¬(∀ {x n : ℕ}, n ≠ 0 → (x * n).maxPrimeFac = max x.maxPrimeFac n.maxPrimeFac) := by
  intro h
  have bad := @h 0 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Int.dvd_of_dvd_mul_right_of_gcd_one [0d34683ef521069c]
example : ∀ {a b c : ℤ}, a ∣ b * c → (h : a.gcd b = 1) → a ∣ c := @_root_.Int.dvd_of_dvd_mul_right_of_gcd_one
example : (∀ {a b c : ℤ}, a ∣ b * c → a.gcd b = 1 → a ∣ c) = (∀ {a b c : ℤ}, a ∣ b * c → (h : a.gcd b = 1) → a ∣ c) := rfl
example : ¬(∀ {x b c : ℤ}, x ∣ b * c → x ∣ c) := by
  intro h
  have bad := @h 2 2 1 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.eq_one_of_dvd_coprimes [97c96bbf73efaa43]
example : ∀ {a b k : ℕ}, (h : a.Coprime b) → k ∣ a → k ∣ b → k = 1 := @_root_.Nat.eq_one_of_dvd_coprimes
example : (∀ {a b k : ℕ}, a.Coprime b → k ∣ a → k ∣ b → k = 1) = (∀ {a b k : ℕ}, (h : a.Coprime b) → k ∣ a → k ∣ b → k = 1) := rfl
example : ¬(∀ {x b k : ℕ}, k ∣ x → k ∣ b → k = 1) := by
  intro h
  have bad := @h 2 2 2 (by decide) (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Int.dvd_of_dvd_mul_left_of_gcd_one [e65e72433fe795d5]
example : ∀ {a b c : ℤ}, a ∣ b * c → (h : a.gcd c = 1) → a ∣ b := @_root_.Int.dvd_of_dvd_mul_left_of_gcd_one
example : (∀ {a b c : ℤ}, a ∣ b * c → a.gcd c = 1 → a ∣ b) = (∀ {a b c : ℤ}, a ∣ b * c → (h : a.gcd c = 1) → a ∣ b) := rfl
example : ¬(∀ {x b c : ℤ}, x ∣ b * c → x ∣ b) := by
  intro h
  have bad := @h 2 1 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.fermatPsp_base_one [b527e25fe11c0b8b]
example : ∀ {n : ℕ}, 1 < n → (h : ¬Nat.Prime n) → n.FermatPsp 1 := @_root_.Nat.fermatPsp_base_one
example : (∀ {n : ℕ}, 1 < n → ¬Nat.Prime n → n.FermatPsp 1) = (∀ {n : ℕ}, 1 < n → (h : ¬Nat.Prime n) → n.FermatPsp 1) := rfl
example : ¬(∀ {x : ℕ}, 1 < x → x.FermatPsp 1) := by
  intro h
  have bad := @h 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.primeFactors_prime_pow [e14cae414139b676]
example : ∀ {k p : ℕ}, (h : k ≠ 0) → Nat.Prime p → (p ^ k).primeFactors = {p} := @_root_.Nat.primeFactors_prime_pow
example : (∀ {k p : ℕ}, k ≠ 0 → Nat.Prime p → (p ^ k).primeFactors = {p}) = (∀ {k p : ℕ}, (h : k ≠ 0) → Nat.Prime p → (p ^ k).primeFactors = {p}) := rfl
example : ¬(∀ {x p : ℕ}, Nat.Prime p → (p ^ x).primeFactors = {p}) := by
  intro h
  have bad := @h 0 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.gcd_eq_one_of_lt_minFac [82e3029b7f286392]
example : ∀ {n m : ℕ}, m ≠ 0 → (h : m < n.minFac) → n.gcd m = 1 := @_root_.Nat.gcd_eq_one_of_lt_minFac
example : (∀ {n m : ℕ}, m ≠ 0 → m < n.minFac → n.gcd m = 1) = (∀ {n m : ℕ}, m ≠ 0 → (h : m < n.minFac) → n.gcd m = 1) := rfl
example : ¬(∀ {x m : ℕ}, m ≠ 0 → x.gcd m = 1) := by
  intro h
  have bad := @h 2 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.minFac_sq_le_self [5c64d70077664f78]
example : ∀ {n : ℕ}, 0 < n → (h : ¬Nat.Prime n) → n.minFac ^ 2 ≤ n := @_root_.Nat.minFac_sq_le_self
example : (∀ {n : ℕ}, 0 < n → ¬Nat.Prime n → n.minFac ^ 2 ≤ n) = (∀ {n : ℕ}, 0 < n → (h : ¬Nat.Prime n) → n.minFac ^ 2 ≤ n) := rfl
example : ¬(∀ {x : ℕ}, 0 < x → x.minFac ^ 2 ≤ x) := by
  intro h
  have bad := @h 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.maxPrimeFac_pow [7208cf3bbcbee65a]
example : ∀ {k : ℕ}, (h : k ≠ 0) → ∀ (n : ℕ), (n ^ k).maxPrimeFac = n.maxPrimeFac := @_root_.Nat.maxPrimeFac_pow
example : (∀ {k : ℕ}, k ≠ 0 → ∀ (n : ℕ), (n ^ k).maxPrimeFac = n.maxPrimeFac) = (∀ {k : ℕ}, (h : k ≠ 0) → ∀ (n : ℕ), (n ^ k).maxPrimeFac = n.maxPrimeFac) := rfl
example : ¬(∀ {x : ℕ}, ∀ (n : ℕ), (n ^ x).maxPrimeFac = n.maxPrimeFac) := by
  intro h
  have bad := @h 0 2
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.factorization_mul_of_coprime [8c2513288188622c]
example : ∀ {a b : ℕ}, a.Coprime b → (a * b).factorization = a.factorization + b.factorization := @_root_.Nat.factorization_mul_of_coprime
example : ¬(∀ {x b : ℕ}, x.Coprime b → ¬((x * b).factorization = x.factorization + b.factorization)) := by
  intro h
  exact @h 1 1 (by decide) (by simp)

-- Nat.mem_factoredNumbers_of_dvd [e2497ab4ab263796]
example : ∀ {s : Finset ℕ} {m k : ℕ}, m ∈ Nat.factoredNumbers s → k ∣ m → k ∈ Nat.factoredNumbers s := @_root_.Nat.mem_factoredNumbers_of_dvd
example : ¬(∀ {x : Finset ℕ} {m k : ℕ}, m ∈ Nat.factoredNumbers x → k ∣ m → ¬(k ∈ Nat.factoredNumbers x)) := by
  intro h
  exact @h ∅ 1 1 (by native_decide) (by decide) (by native_decide)

-- Nat.mem_primeFactorsList_mul_right [3ea2dd1ba47b82c0]
example : ∀ {p a b : ℕ}, p ∈ b.primeFactorsList → a ≠ 0 → p ∈ (a * b).primeFactorsList := @_root_.Nat.mem_primeFactorsList_mul_right
example : ¬(∀ {x a b : ℕ}, x ∈ b.primeFactorsList → a ≠ 0 → ¬(x ∈ (a * b).primeFactorsList)) := by
  intro h
  have bad := @h 2 1 2 (by native_decide) (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.digits_lt_base [30185985365a10c4]
example : ∀ {b m d : ℕ}, 1 < b → d ∈ b.digits m → d < b := @_root_.Nat.digits_lt_base
example : ¬(∀ {x m d : ℕ}, 1 < x → d ∈ x.digits m → ¬(d < x)) := by
  intro h
  have bad := @h 2 1 1 (by decide) (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.ne_zero_of_mem_smoothNumbers [cf195def80e10feb]
example : ∀ {n m : ℕ}, m ∈ n.smoothNumbers → m ≠ 0 := @_root_.Nat.ne_zero_of_mem_smoothNumbers
example : ¬(∀ {x m : ℕ}, m ∈ x.smoothNumbers → ¬(m ≠ 0)) := by
  intro h
  exact @h 2 1 (Nat.mem_smoothNumbers_of_lt (by decide) (by decide)) (by decide)

-- Nat.coprime_of_lt_minFac [4caca03c5a678b8b]
example : ∀ {n m : ℕ}, m ≠ 0 → m < n.minFac → n.Coprime m := @_root_.Nat.coprime_of_lt_minFac
example : ¬(∀ {x m : ℕ}, m ≠ 0 → m < x.minFac → ¬(x.Coprime m)) := by
  intro h
  have bad := @h 2 1 (by decide) (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.even_pow [c19016be06856881]
example : ∀ {m n : ℕ}, Even (m ^ n) ↔ Even m ∧ n ≠ 0 := @_root_.Nat.even_pow
example : ¬(∀ {x n : ℕ}, ¬(Even (x ^ n) ↔ Even x ∧ n ≠ 0)) := by
  intro h
  exact @h 2 1 (by simp)

-- Nat.mul_mem_factoredNumbers [088bad61edaa9daf]
example : ∀ {s : Finset ℕ} {m n : ℕ}, m ∈ Nat.factoredNumbers s → n ∈ Nat.factoredNumbers s → m * n ∈ Nat.factoredNumbers s := @_root_.Nat.mul_mem_factoredNumbers
example : ¬(∀ {x : Finset ℕ} {m n : ℕ}, m ∈ Nat.factoredNumbers x → n ∈ Nat.factoredNumbers x → ¬(m * n ∈ Nat.factoredNumbers x)) := by
  intro h
  have one : 1 ∈ Nat.factoredNumbers (∅ : Finset ℕ) := by native_decide
  exact @h ∅ 1 1 one one one

-- Nat.mem_smoothNumbers_of_lt [83ccbe17ba27df6b]
example : ∀ {m n : ℕ}, 0 < m → m < n → m ∈ n.smoothNumbers := @_root_.Nat.mem_smoothNumbers_of_lt
example : ¬(∀ {x n : ℕ}, 0 < x → x < n → ¬(x ∈ n.smoothNumbers)) := by
  intro h
  exact @h 1 2 (by decide) (by decide) (Nat.mem_smoothNumbers_of_lt (by decide) (by decide))

-- Nat.Prime.maxPrimeFac_eq_self [6ce5587b8cdffc78]
example : ∀ {p : ℕ}, Nat.Prime p → p.maxPrimeFac = p := @_root_.Nat.Prime.maxPrimeFac_eq_self
example : ¬(∀ {x : ℕ}, Nat.Prime x → ¬(x.maxPrimeFac = x)) := by
  intro h
  have bad := @h 2 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.ModEq.pow_card_sub_one_eq_one [90a3e77f3282d57c]
example : ∀ {p : ℕ}, Nat.Prime p → ∀ {n : ℕ}, n.Coprime p → n ^ (p - 1) ≡ 1 [MOD p] := @_root_.Nat.ModEq.pow_card_sub_one_eq_one
example : ¬(∀ {x : ℕ}, Nat.Prime x → ∀ {n : ℕ}, n.Coprime x → ¬(n ^ (x - 1) ≡ 1 [MOD x])) := by
  intro h
  have bad := @h 2 (by decide) 1 (by decide)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Nat.ofDigits_div_eq_ofDigits_tail [50b60b5f0b2f8a50]
example : ∀ {p : ℕ}, 0 < p → ∀ (digits : List ℕ), (∀ l ∈ digits, l < p) → Nat.ofDigits p digits / p = Nat.ofDigits p digits.tail := @_root_.Nat.ofDigits_div_eq_ofDigits_tail
example : ¬(∀ {x : ℕ}, 0 < x → ∀ (digits : List ℕ), (∀ l ∈ digits, l < x) → ¬(Nat.ofDigits x digits / x = Nat.ofDigits x digits.tail)) := by
  intro h
  have bad := @h 2 (by decide) [1] (by simp)
  exact (of_decide_eq_false (by first | decide | native_decide)) bad

-- Fin.le_of_surjective [daeca2b38493cfc9]
example : ∀ {m n : ℕ} (f : Fin m → Fin n), Function.Surjective f → n ≤ m := @_root_.Fin.le_of_surjective
example : (∀ {m n : ℕ} (f : Fin m → Fin n), Function.Surjective f → n ≤ m) = (∀ {x n : ℕ} (f : Fin x → Fin n), Function.Surjective f → n ≤ x) := rfl

-- Fin.le_of_embedding [600f090f2a1acd12]
example : ∀ {m n : ℕ} (f : Fin m ↪ Fin n), m ≤ n := @_root_.Fin.le_of_embedding
example : (∀ {m n : ℕ} (f : Fin m ↪ Fin n), m ≤ n) = (∀ {x n : ℕ} (f : Fin x ↪ Fin n), x ≤ n) := rfl

-- Fin.range_succAbove [735ced2753fdf8c2]
example : ∀ {n : ℕ} (p : Fin (n + 1)), Set.range p.succAbove = {p}ᶜ := @_root_.Fin.range_succAbove
example : (∀ {n : ℕ} (p : Fin (n + 1)), Set.range p.succAbove = {p}ᶜ) = (∀ {x : ℕ} (p : Fin (x + 1)), Set.range p.succAbove = {p}ᶜ) := rfl

-- Fin.succAbove_right_inj [892747afeabfec97]
example : ∀ {n : ℕ} {p : Fin (n + 1)} {i j : Fin n}, p.succAbove i = p.succAbove j ↔ i = j := @_root_.Fin.succAbove_right_inj
example : (∀ {n : ℕ} {p : Fin (n + 1)} {i j : Fin n}, p.succAbove i = p.succAbove j ↔ i = j) = (∀ {x : ℕ} {p : Fin (x + 1)} {i j : Fin x}, p.succAbove i = p.succAbove j ↔ i = j) := rfl

-- Nat.maxPrimeFac_eq_self_iff [410e6ba8edfc00eb]
example : ∀ {n : ℕ}, n.maxPrimeFac = n ↔ n ≤ 1 ∨ Nat.Prime n := @_root_.Nat.maxPrimeFac_eq_self_iff
example : (∀ {n : ℕ}, n.maxPrimeFac = n ↔ n ≤ 1 ∨ Nat.Prime n) = (∀ {x : ℕ}, x.maxPrimeFac = x ↔ x ≤ 1 ∨ Nat.Prime x) := rfl

-- Fin.rev_predAbove [259fb03c4ba5ca37]
example : ∀ {n : ℕ} (p : Fin n) (i : Fin (n + 1)), (p.predAbove i).rev = p.rev.predAbove i.rev := @_root_.Fin.rev_predAbove
example : (∀ {n : ℕ} (p : Fin n) (i : Fin (n + 1)), (p.predAbove i).rev = p.rev.predAbove i.rev) = (∀ {x : ℕ} (p : Fin x) (i : Fin (x + 1)), (p.predAbove i).rev = p.rev.predAbove i.rev) := rfl

-- Nat.mem_smoothNumbers_iff_primeFactors_subset [32635efdd78b8147]
example : ∀ {m n : ℕ}, m ∈ n.smoothNumbers ↔ m ≠ 0 ∧ m.primeFactors ⊆ n.primesBelow := @_root_.Nat.mem_smoothNumbers_iff_primeFactors_subset
example : (∀ {m n : ℕ}, m ∈ n.smoothNumbers ↔ m ≠ 0 ∧ m.primeFactors ⊆ n.primesBelow) = (∀ {x n : ℕ}, x ∈ n.smoothNumbers ↔ x ≠ 0 ∧ x.primeFactors ⊆ n.primesBelow) := rfl

-- Nat.bijOn_ofDigits [9749f0c4c1574183]
example : ∀ {b : ℕ}, 1 < b → ∀ (l : ℕ), Set.BijOn (Nat.ofDigits b) {L | L.length = l ∧ ∀ x ∈ L, x < b} {n | n < b ^ l} := @_root_.Nat.bijOn_ofDigits
example : (∀ {b : ℕ}, 1 < b → ∀ (l : ℕ), Set.BijOn (Nat.ofDigits b) {L | L.length = l ∧ ∀ x ∈ L, x < b} {n | n < b ^ l}) = (∀ {y : ℕ}, 1 < y → ∀ (l : ℕ), Set.BijOn (Nat.ofDigits y) {L | L.length = l ∧ ∀ x ∈ L, x < y} {n | n < y ^ l}) := rfl

-- Nat.isCarmichael_iff_korselt [26103f80d05d5953]
example : ∀ {n : ℕ}, n.IsCarmichael ↔ 2 < n ∧ ¬Nat.Prime n ∧ Squarefree n ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ n → p - 1 ∣ n - 1 := @_root_.Nat.isCarmichael_iff_korselt
example : (∀ {n : ℕ}, n.IsCarmichael ↔ 2 < n ∧ ¬Nat.Prime n ∧ Squarefree n ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ n → p - 1 ∣ n - 1) = (∀ {x : ℕ}, x.IsCarmichael ↔ 2 < x ∧ ¬Nat.Prime x ∧ Squarefree x ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ x → p - 1 ∣ x - 1) := rfl

-- Fin.sum_univ_succAbove [997be1fd0e797813]
example : ∀ {M : Type u_2} [inst : AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (x : Fin (n + 1)), ∑ i, f i = f x + ∑ i, f (x.succAbove i) := @_root_.Fin.sum_univ_succAbove
example : (∀ {M : Type u_2} [inst : AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (x : Fin (n + 1)), ∑ i, f i = f x + ∑ i, f (x.succAbove i)) = (∀ {y : Type u_2} [inst : AddCommMonoid y] {n : ℕ} (f : Fin (n + 1) → y) (x : Fin (n + 1)), ∑ i, f i = f x + ∑ i, f (x.succAbove i)) := rfl

-- Fin.prod_univ_succAbove [ac02f4860d95abdf]
example : ∀ {M : Type u_2} [inst : CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (x : Fin (n + 1)), ∏ i, f i = f x * ∏ i, f (x.succAbove i) := @_root_.Fin.prod_univ_succAbove
example : (∀ {M : Type u_2} [inst : CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (x : Fin (n + 1)), ∏ i, f i = f x * ∏ i, f (x.succAbove i)) = (∀ {y : Type u_2} [inst : CommMonoid y] {n : ℕ} (f : Fin (n + 1) → y) (x : Fin (n + 1)), ∏ i, f i = f x * ∏ i, f (x.succAbove i)) := rfl

-- Nat.mem_smoothNumbers_iff_forall_le [ed28b8980b724093]
example : ∀ {n m : ℕ}, m ∈ n.smoothNumbers ↔ m ≠ 0 ∧ ∀ p ≤ m, Nat.Prime p → p ∣ m → p < n := @_root_.Nat.mem_smoothNumbers_iff_forall_le
example : (∀ {n m : ℕ}, m ∈ n.smoothNumbers ↔ m ≠ 0 ∧ ∀ p ≤ m, Nat.Prime p → p ∣ m → p < n) = (∀ {x m : ℕ}, m ∈ x.smoothNumbers ↔ m ≠ 0 ∧ ∀ p ≤ m, Nat.Prime p → p ∣ m → p < x) := rfl

-- Nat.smoothNumbers_succ [6e7ca0f812d3075b]
example : ∀ {N : ℕ}, ¬Nat.Prime N → (N + 1).smoothNumbers = N.smoothNumbers := @_root_.Nat.smoothNumbers_succ
example : (∀ {N : ℕ}, ¬Nat.Prime N → (N + 1).smoothNumbers = N.smoothNumbers) = (∀ {x : ℕ}, ¬Nat.Prime x → (x + 1).smoothNumbers = x.smoothNumbers) := rfl

-- Nat.card_multiples [f6551df77f0b5565]
example : ∀ (n p : ℕ), {e ∈ Finset.range n | p ∣ e + 1}.card = n / p := @_root_.Nat.card_multiples
example : (∀ (n p : ℕ), {e ∈ Finset.range n | p ∣ e + 1}.card = n / p) = (∀ (x p : ℕ), {e ∈ Finset.range x | p ∣ e + 1}.card = x / p) := rfl

-- Nat.card_multiples' [d6628db735c87b77]
example : ∀ (N n : ℕ), {k ∈ Finset.range N.succ | k ≠ 0 ∧ n ∣ k}.card = N / n := @_root_.Nat.card_multiples'
example : (∀ (N n : ℕ), {k ∈ Finset.range N.succ | k ≠ 0 ∧ n ∣ k}.card = N / n) = (∀ (x n : ℕ), {k ∈ Finset.range x.succ | k ≠ 0 ∧ n ∣ k}.card = x / n) := rfl

-- Nat.Ioc_filter_dvd_card_eq_div [7544e789bafe0eb4]
example : ∀ (n p : ℕ), {x ∈ Finset.Ioc 0 n | p ∣ x}.card = n / p := @_root_.Nat.Ioc_filter_dvd_card_eq_div
example : (∀ (n p : ℕ), {x ∈ Finset.Ioc 0 n | p ∣ x}.card = n / p) = (∀ (y p : ℕ), {x ∈ Finset.Ioc 0 y | p ∣ x}.card = y / p) := rfl

-- Nat.mem_factoredNumbers_iff_primeFactors_subset [fdc0314d54c25f60]
example : ∀ {s : Finset ℕ} {m : ℕ}, m ∈ Nat.factoredNumbers s ↔ m ≠ 0 ∧ m.primeFactors ⊆ s := @_root_.Nat.mem_factoredNumbers_iff_primeFactors_subset
example : (∀ {s : Finset ℕ} {m : ℕ}, m ∈ Nat.factoredNumbers s ↔ m ≠ 0 ∧ m.primeFactors ⊆ s) = (∀ {x : Finset ℕ} {m : ℕ}, m ∈ Nat.factoredNumbers x ↔ m ≠ 0 ∧ m.primeFactors ⊆ x) := rfl

-- Nat.isSquare_iff_even_factorization [2ea0382045af1d8e]
example : ∀ {n : ℕ}, IsSquare n ↔ ∀ (p : ℕ), Nat.Prime p → Even (n.factorization p) := @_root_.Nat.isSquare_iff_even_factorization
example : (∀ {n : ℕ}, IsSquare n ↔ ∀ (p : ℕ), Nat.Prime p → Even (n.factorization p)) = (∀ {x : ℕ}, IsSquare x ↔ ∀ (p : ℕ), Nat.Prime p → Even (x.factorization p)) := rfl

-- Nat.eq_sq_add_sq_iff [9aa97051cb37c0f9]
example : ∀ {n : ℕ}, (∃ x y, n = x ^ 2 + y ^ 2) ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := @_root_.Nat.eq_sq_add_sq_iff
example : (∀ {n : ℕ}, (∃ x y, n = x ^ 2 + y ^ 2) ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) = (∀ {z : ℕ}, (∃ x y, z = x ^ 2 + y ^ 2) ↔ ∀ q ∈ z.primeFactors, q % 4 = 3 → Even (padicValNat q z)) := rfl

-- Nat.ofDigits_lt_base_pow_length [97b5889f5b7284d7]
example : ∀ {b : ℕ} {l : List ℕ}, 1 < b → (∀ x ∈ l, x < b) → Nat.ofDigits b l < b ^ l.length := @_root_.Nat.ofDigits_lt_base_pow_length
example : (∀ {b : ℕ} {l : List ℕ}, 1 < b → (∀ x ∈ l, x < b) → Nat.ofDigits b l < b ^ l.length) = (∀ {y : ℕ} {l : List ℕ}, 1 < y → (∀ x ∈ l, x < y) → Nat.ofDigits y l < y ^ l.length) := rfl

-- Nat.dvd_pow_iff_ceilRoot_dvd [796c5b41aedffcf0]
example : ∀ {a b n : ℕ}, n ≠ 0 → (a ∣ b ^ n ↔ n.ceilRoot a ∣ b) := @_root_.Nat.dvd_pow_iff_ceilRoot_dvd
example : (∀ {a b n : ℕ}, n ≠ 0 → (a ∣ b ^ n ↔ n.ceilRoot a ∣ b)) = (∀ {x b n : ℕ}, n ≠ 0 → (x ∣ b ^ n ↔ n.ceilRoot x ∣ b)) := rfl

-- Nat.pow_mul_mem_smoothNumbers [04f009d7674a2d15]
example : ∀ {p n : ℕ}, p ≠ 0 → ∀ (e : ℕ), n ∈ p.smoothNumbers → p ^ e * n ∈ p.succ.smoothNumbers := @_root_.Nat.pow_mul_mem_smoothNumbers
example : (∀ {p n : ℕ}, p ≠ 0 → ∀ (e : ℕ), n ∈ p.smoothNumbers → p ^ e * n ∈ p.succ.smoothNumbers) = (∀ {x n : ℕ}, x ≠ 0 → ∀ (e : ℕ), n ∈ x.smoothNumbers → x ^ e * n ∈ x.succ.smoothNumbers) := rfl

-- Nat.exists_eq_two_pow_mul_odd [8a999dd0947dd2e2]
example : ∀ {n : ℕ}, n ≠ 0 → ∃ k m, Odd m ∧ n = 2 ^ k * m := @_root_.Nat.exists_eq_two_pow_mul_odd
example : (∀ {n : ℕ}, n ≠ 0 → ∃ k m, Odd m ∧ n = 2 ^ k * m) = (∀ {x : ℕ}, x ≠ 0 → ∃ k m, Odd m ∧ x = 2 ^ k * m) := rfl

-- Nat.eq_pow_of_factorization_eq_single [1e5609d778e6b60a]
example : ∀ {n p k : ℕ}, n ≠ 0 → (n.factorization = fun₀ | p => k) → n = p ^ k := @_root_.Nat.eq_pow_of_factorization_eq_single
example : (∀ {n p k : ℕ}, n ≠ 0 → (n.factorization = fun₀ | p => k) → n = p ^ k) = (∀ {x p k : ℕ}, x ≠ 0 → (x.factorization = fun₀ | p => k) → x = p ^ k) := rfl

-- Nat.exists_prime_lt_and_le_two_mul [ad6c0bc8d19f26db]
example : ∀ (n : ℕ), n ≠ 0 → ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := @_root_.Nat.exists_prime_lt_and_le_two_mul
example : (∀ (n : ℕ), n ≠ 0 → ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n) = (∀ (x : ℕ), x ≠ 0 → ∃ p, Nat.Prime p ∧ x < p ∧ p ≤ 2 * x) := rfl

-- Nat.exists_infinite_primes [6b13979896df9e8b]
example : ∀ (n : ℕ), ∃ p, n ≤ p ∧ Nat.Prime p := @_root_.Nat.exists_infinite_primes
example : (∀ (n : ℕ), ∃ p, n ≤ p ∧ Nat.Prime p) = (∀ (x : ℕ), ∃ p, x ≤ p ∧ Nat.Prime p) := rfl

-- Nat.maxPrimeFac_eq_sSup [cead5d070041524c]
example : ∀ {n : ℕ}, n ≠ 1 → n.maxPrimeFac = sSup {p | Nat.Prime p ∧ p ∣ n} := @_root_.Nat.maxPrimeFac_eq_sSup
example : (∀ {n : ℕ}, n ≠ 1 → n.maxPrimeFac = sSup {p | Nat.Prime p ∧ p ∣ n}) = (∀ {x : ℕ}, x ≠ 1 → x.maxPrimeFac = sSup {p | Nat.Prime p ∧ p ∣ x}) := rfl

-- Nat.coprime_primeFactorsList_disjoint [e07d88021f184b4d]
example : ∀ {a b : ℕ}, a.Coprime b → a.primeFactorsList.Disjoint b.primeFactorsList := @_root_.Nat.coprime_primeFactorsList_disjoint
example : (∀ {a b : ℕ}, a.Coprime b → a.primeFactorsList.Disjoint b.primeFactorsList) = (∀ {x b : ℕ}, x.Coprime b → x.primeFactorsList.Disjoint b.primeFactorsList) := rfl

-- Nat.perm_primeFactorsList_mul [8ffaf675d535ace5]
example : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → (a * b).primeFactorsList.Perm (a.primeFactorsList ++ b.primeFactorsList) := @_root_.Nat.perm_primeFactorsList_mul
example : (∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → (a * b).primeFactorsList.Perm (a.primeFactorsList ++ b.primeFactorsList)) = (∀ {x b : ℕ}, x ≠ 0 → b ≠ 0 → (x * b).primeFactorsList.Perm (x.primeFactorsList ++ b.primeFactorsList)) := rfl

-- Nat.primeFactorsList_add_two [626fe949489fd8ec]
example : ∀ (n : ℕ), (n + 2).primeFactorsList = (n + 2).minFac :: ((n + 2) / (n + 2).minFac).primeFactorsList := @_root_.Nat.primeFactorsList_add_two
example : (∀ (n : ℕ), (n + 2).primeFactorsList = (n + 2).minFac :: ((n + 2) / (n + 2).minFac).primeFactorsList) = (∀ (x : ℕ), (x + 2).primeFactorsList = (x + 2).minFac :: ((x + 2) / (x + 2).minFac).primeFactorsList) := rfl

-- Nat.ModEq.cancel_left_of_coprime [a6c1b7511d2eb138]
example : ∀ {m a b c : ℕ}, m.gcd c = 1 → c * a ≡ c * b [MOD m] → a ≡ b [MOD m] := @_root_.Nat.ModEq.cancel_left_of_coprime
example : (∀ {m a b c : ℕ}, m.gcd c = 1 → c * a ≡ c * b [MOD m] → a ≡ b [MOD m]) = (∀ {x a b c : ℕ}, x.gcd c = 1 → c * a ≡ c * b [MOD x] → a ≡ b [MOD x]) := rfl

-- Nat.Prime.pow_inj [80ebf9a64a2fc838]
example : ∀ {p q m n : ℕ}, Nat.Prime p → Nat.Prime q → p ^ (m + 1) = q ^ (n + 1) → p = q ∧ m = n := @_root_.Nat.Prime.pow_inj
example : (∀ {p q m n : ℕ}, Nat.Prime p → Nat.Prime q → p ^ (m + 1) = q ^ (n + 1) → p = q ∧ m = n) = (∀ {x q m n : ℕ}, Nat.Prime x → Nat.Prime q → x ^ (m + 1) = q ^ (n + 1) → x = q ∧ m = n) := rfl

-- Nat.Icc_factorization_eq_pow_dvd [ea8d2115b21122ab]
example : ∀ (n : ℕ) {p : ℕ}, Nat.Prime p → Finset.Icc 1 (n.factorization p) = {i ∈ Finset.Ico 1 n | p ^ i ∣ n} := @_root_.Nat.Icc_factorization_eq_pow_dvd
example : (∀ (n : ℕ) {p : ℕ}, Nat.Prime p → Finset.Icc 1 (n.factorization p) = {i ∈ Finset.Ico 1 n | p ^ i ∣ n}) = (∀ (x : ℕ) {p : ℕ}, Nat.Prime p → Finset.Icc 1 (x.factorization p) = {i ∈ Finset.Ico 1 x | p ^ i ∣ x}) := rfl
