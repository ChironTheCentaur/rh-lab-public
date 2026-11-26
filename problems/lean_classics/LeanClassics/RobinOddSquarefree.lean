import LeanClassics.Nicolas
import LeanClassics.RobinFinite

/-!
# Robin's inequality for odd `n` and for squarefree `n`

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`, `φ` is `Nat.totient`, `γ` is
`Real.eulerMascheroniConstant`, `N_k = primorialK k` is the product of the first `k` primes.
`RobinIneq n` is `σ(n) < e^γ n log log n` (`LeanClassics.Robin`).

The two statements are Theorems 2 and 1 of Choie, Lichiardopol, Moree and Solé, *On Robin's criterion
for the Riemann hypothesis*, J. Théor. Nombres Bordeaux 19 (2007), arXiv:math/0604314. They prove them
unconditionally on paper. **This file proves them in Lean from one named hypothesis**,
`RSPrimorialBound`, which is an instance of Rosser and Schoenfeld (1962), Theorem 15
(`n/φ(n) < e^γ log log n + 2.50637 / log log n` for `n ≥ 3`, one exception `N_9`, with a constant
below `2.51` there), restricted to primorials `N_k` with `k ≥ 5` and with the constant `2.51`. That
hypothesis is not proved here.

* `RSPrimorialBound`: `∀ k ≥ 5, N_k/φ(N_k) < e^γ L + 2.51/L` with `L = log log N_k`.
* `robinIneq_of_odd`: under `RSPrimorialBound`, every odd `n ∉ {1, 3, 5, 9}` satisfies Robin.
* `robinIneq_of_squarefree`: under `RSPrimorialBound`, every squarefree `n ∉ {1, 2, 3, 5, 6, 10, 30}`
  satisfies Robin.
* `not_robinIneq_odd_exceptions`, `not_robinIneq_squarefree_exceptions`: the listed numbers do fail,
  so both lists are exact.
* Unconditional parts (no hypothesis): `robinIneq_of_odd_of_card_le` (odd `n > 5040` with
  `ω(n) ≤ 4`), `robinIneq_of_squarefree_of_card_le` (squarefree `n > 5040` with `ω(n) ≤ 4`), and
  every `n ≤ 5040` (from `RobinFinite.robinIneq_of_le_5040`).

Proof. `σ(n)/n < n/φ(n)` (`Robin.sigma_div_lt_prod_primeFactors`).
Odd `n`: `φ(2n) = φ(n)` so `n/φ(n) = ½ (2n)/φ(2n) ≤ ½ N_j/φ(N_j)` with `j = ω(n) + 1` and
`N_j ≤ 2n` (primorials are champions, `Nicolas.div_totient_le_primorialK`, `Nicolas.primorialK_le`).
Squarefree `n`: `σ(n)/n = ∏_{p ∣ n} (1 + 1/p) ≤ ∏_{i < k} (1 + 1/p_i)` with `k = ω(n)` and
`N_k ≤ n`, and `∏_{i<k}(1 + 1/p_i) = N_k/φ(N_k) · ∏_{i<k}(1 − p_i⁻²) ≤ (16/25) N_k/φ(N_k)` for `k ≥ 3`.
For `k ≥ 5`, `N_k ≥ 2310` gives `L ≥ 2`, and the factor `½` (odd) or `16/25` (squarefree) absorbs
`2.51/L`. For small `k` the exact values at `N_5 = 2310` suffice once `n > 5040`.
-/

open Real Finset LeanClassics.EulerGammaBounds LeanClassics.Robin LeanClassics.Nicolas
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

namespace LeanClassics.RobinOddSquarefree

/-- Rosser–Schoenfeld (1962, Thm 15) at the primorials `N_k`, `k ≥ 5`, with constant `2.51`.
**A hypothesis, not proved in this file.** -/
def RSPrimorialBound : Prop :=
  ∀ k : ℕ, 5 ≤ k → (primorialK k : ℝ) / (primorialK k).totient <
    exp eulerMascheroniConstant * log (log (primorialK k)) + 2.51 / log (log (primorialK k))

/-- The odd exceptions. -/
def oddExceptions : Finset ℕ := {1, 3, 5, 9}

/-- The squarefree exceptions. -/
def squarefreeExceptions : Finset ℕ := {1, 2, 3, 5, 6, 10, 30}

/-! ### Primorials -/

lemma primorialK_succ_eq (k : ℕ) : primorialK (k + 1) = primorialK k * Nat.nth Nat.Prime k := by
  simp [primorialK, prod_range_succ]

lemma primorialK_mono {j k : ℕ} (h : j ≤ k) : primorialK j ≤ primorialK k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [primorialK_succ_eq]
    exact ih.trans (Nat.le_mul_of_pos_right _ (nth_prime_prime k).pos)

lemma primorialK_five_eq : primorialK 5 = 2310 := primorialK_five

lemma two_le_log_log_of_ge {x : ℝ} (hx : 2048 ≤ x) : 2 ≤ log (log x) := by
  have h2048 : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; norm_num
  have hl : (15 / 2 : ℝ) ≤ log x := by
    have := log_le_log (by norm_num) hx
    linarith [log_two_gt_d9]
  have he : exp 2 ≤ 15 / 2 := by
    have h1 := Real.exp_one_lt_d9
    have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

lemma two_le_log_log_primorialK {k : ℕ} (hk : 5 ≤ k) : 2 ≤ log (log (primorialK k : ℝ)) := by
  apply two_le_log_log_of_ge
  have := primorialK_mono hk
  rw [primorialK_five_eq] at this
  have : (2310 : ℝ) ≤ primorialK k := by exact_mod_cast this
  linarith

lemma two_le_log_log_of_gt_5040 {n : ℕ} (hn : 5040 < n) : 2 ≤ log (log (n : ℝ)) := by
  apply two_le_log_log_of_ge
  have : (5040 : ℝ) < n := by exact_mod_cast hn
  linarith

/-- `N_5/φ(N_5) = 77/16`. -/
lemma primorialK_five_div_totient : (primorialK 5 : ℝ) / (primorialK 5).totient = 77 / 16 := by
  rw [primorialK_div_totient]
  simp only [prod_range_succ, prod_range_zero, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  norm_num

/-! ### A generic champion lemma -/

/-- For `f` nonnegative and antitone on primes, and a finite set `s` of primes,
`∏_{p ∈ s} f p ≤ ∏_{i < |s|} f(p_i)`. -/
theorem prod_le_prod_nth (f : ℕ → ℝ) (hf0 : ∀ p : ℕ, p.Prime → 0 ≤ f p)
    (hanti : ∀ p q : ℕ, p.Prime → p ≤ q → f q ≤ f p) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, f p ≤ ∏ i ∈ range s.card, f (Nat.nth Nat.Prime i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih' := ih fun p hp => hs p (mem_insert_of_mem hp)
    have hle := nth_card_le hlt hs
    have haP := hs a (mem_insert_self a s)
    rw [card_insert_of_notMem ha, prod_insert ha, prod_range_succ, mul_comm]
    exact mul_le_mul ih' (hanti _ _ (nth_prime_prime _) hle) (hf0 a haP)
      (prod_nonneg fun i _ => hf0 _ (nth_prime_prime i))

/-! ### `σ(n)/n` against `n/φ(n)` -/

lemma sigma_div_lt_div_totient {n : ℕ} (hn : 2 ≤ n) :
    (sigma 1 n : ℝ) / n < (n : ℝ) / n.totient := by
  have h := sigma_div_lt_prod_primeFactors hn
  rw [div_totient_eq_prod (by omega)]
  calc (sigma 1 n : ℝ) / n < ∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1) := h
    _ = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹ :=
      prod_congr rfl fun p hp => Gronwall.div_pred_eq (Nat.prime_of_mem_primeFactors hp)

/-- `RobinIneq n` from a bound on `σ(n)/n`. -/
lemma robinIneq_of_div {n : ℕ} (hn : 0 < n) {B : ℝ} (h1 : (sigma 1 n : ℝ) / n < B)
    (h2 : B ≤ exp eulerMascheroniConstant * log (log (n : ℝ))) : RobinIneq n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold RobinIneq
  rw [div_lt_iff₀ hn0] at h1
  calc (sigma 1 n : ℝ) < B * n := h1
    _ ≤ exp eulerMascheroniConstant * log (log (n : ℝ)) * n := by gcongr
    _ = exp eulerMascheroniConstant * n * log (log n) := by ring

/-! ### Odd `n` -/

lemma primeFactors_two_mul_card {n : ℕ} (hodd : Odd n) :
    (2 * n).primeFactors.card = n.primeFactors.card + 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
  rw [Nat.primeFactors_mul (by norm_num) hn0, Nat.Prime.primeFactors Nat.prime_two]
  have h2 : 2 ∉ n.primeFactors := by
    intro h
    have := Nat.dvd_of_mem_primeFactors h
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  rw [show ({2} : Finset ℕ) ∪ n.primeFactors = insert 2 n.primeFactors by rfl,
    card_insert_of_notMem h2]

/-- For odd `n ≥ 1`: `n/φ(n) ≤ ½ N_j/φ(N_j)` and `N_j ≤ 2n`, with `j = ω(n) + 1`. -/
lemma odd_div_totient_le {n : ℕ} (hodd : Odd n) :
    (n : ℝ) / n.totient ≤ (1 / 2) * ((primorialK (n.primeFactors.card + 1) : ℝ) /
        (primorialK (n.primeFactors.card + 1)).totient) ∧
      primorialK (n.primeFactors.card + 1) ≤ 2 * n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
  have h2n : 2 * n ≠ 0 := by omega
  have hcop : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hodd
  have htot : (2 * n).totient = n.totient := by
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hcard := primeFactors_two_mul_card hodd
  have hch := div_totient_le_primorialK h2n
  have hle := primorialK_le h2n
  rw [hcard] at hch hle
  refine ⟨?_, hle⟩
  rw [htot] at hch
  push_cast at hch
  have : (n : ℝ) / n.totient = (1 / 2) * (2 * (n : ℝ) / n.totient) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hch (by norm_num)

/-- Unconditional: odd `n > 5040` with `ω(n) ≤ 4` satisfies Robin's inequality. -/
theorem robinIneq_of_odd_of_card_le {n : ℕ} (hodd : Odd n) (hn : 5040 < n)
    (hω : n.primeFactors.card ≤ 4) : RobinIneq n := by
  obtain ⟨h1, -⟩ := odd_div_totient_le hodd
  have hmono := primorialK_div_totient_mono (show n.primeFactors.card + 1 ≤ 5 by omega)
  rw [primorialK_five_div_totient] at hmono
  have hσ := sigma_div_lt_div_totient (n := n) (by omega)
  have hll := two_le_log_log_of_gt_5040 hn
  have hE := exp_eulerMascheroniConstant_gt
  refine robinIneq_of_div (by omega) (B := 77 / 32) ?_ ?_
  · calc (sigma 1 n : ℝ) / n < (n : ℝ) / n.totient := hσ
      _ ≤ _ := h1
      _ ≤ 1 / 2 * (77 / 16) := by gcongr
      _ = 77 / 32 := by norm_num
  · nlinarith

/-- Under `RSPrimorialBound`: odd `n > 5040` with `ω(n) ≥ 5` satisfies Robin's inequality. -/
theorem robinIneq_of_odd_of_card_ge (hRS : RSPrimorialBound) {n : ℕ} (hodd : Odd n)
    (hn : 5040 < n) (hω : 5 ≤ n.primeFactors.card) : RobinIneq n := by
  set j := n.primeFactors.card + 1 with hj
  obtain ⟨h1, hN⟩ := odd_div_totient_le hodd
  rw [← hj] at h1 hN
  set N := primorialK j with hNdef
  have hRSj := hRS j (by omega)
  rw [← hNdef] at hRSj
  set A := log (log (N : ℝ)) with hA
  have hA2 : 2 ≤ A := two_le_log_log_primorialK (by omega)
  -- `log n ≥ log N − log 2 ≥ (10/11) log N`
  have hNpos : (0 : ℝ) < N := by exact_mod_cast primorialK_pos j
  have hN2310 : (2310 : ℝ) ≤ N := by
    have := primorialK_mono (show 5 ≤ j by omega)
    rw [primorialK_five_eq] at this
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogN : (77 / 10 : ℝ) ≤ log N := by
    have h2304 : log (2304 : ℝ) = 8 * log 2 + 2 * log 3 := by
      rw [show (2304 : ℝ) = 2 ^ 8 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have := log_le_log (by norm_num) (show (2304 : ℝ) ≤ N by linarith)
    linarith [log_two_gt_d9, log_three_gt_d9]
  have hlogn : (10 / 11) * log N ≤ log n := by
    have hle : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
    have := log_le_log hNpos hle
    rw [Real.log_mul (by norm_num) hnpos.ne'] at this
    nlinarith [log_two_lt_d9]
  have hlln : A - 1 / 10 ≤ log (log (n : ℝ)) := by
    have hpos : 0 < (10 / 11) * log (N : ℝ) := by linarith
    have h := log_le_log hpos hlogn
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have hl : log (10 / 11 : ℝ) ≥ -(1 / 10) := by
      have := Real.add_one_le_exp (-(1 / 10) : ℝ)
      have h' : log (10 / 11 : ℝ) = -log (11 / 10) := by
        rw [← Real.log_inv]; norm_num
      have h'' : log (11 / 10 : ℝ) ≤ 11 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    linarith
  have hσ := sigma_div_lt_div_totient (n := n) (by omega)
  have hE := exp_eulerMascheroniConstant_gt
  have hinv : 2.51 / A ≤ 2.51 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA2
  refine robinIneq_of_div (by omega)
    (B := (1 / 2) * (exp eulerMascheroniConstant * A + 2.51 / A)) ?_ ?_
  · calc (sigma 1 n : ℝ) / n < (n : ℝ) / n.totient := hσ
      _ ≤ _ := h1
      _ ≤ _ := by gcongr
  · have : exp eulerMascheroniConstant * (A - 1 / 10) ≤
        exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlln (by linarith)
    nlinarith

/-- **Robin's inequality for odd `n`** (Choie–Lichiardopol–Moree–Solé 2007, Thm 2), under
`RSPrimorialBound`: every odd `n ∉ {1, 3, 5, 9}` satisfies `σ(n) < e^γ n log log n`. -/
theorem robinIneq_of_odd (hRS : RSPrimorialBound) {n : ℕ} (hodd : Odd n)
    (hx : n ∉ oddExceptions) : RobinIneq n := by
  simp only [oddExceptions, mem_insert, mem_singleton, not_or] at hx
  obtain ⟨h1, h3, h5, h9⟩ := hx
  have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
  have hmod := Nat.odd_iff.mp hodd
  by_cases hn : n ≤ 5040
  · apply RobinFinite.robinIneq_of_le_5040 (by omega) hn
    intro hmem
    have : n ∈ ({3, 5, 9} : Finset ℕ) := by
      have hsub : ∀ m ∈ exceptions, Odd m → m ∈ ({3, 5, 9} : Finset ℕ) := by decide
      exact hsub n hmem hodd
    simp only [mem_insert, mem_singleton] at this
    omega
  · push_neg at hn
    by_cases hω : n.primeFactors.card ≤ 4
    · exact robinIneq_of_odd_of_card_le hodd hn hω
    · exact robinIneq_of_odd_of_card_ge hRS hodd hn (by omega)

/-- The odd list is exact: Robin fails at `1, 3, 5, 9`. -/
theorem not_robinIneq_odd_exceptions {n : ℕ} (hn : n ∈ oddExceptions) : ¬ RobinIneq n := by
  simp only [oddExceptions, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact RobinFinite.not_robinIneq_of_le_two (by norm_num)
  all_goals exact not_robinIneq_of_mem_exceptions (by decide)

/-! ### Squarefree `n` -/

/-- For squarefree `n`: `σ(n)/n = ∏_{p ∣ n} (1 + 1/p)`. -/
lemma sigma_div_eq_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    (sigma 1 n : ℝ) / n = ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hσ : sigma 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn0]
    show ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) = _
    refine prod_congr rfl fun p hp => ?_
    have hpP := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hsq hpP (Nat.dvd_of_mem_primeFactors hp),
      sigma_one_apply_prime_pow hpP]
    simp [sum_range_succ, add_comm]
  have hnprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast; rfl
  rw [hσ, hnprod]
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp

lemma one_add_inv_anti (p q : ℕ) (hp : p.Prime) (hpq : p ≤ q) :
    1 + 1 / (q : ℝ) ≤ 1 + 1 / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have := one_div_le_one_div_of_le hp0 this
  linarith

/-- For squarefree `n`: `σ(n)/n ≤ ∏_{i < k} (1 + 1/p_i)` with `k = ω(n)`. -/
lemma squarefree_sigma_div_le {n : ℕ} (hsq : Squarefree n) :
    (sigma 1 n : ℝ) / n ≤
      ∏ i ∈ range n.primeFactors.card, (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) := by
  rw [sigma_div_eq_of_squarefree hsq]
  exact prod_le_prod_nth (fun p => 1 + 1 / (p : ℝ)) (fun p _ => by positivity) one_add_inv_anti _
    fun p hp => Nat.prime_of_mem_primeFactors hp

/-- `∏_{i<k}(1 + 1/p_i) ≤ (16/25) N_k/φ(N_k)` for `k ≥ 3`. -/
lemma prod_one_add_le {k : ℕ} (hk : 3 ≤ k) :
    ∏ i ∈ range k, (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) ≤
      (16 / 25) * ((primorialK k : ℝ) / (primorialK k).totient) := by
  rw [primorialK_div_totient]
  have hsplit : ∀ i ∈ range k, (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) =
      (1 - 1 / (Nat.nth Nat.Prime i : ℝ))⁻¹ * (1 - 1 / (Nat.nth Nat.Prime i : ℝ) ^ 2) := by
    intro i _
    have hp2 : (2 : ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (nth_prime_prime i).two_le
    have h1 : (1 - 1 / (Nat.nth Nat.Prime i : ℝ)) ≠ 0 := by
      have : 1 / (Nat.nth Nat.Prime i : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      intro h; linarith
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h1]
    have hx : (Nat.nth Nat.Prime i : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [prod_congr rfl hsplit, prod_mul_distrib, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => (inv_one_sub_pos (nth_prime_prime i)).le)
  rw [← prod_range_mul_prod_Ico _ hk]
  have h3 : ∏ i ∈ range 3, (1 - 1 / (Nat.nth Nat.Prime i : ℝ) ^ 2) = 16 / 25 := by
    simp only [prod_range_succ, prod_range_zero, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
    norm_num
  rw [h3]
  have hle : ∏ i ∈ Ico 3 k, (1 - 1 / (Nat.nth Nat.Prime i : ℝ) ^ 2) ≤ 1 := by
    apply prod_le_one₀
    · intro i _
      have hp2 : (2 : ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (nth_prime_prime i).two_le
      have : 1 / (Nat.nth Nat.Prime i : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    · intro i _; have : 0 ≤ 1 / (Nat.nth Nat.Prime i : ℝ) ^ 2 := by positivity
      linarith
  nlinarith

/-- Unconditional: squarefree `n > 5040` with `ω(n) ≤ 4` satisfies Robin's inequality. -/
theorem robinIneq_of_squarefree_of_card_le {n : ℕ} (hsq : Squarefree n) (hn : 5040 < n)
    (hω : n.primeFactors.card ≤ 4) : RobinIneq n := by
  have h1 := squarefree_sigma_div_le hsq
  have h5 : ∏ i ∈ range n.primeFactors.card, (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) ≤
      ∏ i ∈ range 5, (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) :=
    prod_le_prod_of_subset_of_one_le₀ (range_subset_range.mpr (by omega))
      (fun i _ => by positivity) fun i _ _ => by
        have : 0 ≤ 1 / (Nat.nth Nat.Prime i : ℝ) := by positivity
        linarith
  have hv : ∏ i ∈ range 5, (1 + 1 / (Nat.nth Nat.Prime i : ℝ)) = 1152 / 385 := by
    simp only [prod_range_succ, prod_range_zero, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
    norm_num
  have hll := two_le_log_log_of_gt_5040 hn
  have hE := exp_eulerMascheroniConstant_gt
  refine robinIneq_of_div (by omega) (B := 3) ?_ ?_
  · calc (sigma 1 n : ℝ) / n ≤ _ := h1
      _ ≤ _ := h5
      _ = 1152 / 385 := hv
      _ < 3 := by norm_num
  · nlinarith

/-- Under `RSPrimorialBound`: squarefree `n > 5040` with `ω(n) ≥ 5` satisfies Robin's inequality. -/
theorem robinIneq_of_squarefree_of_card_ge (hRS : RSPrimorialBound) {n : ℕ} (hsq : Squarefree n)
    (hn : 5040 < n) (hω : 5 ≤ n.primeFactors.card) : RobinIneq n := by
  set k := n.primeFactors.card with hk
  have h1 := squarefree_sigma_div_le hsq
  rw [← hk] at h1
  have h2 := prod_one_add_le (k := k) (by omega)
  have hRSk := hRS k hω
  set N := primorialK k with hNdef
  set A := log (log (N : ℝ)) with hA
  have hA2 : 2 ≤ A := two_le_log_log_primorialK hω
  have hNn : N ≤ n := primorialK_le hsq.ne_zero
  have hAn : A ≤ log (log (n : ℝ)) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast primorialK_pos k
    have hle : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have hlogN : 0 < log (N : ℝ) := by
      have : (1 : ℝ) < N := by
        have := primorialK_mono hω
        rw [primorialK_five_eq] at this
        have : (2310 : ℝ) ≤ N := by exact_mod_cast this
        linarith
      exact Real.log_pos this
    exact log_le_log hlogN (log_le_log hNpos hle)
  have hE := exp_eulerMascheroniConstant_gt
  have hinv : 2.51 / A ≤ 2.51 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA2
  refine robinIneq_of_div hsq.ne_zero.bot_lt
    (B := (16 / 25) * (exp eulerMascheroniConstant * A + 2.51 / A)) ?_ ?_
  · calc (sigma 1 n : ℝ) / n ≤ _ := h1
      _ ≤ _ := h2
      _ < _ := by gcongr
  · have : exp eulerMascheroniConstant * A ≤ exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hAn (by linarith)
    nlinarith

/-- **Robin's inequality for squarefree `n`** (Choie–Lichiardopol–Moree–Solé 2007, Thm 1), under
`RSPrimorialBound`: every squarefree `n ∉ {1, 2, 3, 5, 6, 10, 30}` satisfies
`σ(n) < e^γ n log log n`. -/
theorem robinIneq_of_squarefree (hRS : RSPrimorialBound) {n : ℕ} (hsq : Squarefree n)
    (hx : n ∉ squarefreeExceptions) : RobinIneq n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  by_cases hn : n ≤ 5040
  · have hx' := hx
    simp only [squarefreeExceptions, mem_insert, mem_singleton, not_or] at hx'
    apply RobinFinite.robinIneq_of_le_5040 (by omega) hn
    intro hmem
    have h4 : ¬ (2 * 2 ∣ n) := fun h => by
      have := hsq 2 h; simp at this
    have h9 : ¬ (3 * 3 ∣ n) := fun h => by
      have := hsq 3 h; simp [Nat.isUnit_iff] at this
    have hsub : ∀ m ∈ exceptions, ¬ (2 * 2 ∣ m) → ¬ (3 * 3 ∣ m) →
        m ∈ squarefreeExceptions := by decide
    exact hx (hsub n hmem h4 h9)
  · push_neg at hn
    by_cases hω : n.primeFactors.card ≤ 4
    · exact robinIneq_of_squarefree_of_card_le hsq hn hω
    · exact robinIneq_of_squarefree_of_card_ge hRS hsq hn (by omega)

/-- The squarefree list is exact: Robin fails at `1, 2, 3, 5, 6, 10, 30`. -/
theorem not_robinIneq_squarefree_exceptions {n : ℕ} (hn : n ∈ squarefreeExceptions) :
    ¬ RobinIneq n := by
  simp only [squarefreeExceptions, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RobinFinite.not_robinIneq_of_le_two (by norm_num)
  · exact RobinFinite.not_robinIneq_of_le_two (by norm_num)
  all_goals exact not_robinIneq_of_mem_exceptions (by decide)

end LeanClassics.RobinOddSquarefree
