import LeanClassics.EulerGammaBounds

/-!
# Robin's inequality: statements, the 26 small exceptions, Lagarias' form, three prime factors

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`, `γ` is Mathlib's
`Real.eulerMascheroniConstant`, `H(n)` is Mathlib's `harmonic n`, and `log` is `Real.log`
(so `log 0 = 0`).

* `RobinIneq n`: `σ(n) < e^γ n log log n`. `RobinStatement`: `RobinIneq n` for every `n > 5040`.
  These are definitions only. **This file does not prove that `RobinStatement` is equivalent to the
  Riemann hypothesis (Robin's criterion), nor either direction of it.**
* `LagariasIneq n`: `σ(n) ≤ H(n) + exp(H(n)) log H(n)`.
* `not_robinIneq_of_mem_exceptions`: `RobinIneq n` fails for each of the 26 numbers
  3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 48, 60, 72, 84, 120, 180, 240, 360, 720, 840,
  2520, 5040. In particular `not_robinIneq_5040`: the bound `5040` in `RobinStatement` cannot be
  lowered. This file does not prove that these are the only `n ≥ 3` up to 5040 where it fails.
* `exp_mul_log_log_lt_exp_harmonic_mul_log`: `e^γ n log log n < exp(H(n)) log H(n)` for `n ≥ 3`.
* `lagarias_strict_of_robinIneq`: for every `n`, `RobinIneq n` implies
  `σ(n) < H(n) + exp(H(n)) log H(n)` (strict). Hence `lagariasIneq_of_robinStatement`: if
  `RobinStatement` holds then `LagariasIneq n` holds for every `n > 5040`. The cases `n ≤ 5040` of
  `LagariasIneq` are not proved here.
* `sigma_div_lt_prod_primeFactors`: `σ(n)/n < ∏_{p ∣ n} p/(p − 1)` for `n ≥ 2`.
* `robinIneq_of_card_primeFactors_le_three`: `RobinIneq n` holds for every `n > 5040` with at most
  three distinct prime factors (unconditionally).

Numerics: `γ` and `e^γ` from `EulerGammaBounds`; `log 2`, `log 3`, `log 5` from Mathlib's
`log_two_lt_d9` etc.; `log 7` and `log log n` from partial sums of `−log(1 − x)` with an explicit
tail (`log_le_log_add_series`). `σ` of a 7-smooth number from multiplicativity (`sigma_smooth`).
-/

open Real Finset LeanClassics.EulerGammaBounds
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

namespace LeanClassics.Robin

/-- Robin's inequality at `n`: `σ(n) < e^γ n log log n`. -/
def RobinIneq (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

/-- Robin's inequality for every `n > 5040` (a statement; not proved, and its equivalence with RH
is not proved here). -/
def RobinStatement : Prop := ∀ n : ℕ, 5040 < n → RobinIneq n

/-- Lagarias' inequality at `n`: `σ(n) ≤ H(n) + exp(H(n)) log H(n)`. -/
def LagariasIneq (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) ≤ harmonic n + exp (harmonic n) * log (harmonic n)

/-! ### Robin implies Lagarias, pointwise -/

/-- `e^γ n log log n < exp(H(n)) log H(n)` for `n ≥ 3` (the strict form of Lemma 3.1 in Lagarias,
arXiv:math/0008177v2). -/
theorem exp_mul_log_log_lt_exp_harmonic_mul_log {n : ℕ} (hn : 3 ≤ n) :
    exp eulerMascheroniConstant * n * log (log n) < exp (harmonic n) * log (harmonic n) := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < n := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 < log n := by
    have := log_le_log (by norm_num) hn3
    linarith [log_three_gt_d9]
  have hlogn : 0 < log n := by linarith
  have hγ : eulerMascheroniConstant < harmonic n - log n := by
    have := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simpa [eulerMascheroniSeq', hn0] using this
  have hH : log n < harmonic n := by linarith [one_half_lt_eulerMascheroniConstant]
  have hll : 0 < log (log n) := log_pos hlog1
  have h1 : exp eulerMascheroniConstant * n < exp (harmonic n) := by
    rw [← exp_log hnr, ← exp_add]
    exact exp_lt_exp.mpr (by linarith)
  have h2 : log (log n) < log (harmonic n) := log_lt_log hlogn hH
  calc exp eulerMascheroniConstant * n * log (log n) < exp (harmonic n) * log (log n) :=
        mul_lt_mul_of_pos_right h1 hll
    _ < exp (harmonic n) * log (harmonic n) := mul_lt_mul_of_pos_left h2 (exp_pos _)

/-- `RobinIneq n` implies Lagarias' inequality at `n`, strictly. -/
theorem lagarias_strict_of_robinIneq {n : ℕ} (h : RobinIneq n) :
    (sigma 1 n : ℝ) < harmonic n + exp (harmonic n) * log (harmonic n) := by
  unfold RobinIneq at h
  have hσ0 : (0 : ℝ) ≤ sigma 1 n := Nat.cast_nonneg _
  rcases Nat.lt_or_ge n 3 with hn | hn
  · -- for `n ≤ 2`, `log log n ≤ 0`, so `RobinIneq n` is false
    exfalso
    have hll : log (log (n : ℝ)) ≤ 0 := by
      interval_cases n
      · simp
      · simp
      · have h2 : log (2 : ℝ) < 1 := by linarith [log_two_lt_d9]
        have h20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
        push_cast
        exact (log_neg h20 h2).le
    have : exp eulerMascheroniConstant * n * log (log n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hll
    linarith
  have hH : (0 : ℝ) < harmonic n := by
    have : (0 : ℚ) < harmonic n := harmonic_pos (by omega)
    exact_mod_cast this
  linarith [exp_mul_log_log_lt_exp_harmonic_mul_log hn]

/-- If `RobinStatement` holds, Lagarias' inequality holds for every `n > 5040`. -/
theorem lagariasIneq_of_robinStatement (h : RobinStatement) {n : ℕ} (hn : 5040 < n) :
    LagariasIneq n :=
  (lagarias_strict_of_robinIneq (h n hn)).le

/-! ### Small logarithms, `log` and `σ` of 7-smooth numbers -/

lemma log_six_eq : log 6 = log 2 + log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]

lemma log_eight_eq : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring

lemma log_smooth (a b c d : ℕ) : log ((2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d : ℕ) : ℝ) =
    a * log 2 + b * log 3 + c * log 5 + d * log 7 := by
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]

lemma sigma_smooth (a b c d : ℕ) : sigma 1 (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) =
    (∑ i ∈ range (a + 1), 2 ^ i) * (∑ i ∈ range (b + 1), 3 ^ i) *
      (∑ i ∈ range (c + 1), 5 ^ i) * (∑ i ∈ range (d + 1), 7 ^ i) := by
  have hm := isMultiplicative_sigma (k := 1)
  have c23 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  have c235 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have c2357 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num))
      (Nat.Coprime.pow _ _ (by norm_num))) (Nat.Coprime.pow _ _ (by norm_num))
  rw [hm.map_mul_of_coprime c2357, hm.map_mul_of_coprime c235, hm.map_mul_of_coprime c23,
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]

/-! ### The 26 exceptions -/

/-- Certificate shape for a failure of Robin's inequality: `log n ≤ U`, `log U ≤ V`, and
`1.78115 · n · V ≤ σ(n)` (with `e^γ < 1.78115`). -/
lemma not_robinIneq_of_bounds {n : ℕ} {U V : ℝ} (hn : 3 ≤ n) (hU : log n ≤ U) (hV : log U ≤ V)
    (hσ : 1.78115 * n * V ≤ sigma 1 n) : ¬ RobinIneq n := by
  unfold RobinIneq
  push Not
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 < log n := by
    have := log_le_log (by norm_num) hn3
    linarith [log_three_gt_d9]
  have hll : 0 < log (log n) := log_pos hlog1
  have hllV : log (log n) ≤ V := (log_le_log (by linarith) hU).trans hV
  have hE := exp_eulerMascheroniConstant_lt
  have hn0 : (0 : ℝ) < n := by positivity
  calc exp eulerMascheroniConstant * n * log (log n) ≤ 1.78115 * n * V := by
        gcongr
    _ ≤ sigma 1 n := hσ

lemma not_robinIneq_3 : ¬ RobinIneq 3 := by
  have hl := log_smooth 0 1 0 0
  have hs := sigma_smooth 0 1 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1098613 / 1000000 : ℝ)) (V := (98613 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 1) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
  · simp only [hs]; norm_num

lemma not_robinIneq_4 : ¬ RobinIneq 4 := by
  have hl := log_smooth 2 0 0 0
  have hs := sigma_smooth 2 0 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (277259 / 200000 : ℝ)) (V := (77259 / 200000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 1) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
  · simp only [hs]; norm_num

lemma not_robinIneq_5 : ¬ RobinIneq 5 := by
  have hl := log_smooth 0 0 1 0
  have hs := sigma_smooth 0 0 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (804719 / 500000 : ℝ)) (V := (304719 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 1) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
  · simp only [hs]; norm_num

lemma not_robinIneq_6 : ¬ RobinIneq 6 := by
  have hl := log_smooth 1 1 0 0
  have hs := sigma_smooth 1 1 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (22397 / 12500 : ℝ)) (V := (9897 / 12500 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 1) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
  · simp only [hs]; norm_num

lemma not_robinIneq_8 : ¬ RobinIneq 8 := by
  have hl := log_smooth 3 0 0 0
  have hs := sigma_smooth 3 0 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1039721 / 500000 : ℝ)) (V := (732869 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_9 : ¬ RobinIneq 9 := by
  have hl := log_smooth 0 2 0 0
  have hs := sigma_smooth 0 2 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (87889 / 40000 : ℝ)) (V := (9897 / 12500 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_10 : ¬ RobinIneq 10 := by
  have hl := log_smooth 1 0 1 0
  have hs := sigma_smooth 1 0 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1151293 / 500000 : ℝ)) (V := (844441 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_12 : ¬ RobinIneq 12 := by
  have hl := log_smooth 2 1 0 0
  have hs := sigma_smooth 2 1 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (2484907 / 1000000 : ℝ)) (V := (935601 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_16 : ¬ RobinIneq 16 := by
  have hl := log_smooth 4 0 0 0
  have hs := sigma_smooth 4 0 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (2772589 / 1000000 : ℝ)) (V := (539721 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_18 : ¬ RobinIneq 18 := by
  have hl := log_smooth 1 2 0 0
  have hs := sigma_smooth 1 2 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (722593 / 250000 : ℝ)) (V := (569167 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_20 : ¬ RobinIneq 20 := by
  have hl := log_smooth 2 0 1 0
  have hs := sigma_smooth 2 0 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (2995733 / 1000000 : ℝ)) (V := (45431 / 40000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 2) (by norm_num) (by norm_num) 4).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_24 : ¬ RobinIneq 24 := by
  have hl := log_smooth 3 1 0 0
  have hs := sigma_smooth 3 1 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1589027 / 500000 : ℝ)) (V := (289491 / 250000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 3) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_30 : ¬ RobinIneq 30 := by
  have hl := log_smooth 1 1 1 0
  have hs := sigma_smooth 1 1 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1700599 / 500000 : ℝ)) (V := (246469 / 200000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 3) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_36 : ¬ RobinIneq 36 := by
  have hl := log_smooth 2 2 0 0
  have hs := sigma_smooth 2 2 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (3583519 / 1000000 : ℝ)) (V := (1293119 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 3) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_48 : ¬ RobinIneq 48 := by
  have hl := log_smooth 4 1 0 0
  have hs := sigma_smooth 4 1 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1935601 / 500000 : ℝ)) (V := (1389013 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 3) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_60 : ¬ RobinIneq 60 := by
  have hl := log_smooth 2 1 1 0
  have hs := sigma_smooth 2 1 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (818869 / 200000 : ℝ)) (V := (1409881 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 4) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_72 : ¬ RobinIneq 72 := by
  have hl := log_smooth 3 2 0 0
  have hs := sigma_smooth 3 2 0 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (4276667 / 1000000 : ℝ)) (V := (727731 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 4) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_84 : ¬ RobinIneq 84 := by
  have hl := log_smooth 2 1 0 1
  have hs := sigma_smooth 2 1 0 1
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (4430817 / 1000000 : ℝ)) (V := (1493999 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 4) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_120 : ¬ RobinIneq 120 := by
  have hl := log_smooth 3 1 1 0
  have hs := sigma_smooth 3 1 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1196873 / 250000 : ℝ)) (V := (24737 / 15625 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 4) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_180 : ¬ RobinIneq 180 := by
  have hl := log_smooth 2 2 1 0
  have hs := sigma_smooth 2 2 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (5192957 / 1000000 : ℝ)) (V := (164803 / 100000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 5) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_240 : ¬ RobinIneq 240 := by
  have hl := log_smooth 4 1 1 0
  have hs := sigma_smooth 4 1 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (5480639 / 1000000 : ℝ)) (V := (852783 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 5) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_360 : ¬ RobinIneq 360 := by
  have hl := log_smooth 3 2 1 0
  have hs := sigma_smooth 3 2 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1177221 / 200000 : ℝ)) (V := (1786659 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 5) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_720 : ¬ RobinIneq 720 := by
  have hl := log_smooth 4 2 1 0
  have hs := sigma_smooth 4 2 1 0
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1644813 / 250000 : ℝ)) (V := (942213 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 6) (by norm_num) (by norm_num) 4).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_840 : ¬ RobinIneq 840 := by
  have hl := log_smooth 3 1 1 1
  have hs := sigma_smooth 3 1 1 1
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (3366701 / 500000 : ℝ)) (V := (956997 / 500000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 6) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_2520 : ¬ RobinIneq 2520 := by
  have hl := log_smooth 3 2 1 1
  have hs := sigma_smooth 3 2 1 1
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (1566403 / 200000 : ℝ)) (V := (206477 / 100000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 7) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

lemma not_robinIneq_5040 : ¬ RobinIneq 5040 := by
  have hl := log_smooth 4 2 1 1
  have hs := sigma_smooth 4 2 1 1
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (4262581 / 500000 : ℝ)) (V := (2145087 / 1000000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 8) (by norm_num) (by norm_num) 3).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt, log_four_eq, log_six_eq,
      log_eight_eq]
  · simp only [hs]; norm_num

/-- The 26 numbers `n ≥ 3` (listed in the file docstring) at which Robin's inequality is checked
to fail. -/
def exceptions : Finset ℕ := {3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 48, 60, 72, 84, 120, 180, 240, 360, 720, 840, 2520, 5040}

/-- Robin's inequality fails at each of the 26 listed numbers, the largest being `5040`. -/
theorem not_robinIneq_of_mem_exceptions {n : ℕ} (hn : n ∈ exceptions) : ¬ RobinIneq n := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_robinIneq_3
  · exact not_robinIneq_4
  · exact not_robinIneq_5
  · exact not_robinIneq_6
  · exact not_robinIneq_8
  · exact not_robinIneq_9
  · exact not_robinIneq_10
  · exact not_robinIneq_12
  · exact not_robinIneq_16
  · exact not_robinIneq_18
  · exact not_robinIneq_20
  · exact not_robinIneq_24
  · exact not_robinIneq_30
  · exact not_robinIneq_36
  · exact not_robinIneq_48
  · exact not_robinIneq_60
  · exact not_robinIneq_72
  · exact not_robinIneq_84
  · exact not_robinIneq_120
  · exact not_robinIneq_180
  · exact not_robinIneq_240
  · exact not_robinIneq_360
  · exact not_robinIneq_720
  · exact not_robinIneq_840
  · exact not_robinIneq_2520
  · exact not_robinIneq_5040

/-! ### `σ(n)/n < ∏_{p ∣ n} p/(p − 1)` -/

lemma sigma_prime_pow_div_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (sigma 1 (p ^ k) : ℝ) / (p : ℝ) ^ k < (p : ℝ) / (p - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p - 1 := by linarith
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  rw [sigma_one_apply_prime_pow hp, div_lt_div_iff₀ hpk hp0]
  push_cast
  rw [geom_sum_mul]
  have : (p : ℝ) * (p : ℝ) ^ k = (p : ℝ) ^ (k + 1) := by ring
  linarith

/-- `σ(n)/n < ∏_{p ∣ n} p/(p − 1)` for `n ≥ 2`. -/
theorem sigma_div_lt_prod_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    (sigma 1 n : ℝ) / n < ∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hσ : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn0]
    rfl
  have hnprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod]
    push_cast
    rfl
  rw [hσ, hnprod]
  push_cast
  rw [← prod_div_distrib]
  refine prod_lt_prod_of_nonempty₀ (fun p hp => ?_) (fun p hp => ?_) ?_
  · have hp := Nat.prime_of_mem_primeFactors hp
    have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    have : (0 : ℝ) < sigma 1 (p ^ n.factorization p) := by
      exact_mod_cast (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
    positivity
  · exact_mod_cast sigma_prime_pow_div_lt (Nat.prime_of_mem_primeFactors hp) _
  · exact Nat.nonempty_primeFactors.mpr (by omega)

/-! ### At most three prime factors -/

lemma div_pred_le_five_fourths {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    (p : ℝ) / (p - 1) ≤ 5 / 4 := by
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  have h5r : (5 : ℝ) ≤ p := by exact_mod_cast h5
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma prod_le_five_fourths_pow (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) :
    ∏ p ∈ T, (p : ℝ) / (p - 1) ≤ (5 / 4) ^ T.card := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have : (1 : ℝ) < p := by exact_mod_cast (hT p hp).1.one_lt
    exact div_nonneg (by linarith) (by linarith)
  · exact div_pred_le_five_fourths (hT p hp).1 (hT p hp).2.1 (hT p hp).2.2

/-- `∏_{p ∈ S} p/(p − 1) ≤ 15/4` for a set `S` of at most three primes. -/
theorem prod_div_pred_le_of_card_le_three (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hc : S.card ≤ 3) : ∏ p ∈ S, (p : ℝ) / (p - 1) ≤ 15 / 4 := by
  have hpow : ∀ m k : ℕ, k ≤ m → ((5 : ℝ) / 4) ^ k ≤ (5 / 4) ^ m := fun m k hk =>
    pow_le_pow_right₀ (by norm_num) hk
  have hnn : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, ((p : ℝ) / (p - 1)) := fun T =>
    prod_nonneg fun p _ => by
      rcases Nat.lt_or_ge p 1 with h | h
      · interval_cases p; norm_num
      · have : (1 : ℝ) ≤ p := by exact_mod_cast h
        exact div_nonneg (by linarith) (by linarith)
  have hf2 : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) = 2 := by norm_num
  have hf3 : ((3 : ℕ) : ℝ) / ((3 : ℕ) - 1) = 3 / 2 := by norm_num
  by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S
  · have h3' : 3 ∈ S.erase 2 := mem_erase.mpr ⟨by norm_num, h3⟩
    have hcard : ((S.erase 2).erase 3).card ≤ 1 := by
      have := card_erase_of_mem h3'
      have := card_erase_of_mem h2
      omega
    have hT : ∀ p ∈ (S.erase 2).erase 3, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp => by
      simp only [mem_erase] at hp
      exact ⟨hS p hp.2.2, hp.2.1, hp.1⟩
    have := (prod_le_five_fourths_pow _ hT).trans (hpow 1 _ hcard)
    have h0 := hnn ((S.erase 2).erase 3)
    rw [← mul_prod_erase S _ h2, ← mul_prod_erase _ _ h3', hf2, hf3]
    nlinarith
  · have hcard : (S.erase 2).card ≤ 2 := by
      have := card_erase_of_mem h2
      omega
    have hT : ∀ p ∈ S.erase 2, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp => by
      simp only [mem_erase] at hp
      exact ⟨hS p hp.2, hp.1, fun h => h3 (h ▸ hp.2)⟩
    have := (prod_le_five_fourths_pow _ hT).trans (hpow 2 _ hcard)
    have h0 := hnn (S.erase 2)
    rw [← mul_prod_erase S _ h2, hf2]
    nlinarith
  · have hcard : (S.erase 3).card ≤ 2 := by
      have := card_erase_of_mem h3
      omega
    have hT : ∀ p ∈ S.erase 3, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp => by
      simp only [mem_erase] at hp
      exact ⟨hS p hp.2, fun h => h2 (h ▸ hp.2), hp.1⟩
    have := (prod_le_five_fourths_pow _ hT).trans (hpow 2 _ hcard)
    have h0 := hnn (S.erase 3)
    rw [← mul_prod_erase S _ h3, hf3]
    nlinarith
  · have hT : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp =>
      ⟨hS p hp, fun h => h2 (h ▸ hp), fun h => h3 (h ▸ hp)⟩
    have := (prod_le_five_fourths_pow S hT).trans (hpow 3 _ hc)
    linarith

/-- Robin's inequality holds for every `n > 5040` with at most three distinct prime factors. -/
theorem robinIneq_of_card_primeFactors_le_three {n : ℕ} (hn : 5040 < n)
    (hω : n.primeFactors.card ≤ 3) : RobinIneq n := by
  have h1 := sigma_div_lt_prod_primeFactors (n := n) (by omega)
  have h2 := prod_div_pred_le_of_card_le_three n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hω
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : (17 / 2 : ℝ) ≤ log n := by
    have hl := log_smooth 4 2 1 1
    norm_num at hl
    have : log 5040 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn.le)
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  have hll : (2.13 : ℝ) ≤ log (log n) := by
    have h := log_add_series_le_log (c := 8) (L := 17 / 2) (by norm_num) (by norm_num) 3
    have hm := log_le_log (by norm_num) hlog
    norm_num [Finset.sum_range_succ] at h
    linarith [log_two_gt_d9, log_eight_eq]
  have hE := exp_eulerMascheroniConstant_gt
  unfold RobinIneq
  rw [div_lt_iff₀ hn0] at h1
  calc (sigma 1 n : ℝ) < (∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1)) * n := h1
    _ ≤ 15 / 4 * n := by gcongr
    _ < exp eulerMascheroniConstant * n * log (log n) := by
      have h3 : (15 / 4 : ℝ) < exp eulerMascheroniConstant * log (log n) := by nlinarith
      have := mul_lt_mul_of_pos_right h3 hn0
      linarith

end LeanClassics.Robin
