import LeanClassics.RobinFiniteA
import LeanClassics.RobinFiniteB
import LeanClassics.RobinFiniteC
import LeanClassics.RobinFiniteD

/-!
# Robin's and Lagarias' inequalities for `n ≤ 5040`

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`, `H(n)` is Mathlib's `harmonic n`.

* `robinIneq_of_le_5040`: `RobinIneq n` for every `3 ≤ n ≤ 5040` outside `Robin.exceptions`
  (glue of the 30 chunk lemmas of `RobinFiniteA` … `RobinFiniteD`).
* `not_robinIneq_of_le_two`: `RobinIneq n` fails for `n ≤ 2` (`log log n ≤ 0`).
* `robinIneq_iff_of_le_5040`: for `n ≤ 5040`, `RobinIneq n ↔ 3 ≤ n ∧ n ∉ exceptions`; so the 26
  listed numbers are exactly the `n ≤ 5040` (with `n ≥ 3`) where Robin's inequality fails.
* `robinStatement_iff`: `RobinStatement ↔ ∀ n ≥ 3, n ∉ exceptions → RobinIneq n`.
* `lagariasIneq_of_le_5040`: Lagarias' inequality `σ(n) ≤ H(n) + exp(H(n)) log H(n)` for every
  `n ≤ 5040`: at `n ∈ {1, 2, 4, 6, 12}` with `H(n)` computed exactly, at the other exceptions from
  `H(n) > log n + γ`, elsewhere from `RobinIneq n` (`Robin.lagarias_strict_of_robinIneq`).
* `lagariasIneq_of_robinStatement'`: if `RobinStatement` holds then `LagariasIneq n` for every `n`.

This file does not prove Robin's criterion (`RobinStatement ↔ RH`) or Lagarias' criterion.
-/

open Real Finset LeanClassics.EulerGammaBounds LeanClassics.Robin LeanClassics.RobinCheck
open ArithmeticFunction (sigma)

namespace LeanClassics.RobinFinite

/-- Robin's inequality for every `3 ≤ n ≤ 5040` outside the 26 exceptions. -/
theorem robinIneq_of_le_5040 {n : ℕ} (h3 : 3 ≤ n) (h5040 : n ≤ 5040) (hx : n ∉ exceptions) :
    RobinIneq n := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
-- BEGIN GENERATED exc
  obtain ⟨x3, x4, x5, x6, x8, x9, x10, x12, x16, x18, x20, x24, x30, x36, x48, x60, x72, x84, x120, x180, x240, x360, x720, x840, x2520, x5040⟩ := hx
-- END GENERATED exc
-- BEGIN GENERATED glue
  rcases Nat.lt_or_ge n 7 with h | h1
  · omega
  rcases Nat.lt_or_ge 7 n with h2 | h
  swap
  · exact robin_chunk_7_7 n h1 h
  rcases Nat.lt_or_ge n 11 with h | h1
  · omega
  rcases Nat.lt_or_ge 11 n with h2 | h
  swap
  · exact robin_chunk_11_11 n h1 h
  rcases Nat.lt_or_ge n 13 with h | h1
  · omega
  rcases Nat.lt_or_ge 13 n with h2 | h
  swap
  · exact robin_chunk_13_13 n h1 h
  rcases Nat.lt_or_ge n 14 with h | h1
  · omega
  rcases Nat.lt_or_ge 15 n with h2 | h
  swap
  · exact robin_chunk_14_15 n h1 h
  rcases Nat.lt_or_ge n 17 with h | h1
  · omega
  rcases Nat.lt_or_ge 17 n with h2 | h
  swap
  · exact robin_chunk_17_17 n h1 h
  rcases Nat.lt_or_ge n 19 with h | h1
  · omega
  rcases Nat.lt_or_ge 19 n with h2 | h
  swap
  · exact robin_chunk_19_19 n h1 h
  rcases Nat.lt_or_ge n 21 with h | h1
  · omega
  rcases Nat.lt_or_ge 23 n with h2 | h
  swap
  · exact robin_chunk_21_23 n h1 h
  rcases Nat.lt_or_ge n 25 with h | h1
  · omega
  rcases Nat.lt_or_ge 29 n with h2 | h
  swap
  · exact robin_chunk_25_29 n h1 h
  rcases Nat.lt_or_ge n 31 with h | h1
  · omega
  rcases Nat.lt_or_ge 35 n with h2 | h
  swap
  · exact robin_chunk_31_35 n h1 h
  rcases Nat.lt_or_ge n 37 with h | h1
  · omega
  rcases Nat.lt_or_ge 41 n with h2 | h
  swap
  · exact robin_chunk_37_41 n h1 h
  rcases Nat.lt_or_ge n 42 with h | h1
  · omega
  rcases Nat.lt_or_ge 47 n with h2 | h
  swap
  · exact robin_chunk_42_47 n h1 h
  rcases Nat.lt_or_ge n 49 with h | h1
  · omega
  rcases Nat.lt_or_ge 59 n with h2 | h
  swap
  · exact robin_chunk_49_59 n h1 h
  rcases Nat.lt_or_ge n 61 with h | h1
  · omega
  rcases Nat.lt_or_ge 71 n with h2 | h
  swap
  · exact robin_chunk_61_71 n h1 h
  rcases Nat.lt_or_ge n 73 with h | h1
  · omega
  rcases Nat.lt_or_ge 83 n with h2 | h
  swap
  · exact robin_chunk_73_83 n h1 h
  rcases Nat.lt_or_ge n 85 with h | h1
  · omega
  rcases Nat.lt_or_ge 119 n with h2 | h
  swap
  · exact robin_chunk_85_119 n h1 h
  rcases Nat.lt_or_ge n 121 with h | h1
  · omega
  rcases Nat.lt_or_ge 143 n with h2 | h
  swap
  · exact robin_chunk_121_143 n h1 h
  rcases Nat.lt_or_ge n 144 with h | h1
  · omega
  rcases Nat.lt_or_ge 167 n with h2 | h
  swap
  · exact robin_chunk_144_167 n h1 h
  rcases Nat.lt_or_ge n 168 with h | h1
  · omega
  rcases Nat.lt_or_ge 179 n with h2 | h
  swap
  · exact robin_chunk_168_179 n h1 h
  rcases Nat.lt_or_ge n 181 with h | h1
  · omega
  rcases Nat.lt_or_ge 239 n with h2 | h
  swap
  · exact robin_chunk_181_239 n h1 h
  rcases Nat.lt_or_ge n 241 with h | h1
  · omega
  rcases Nat.lt_or_ge 359 n with h2 | h
  swap
  · exact robin_chunk_241_359 n h1 h
  rcases Nat.lt_or_ge n 361 with h | h1
  · omega
  rcases Nat.lt_or_ge 419 n with h2 | h
  swap
  · exact robin_chunk_361_419 n h1 h
  rcases Nat.lt_or_ge n 420 with h | h1
  · omega
  rcases Nat.lt_or_ge 719 n with h2 | h
  swap
  · exact robin_chunk_420_719 n h1 h
  rcases Nat.lt_or_ge n 721 with h | h1
  · omega
  rcases Nat.lt_or_ge 839 n with h2 | h
  swap
  · exact robin_chunk_721_839 n h1 h
  rcases Nat.lt_or_ge n 841 with h | h1
  · omega
  rcases Nat.lt_or_ge 1259 n with h2 | h
  swap
  · exact robin_chunk_841_1259 n h1 h
  rcases Nat.lt_or_ge n 1260 with h | h1
  · omega
  rcases Nat.lt_or_ge 1679 n with h2 | h
  swap
  · exact robin_chunk_1260_1679 n h1 h
  rcases Nat.lt_or_ge n 1680 with h | h1
  · omega
  rcases Nat.lt_or_ge 2309 n with h2 | h
  swap
  · exact robin_chunk_1680_2309 n h1 h
  rcases Nat.lt_or_ge n 2310 with h | h1
  · omega
  rcases Nat.lt_or_ge 2519 n with h2 | h
  swap
  · exact robin_chunk_2310_2519 n h1 h
  rcases Nat.lt_or_ge n 2521 with h | h1
  · omega
  rcases Nat.lt_or_ge 3150 n with h2 | h
  swap
  · exact robin_chunk_2521_3150 n h1 h
  rcases Nat.lt_or_ge n 3151 with h | h1
  · omega
  rcases Nat.lt_or_ge 3780 n with h2 | h
  swap
  · exact robin_chunk_3151_3780 n h1 h
  rcases Nat.lt_or_ge n 3781 with h | h1
  · omega
  rcases Nat.lt_or_ge 4410 n with h2 | h
  swap
  · exact robin_chunk_3781_4410 n h1 h
  rcases Nat.lt_or_ge n 4411 with h | h1
  · omega
  rcases Nat.lt_or_ge 5039 n with h2 | h
  swap
  · exact robin_chunk_4411_5039 n h1 h
  omega
-- END GENERATED glue
/-- `RobinIneq n` fails for `n ≤ 2`. -/
theorem not_robinIneq_of_le_two {n : ℕ} (hn : n ≤ 2) : ¬ RobinIneq n := by
  unfold RobinIneq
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
  have : (0 : ℝ) ≤ sigma 1 n := Nat.cast_nonneg _
  linarith

lemma le_5040_of_mem_exceptions {n : ℕ} (h : n ∈ exceptions) : n ≤ 5040 := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at h
  omega

lemma three_le_of_mem_exceptions {n : ℕ} (h : n ∈ exceptions) : 3 ≤ n := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- For `n ≤ 5040`, Robin's inequality holds exactly when `n ≥ 3` and `n` is not one of the 26
exceptions. -/
theorem robinIneq_iff_of_le_5040 {n : ℕ} (hn : n ≤ 5040) :
    RobinIneq n ↔ 3 ≤ n ∧ n ∉ exceptions := by
  constructor
  · intro h
    refine ⟨?_, fun hx => not_robinIneq_of_mem_exceptions hx h⟩
    by_contra h3
    exact not_robinIneq_of_le_two (by omega) h
  · rintro ⟨h3, hx⟩
    exact robinIneq_of_le_5040 h3 hn hx

/-- `RobinStatement` is equivalent to Robin's inequality at every `n ≥ 3` outside the 26
exceptions. -/
theorem robinStatement_iff :
    RobinStatement ↔ ∀ n : ℕ, 3 ≤ n → n ∉ exceptions → RobinIneq n := by
  constructor
  · intro h n h3 hx
    rcases Nat.lt_or_ge 5040 n with hn | hn
    · exact h n hn
    · exact robinIneq_of_le_5040 h3 hn hx
  · intro h n hn
    exact h n (by omega) (fun hx => by have := le_5040_of_mem_exceptions hx; omega)

/-! ### Lagarias' inequality for `n ≤ 5040` -/

/-- Lagarias' inequality at `n` from an exact value `h` of `H(n)`, `E ≤ exp h`, `0 ≤ W ≤ log h`. -/
lemma lagariasIneq_of_exact {n : ℕ} {h E W : ℝ} (hH : (harmonic n : ℝ) = h) (hE : E ≤ exp h)
    (hW : W ≤ log h) (hW0 : 0 ≤ W) (hσ : (sigma 1 n : ℝ) ≤ h + E * W) : LagariasIneq n := by
  unfold LagariasIneq
  rw [hH]
  have : E * W ≤ exp h * log h := mul_le_mul hE hW hW0 (exp_pos _).le
  linarith

/-- Lagarias' inequality at `n ≥ 1` from `L ≤ log n`, `0 ≤ W ≤ log (L + 0.57715)` and
`σ(n) ≤ L + 0.57715 + 1.78095 n W`, using `H(n) > log n + γ`. -/
lemma lagariasIneq_of_weak {n : ℕ} {L W : ℝ} (hn : 1 ≤ n) (hL : L ≤ log n)
    (hA : 0 < L + 0.57715) (hW : W ≤ log (L + 0.57715)) (hW0 : 0 ≤ W)
    (hσ : (sigma 1 n : ℝ) ≤ L + 0.57715 + 1.78095 * n * W) : LagariasIneq n := by
  unfold LagariasIneq
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < n := by positivity
  have hγ : eulerMascheroniConstant < harmonic n - log n := by
    have := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simpa [eulerMascheroniSeq', hn0] using this
  have hg := eulerMascheroniConstant_gt
  have hAH : L + 0.57715 < harmonic n := by linarith
  have hexp : 1.78095 * (n : ℝ) ≤ exp (harmonic n) := by
    have h1 : exp eulerMascheroniConstant * n < exp (harmonic n) := by
      rw [← exp_log hnr, ← exp_add]
      exact exp_lt_exp.mpr (by linarith)
    have h2 := exp_eulerMascheroniConstant_gt
    nlinarith
  have hlog : W ≤ log (harmonic n) := hW.trans (log_le_log hA hAH.le)
  have : 1.78095 * (n : ℝ) * W ≤ exp (harmonic n) * log (harmonic n) :=
    mul_le_mul hexp hlog hW0 (exp_pos _).le
  linarith

-- BEGIN GENERATED lagarias
lemma lagariasIneq_1 : LagariasIneq 1 := by
  unfold LagariasIneq
  simp [harmonic]

lemma lagariasIneq_2 : LagariasIneq 2 := by
  have hH : harmonic 2 = (3 / 2 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasIneq_of_exact (h := (3 / 2 : ℝ)) (E := (448167 / 100000 : ℝ)) (W := (405457 / 1000000 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 1) (by norm_num) (by norm_num) 8)
    norm_num [Finset.sum_range_succ]
  · rw [sigma_eq_sumPairs (k := 1) (by norm_num) (by norm_num),
      show sumPairs 2 1 = 3 by decide +kernel]
    norm_num

lemma lagariasIneq_3 : LagariasIneq 3 := by
  have hl := log_smooth 0 1 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 3) (L := (274653 / 250000 : ℝ)) (W := (516261 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 1) (by norm_num) (by norm_num) 10)
    norm_num [Finset.sum_range_succ]
  · rw [sigma_eq_sumPairs (k := 1) (by norm_num) (by norm_num),
      show sumPairs 3 1 = 4 by decide +kernel]
    norm_num

lemma lagariasIneq_4 : LagariasIneq 4 := by
  have hH : harmonic 4 = (25 / 12 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasIneq_of_exact (h := (25 / 12 : ℝ)) (E := (4015589 / 500000 : ℝ)) (W := (45873 / 62500 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 4 2 = 7 by decide +kernel]
    norm_num

lemma lagariasIneq_5 : LagariasIneq 5 := by
  have hl := log_smooth 0 0 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 5) (L := (1609437 / 1000000 : ℝ)) (W := (39117 / 50000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 5 2 = 6 by decide +kernel]
    norm_num

lemma lagariasIneq_6 : LagariasIneq 6 := by
  have hH : harmonic 6 = (49 / 20 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasIneq_of_exact (h := (49 / 20 : ℝ)) (E := (2897081 / 250000 : ℝ)) (W := (11201 / 12500 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 6 2 = 12 by decide +kernel]
    norm_num

lemma lagariasIneq_8 : LagariasIneq 8 := by
  have hl := log_smooth 3 0 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 8) (L := (2079441 / 1000000 : ℝ)) (W := (977041 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 7)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 8 2 = 15 by decide +kernel]
    norm_num

lemma lagariasIneq_9 : LagariasIneq 9 := by
  have hl := log_smooth 0 2 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 9) (L := (274653 / 125000 : ℝ)) (W := (1020419 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 7)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 3) (by norm_num) (by norm_num),
      show sumPairs 9 3 = 13 by decide +kernel]
    norm_num

lemma lagariasIneq_10 : LagariasIneq 10 := by
  have hl := log_smooth 1 0 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 10) (L := (460517 / 200000 : ℝ)) (W := (528847 / 500000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 8)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 3) (by norm_num) (by norm_num),
      show sumPairs 10 3 = 18 by decide +kernel]
    norm_num

lemma lagariasIneq_12 : LagariasIneq 12 := by
  have hH : harmonic 12 = (86021 / 27720 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasIneq_of_exact (h := (86021 / 27720 : ℝ)) (E := (890769 / 40000 : ℝ)) (W := (283109 / 250000 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9]
  · rw [sigma_eq_sumPairs (k := 3) (by norm_num) (by norm_num),
      show sumPairs 12 3 = 28 by decide +kernel]
    norm_num

lemma lagariasIneq_16 : LagariasIneq 16 := by
  have hl := log_smooth 4 0 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 16) (L := (693147 / 250000 : ℝ)) (W := (1208879 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 16 4 = 31 by decide +kernel]
    norm_num

lemma lagariasIneq_18 : LagariasIneq 18 := by
  have hl := log_smooth 1 2 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 18) (L := (2890371 / 1000000 : ℝ)) (W := (621719 / 500000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 18 4 = 39 by decide +kernel]
    norm_num

lemma lagariasIneq_20 : LagariasIneq 20 := by
  have hl := log_smooth 2 0 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 20) (L := (748933 / 250000 : ℝ)) (W := (1273369 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 20 4 = 42 by decide +kernel]
    norm_num

lemma lagariasIneq_24 : LagariasIneq 24 := by
  have hl := log_smooth 3 1 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 24) (L := (3178053 / 1000000 : ℝ)) (W := (66157 / 50000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 6)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 24 4 = 60 by decide +kernel]
    norm_num

lemma lagariasIneq_30 : LagariasIneq 30 := by
  have hl := log_smooth 1 1 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 30) (L := (3401197 / 1000000 : ℝ)) (W := (172607 / 125000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 6)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 5) (by norm_num) (by norm_num),
      show sumPairs 30 5 = 72 by decide +kernel]
    norm_num

lemma lagariasIneq_36 : LagariasIneq 36 := by
  have hl := log_smooth 2 2 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 36) (L := (1791759 / 500000 : ℝ)) (W := (57027 / 40000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 6) (by norm_num) (by norm_num),
      show sumPairs 36 6 = 91 by decide +kernel]
    norm_num

lemma lagariasIneq_48 : LagariasIneq 48 := by
  have hl := log_smooth 4 1 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 48) (L := (3871201 / 1000000 : ℝ)) (W := (1492531 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 6) (by norm_num) (by norm_num),
      show sumPairs 48 6 = 124 by decide +kernel]
    norm_num

lemma lagariasIneq_60 : LagariasIneq 60 := by
  have hl := log_smooth 2 1 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 60) (L := (511793 / 125000 : ℝ)) (W := (1541477 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 7) (by norm_num) (by norm_num),
      show sumPairs 60 7 = 168 by decide +kernel]
    norm_num

lemma lagariasIneq_72 : LagariasIneq 72 := by
  have hl := log_smooth 3 2 0 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 72) (L := (2138333 / 500000 : ℝ)) (W := (1579759 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 8) (by norm_num) (by norm_num),
      show sumPairs 72 8 = 195 by decide +kernel]
    norm_num

lemma lagariasIneq_84 : LagariasIneq 84 := by
  have hl := log_smooth 2 1 0 1
  norm_num at hl
  refine lagariasIneq_of_weak (n := 84) (L := (138463 / 31250 : ℝ)) (W := (402757 / 250000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 5) (by norm_num) (by norm_num) 1)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 9) (by norm_num) (by norm_num),
      show sumPairs 84 9 = 224 by decide +kernel]
    norm_num

lemma lagariasIneq_120 : LagariasIneq 120 := by
  have hl := log_smooth 3 1 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 120) (L := (4787491 / 1000000 : ℝ)) (W := (1679823 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 5) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 10) (by norm_num) (by norm_num),
      show sumPairs 120 10 = 360 by decide +kernel]
    norm_num

lemma lagariasIneq_180 : LagariasIneq 180 := by
  have hl := log_smooth 2 2 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 180) (L := (1298239 / 250000 : ℝ)) (W := (43817 / 25000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 5) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 13) (by norm_num) (by norm_num),
      show sumPairs 180 13 = 546 by decide +kernel]
    norm_num

lemma lagariasIneq_240 : LagariasIneq 240 := by
  have hl := log_smooth 4 1 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 240) (L := (2740319 / 500000 : ℝ)) (W := (28146 / 15625 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 6) (by norm_num) (by norm_num) 2)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 15) (by norm_num) (by norm_num),
      show sumPairs 240 15 = 744 by decide +kernel]
    norm_num

lemma lagariasIneq_360 : LagariasIneq 360 := by
  have hl := log_smooth 3 2 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 360) (L := (735763 / 125000 : ℝ)) (W := (14929 / 8000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 6) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 18) (by norm_num) (by norm_num),
      show sumPairs 360 18 = 1170 by decide +kernel]
    norm_num

lemma lagariasIneq_720 : LagariasIneq 720 := by
  have hl := log_smooth 4 2 1 0
  norm_num at hl
  refine lagariasIneq_of_weak (n := 720) (L := (6579251 / 1000000 : ℝ)) (W := (1968003 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 7) (by norm_num) (by norm_num) 2)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 26) (by norm_num) (by norm_num),
      show sumPairs 720 26 = 2418 by decide +kernel]
    norm_num

lemma lagariasIneq_840 : LagariasIneq 840 := by
  have hl := log_smooth 3 1 1 1
  norm_num at hl
  refine lagariasIneq_of_weak (n := 840) (L := (6733401 / 1000000 : ℝ)) (W := (1989317 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 7) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 28) (by norm_num) (by norm_num),
      show sumPairs 840 28 = 2880 by decide +kernel]
    norm_num

lemma lagariasIneq_2520 : LagariasIneq 2520 := by
  have hl := log_smooth 3 2 1 1
  norm_num at hl
  refine lagariasIneq_of_weak (n := 2520) (L := (3916007 / 500000 : ℝ)) (W := (53233 / 25000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 8) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 50) (by norm_num) (by norm_num),
      show sumPairs 2520 50 = 9360 by decide +kernel]
    norm_num

lemma lagariasIneq_5040 : LagariasIneq 5040 := by
  have hl := log_smooth 4 2 1 1
  norm_num at hl
  refine lagariasIneq_of_weak (n := 5040) (L := (8525161 / 1000000 : ℝ)) (W := (1104261 / 500000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 8) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 70) (by norm_num) (by norm_num),
      show sumPairs 5040 70 = 19344 by decide +kernel]
    norm_num
-- END GENERATED lagarias
lemma lagariasIneq_0 : LagariasIneq 0 := by
  unfold LagariasIneq
  simp

/-- Lagarias' inequality for every `n ≤ 5040`. -/
theorem lagariasIneq_of_le_5040 {n : ℕ} (hn : n ≤ 5040) : LagariasIneq n := by
  by_cases hx : n ∈ exceptions
  · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hx
-- BEGIN GENERATED lagcases
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lagariasIneq_3
    · exact lagariasIneq_4
    · exact lagariasIneq_5
    · exact lagariasIneq_6
    · exact lagariasIneq_8
    · exact lagariasIneq_9
    · exact lagariasIneq_10
    · exact lagariasIneq_12
    · exact lagariasIneq_16
    · exact lagariasIneq_18
    · exact lagariasIneq_20
    · exact lagariasIneq_24
    · exact lagariasIneq_30
    · exact lagariasIneq_36
    · exact lagariasIneq_48
    · exact lagariasIneq_60
    · exact lagariasIneq_72
    · exact lagariasIneq_84
    · exact lagariasIneq_120
    · exact lagariasIneq_180
    · exact lagariasIneq_240
    · exact lagariasIneq_360
    · exact lagariasIneq_720
    · exact lagariasIneq_840
    · exact lagariasIneq_2520
    · exact lagariasIneq_5040
-- END GENERATED lagcases
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · exact lagariasIneq_0
    · exact lagariasIneq_1
    · exact lagariasIneq_2
  exact (lagarias_strict_of_robinIneq (robinIneq_of_le_5040 h3 hn hx)).le

/-- If `RobinStatement` holds, Lagarias' inequality holds for every `n`. -/
theorem lagariasIneq_of_robinStatement' (h : RobinStatement) (n : ℕ) : LagariasIneq n := by
  rcases Nat.lt_or_ge 5040 n with hn | hn
  · exact lagariasIneq_of_robinStatement h hn
  · exact lagariasIneq_of_le_5040 hn

end LeanClassics.RobinFinite
