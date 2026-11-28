/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `lagarias_criterion` and its `open` line, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  file `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.FCRHDefs
import LeanClassics.RobinFinite
import Robin1984.Equivalence.Equivalence
import Robin1984.Lagarias.Forward
import Robin1984.Lagarias.Reverse

/-!
# formal-conjectures' `lagarias_criterion`, proved for its exact statement

formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (pin 9097e2f9):

```
theorem lagarias_criterion : RiemannHypothesis ↔
    ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) := by
```

FC's form is STRICT and for `n > 1` (Lagarias 2001 states `≤` for `n ≥ 1`, with equality only at `n = 1`).
The statement below is FC's text verbatim (`scripts/fc_verbatim_check_lagarias.py`).

**Incumbent.** kimihiro64/Robin1984 proves Lagarias' criterion in Lagarias' own (non-strict, `n ≥ 1`) form,
`Robin1984.riemannHypothesis_iff_lagariasElementaryCriterion`, both directions (here through our port
`../robin1984_v435`). We use its converse direction `riemannHypothesis_of_lagariasElementaryCriterion` as is (the
strict `n > 1` form implies the non-strict one, `n = 1` being `lagariasElementaryCriterion_one`). For the forward
direction the strict form needs more than Robin1984 states:
* `n > 5040`: Robin1984's `nativeRobinInequalityAll_of_riemannHypothesis`, then
  `LeanClassics.Robin.lagarias_strict_of_robinIneq` (strict Lagarias Lemma 3.1);
* `3 ≤ n ≤ 5040` outside the 26 Robin exceptions: `LeanClassics.RobinFinite.robinIneq_of_le_5040`, then the same;
* `n = 2` and the 26 exceptions: the 27 lemmas `lagariasStrict_N` below.

The 27 lemmas are generated (`scripts/gen_lagarias.py`) from the block `-- BEGIN GENERATED lagarias` of
`LeanClassics/RobinFinite.lean` (block sha256 `e2fce7aa3cfcb33d1bf30872b1be73f54f87c79a2ca90920c0a09c5502e6754d`), which proves the NON-strict inequality at the same `n`
with the same rational certificates; the only changes are the names and the two helper lemmas, whose conclusions
here are strict (`lagariasStrict_of_weak` gets strictness from `H(n) > log n + γ`; `lagariasStrict_of_exact` takes a
strict `σ(n) < h + E·W`, which each certificate's final `norm_num` proves). `n` = 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 48, 60, 72, 84, 120, 180, 240, 360, 720, 840, 2520, 5040.
-/

open Real Finset LeanClassics.EulerGammaBounds LeanClassics.Robin LeanClassics.RobinCheck LeanClassics.RobinFinite
open ArithmeticFunction (sigma)

namespace LeanClassics.FCRH.LagariasCases

/-- Lagarias' inequality at `n`, strict: `σ(n) < H(n) + exp(H(n)) log H(n)`. -/
def LagariasStrict (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) < harmonic n + exp (harmonic n) * log (harmonic n)

/-- Strict Lagarias at `n` from an exact value `h` of `H(n)`, `E ≤ exp h`, `0 ≤ W ≤ log h`, `σ(n) < h + E W`. -/
lemma lagariasStrict_of_exact {n : ℕ} {h E W : ℝ} (hH : (harmonic n : ℝ) = h) (hE : E ≤ exp h)
    (hW : W ≤ log h) (hW0 : 0 ≤ W) (hσ : (sigma 1 n : ℝ) < h + E * W) : LagariasStrict n := by
  unfold LagariasStrict
  rw [hH]
  have : E * W ≤ exp h * log h := mul_le_mul hE hW hW0 (exp_pos _).le
  linarith

/-- Strict Lagarias at `n ≥ 1` from `L ≤ log n`, `0 ≤ W ≤ log (L + 0.57715)` and
`σ(n) ≤ L + 0.57715 + 1.78095 n W`, using `H(n) > log n + γ` (strict, so the conclusion is strict). -/
lemma lagariasStrict_of_weak {n : ℕ} {L W : ℝ} (hn : 1 ≤ n) (hL : L ≤ log n)
    (hA : 0 < L + 0.57715) (hW : W ≤ log (L + 0.57715)) (hW0 : 0 ≤ W)
    (hσ : (sigma 1 n : ℝ) ≤ L + 0.57715 + 1.78095 * n * W) : LagariasStrict n := by
  unfold LagariasStrict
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

-- BEGIN GENERATED lagarias-strict (scripts/gen_lagarias.py; do not edit by hand)
lemma lagariasStrict_2 : LagariasStrict 2 := by
  have hH : harmonic 2 = (3 / 2 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasStrict_of_exact (h := (3 / 2 : ℝ)) (E := (448167 / 100000 : ℝ)) (W := (405457 / 1000000 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 1) (by norm_num) (by norm_num) 8)
    norm_num [Finset.sum_range_succ]
  · rw [sigma_eq_sumPairs (k := 1) (by norm_num) (by norm_num),
      show sumPairs 2 1 = 3 by decide +kernel]
    norm_num

lemma lagariasStrict_3 : LagariasStrict 3 := by
  have hl := log_smooth 0 1 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 3) (L := (274653 / 250000 : ℝ)) (W := (516261 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 1) (by norm_num) (by norm_num) 10)
    norm_num [Finset.sum_range_succ]
  · rw [sigma_eq_sumPairs (k := 1) (by norm_num) (by norm_num),
      show sumPairs 3 1 = 4 by decide +kernel]
    norm_num

lemma lagariasStrict_4 : LagariasStrict 4 := by
  have hH : harmonic 4 = (25 / 12 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasStrict_of_exact (h := (25 / 12 : ℝ)) (E := (4015589 / 500000 : ℝ)) (W := (45873 / 62500 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 4 2 = 7 by decide +kernel]
    norm_num

lemma lagariasStrict_5 : LagariasStrict 5 := by
  have hl := log_smooth 0 0 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 5) (L := (1609437 / 1000000 : ℝ)) (W := (39117 / 50000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 5 2 = 6 by decide +kernel]
    norm_num

lemma lagariasStrict_6 : LagariasStrict 6 := by
  have hH : harmonic 6 = (49 / 20 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasStrict_of_exact (h := (49 / 20 : ℝ)) (E := (2897081 / 250000 : ℝ)) (W := (11201 / 12500 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 6 2 = 12 by decide +kernel]
    norm_num

lemma lagariasStrict_8 : LagariasStrict 8 := by
  have hl := log_smooth 3 0 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 8) (L := (2079441 / 1000000 : ℝ)) (W := (977041 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 7)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 2) (by norm_num) (by norm_num),
      show sumPairs 8 2 = 15 by decide +kernel]
    norm_num

lemma lagariasStrict_9 : LagariasStrict 9 := by
  have hl := log_smooth 0 2 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 9) (L := (274653 / 125000 : ℝ)) (W := (1020419 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 7)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 3) (by norm_num) (by norm_num),
      show sumPairs 9 3 = 13 by decide +kernel]
    norm_num

lemma lagariasStrict_10 : LagariasStrict 10 := by
  have hl := log_smooth 1 0 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 10) (L := (460517 / 200000 : ℝ)) (W := (528847 / 500000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 2) (by norm_num) (by norm_num) 8)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 3) (by norm_num) (by norm_num),
      show sumPairs 10 3 = 18 by decide +kernel]
    norm_num

lemma lagariasStrict_12 : LagariasStrict 12 := by
  have hH : harmonic 12 = (86021 / 27720 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
  refine lagariasStrict_of_exact (h := (86021 / 27720 : ℝ)) (E := (890769 / 40000 : ℝ)) (W := (283109 / 250000 : ℝ)) (by rw [hH]; norm_num) ?_ ?_ (by norm_num) ?_
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9]
  · rw [sigma_eq_sumPairs (k := 3) (by norm_num) (by norm_num),
      show sumPairs 12 3 = 28 by decide +kernel]
    norm_num

lemma lagariasStrict_16 : LagariasStrict 16 := by
  have hl := log_smooth 4 0 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 16) (L := (693147 / 250000 : ℝ)) (W := (1208879 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 16 4 = 31 by decide +kernel]
    norm_num

lemma lagariasStrict_18 : LagariasStrict 18 := by
  have hl := log_smooth 1 2 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 18) (L := (2890371 / 1000000 : ℝ)) (W := (621719 / 500000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 18 4 = 39 by decide +kernel]
    norm_num

lemma lagariasStrict_20 : LagariasStrict 20 := by
  have hl := log_smooth 2 0 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 20) (L := (748933 / 250000 : ℝ)) (W := (1273369 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 20 4 = 42 by decide +kernel]
    norm_num

lemma lagariasStrict_24 : LagariasStrict 24 := by
  have hl := log_smooth 3 1 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 24) (L := (3178053 / 1000000 : ℝ)) (W := (66157 / 50000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 6)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 4) (by norm_num) (by norm_num),
      show sumPairs 24 4 = 60 by decide +kernel]
    norm_num

lemma lagariasStrict_30 : LagariasStrict 30 := by
  have hl := log_smooth 1 1 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 30) (L := (3401197 / 1000000 : ℝ)) (W := (172607 / 125000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 3) (by norm_num) (by norm_num) 6)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 5) (by norm_num) (by norm_num),
      show sumPairs 30 5 = 72 by decide +kernel]
    norm_num

lemma lagariasStrict_36 : LagariasStrict 36 := by
  have hl := log_smooth 2 2 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 36) (L := (1791759 / 500000 : ℝ)) (W := (57027 / 40000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 6) (by norm_num) (by norm_num),
      show sumPairs 36 6 = 91 by decide +kernel]
    norm_num

lemma lagariasStrict_48 : LagariasStrict 48 := by
  have hl := log_smooth 4 1 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 48) (L := (3871201 / 1000000 : ℝ)) (W := (1492531 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 6) (by norm_num) (by norm_num),
      show sumPairs 48 6 = 124 by decide +kernel]
    norm_num

lemma lagariasStrict_60 : LagariasStrict 60 := by
  have hl := log_smooth 2 1 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 60) (L := (511793 / 125000 : ℝ)) (W := (1541477 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 7) (by norm_num) (by norm_num),
      show sumPairs 60 7 = 168 by decide +kernel]
    norm_num

lemma lagariasStrict_72 : LagariasStrict 72 := by
  have hl := log_smooth 3 2 0 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 72) (L := (2138333 / 500000 : ℝ)) (W := (1579759 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 4) (by norm_num) (by norm_num) 5)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 8) (by norm_num) (by norm_num),
      show sumPairs 72 8 = 195 by decide +kernel]
    norm_num

lemma lagariasStrict_84 : LagariasStrict 84 := by
  have hl := log_smooth 2 1 0 1
  norm_num at hl
  refine lagariasStrict_of_weak (n := 84) (L := (138463 / 31250 : ℝ)) (W := (402757 / 250000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 5) (by norm_num) (by norm_num) 1)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 9) (by norm_num) (by norm_num),
      show sumPairs 84 9 = 224 by decide +kernel]
    norm_num

lemma lagariasStrict_120 : LagariasStrict 120 := by
  have hl := log_smooth 3 1 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 120) (L := (4787491 / 1000000 : ℝ)) (W := (1679823 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 5) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 10) (by norm_num) (by norm_num),
      show sumPairs 120 10 = 360 by decide +kernel]
    norm_num

lemma lagariasStrict_180 : LagariasStrict 180 := by
  have hl := log_smooth 2 2 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 180) (L := (1298239 / 250000 : ℝ)) (W := (43817 / 25000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 5) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 13) (by norm_num) (by norm_num),
      show sumPairs 180 13 = 546 by decide +kernel]
    norm_num

lemma lagariasStrict_240 : LagariasStrict 240 := by
  have hl := log_smooth 4 1 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 240) (L := (2740319 / 500000 : ℝ)) (W := (28146 / 15625 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 6) (by norm_num) (by norm_num) 2)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 15) (by norm_num) (by norm_num),
      show sumPairs 240 15 = 744 by decide +kernel]
    norm_num

lemma lagariasStrict_360 : LagariasStrict 360 := by
  have hl := log_smooth 3 2 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 360) (L := (735763 / 125000 : ℝ)) (W := (14929 / 8000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 6) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 18) (by norm_num) (by norm_num),
      show sumPairs 360 18 = 1170 by decide +kernel]
    norm_num

lemma lagariasStrict_720 : LagariasStrict 720 := by
  have hl := log_smooth 4 2 1 0
  norm_num at hl
  refine lagariasStrict_of_weak (n := 720) (L := (6579251 / 1000000 : ℝ)) (W := (1968003 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 7) (by norm_num) (by norm_num) 2)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 26) (by norm_num) (by norm_num),
      show sumPairs 720 26 = 2418 by decide +kernel]
    norm_num

lemma lagariasStrict_840 : LagariasStrict 840 := by
  have hl := log_smooth 3 1 1 1
  norm_num at hl
  refine lagariasStrict_of_weak (n := 840) (L := (6733401 / 1000000 : ℝ)) (W := (1989317 / 1000000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 7) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 28) (by norm_num) (by norm_num),
      show sumPairs 840 28 = 2880 by decide +kernel]
    norm_num

lemma lagariasStrict_2520 : LagariasStrict 2520 := by
  have hl := log_smooth 3 2 1 1
  norm_num at hl
  refine lagariasStrict_of_weak (n := 2520) (L := (3916007 / 500000 : ℝ)) (W := (53233 / 25000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 8) (by norm_num) (by norm_num) 3)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 50) (by norm_num) (by norm_num),
      show sumPairs 2520 50 = 9360 by decide +kernel]
    norm_num

lemma lagariasStrict_5040 : LagariasStrict 5040 := by
  have hl := log_smooth 4 2 1 1
  norm_num at hl
  refine lagariasStrict_of_weak (n := 5040) (L := (8525161 / 1000000 : ℝ)) (W := (1104261 / 500000 : ℝ)) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_
  · push_cast; linarith [hl, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  · refine le_trans ?_ (log_add_series_le_log (c := 8) (by norm_num) (by norm_num) 4)
    norm_num [Finset.sum_range_succ]
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt, log_four_eq, log_six_eq,
      log_eight_eq]
  · rw [sigma_eq_sumPairs (k := 70) (by norm_num) (by norm_num),
      show sumPairs 5040 70 = 19344 by decide +kernel]
    norm_num
-- END GENERATED lagarias-strict

/-- Strict Lagarias at `n = 2` and at the 26 Robin exceptions. -/
theorem lagariasStrict_of_special {n : ℕ} (h : n = 2 ∨ n ∈ exceptions) : LagariasStrict n := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lagariasStrict_2
  · exact lagariasStrict_3
  · exact lagariasStrict_4
  · exact lagariasStrict_5
  · exact lagariasStrict_6
  · exact lagariasStrict_8
  · exact lagariasStrict_9
  · exact lagariasStrict_10
  · exact lagariasStrict_12
  · exact lagariasStrict_16
  · exact lagariasStrict_18
  · exact lagariasStrict_20
  · exact lagariasStrict_24
  · exact lagariasStrict_30
  · exact lagariasStrict_36
  · exact lagariasStrict_48
  · exact lagariasStrict_60
  · exact lagariasStrict_72
  · exact lagariasStrict_84
  · exact lagariasStrict_120
  · exact lagariasStrict_180
  · exact lagariasStrict_240
  · exact lagariasStrict_360
  · exact lagariasStrict_720
  · exact lagariasStrict_840
  · exact lagariasStrict_2520
  · exact lagariasStrict_5040

/-- Under RH, strict Lagarias for every `n > 1`. -/
theorem lagariasStrict_of_riemannHypothesis (hRH : RiemannHypothesis) {n : ℕ} (hn : 1 < n) :
    LagariasStrict n := by
  by_cases hbig : 5040 < n
  · have hR : RobinIneq n := Robin1984.nativeRobinInequalityAll_of_riemannHypothesis hRH n hbig
    exact lagarias_strict_of_robinIneq hR
  · by_cases hs : n = 2 ∨ n ∈ exceptions
    · exact lagariasStrict_of_special hs
    · push Not at hs
      exact lagarias_strict_of_robinIneq (robinIneq_of_le_5040 (by omega) (by omega) hs.2)

end LeanClassics.FCRH.LagariasCases

namespace LeanClassics.FCRH

-- FC-VERBATIM-BEGIN opens_lagarias
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

namespace RiemannHypothesis

-- FC-VERBATIM-BEGIN lagarias_criterion
theorem lagarias_criterion : RiemannHypothesis ↔
    ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) := by
-- FC-VERBATIM-END
  constructor
  · intro hRH n hn
    exact LagariasCases.lagariasStrict_of_riemannHypothesis hRH hn
  · intro h
    apply Robin1984.riemannHypothesis_of_lagariasElementaryCriterion
    intro n hn
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · exact (h n h1).le
    · obtain rfl : n = 1 := by omega
      exact Robin1984.lagariasElementaryCriterion_one

end RiemannHypothesis

end LeanClassics.FCRH
