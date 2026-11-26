import Mathlib

/-!
# Two-sided bounds for the Euler–Mascheroni constant `γ` and for `e^γ`

Mathlib proves `1/2 < γ < 2/3`. This file sharpens that to `0.57715 < γ < 0.57725` and
`1.78095 < e^γ < 1.78115`, and supplies the logarithm bounds used for Robin's inequality.

* `eulerMascheroniConstant_le_harmonic_sub_log_add_half`: `γ ≤ H(n) − log(n + 1/2)` for every `n`.
* `harmonic_sub_log_sub_le_eulerMascheroniConstant`: `H(n) − log n − 1/(2n) ≤ γ` for `n ≥ 1`.
* `eulerMascheroniConstant_gt`, `eulerMascheroniConstant_lt`: `0.57715 < γ < 0.57725` (from `n = 40`).
* `exp_eulerMascheroniConstant_gt`, `exp_eulerMascheroniConstant_lt`: `1.78095 < e^γ < 1.78115`.
* `log_le_log_add_series`, `log_add_series_le_log`: `log` of a real `≥ c` bounded through
  `log c` and partial sums of `−log(1 − x) = ∑ x^(i+1)/(i+1)` (Mathlib's
  `hasSum_pow_div_log_of_abs_lt_one`, `abs_log_sub_add_sum_range_le`).
* `log_seven_gt`, `log_seven_lt`: `1.94591014 < log 7 < 1.9459102`.

Proof of the `γ` sandwich. With `y = 1/(2a + 1)`, Mathlib's `hasSum_log_one_add_inv` gives
`log(1 + 1/a) = 2 ∑ y^(2k+1)/(2k+1)`. Its first term gives `log(1 + 1/a) > 2/(2a+1)`, and the
termwise bound `2y^(2k+1)/(2k+1) ≤ 2y^(2k+1)` gives `log(1 + 1/a) ≤ (1/a + 1/(a+1))/2`. So
`H(n) − log(n + 1/2)` decreases and `H(n) − log n − 1/(2n)` increases; both tend to `γ`.
-/

open Real Finset Filter Topology

noncomputable section

namespace LeanClassics.EulerGammaBounds

/-! ### Logarithm series bounds -/

/-- Partial sums of `−log(1 − x) = ∑ x^(i+1)/(i+1)` are lower bounds for `0 ≤ x < 1`. -/
lemma sum_le_neg_log_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (K : ℕ) :
    ∑ i ∈ range K, x ^ (i + 1) / (i + 1) ≤ -log (1 - x) :=
  sum_le_hasSum (range K) (fun i _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h0]))

/-- Upper bound for `−log(1 − x)` by a partial sum plus the geometric tail, `0 ≤ x < 1`. -/
lemma neg_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (K : ℕ) :
    -log (1 - x) ≤ ∑ i ∈ range K, x ^ (i + 1) / (i + 1) + x ^ (K + 1) / (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by rwa [abs_of_nonneg h0]) K
  rw [abs_of_nonneg h0] at h
  linarith [(abs_le.mp h).1]

/-- `log U ≤ log c + S_K(x) + x^(K+1)/(1 − x)` with `x = 1 − c/U`, for `0 < c ≤ U`. -/
lemma log_le_log_add_series {c U : ℝ} (hc : 0 < c) (hcU : c ≤ U) (K : ℕ) :
    log U ≤ log c + (∑ i ∈ range K, (1 - c / U) ^ (i + 1) / (i + 1)
      + (1 - c / U) ^ (K + 1) / (c / U)) := by
  have hU : 0 < U := hc.trans_le hcU
  have hx0 : 0 ≤ 1 - c / U := by rw [sub_nonneg, div_le_one hU]; exact hcU
  have hx1 : 1 - c / U < 1 := by have : 0 < c / U := div_pos hc hU; linarith
  have h := neg_log_one_sub_le hx0 hx1 K
  rw [sub_sub_cancel, log_div hc.ne' hU.ne'] at h
  linarith

/-- `log c + S_K(x) ≤ log L` with `x = 1 − c/L`, for `0 < c ≤ L`. -/
lemma log_add_series_le_log {c L : ℝ} (hc : 0 < c) (hcL : c ≤ L) (K : ℕ) :
    log c + ∑ i ∈ range K, (1 - c / L) ^ (i + 1) / (i + 1) ≤ log L := by
  have hL : 0 < L := hc.trans_le hcL
  have hx0 : 0 ≤ 1 - c / L := by rw [sub_nonneg, div_le_one hL]; exact hcL
  have hx1 : 1 - c / L < 1 := by have : 0 < c / L := div_pos hc hL; linarith
  have h := sum_le_neg_log_one_sub hx0 hx1 K
  rw [sub_sub_cancel, log_div hc.ne' hL.ne'] at h
  linarith

lemma log_seven_eq : log 7 = 3 * log 2 - -log (1 - 1 / 8) := by
  rw [show (1 : ℝ) - 1 / 8 = 7 / 2 ^ 3 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
  push_cast; ring

theorem log_seven_gt : (1.9459101 : ℝ) < log 7 := by
  have h := neg_log_one_sub_le (x := 1 / 8) (by norm_num) (by norm_num) 12
  rw [log_seven_eq, show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
  norm_num [Finset.sum_range_succ] at h
  linarith [log_two_gt_d9]

theorem log_seven_lt : log 7 < 1.9459102 := by
  have h := sum_le_neg_log_one_sub (x := 1 / 8) (by norm_num) (by norm_num) 12
  rw [log_seven_eq, show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
  norm_num [Finset.sum_range_succ] at h
  linarith [log_two_lt_d9]

/-! ### `log(1 + 1/a)` between `2/(2a+1)` and `(1/a + 1/(a+1))/2` -/

lemma two_div_lt_log_one_add_inv {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) < log (1 + a⁻¹) := by
  have hs := hasSum_log_one_add_inv ha
  have hy : 0 < 1 / (2 * a + 1) := by positivity
  have h2 := sum_le_hasSum (range 2) (fun i _ => by positivity) hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  have h1 : 0 < (2 : ℝ) * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * 1 + 1) := by
    positivity
  have h0 : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * 0 + 1)
      = 2 / (2 * a + 1) := by
    push_cast; ring
  linarith

lemma log_one_add_inv_le {a : ℝ} (ha : 0 < a) : log (1 + a⁻¹) ≤ (a⁻¹ + (a + 1)⁻¹) / 2 := by
  set y : ℝ := 1 / (2 * a + 1) with hy_def
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy_def, div_lt_one (by positivity)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have hle := hasSum_le (fun k => ?_) (hasSum_log_one_add_inv ha) hg
  · refine hle.trans (le_of_eq ?_)
    have h2a : (2 * a + 1) ≠ 0 := by positivity
    have h1y : 1 - y ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
      rw [hy_def]; field_simp; ring
    rw [h1y, hy_def]
    field_simp
    ring
  · rw [← hy_def, pow_succ, pow_mul]
    have hk : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have : 0 ≤ (y ^ 2) ^ k * y := by positivity
    nlinarith

/-! ### The sandwich for `γ` -/

/-- `H(n) − log(n + 1/2)`. -/
def upperSeq (n : ℕ) : ℝ := harmonic n - log (n + 1 / 2)

lemma upperSeq_antitone : Antitone upperSeq := by
  refine antitone_nat_of_succ_le fun n => ?_
  have ha : (0 : ℝ) < n + 1 / 2 := by positivity
  have h := two_div_lt_log_one_add_inv ha
  have hlog : log (1 + (n + 1 / 2 : ℝ)⁻¹) = log ((n + 1 : ℕ) + 1 / 2 : ℝ) - log (n + 1 / 2) := by
    rw [← log_div (by positivity) ha.ne']
    congr 1
    push_cast
    field_simp
    ring
  unfold upperSeq
  rw [harmonic_succ]
  push_cast at hlog ⊢
  have he : 2 / (2 * ((n : ℝ) + 1 / 2) + 1) = ((n : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [he, hlog] at h
  linarith

lemma tendsto_upperSeq : Tendsto upperSeq atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ => log ((n : ℝ) + 1 / 2 + 1 / 2) - log ((n : ℝ) + 1 / 2))
      atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log (1 / 2)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := tendsto_eulerMascheroniSeq.add h1
  rw [add_zero] at h
  refine h.congr fun n => ?_
  simp only [eulerMascheroniSeq, upperSeq]
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 = n + 1 by ring]
  ring

/-- `γ ≤ H(n) − log(n + 1/2)` for every `n`. -/
theorem eulerMascheroniConstant_le_harmonic_sub_log_add_half (n : ℕ) :
    eulerMascheroniConstant ≤ harmonic n - log (n + 1 / 2) :=
  upperSeq_antitone.le_of_tendsto tendsto_upperSeq n

/-- `H(m+1) − log(m+1) − 1/(2(m+1))`. -/
def lowerSeq (m : ℕ) : ℝ := harmonic (m + 1) - log (m + 1) - 1 / (2 * (m + 1))

lemma lowerSeq_monotone : Monotone lowerSeq := by
  refine monotone_nat_of_le_succ fun m => ?_
  have ha : (0 : ℝ) < m + 1 := by positivity
  have h := log_one_add_inv_le ha
  have hlog : log (1 + ((m : ℝ) + 1)⁻¹) = log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1) := by
    rw [← log_div (by positivity) ha.ne']
    congr 1
    field_simp
  unfold lowerSeq
  rw [harmonic_succ (m + 1)]
  push_cast
  rw [hlog] at h
  have e1 : 1 / (2 * ((m : ℝ) + 1 + 1)) = ((m : ℝ) + 1 + 1)⁻¹ / 2 := by field_simp
  have e2 : 1 / (2 * ((m : ℝ) + 1)) = ((m : ℝ) + 1)⁻¹ / 2 := by field_simp
  rw [e1, e2]
  linarith

lemma tendsto_lowerSeq : Tendsto lowerSeq atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun m : ℕ => (harmonic (m + 1) : ℝ) - log ((m + 1 : ℕ) : ℝ)) atTop
      (𝓝 eulerMascheroniConstant) :=
    tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => 1 / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    field_simp
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr fun m => ?_
  simp only [lowerSeq]
  push_cast
  ring

/-- `H(n) − log n − 1/(2n) ≤ γ` for `n ≥ 1`. -/
theorem harmonic_sub_log_sub_le_eulerMascheroniConstant {n : ℕ} (hn : 1 ≤ n) :
    harmonic n - log n - 1 / (2 * n) ≤ eulerMascheroniConstant := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := lowerSeq_monotone.ge_of_tendsto tendsto_lowerSeq m
  simpa [lowerSeq] using this

/-! ### Numerical values -/

lemma harmonic_forty : (harmonic 40 : ℝ) =
    2078178381193813 / 485721041551200 := by
  rw [show (2078178381193813 / 485721041551200 : ℝ) =
    ((2078178381193813 / 485721041551200 : ℚ) : ℝ) by norm_num]
  congr 1
  simp [harmonic, Finset.sum_range_succ]
  norm_num

/-- `γ < 0.57725`. -/
theorem eulerMascheroniConstant_lt : eulerMascheroniConstant < 0.57725 := by
  have h := eulerMascheroniConstant_le_harmonic_sub_log_add_half 40
  rw [harmonic_forty] at h
  have hl : log ((40 : ℕ) + 1 / 2 : ℝ) = 4 * log 3 - log 2 := by
    rw [show ((40 : ℕ) + 1 / 2 : ℝ) = 3 ^ 4 / 2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow]
    push_cast; ring
  rw [hl] at h
  linarith [log_three_gt_d9, log_two_lt_d9]

/-- `0.57715 < γ`. -/
theorem eulerMascheroniConstant_gt : 0.57715 < eulerMascheroniConstant := by
  have h := harmonic_sub_log_sub_le_eulerMascheroniConstant (n := 40) (by norm_num)
  rw [harmonic_forty] at h
  have hl : log ((40 : ℕ) : ℝ) = 3 * log 2 + log 5 := by
    rw [show ((40 : ℕ) : ℝ) = 2 ^ 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  rw [hl] at h
  norm_num at h
  linarith [log_five_lt_d9, log_two_lt_d9]

/-- `e^γ < 1.78115`. -/
theorem exp_eulerMascheroniConstant_lt : exp eulerMascheroniConstant < 1.78115 := by
  have hm : exp eulerMascheroniConstant < exp (2309 / 4000) :=
    exp_lt_exp.mpr (by linarith [eulerMascheroniConstant_lt])
  have h := Real.exp_bound' (x := 2309 / 4000) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `1.78095 < e^γ`. -/
theorem exp_eulerMascheroniConstant_gt : 1.78095 < exp eulerMascheroniConstant := by
  have hm : exp (11543 / 20000) < exp eulerMascheroniConstant :=
    exp_lt_exp.mpr (by linarith [eulerMascheroniConstant_gt])
  have h := Real.sum_le_exp_of_nonneg (x := 11543 / 20000) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

end LeanClassics.EulerGammaBounds
