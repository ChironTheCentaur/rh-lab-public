import LeanClassics.S1Fubini

/-!
# Littlewood's `S₁(T)`: the side `σ = 2`

`A(t) = Im (i ∫₀ᵗ ζ'/ζ(2 + iu) du)` is `arg ζ(2 + it)` (continuous variation from `arg ζ(2) = 0`).
With `P = L(Λ/log)` and `Q = L(Λ/log²)` (Mathlib's `LSeries`), `P' = ζ'/ζ` and `Q' = −P` on
`Re s > 1`, so `i ∫₀ᵗ ζ'/ζ(2 + iu) du = P(2 + it) − P(2)`, `P(2)` is real, and
`∫₀ᵀ A(t) dt = Re (Q(2 + iT) − Q(2))`, which is bounded by `2 ∑ Λ(n)/(n² log² n)`.
-/

open Complex Real Set MeasureTheory Filter LSeries ArithmeticFunction

noncomputable section

namespace LeanClassics.S1

/-- Coefficients `Λ(n)/log n`. -/
def cP (n : ℕ) : ℂ := (Λ n : ℂ) / Complex.log n

/-- Coefficients `Λ(n)/log² n`. -/
def cQ (n : ℕ) : ℂ := (Λ n : ℂ) / Complex.log n ^ 2

lemma vonMangoldt_eq_zero_of_log {n : ℕ} (h : Complex.log n = 0) : Λ n = 0 := by
  have hr : Real.log n = 0 := by
    have := Complex.natCast_log (n := n)
    rw [h] at this; exact_mod_cast this
  exact le_antisymm (hr ▸ vonMangoldt_le_log) vonMangoldt_nonneg

lemma logMul_cQ : logMul cQ = cP := by
  funext n
  simp only [logMul, cQ, cP]
  by_cases h : Complex.log n = 0
  · simp [h]
  · field_simp

lemma logMul_cP : logMul cP = fun n => (Λ n : ℂ) := by
  funext n
  simp only [logMul, cP]
  by_cases h : Complex.log n = 0
  · simp [h, vonMangoldt_eq_zero_of_log h]
  · field_simp

lemma cP_eq (n : ℕ) : cP n = ((Λ n / Real.log n : ℝ) : ℂ) := by
  simp [cP, Complex.natCast_log]

lemma cQ_eq (n : ℕ) : cQ n = ((Λ n / Real.log n ^ 2 : ℝ) : ℂ) := by
  simp [cQ, Complex.natCast_log]

lemma norm_cP_le (n : ℕ) : ‖cP n‖ ≤ 1 := by
  rw [cP_eq, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt (Real.log n) 0 with h | h
  · have h0 : Real.log n = 0 := le_antisymm h (Real.log_natCast_nonneg n)
    simp [h0]
  · rw [abs_of_nonneg (div_nonneg vonMangoldt_nonneg h.le), div_le_one h]
    exact vonMangoldt_le_log

lemma norm_cQ_le (n : ℕ) : ‖cQ n‖ ≤ 2 := by
  rw [cQ_eq, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt (Real.log n) 0 with h | h
  · have h0 : Real.log n = 0 := le_antisymm h (Real.log_natCast_nonneg n)
    simp [h0]
  · have hn : 2 ≤ n := by
      by_contra hn
      interval_cases n <;> simp at h
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log n := by
      have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have := Real.log_two_gt_d9
      linarith
    rw [abs_of_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))]
    rw [div_le_iff₀ (by positivity)]
    have hΛ : Λ n ≤ Real.log n := vonMangoldt_le_log
    nlinarith

lemma abscissa_cP_le : abscissaOfAbsConv cP ≤ 1 :=
  abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_cP_le n⟩

lemma abscissa_cQ_le : abscissaOfAbsConv cQ ≤ 1 :=
  abscissaOfAbsConv_le_of_le_const ⟨2, fun n _ => norm_cQ_le n⟩

lemma lt_re_of {f : ℕ → ℂ} (hf : abscissaOfAbsConv f ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    abscissaOfAbsConv f < s.re :=
  lt_of_le_of_lt hf (by exact_mod_cast hs)

/-- `P = L(Λ/log)`; `P' = ζ'/ζ` on `Re s > 1`. -/
def P (s : ℂ) : ℂ := LSeries cP s

/-- `Q = L(Λ/log²)`; `Q' = −P` on `Re s > 1`. -/
def Q (s : ℂ) : ℂ := LSeries cQ s

lemma hasDerivAt_P {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt P (logDeriv riemannZeta s) s := by
  have h := LSeries_hasDerivAt (lt_re_of abscissa_cP_le hs)
  rw [logMul_cP, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, neg_neg] at h
  exact h

lemma hasDerivAt_Q {s : ℂ} (hs : 1 < s.re) : HasDerivAt Q (-P s) s := by
  have h := LSeries_hasDerivAt (lt_re_of abscissa_cQ_le hs)
  rw [logMul_cQ] at h
  exact h

/-- Along the line `Re s = 2`: `d/du G(2 + iu) = G'(2 + iu) · i`. -/
lemma hasDerivAt_line_two {G : ℂ → ℂ} {G' : ℂ} {u : ℝ} (h : HasDerivAt G G' (2 + u * I)) :
    HasDerivAt (fun v : ℝ => G (2 + v * I)) (G' * I) u := by
  have hl : HasDerivAt (fun w : ℂ => 2 + w * I) I (u : ℂ) := by
    simpa using ((hasDerivAt_id (u : ℂ)).mul_const I).const_add 2
  have := (h.comp (u : ℂ) hl).comp_ofReal
  simpa [Function.comp_def] using this

lemma re_two_line (u : ℝ) : (2 + (u : ℂ) * I).re = 2 := by simp

lemma continuous_logDeriv_two : Continuous (fun u : ℝ => logDeriv riemannZeta (2 + u * I)) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hs1 : (2 : ℂ) + u * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hz : riemannZeta (2 + u * I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [re_two_line]; norm_num)
  exact ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun u : ℝ => (2 : ℂ) + u * I) (x := u)
    (continuousAt_logDeriv_riemannZeta hs1 hz) (by fun_prop)

lemma continuous_P_two : Continuous (fun u : ℝ => P (2 + u * I)) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact ContinuousAt.comp (g := P) (f := fun u : ℝ => (2 : ℂ) + u * I) (x := u)
    ((hasDerivAt_P (by rw [re_two_line]; norm_num)).continuousAt) (by fun_prop)

/-- `i ∫₀ᵗ ζ'/ζ(2 + iu) du = P(2 + it) − P(2)`. -/
lemma vertical_eq (t : ℝ) :
    I * ∫ u in (0 : ℝ)..t, logDeriv riemannZeta (2 + u * I) = P (2 + t * I) - P 2 := by
  have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun v : ℝ => P (2 + v * I))
      (logDeriv riemannZeta (2 + u * I) * I) u :=
    fun u _ => hasDerivAt_line_two (hasDerivAt_P (by rw [re_two_line]; norm_num))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_logDeriv_two.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at h
  simp only [ofReal_zero, zero_mul, add_zero] at h
  rw [mul_comm, h]

lemma im_term_cP_two (n : ℕ) : (term cP 2 n).im = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_of_ne_zero hn, cP_eq, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  have : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← ofReal_div, ofReal_im]

lemma P_two_im : (P 2).im = 0 := by
  have hs : LSeriesSummable cP 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_re_of abscissa_cP_le (by norm_num))
  rw [P, LSeries, Complex.im_tsum hs]
  simp [im_term_cP_two]

/-- `A(t) = Im P(2 + it)`. -/
lemma A_eq (t : ℝ) :
    (I * ∫ u in (0 : ℝ)..t, logDeriv riemannZeta (2 + u * I)).im = (P (2 + t * I)).im := by
  rw [vertical_eq, sub_im, P_two_im, sub_zero]

/-- `∫₀ᵀ P(2 + it) dt = i (Q(2 + iT) − Q(2))`. -/
lemma integral_P_two (T : ℝ) :
    ∫ t in (0 : ℝ)..T, P (2 + t * I) = I * (Q (2 + T * I) - Q 2) := by
  have hd : ∀ u ∈ uIcc 0 T, HasDerivAt (fun v : ℝ => Q (2 + v * I))
      (-P (2 + u * I) * I) u :=
    fun u _ => hasDerivAt_line_two (hasDerivAt_Q (by rw [re_two_line]; norm_num))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_P_two.neg.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg] at h
  simp only [ofReal_zero, zero_mul, add_zero] at h
  set J := ∫ t in (0 : ℝ)..T, P (2 + t * I)
  linear_combination I * h + J * I_sq

lemma norm_Q_le {s : ℂ} (hs : s.re = 2) : ‖Q s‖ ≤ ∑' n, ‖term cQ 2 n‖ := by
  have hsum : LSeriesSummable cQ s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_re_of abscissa_cQ_le (by rw [hs]; norm_num))
  have hn : Summable (fun n => ‖term cQ s n‖) := summable_norm_iff.mpr hsum
  have he : (fun n => ‖term cQ s n‖) = (fun n => ‖term cQ 2 n‖) := by
    funext n; simp [norm_term_eq, hs]
  calc ‖Q s‖ ≤ ∑' n, ‖term cQ s n‖ := norm_tsum_le_tsum_norm hn
    _ = ∑' n, ‖term cQ 2 n‖ := by rw [he]

/-- **The side `σ = 2` integrates to a bounded quantity.** -/
theorem integral_A_bounded : ∃ C : ℝ, ∀ T : ℝ,
    |∫ t in (0 : ℝ)..T, (I * ∫ u in (0 : ℝ)..t, logDeriv riemannZeta (2 + u * I)).im| ≤ C := by
  refine ⟨2 * ∑' n, ‖term cQ 2 n‖, fun T => ?_⟩
  simp_rw [A_eq]
  have hint : IntervalIntegrable (fun t : ℝ => P (2 + t * I)) volume 0 T :=
    continuous_P_two.intervalIntegrable _ _
  have h1 : ∫ t in (0 : ℝ)..T, (P (2 + t * I)).im = (∫ t in (0 : ℝ)..T, P (2 + t * I)).im := by
    have := Complex.imCLM.intervalIntegral_comp_comm hint
    simpa using this
  rw [h1, integral_P_two]
  have e : (I * (Q (2 + T * I) - Q 2)).im = (Q (2 + T * I) - Q 2).re := by simp
  rw [e]
  have hA := norm_Q_le (s := 2 + T * I) (by simp)
  have hB := norm_Q_le (s := 2) (by simp)
  calc |(Q (2 + T * I) - Q 2).re| ≤ ‖Q (2 + T * I) - Q 2‖ := abs_re_le_norm _
    _ ≤ ‖Q (2 + T * I)‖ + ‖Q 2‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end LeanClassics.S1
