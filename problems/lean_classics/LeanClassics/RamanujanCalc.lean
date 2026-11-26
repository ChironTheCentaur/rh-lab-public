import LeanClassics.RamanujanDefs

/-
Copyright (c) 2025-2026 the PrimeNumberTheoremAnd contributors. Released under the Apache 2.0 license.
Vendored from AlexKontorovich/PrimeNumberTheoremAnd at commit a4fb698,
`PrimeNumberTheoremAnd/IEANTN/Ramanujan/Ramanujan.lean, RamanujanCalculations.lean` (lines RamanujanCalculations.lean 179-200; RamanujanCalculations.lean 331-685; Ramanujan.lean 1191-1457),
by `scripts/ramanujan_vendor/vendor.py`. Changes: blueprint attributes removed, namespace renamed
to `LeanClassics.Ramanujan`, `pi`/`Li` re-pointed to the definitions in `LeanClassics.RamanujanDefs`.
The proofs are unchanged.
-/

noncomputable section

namespace LeanClassics.Ramanujan

open Real Set MeasureTheory intervalIntegral Chebyshev
open Filter
open scoped Topology Chebyshev

lemma integral_Icc_split
    (f : ℝ → ℝ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hInt : IntegrableOn f (Set.Icc a c) volume) :
    ∫ t in Set.Icc a c, f t = (∫ t in Set.Icc a b, f t) + (∫ t in Set.Icc b c, f t) := by
  have h_int_left : IntegrableOn f (Set.Icc a b) volume :=
    hInt.mono_set (by intro t ht; exact ⟨ht.1, le_trans ht.2 hbc⟩)
  have h_int_right : IntegrableOn f (Set.Icc b c) volume :=
    hInt.mono_set (by intro t ht; exact ⟨le_trans hab ht.1, ht.2⟩)
  have h_int_left_u : IntegrableOn f (Set.uIcc a b) volume := by
    simpa [Set.uIcc_of_le hab] using h_int_left
  have h_int_right_u : IntegrableOn f (Set.uIcc b c) volume := by
    simpa [Set.uIcc_of_le hbc] using h_int_right
  have h_split_interval :
      ∫ t in a..c, f t = (∫ t in a..b, f t) + (∫ t in b..c, f t) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (MeasureTheory.IntegrableOn.intervalIntegrable h_int_left_u)
      (MeasureTheory.IntegrableOn.intervalIntegrable h_int_right_u)).symm
  simpa [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (le_trans hab hbc),
      intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hbc] using h_split_interval

/-- The antiderivative `x ↦ x / log x + ∫ 1 / log² u` appearing in the integration-by-parts
identity for `Li` has derivative `1 / log t` at any `t > 1`, provided the lower limit `a` of
the integral also exceeds `1` (so `1 / log² u` is continuous across the interval). -/
lemma hasDerivAt_li_antideriv {a t : ℝ} (ha : 1 < a) (ht : 1 < t) :
    HasDerivAt (fun x ↦ x / log x + ∫ u in (a : ℝ)..x, 1 / log u ^ 2) (1 / log t) t := by
  have ht0 : t ≠ 0 := (one_pos.trans ht).ne'
  have htlog : log t ≠ 0 := ne_of_gt (log_pos ht)
  have h_ftc : HasDerivAt (fun x ↦ ∫ u in (a : ℝ)..x, 1 / log u ^ 2) (1 / log t ^ 2) t := by
    apply_rules [intervalIntegral.integral_hasDerivAt_right]
    · apply_rules [ContinuousOn.intervalIntegrable]
      exact continuousOn_of_forall_continuousAt fun u hu ↦
        ContinuousAt.div continuousAt_const (ContinuousAt.pow
          (continuousAt_log (by cases Set.mem_uIcc.mp hu <;> linarith)) _)
            (ne_of_gt (sq_pos_of_pos (log_pos (by cases Set.mem_uIcc.mp hu <;> linarith))))
    · exact (measurable_const.div (measurable_log.pow_const _)).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact ContinuousAt.div continuousAt_const
        (ContinuousAt.pow (continuousAt_log ht0) _) (ne_of_gt (sq_pos_of_pos (log_pos ht)))
  convert! (HasDerivAt.div (hasDerivAt_id t) (hasDerivAt_log ht0) htlog).add h_ftc using 1
  simp only [id_eq]
  field_simp
  ring

/-- Integration by parts formula for `Li(x)`. -/
lemma Li_eq_sub_add_integral (x : ℝ) (hx : 2 ≤ x) :
    Li x = x / log x - 2 / log 2 + ∫ t in Icc 2 x, 1 / log t ^ 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    Li, intervalIntegral.integral_eq_sub_of_hasDerivAt]
  rotate_right
  · use fun t ↦ t / log t + ∫ u in (2 : ℝ)..t, 1 / log u ^ 2
  · norm_num; ring
  · intro t ht
    exact hasDerivAt_li_antideriv (by norm_num) (by cases Set.mem_uIcc.mp ht <;> linarith)
  · exact ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun t ht ↦
      ContinuousAt.div continuousAt_const (continuousAt_log
        (by linarith [Set.mem_Icc.mp (by simpa [hx] using ht)]))
          (ne_of_gt (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hx] using ht)]))))

theorem pi_error_identity (x : ℝ) (hx : 2 ≤ x) :
    pi x - Li x = (θ x - x) / log x + 2 / log 2 + ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) := by
  have h_integral : ∫ t in Set.Icc 2 x, (θ t - t) / (t * log t ^ 2) =
      (∫ t in Set.Icc 2 x, θ t / (t * log t ^ 2)) -
      (∫ t in Set.Icc 2 x, 1 / log t ^ 2) := by
    rw [← MeasureTheory.integral_sub]
    · exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        rw [sub_div, div_eq_mul_inv]; ring_nf
        norm_num [show t ≠ 0 by linarith [ht.1], show log t ≠ 0 from ne_of_gt <| log_pos <| by linarith [ht.1]]
    · have h_bound : ∀ t ∈ Set.Icc 2 x, |θ t / (t * log t ^ 2)| ≤ log 4 / log t ^ 2 := by
        intro t ht
        have : θ t ≤ log 4 * t := Chebyshev.theta_le_log4_mul_x (by linarith [ht.1])
        rw [abs_of_nonneg (div_nonneg (by exact Finset.sum_nonneg fun _ _ ↦
              log_nonneg <| Nat.one_le_cast.2 <| Nat.Prime.pos <| by aesop)
            (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))), div_le_div_iff₀] <;>
          nlinarith [ht.1, ht.2, log_pos <| show 1 < t by linarith [ht.1],
            log_le_sub_one_of_pos <| show 0 < t by linarith [ht.1],
            show 0 ≤ θ t from Finset.sum_nonneg fun _ _ ↦
              log_nonneg <| Nat.one_le_cast.2 <| Nat.Prime.pos <| by aesop]
      refine MeasureTheory.Integrable.mono' (g := fun t ↦ log 4 / log t ^ 2) ?_ ?_ ?_
      · exact ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun t ht ↦
          ContinuousAt.div continuousAt_const
            (ContinuousAt.pow (continuousAt_log (by linarith [ht.1])) _)
              (ne_of_gt (sq_pos_of_pos (log_pos (by linarith [ht.1])))))
      · refine (Measurable.mul ?_ ?_).aestronglyMeasurable
        · have : Measurable (fun t : ℕ ↦ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 0 t), log p) :=
            measurable_from_nat
          exact this.comp measurable_id'.nat_floor
        · exact Measurable.inv (measurable_id.mul (measurable_log.pow_const 2))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht using h_bound t ht
    · exact ContinuousOn.integrableOn_Icc (continuousOn_const.div
        (ContinuousOn.pow (continuousOn_log.mono <| by norm_num) _) fun t ht ↦
        ne_of_gt <| sq_pos_of_pos <| log_pos <| by linarith [ht.1])
  have h_pi : pi x = θ x / log x + ∫ t in Icc 2 x, θ t / (t * log t ^ 2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
    exact primeCounting_eq_theta_div_log_add_integral hx
  rw [h_integral, h_pi, Li_eq_sub_add_integral x hx]; ring

theorem integrable_theta (x : ℝ) :
    IntegrableOn (fun t ↦ (θ t - t) / (t * log t ^ 2)) (Icc 2 x) volume := by
  have l0 : ContinuousOn (fun t ↦ (t * log t ^ 2)⁻¹) (Set.Icc 2 x) := by
    refine ContinuousOn.inv₀ (continuousOn_id.mul (ContinuousOn.pow (ContinuousOn.log
      continuousOn_id fun y hy ↦ ?_) 2)) fun y hy ↦ ?_
    repeat simp_all; grind
  have l1 : IntegrableOn (fun t ↦ θ t / (t * log t ^ 2)) (Icc 2 x) volume :=
    (theta_mono.monotoneOn _).integrableOn_isCompact isCompact_Icc |>.mul_continuousOn l0
    isCompact_Icc
  have l2 : IntegrableOn (fun t ↦ t / (t * log t ^ 2)) (Icc 2 x) volume :=
    monotoneOn_id.integrableOn_isCompact isCompact_Icc |>.mul_continuousOn l0 isCompact_Icc
  simpa [div_sub_div_same] using! l1.sub' l2

theorem pi_upper (a : ℝ → ℝ) (htheta : ∀ x ≥ 2, |θ x - x| * log x ^ 5 ≤ x * a x) (x : ℝ)
    (ha : IntegrableOn (fun t ↦ a t / log t ^ 7) (Icc 2 x) volume)
    (hx : 2 ≤ x) :
    pi x ≤ x / log x + a x * x / log x ^ 6 + (∫ t in Icc 2 x, 1 / log t ^ 2)
    + ∫ t in Icc 2 x, a t / log t ^ 7 := calc
  _ = pi x - Li x + Li x := by ring
  _ = x / log x + (θ x - x) / log x + (∫ (t : ℝ) in Icc 2 x, 1 / log t ^ 2) +
     ∫ (t : ℝ) in Icc 2 x, (θ t - t) / (t * log t ^ 2) := by
     rw [pi_error_identity x hx, Li_eq_sub_add_integral x hx]; ring
  _ ≤ _ := by
    gcongr ?_ + ?_ + ?_ + ?_
    · exact le_rfl
    · calc
      _ = (θ x - x) * log x ^ 5 / log x ^ 6 := by field_simp
      _ ≤ |θ x - x| * log x ^ 5 / log x ^ 6 := by
        gcongr
        · exact pow_nonneg (log_nonneg (by grind)) 5
        · exact le_abs_self _
      _ ≤ _ := by grw [htheta x hx, mul_comm]
    · exact le_rfl
    · refine setIntegral_mono_on (integrable_theta x) ha measurableSet_Icc (fun t ht => ?_)
      calc
      _ = (θ t - t) * log t ^ 5 / (t * log t ^ 7) := by field_simp
      _ ≤ |θ t - t| * log t ^ 5 / (t * log t ^ 7) := by
        gcongr
        · exact mul_nonneg (by grind) (pow_nonneg (log_nonneg (by grind)) 7)
        · exact pow_nonneg (log_nonneg (by grind)) 5
        · exact le_abs_self _
      _ ≤ _ := by
        grw [htheta t ht.1, mul_comm]
        · field_simp (disch := grind); rfl
        · exact mul_nonneg (by grind) (pow_nonneg (log_nonneg (by grind)) 7)

theorem pi_lower (a : ℝ → ℝ) (htheta : ∀ x ≥ 2, |θ x - x| * log x ^ 5 ≤ x * a x) (x : ℝ)
    (ha : IntegrableOn (fun t ↦ a t / log t ^ 7) (Icc 2 x) volume)
    (hx : 2 ≤ x) :
    pi x ≥ x / log x - a x * x / log x ^ 6 + (∫ t in Icc 2 x, 1 / log t ^ 2) - ∫ t in Icc 2 x, a t / log t ^ 7 := by
  have h1 : (θ x - x) / log x ≥ - (x * a x / log x ^ 6) := by
    have hlog_pos : 0 < log x := log_pos (by linarith)
    have h1a : (θ x - x) / log x ≥ - (|θ x - x| / log x) := by
      have h1a1 : - |θ x - x| ≤ (θ x - x) := neg_abs_le (θ x - x)
      have h : (- |θ x - x|) / log x ≤ (θ x - x) / log x := div_le_div_of_nonneg_right h1a1 hlog_pos.le
      have h' : (- |θ x - x|) / log x = - (|θ x - x| / log x) := by field_simp [hlog_pos.ne']
      rw [h'] at h; exact h.ge
    have h1b : |θ x - x| * log x ^ 5 ≤ x * a x := htheta x hx
    have h1c : |θ x - x| / log x ≤ (x * a x) / log x ^ 6 := by
      have h1c1 : |θ x - x| ≤ (x * a x) / log x ^ 5 := by
        have h1c2 : 0 < log x ^ 5 := by positivity
        calc
          |θ x - x| = (|θ x - x| * log x ^ 5) / log x ^ 5 := by field_simp [hlog_pos.ne']
          _ ≤ (x * a x) / log x ^ 5 := by gcongr
      calc
        |θ x - x| / log x ≤ ((x * a x) / log x ^ 5) / log x := by gcongr
        _ = (x * a x) / log x ^ 6 := by field_simp [pow_succ, hlog_pos.ne']
    have h1d : - (|θ x - x| / log x) ≥ - ((x * a x) / log x ^ 6) := by gcongr
    linarith
  have h_int_abs : IntegrableOn (fun t : ℝ ↦ |(θ t - t) / (t * log t ^ 2)|) (Icc 2 x) volume := integrable_theta x |>.abs
  have h_neg_abs_int : IntegrableOn (fun t : ℝ ↦ - |(θ t - t) / (t * log t ^ 2)|) (Icc 2 x) volume := h_int_abs.neg
  have h2a : ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) ≥ - (∫ t in Icc 2 x, |(θ t - t) / (t * log t ^ 2)|) := by
    have h2a1 : ∀ t ∈ Icc 2 x, - |(θ t - t) / (t * log t ^ 2)| ≤ (θ t - t) / (t * log t ^ 2) := fun t _ => neg_abs_le _
    have h2a2 : ∫ t in Icc 2 x, (- |(θ t - t) / (t * log t ^ 2)|) ≤ ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) :=
      MeasureTheory.setIntegral_mono_on h_neg_abs_int (integrable_theta x) measurableSet_Icc h2a1
    have h2a3 : ∫ t in Icc 2 x, (- |(θ t - t) / (t * log t ^ 2)|) = - (∫ t in Icc 2 x, |(θ t - t) / (t * log t ^ 2)|) := by rw [MeasureTheory.integral_neg]
    rw [h2a3] at h2a2; exact h2a2.ge
  have h2b : ∫ t in Icc 2 x, |(θ t - t) / (t * log t ^ 2)| ≤ ∫ t in Icc 2 x, a t / log t ^ 7 :=
    MeasureTheory.setIntegral_mono_on h_int_abs ha measurableSet_Icc (fun t ht => by
      have ht2 : 2 ≤ t := ht.1
      have hlog_t_pos : 0 < log t := log_pos (by linarith)
      have h71 : |θ t - t| * log t ^ 5 ≤ t * a t := htheta t ht2
      have h72 : |θ t - t| ≤ (t * a t) / log t ^ 5 := by
        have h : 0 < log t ^ 5 := by positivity
        calc
          |θ t - t| = (|θ t - t| * log t ^ 5) / log t ^ 5 := by field_simp [hlog_t_pos.ne']
          _ ≤ (t * a t) / log t ^ 5 := by gcongr
      have h73 : |(θ t - t) / (t * log t ^ 2)| = |θ t - t| / (t * log t ^ 2) := by
        have h_t_pos : 0 < t := by linarith
        rw [abs_div, abs_of_pos (show 0 < t * log t ^ 2 from by positivity)]
      rw [h73]
      calc
        |θ t - t| / (t * log t ^ 2) ≤ ((t * a t) / log t ^ 5) / (t * log t ^ 2) := by gcongr
        _ = (t * a t) / (t * log t ^ 7) := by field_simp [pow_succ, hlog_t_pos.ne']
        _ = a t / log t ^ 7 := by
          have h_t_pos : 0 < t := by linarith
          field_simp [h_t_pos.ne'])
  have h2c : - (∫ t in Icc 2 x, |(θ t - t) / (t * log t ^ 2)|) ≥ - (∫ t in Icc 2 x, a t / log t ^ 7) := by gcongr
  have h2 : ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) ≥ - (∫ t in Icc 2 x, a t / log t ^ 7) := by linarith
  calc
    pi x = x / log x + (θ x - x) / log x + (∫ t in Icc 2 x, 1 / log t ^ 2) + ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) := by
      have h_eq1 : pi x - Li x = (θ x - x) / log x + 2 / log 2 + ∫ t in Icc 2 x, (θ t - t) / (t * log t ^ 2) := pi_error_identity x hx
      have h_eq2 : Li x = x / log x - 2 / log 2 + ∫ t in Icc 2 x, 1 / log t ^ 2 := Li_eq_sub_add_integral x hx
      linarith
    _ ≥ x / log x + (- (x * a x / log x ^ 6)) + (∫ t in Icc 2 x, 1 / log t ^ 2) + (- (∫ t in Icc 2 x, a t / log t ^ 7)) := by
      gcongr
    _ = x / log x - a x * x / log x ^ 6 + (∫ t in Icc 2 x, 1 / log t ^ 2) - ∫ t in Icc 2 x, a t / log t ^ 7 := by ring

theorem log_7_IBP (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 7 =
      x / log x ^ 7 - 2 / log 2 ^ 7 +
        7 * ∫ t in Set.Icc 2 x, 1 / log t ^ 8 := by
  suffices h_ibp : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 / (log t) ^ 7) = (b / (log b) ^ 7) - (a / (log a) ^ 7) +
        7 * ∫ t in a..b, (1 / (log t) ^ 8) by
    simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx] using h_ibp 2 x (by norm_num) hx
  intro a b ha hab
  have h_deriv : ∀ t ∈ Set.Icc a b,
      deriv (fun t ↦ t / (log t) ^ 7) t =
        1 / (log t) ^ 7 - 7 * (1 / (log t) ^ 8) := by
    intro t ht
    norm_num [differentiableAt_log, ne_of_gt (show 0 < log t from log_pos <| by linarith [ht.1]),
      ne_of_gt (show 0 < t from by linarith [ht.1])]; ring_nf
    grind
  have h_ftc : ∫ t in a..b, deriv (fun t ↦ t / (log t) ^ 7) t =
      (b / (log b) ^ 7) - (a / (log a) ^ 7) := by
    rw [intervalIntegral.integral_deriv_eq_sub']
    · rfl
    · exact fun x hx ↦ DifferentiableAt.div differentiableAt_id
        (DifferentiableAt.pow (differentiableAt_log
          (by cases Set.mem_uIcc.mp hx <;> linarith)) _)
        (pow_ne_zero _ <| ne_of_gt <| log_pos <|
          by cases Set.mem_uIcc.mp hx <;> linarith)
    · rw [Set.uIcc_of_le hab]
      have hlog_cont := continuousOn_log.mono fun y (hy : y ∈ Set.Icc a b) ↦
        ne_of_gt <| by linarith [hy.1]
      have hpow_ne : ∀ (n : ℕ), ∀ y ∈ Set.Icc a b, log y ^ n ≠ 0 :=
        fun n y hy ↦ pow_ne_zero n <| ne_of_gt <| log_pos <| by linarith [hy.1]
      exact ContinuousOn.congr (ContinuousOn.sub
        (continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))
        (continuousOn_const.mul <| continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))) h_deriv
  rw [← h_ftc, intervalIntegral.integral_congr fun t ht =>
    h_deriv t <| by simpa [hab] using ht]
  rw [intervalIntegral.integral_sub] <;> norm_num
  · ring_nf
    exact ContinuousOn.intervalIntegrable (
      continuousOn_of_forall_continuousAt fun x hx =>
        ContinuousAt.pow (ContinuousAt.inv₀
          (continuousAt_log (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)]))
          (ne_of_gt (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])))) _) ..
  · apply_rules [ContinuousOn.intervalIntegrable]
    exact ContinuousOn.mul continuousOn_const <|
      ContinuousOn.inv₀ (ContinuousOn.pow
        (continuousOn_log.mono <| by
          intro x hx; cases Set.mem_uIcc.mp hx <;> norm_num <;> linarith) _)
        fun x hx ↦ ne_of_gt <| pow_pos (log_pos <| by
          cases Set.mem_uIcc.mp hx <;> linarith) _

theorem log_8_bound (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 8 <
      sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8 := by
  by_cases h : x < 4
  · refine lt_of_le_of_lt (MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t ht =>
      one_div_le_one_div_of_le ?_ <| pow_le_pow_left₀ (log_nonneg <| by linarith [ht.1])
        (log_le_log (by linarith [ht.1]) ht.1) 8) ?_
    · exact ContinuousOn.integrableOn_Icc (continuousOn_const.div (ContinuousOn.pow
        (continuousOn_log.mono <| by norm_num) _) fun t ht ↦ pow_ne_zero _ <| ne_of_gt <|
        log_pos <| by linarith [ht.1])
    · norm_num
    · positivity
    · norm_num [← div_eq_mul_inv]
      exact lt_add_of_le_of_pos (by
        gcongr; cases max_cases (x - 2) 0 <;>
          nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)]) (
        div_pos (by positivity) (pow_pos (log_pos (by linarith)) _))
  · have h_split : ∫ t in Set.Icc 2 x, 1 / log t ^ 8 =
        (∫ t in Set.Icc 2 (sqrt x), 1 / log t ^ 8) +
          (∫ t in Set.Icc (sqrt x) x, 1 / log t ^ 8) := by
      norm_num [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le, sqrt_le_iff, hx]
      rw [← intervalIntegral.integral_of_le (by
            nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)]),
        ← intervalIntegral.integral_of_le (by
          nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)]),
        intervalIntegral.integral_add_adjacent_intervals]
        <;> apply_rules [ContinuousOn.intervalIntegrable]
      · exact continuousOn_of_forall_continuousAt fun y hy =>
          ContinuousAt.inv₀ (ContinuousAt.pow (continuousAt_log (by
            cases Set.mem_uIcc.mp hy <;>
              nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)])) _)
            (pow_ne_zero _ <| ne_of_gt <| log_pos <| by
              cases Set.mem_uIcc.mp hy <;>
                nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)])
      · exact continuousOn_of_forall_continuousAt fun y hy =>
          ContinuousAt.inv₀ (ContinuousAt.pow (continuousAt_log (by
            cases Set.mem_uIcc.mp hy <;>
              nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)])) _)
            (pow_ne_zero _ <| ne_of_gt <| log_pos <| by
              cases Set.mem_uIcc.mp hy <;>
                nlinarith [sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)])
    have h_first : ∫ t in Set.Icc 2 (sqrt x), 1 / log t ^ 8 ≤
        sqrt x / (log 2) ^ 8 := by
      have h_mono : ∫ t in Set.Icc 2 (sqrt x), 1 / log t ^ 8 ≤
          ∫ t in Set.Icc 2 (sqrt x), 1 / log 2 ^ 8 := by
        refine MeasureTheory.setIntegral_mono_on ?_ ?_ ?_ ?_ <;> norm_num
        · exact ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun t ht =>
            ContinuousAt.inv₀
              ((Real.continuousAt_log (show t ≠ 0 from ne_of_gt (by linarith [ht.1]))).pow _)
              (ne_of_gt (pow_pos (log_pos (show 1 < t by linarith [ht.1])) _)))
        · exact fun t ht₁ ht₂ ↦ inv_anti₀ (pow_pos (log_pos (by linarith)) _)
            (pow_le_pow_left₀ (log_nonneg (by linarith)) (log_le_log (by linarith) (by linarith)) _)
      refine le_trans h_mono ?_; norm_num
      rw [max_eq_left (sub_nonneg.mpr <| le_sqrt_of_sq_le <| by linarith)]
      ring_nf; norm_num; positivity
    have h_second : ∫ t in Set.Icc (sqrt x) x, 1 / log t ^ 8 ≤
        (x - sqrt x) * (2 ^ 8 / (log x) ^ 8) := by
      have hbd : ∀ t ∈ Set.Icc (sqrt x) x,
          1 / log t ^ 8 ≤ 2 ^ 8 / (log x) ^ 8 := by
        intro t ht
        have hlog_half : log t ≥ log (sqrt x) := log_le_log (by positivity) ht.1
        rw [log_sqrt (by positivity)] at hlog_half
        rw [div_le_div_iff₀] <;>
          nlinarith [pow_pos (log_pos (by linarith : 1 < x)) 8,
            pow_le_pow_left₀ (by linarith [log_pos (by linarith : 1 < x)]) hlog_half 8]
      convert! MeasureTheory.setIntegral_mono_on _ _ _ hbd <;> norm_num
      · exact Or.inl <| Or.inr <| by linarith
      · exact ContinuousOn.integrableOn_Icc (continuousOn_of_forall_continuousAt fun t ht =>
          ContinuousAt.inv₀ (ContinuousAt.pow (continuousAt_log (by
            nlinarith [ht.1, sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)])) _)
            (pow_ne_zero _ <| ne_of_gt <| log_pos <| by
              nlinarith [ht.1, sqrt_nonneg x, sq_sqrt (show 0 ≤ x by linarith)]))
    refine h_split.symm ▸ lt_of_le_of_lt (add_le_add h_first h_second) ?_
    ring_nf
    nlinarith [show 0 < sqrt x * (log x)⁻¹ ^ 8 from
      mul_pos (sqrt_pos.mpr (by linarith))
        (pow_pos (inv_pos.mpr (log_pos (by linarith))) _)]

theorem log_7_int_bound (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 7 < x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8) := by
  rw [log_7_IBP x hx]; linarith [log_8_bound x hx, show 0 ≤ 2 / log 2 ^ 7 by positivity]

lemma log_6_IBP_t (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 6 =
      x / log x ^ 6 - 2 / log 2 ^ 6 +
        6 * ∫ t in Set.Icc 2 x, 1 / log t ^ 7 := by
  suffices h_ibp : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 / (log t) ^ 6) = (b / (log b) ^ 6) - (a / (log a) ^ 6) +
        6 * ∫ t in a..b, (1 / (log t) ^ 7) by
    simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx] using h_ibp 2 x (by norm_num) hx
  intro a b ha hab
  have h_deriv : ∀ t ∈ Set.Icc a b,
      deriv (fun t ↦ t / (log t) ^ 6) t =
        1 / (log t) ^ 6 - 6 * (1 / (log t) ^ 7) := by
    intro t ht
    norm_num [differentiableAt_log, ne_of_gt (show 0 < log t from log_pos <| by linarith [ht.1]),
      ne_of_gt (show 0 < t from by linarith [ht.1])]
    ring_nf
    grind
  have h_ftc : ∫ t in a..b, deriv (fun t ↦ t / (log t) ^ 6) t =
      (b / (log b) ^ 6) - (a / (log a) ^ 6) := by
    rw [intervalIntegral.integral_deriv_eq_sub']
    · rfl
    · exact fun x hx ↦ DifferentiableAt.div differentiableAt_id
        (DifferentiableAt.pow (differentiableAt_log
          (by cases Set.mem_uIcc.mp hx <;> linarith)) _)
        (pow_ne_zero _ <| ne_of_gt <| log_pos <|
          by cases Set.mem_uIcc.mp hx <;> linarith)
    · rw [Set.uIcc_of_le hab]
      have hlog_cont := continuousOn_log.mono fun y (hy : y ∈ Set.Icc a b) ↦
        ne_of_gt <| by linarith [hy.1]
      have hpow_ne : ∀ (n : ℕ), ∀ y ∈ Set.Icc a b, log y ^ n ≠ 0 :=
        fun n y hy ↦ pow_ne_zero n <| ne_of_gt <| log_pos <| by linarith [hy.1]
      exact ContinuousOn.congr (ContinuousOn.sub
        (continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))
        (continuousOn_const.mul <| continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))) h_deriv
  rw [← h_ftc, intervalIntegral.integral_congr fun t ht =>
    h_deriv t <| by simpa [hab] using ht]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x hx ↦
      ContinuousAt.div continuousAt_const
        (ContinuousAt.pow (continuousAt_log
          (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
        (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))
  · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦
        ContinuousAt.div continuousAt_const
          (ContinuousAt.pow (continuousAt_log
            (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
          (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))))

lemma log_5_IBP_t (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 5 =
      x / log x ^ 5 - 2 / log 2 ^ 5 +
        5 * ∫ t in Set.Icc 2 x, 1 / log t ^ 6 := by
  suffices h_ibp : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 / (log t) ^ 5) = (b / (log b) ^ 5) - (a / (log a) ^ 5) +
        5 * ∫ t in a..b, (1 / (log t) ^ 6) by
    simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx] using h_ibp 2 x (by norm_num) hx
  intro a b ha hab
  have h_deriv : ∀ t ∈ Set.Icc a b,
      deriv (fun t ↦ t / (log t) ^ 5) t =
        1 / (log t) ^ 5 - 5 * (1 / (log t) ^ 6) := by
    intro t ht
    norm_num [differentiableAt_log, ne_of_gt (show 0 < log t from log_pos <| by linarith [ht.1]),
      ne_of_gt (show 0 < t from by linarith [ht.1])]
    ring_nf
    grind
  have h_ftc : ∫ t in a..b, deriv (fun t ↦ t / (log t) ^ 5) t =
      (b / (log b) ^ 5) - (a / (log a) ^ 5) := by
    rw [intervalIntegral.integral_deriv_eq_sub']
    · rfl
    · exact fun x hx ↦ DifferentiableAt.div differentiableAt_id
        (DifferentiableAt.pow (differentiableAt_log
          (by cases Set.mem_uIcc.mp hx <;> linarith)) _)
        (pow_ne_zero _ <| ne_of_gt <| log_pos <|
          by cases Set.mem_uIcc.mp hx <;> linarith)
    · rw [Set.uIcc_of_le hab]
      have hlog_cont := continuousOn_log.mono fun y (hy : y ∈ Set.Icc a b) ↦
        ne_of_gt <| by linarith [hy.1]
      have hpow_ne : ∀ (n : ℕ), ∀ y ∈ Set.Icc a b, log y ^ n ≠ 0 :=
        fun n y hy ↦ pow_ne_zero n <| ne_of_gt <| log_pos <| by linarith [hy.1]
      exact ContinuousOn.congr (ContinuousOn.sub
        (continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))
        (continuousOn_const.mul <| continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))) h_deriv
  rw [← h_ftc, intervalIntegral.integral_congr fun t ht =>
    h_deriv t <| by simpa [hab] using ht]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x hx ↦
      ContinuousAt.div continuousAt_const
        (ContinuousAt.pow (continuousAt_log
          (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
        (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))
  · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦
        ContinuousAt.div continuousAt_const
          (ContinuousAt.pow (continuousAt_log
            (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
          (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))))

lemma log_4_IBP_t (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 4 =
      x / log x ^ 4 - 2 / log 2 ^ 4 +
        4 * ∫ t in Set.Icc 2 x, 1 / log t ^ 5 := by
  suffices h_ibp : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 / (log t) ^ 4) = (b / (log b) ^ 4) - (a / (log a) ^ 4) +
        4 * ∫ t in a..b, (1 / (log t) ^ 5) by
    simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx] using h_ibp 2 x (by norm_num) hx
  intro a b ha hab
  have h_deriv : ∀ t ∈ Set.Icc a b,
      deriv (fun t ↦ t / (log t) ^ 4) t =
        1 / (log t) ^ 4 - 4 * (1 / (log t) ^ 5) := by
    intro t ht
    norm_num [differentiableAt_log, ne_of_gt (show 0 < log t from log_pos <| by linarith [ht.1]),
      ne_of_gt (show 0 < t from by linarith [ht.1])]
    ring_nf
    grind
  have h_ftc : ∫ t in a..b, deriv (fun t ↦ t / (log t) ^ 4) t =
      (b / (log b) ^ 4) - (a / (log a) ^ 4) := by
    rw [intervalIntegral.integral_deriv_eq_sub']
    · rfl
    · exact fun x hx ↦ DifferentiableAt.div differentiableAt_id
        (DifferentiableAt.pow (differentiableAt_log
          (by cases Set.mem_uIcc.mp hx <;> linarith)) _)
        (pow_ne_zero _ <| ne_of_gt <| log_pos <|
          by cases Set.mem_uIcc.mp hx <;> linarith)
    · rw [Set.uIcc_of_le hab]
      have hlog_cont := continuousOn_log.mono fun y (hy : y ∈ Set.Icc a b) ↦
        ne_of_gt <| by linarith [hy.1]
      have hpow_ne : ∀ (n : ℕ), ∀ y ∈ Set.Icc a b, log y ^ n ≠ 0 :=
        fun n y hy ↦ pow_ne_zero n <| ne_of_gt <| log_pos <| by linarith [hy.1]
      exact ContinuousOn.congr (ContinuousOn.sub
        (continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))
        (continuousOn_const.mul <| continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))) h_deriv
  rw [← h_ftc, intervalIntegral.integral_congr fun t ht =>
    h_deriv t <| by simpa [hab] using ht]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x hx ↦
      ContinuousAt.div continuousAt_const
        (ContinuousAt.pow (continuousAt_log
          (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
        (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))
  · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦
        ContinuousAt.div continuousAt_const
          (ContinuousAt.pow (continuousAt_log
            (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
          (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))))

lemma log_3_IBP_t (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 3 =
      x / log x ^ 3 - 2 / log 2 ^ 3 +
        3 * ∫ t in Set.Icc 2 x, 1 / log t ^ 4 := by
  suffices h_ibp : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 / (log t) ^ 3) = (b / (log b) ^ 3) - (a / (log a) ^ 3) +
        3 * ∫ t in a..b, (1 / (log t) ^ 4) by
    simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx] using h_ibp 2 x (by norm_num) hx
  intro a b ha hab
  have h_deriv : ∀ t ∈ Set.Icc a b,
      deriv (fun t ↦ t / (log t) ^ 3) t =
        1 / (log t) ^ 3 - 3 * (1 / (log t) ^ 4) := by
    intro t ht
    norm_num [differentiableAt_log, ne_of_gt (show 0 < log t from log_pos <| by linarith [ht.1]),
      ne_of_gt (show 0 < t from by linarith [ht.1])]
    ring_nf
    grind
  have h_ftc : ∫ t in a..b, deriv (fun t ↦ t / (log t) ^ 3) t =
      (b / (log b) ^ 3) - (a / (log a) ^ 3) := by
    rw [intervalIntegral.integral_deriv_eq_sub']
    · rfl
    · exact fun x hx ↦ DifferentiableAt.div differentiableAt_id
        (DifferentiableAt.pow (differentiableAt_log
          (by cases Set.mem_uIcc.mp hx <;> linarith)) _)
        (pow_ne_zero _ <| ne_of_gt <| log_pos <|
          by cases Set.mem_uIcc.mp hx <;> linarith)
    · rw [Set.uIcc_of_le hab]
      have hlog_cont := continuousOn_log.mono fun y (hy : y ∈ Set.Icc a b) ↦
        ne_of_gt <| by linarith [hy.1]
      have hpow_ne : ∀ (n : ℕ), ∀ y ∈ Set.Icc a b, log y ^ n ≠ 0 :=
        fun n y hy ↦ pow_ne_zero n <| ne_of_gt <| log_pos <| by linarith [hy.1]
      exact ContinuousOn.congr (ContinuousOn.sub
        (continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))
        (continuousOn_const.mul <| continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))) h_deriv
  rw [← h_ftc, intervalIntegral.integral_congr fun t ht =>
    h_deriv t <| by simpa [hab] using ht]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x hx ↦
      ContinuousAt.div continuousAt_const
        (ContinuousAt.pow (continuousAt_log
          (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
        (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))
  · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦
        ContinuousAt.div continuousAt_const
          (ContinuousAt.pow (continuousAt_log
            (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
          (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))))

lemma log_2_IBP_t (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 2 =
      x / log x ^ 2 - 2 / log 2 ^ 2 +
        2 * ∫ t in Set.Icc 2 x, 1 / log t ^ 3 := by
  suffices h_ibp : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 / (log t) ^ 2) = (b / (log b) ^ 2) - (a / (log a) ^ 2) +
        2 * ∫ t in a..b, (1 / (log t) ^ 3) by
    simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx] using h_ibp 2 x (by norm_num) hx
  intro a b ha hab
  have h_deriv : ∀ t ∈ Set.Icc a b,
      deriv (fun t ↦ t / (log t) ^ 2) t =
        1 / (log t) ^ 2 - 2 * (1 / (log t) ^ 3) := by
    intro t ht
    norm_num [differentiableAt_log, ne_of_gt (show 0 < log t from log_pos <| by linarith [ht.1]),
      ne_of_gt (show 0 < t from by linarith [ht.1])]
    ring_nf
    grind
  have h_ftc : ∫ t in a..b, deriv (fun t ↦ t / (log t) ^ 2) t =
      (b / (log b) ^ 2) - (a / (log a) ^ 2) := by
    rw [intervalIntegral.integral_deriv_eq_sub']
    · rfl
    · exact fun x hx ↦ DifferentiableAt.div differentiableAt_id
        (DifferentiableAt.pow (differentiableAt_log
          (by cases Set.mem_uIcc.mp hx <;> linarith)) _)
        (pow_ne_zero _ <| ne_of_gt <| log_pos <|
          by cases Set.mem_uIcc.mp hx <;> linarith)
    · rw [Set.uIcc_of_le hab]
      have hlog_cont := continuousOn_log.mono fun y (hy : y ∈ Set.Icc a b) ↦
        ne_of_gt <| by linarith [hy.1]
      have hpow_ne : ∀ (n : ℕ), ∀ y ∈ Set.Icc a b, log y ^ n ≠ 0 :=
        fun n y hy ↦ pow_ne_zero n <| ne_of_gt <| log_pos <| by linarith [hy.1]
      exact ContinuousOn.congr (ContinuousOn.sub
        (continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))
        (continuousOn_const.mul <| continuousOn_const.div (hlog_cont.pow _) (hpow_ne _))) h_deriv
  rw [← h_ftc, intervalIntegral.integral_congr fun t ht =>
    h_deriv t <| by simpa [hab] using ht]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact ContinuousOn.intervalIntegrable (continuousOn_of_forall_continuousAt fun x hx ↦
      ContinuousAt.div continuousAt_const
        (ContinuousAt.pow (continuousAt_log
          (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
        (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))
  · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (continuousOn_of_forall_continuousAt fun x hx ↦
        ContinuousAt.div continuousAt_const
          (ContinuousAt.pow (continuousAt_log
            (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)
          (ne_of_gt (pow_pos (log_pos (by linarith [Set.mem_Icc.mp (by simpa [hab] using hx)])) _)))))

lemma log_2_expansion_t (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Icc 2 x, 1 / log t ^ 2 =
      x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 + 120 * x / log x ^ 6
      - 2 * (∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)) + 720 * ∫ t in Set.Icc 2 x, 1 / log t ^ 7 := by
  rw [log_2_IBP_t x hx, log_3_IBP_t x hx, log_4_IBP_t x hx, log_5_IBP_t x hx, log_6_IBP_t x hx]
  have hsum :
      (∑ k ∈ Finset.Icc 1 5, (k.factorial : ℝ) / log 2 ^ (k + 1)) =
        (log 2)⁻¹ ^ 2 + (log 2)⁻¹ ^ 3 * 2 + (log 2)⁻¹ ^ 4 * 6 + (log 2)⁻¹ ^ 5 * 24 + (log 2)⁻¹ ^ 6 * 120 := by
    norm_num [Finset.sum_Icc_succ_top, Nat.factorial]
    ring_nf
  rw [hsum]
  ring_nf

end LeanClassics.Ramanujan
