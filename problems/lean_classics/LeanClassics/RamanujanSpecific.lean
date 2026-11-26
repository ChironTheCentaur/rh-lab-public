/-
**Dudek–Platt's specific π bounds, generic in the a-function** (Ramanujan's inequality, rung L4).

`pi_upper_specific` / `pi_lower_specific` turn any a-function `a` and threshold `xₐ` satisfying `RamHyp a xₐ`
(the θ bound in the a-form on `x ≥ 2`, integrability of `a t / log⁷ t`, `a` antitone above `xₐ`, `0 < a xₐ`,
`xₐ ≥ 2`, `log xₐ ≥ 12`) into the `hupper` / `hlower` inputs of `Ramanujan.criterion`, with
`Mₐ a xₐ = 120 + a(e xₐ) + C₁ + (720 + a xₐ) B` and `mₐ a xₐ = 120 − a xₐ − (C₁ + C₃) − a xₐ · B`.
Nothing here depends on which `a` is used; the numerics for our `a` are in `RamanujanNumerics`.

Copyright (c) 2025-2026 the PrimeNumberTheoremAnd contributors. Released under the Apache 2.0 license.
Adapted from AlexKontorovich/PrimeNumberTheoremAnd at commit a4fb698,
`PrimeNumberTheoremAnd/IEANTN/Ramanujan/Ramanujan.lean` lines 975-988 (definitions), 1459-1739, 1747-1983
(`pi_upper_specific`), 2086-2146 (`C₂_abs_le_C₁`), 2261-2405 (`pi_lower_specific`). Changes: the specific
(sorry-backed) `a` and `xₐ = e^{3914}` are replaced by parameters with the hypotheses bundled in `RamHyp`;
the facts PNT+ proved about its own `xₐ` (`two_le_xₐ`, `log_xₐ_val`, `a_mono`, `a_xa_pos`, ...) are read off
`RamHyp`; `C₁`, `C₂`, `C₃`, `B`, `Mₐ`, `mₐ` take `a`, `xₐ` as arguments; blueprint attributes removed.
The proof steps are otherwise unchanged.
-/
import LeanClassics.RamanujanCriterion
import LeanClassics.RamanujanCalc

noncomputable section

namespace LeanClassics.Ramanujan

open Real Set MeasureTheory intervalIntegral Chebyshev
open Filter
open scoped Topology Chebyshev

/-- The hypotheses the specific π bounds need of an a-function `a` and threshold `xₐ`. -/
structure RamHyp (a : ℝ → ℝ) (xₐ : ℝ) : Prop where
  two_le : 2 ≤ xₐ
  log_ge : 12 ≤ log xₐ
  htheta : ∀ x ≥ 2, |θ x - x| * log x ^ 5 ≤ x * a x
  hint : ∀ x, IntegrableOn (fun t ↦ a t / log t ^ 7) (Set.Icc 2 x) volume
  anti : AntitoneOn a (Set.Ici xₐ)
  a_pos : 0 < a xₐ

noncomputable def C₁ (a : ℝ → ℝ) (xₐ : ℝ) : ℝ := log xₐ ^ 6 / xₐ * ∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7

noncomputable def C₂ (a : ℝ → ℝ) (xₐ : ℝ) : ℝ := log xₐ ^ 6 / xₐ * ∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7

noncomputable def C₃ (xₐ : ℝ) : ℝ := 2 * log xₐ ^ 6 / xₐ * ∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)

noncomputable def B (xₐ : ℝ) : ℝ :=
  1 / log xₐ + 7 * 2 ^ 8 / log xₐ ^ 2 + 7 * log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)

/-- The upper constant, evaluated at `e xₐ` as in PNT+ (`Mₐ exₐ`). -/
noncomputable def Mₐ (a : ℝ → ℝ) (xₐ : ℝ) : ℝ := 120 + a (exp 1 * xₐ) + C₁ a xₐ + (720 + a xₐ) * B xₐ

/-- The lower constant (PNT+ `mₐ xₐ`). -/
noncomputable def mₐ (a : ℝ → ℝ) (xₐ : ℝ) : ℝ := 120 - a xₐ - (C₁ a xₐ + C₃ xₐ) - a xₐ * B xₐ

variable {a : ℝ → ℝ} {xₐ : ℝ}

namespace RamHyp

lemma pos (D : RamHyp a xₐ) : 0 < xₐ := by linarith [D.two_le]

lemma one_lt (D : RamHyp a xₐ) : 1 < xₐ := by linarith [D.two_le]

lemma log_pos (D : RamHyp a xₐ) : 0 < log xₐ := by linarith [D.log_ge]

lemma le_exa (D : RamHyp a xₐ) : xₐ ≤ exp 1 * xₐ := by
  have : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
  nlinarith [D.pos]

lemma a_nonneg (D : RamHyp a xₐ) {t : ℝ} (ht : 2 ≤ t) : 0 ≤ a t := by
  have h := D.htheta t ht
  have h0 : 0 ≤ |θ t - t| * log t ^ 5 :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (Real.log_nonneg (by linarith)) 5)
  have ht0 : 0 < t := by linarith
  by_contra hneg
  have : t * a t < 0 := mul_neg_of_pos_of_neg ht0 (lt_of_not_ge hneg)
  linarith

end RamHyp

lemma C₁_nonneg (D : RamHyp a xₐ) : 0 ≤ C₁ a xₐ := by
  unfold C₁
  refine mul_nonneg (div_nonneg (pow_nonneg D.log_pos.le 6) D.pos.le) ?_
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  exact div_nonneg (by linarith [D.a_nonneg ht.1]) (pow_nonneg (Real.log_nonneg (by linarith [ht.1])) 7)

lemma C₃_nonneg (D : RamHyp a xₐ) : 0 ≤ C₃ xₐ := by
  unfold C₃
  refine mul_nonneg (div_nonneg (by positivity) D.pos.le) ?_
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (by positivity) (pow_nonneg (Real.log_nonneg (by norm_num)) _)

private lemma integral_Icc_split_at_xa (f : ℝ → ℝ) (x : ℝ) (h2xa : 2 ≤ xₐ) (hxax : xₐ ≤ x)
    (hInt : IntegrableOn f (Set.Icc 2 x) volume) :
    ∫ t in Set.Icc 2 x, f t = (∫ t in Set.Icc 2 xₐ, f t) + (∫ t in Set.Icc xₐ x, f t) := by
  have hx2 : 2 ≤ x := le_trans h2xa hxax
  have h_int_left : IntegrableOn f (Set.Icc 2 xₐ) volume :=
    hInt.mono_set (by intro t ht; exact ⟨ht.1, le_trans ht.2 hxax⟩)
  have h_int_right : IntegrableOn f (Set.Icc xₐ x) volume :=
    hInt.mono_set (by intro t ht; exact ⟨by linarith [h2xa, ht.1], ht.2⟩)
  have h_int_left_u : IntegrableOn f (Set.uIcc 2 xₐ) volume := by
    simpa [Set.uIcc_of_le h2xa] using h_int_left
  have h_int_right_u : IntegrableOn f (Set.uIcc xₐ x) volume := by
    simpa [Set.uIcc_of_le hxax] using h_int_right
  have h_split_interval :
      ∫ t in (2 : ℝ)..x, f t =
        (∫ t in (2 : ℝ)..xₐ, f t) + (∫ t in xₐ..x, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (MeasureTheory.IntegrableOn.intervalIntegrable h_int_left_u)
      (MeasureTheory.IntegrableOn.intervalIntegrable h_int_right_u)).symm
  simpa [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hx2,
      intervalIntegral.integral_of_le h2xa,
      intervalIntegral.integral_of_le hxax] using h_split_interval

private lemma h_monotone_aux : MonotoneOn (fun y : ℝ => y - 12 * log y) (Set.Ici 12) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 12) ?_ ?_ ?_
  · exact continuousOn_id.sub (continuousOn_const.mul
      (continuousOn_log.mono (by intro y hy; exact ne_of_gt (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hy)))))
  · intro y hy
    rw [interior_Ici] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((hasDerivAt_id y).sub
      ((Real.hasDerivAt_log (show y ≠ 0 by linarith [Set.mem_Ioi.mp hy])).const_mul 12)).differentiableAt
  · intro y hy
    rw [interior_Ici] at hy
    have hypos : 0 < y := by linarith [Set.mem_Ioi.mp hy]
    have hderiv : deriv (fun y : ℝ => y - 12 * log y) y = 1 - 12 * y⁻¹ :=
      ((hasDerivAt_id y).sub
        ((Real.hasDerivAt_log (show y ≠ 0 by linarith [hypos])).const_mul 12)).deriv
    rw [hderiv]
    have hyge12 : 12 ≤ y := le_of_lt (Set.mem_Ioi.mp hy)
    have hyinv : 12 * y⁻¹ ≤ 1 := by
      have hdiv : 12 / y ≤ 1 := (div_le_iff₀ hypos).2 (by simpa using hyge12)
      simpa [div_eq_mul_inv] using hdiv
    nlinarith

private lemma ratio_bound_xa (D : RamHyp a xₐ) (x : ℝ) (hxax : xₐ ≤ x) : xₐ / log xₐ ^ 12 ≤ x / log x ^ 12 := by
  have h2xa : 2 ≤ xₐ := D.two_le
  have hxapos : 0 < xₐ := D.pos
  have hxpos : 0 < x := lt_of_lt_of_le hxapos hxax
  have h1xa : 1 < xₐ := D.one_lt
  have h1x : 1 < x := lt_of_lt_of_le h1xa hxax
  have hlogapos : 0 < log xₐ := D.log_pos
  have hlogpos : 0 < log x := log_pos h1x
  have hlogxa_le : log xₐ ≤ log x := log_le_log hxapos hxax
  have hlogxa_ge12 : 12 ≤ log xₐ := D.log_ge
  have hlogx_ge12 : 12 ≤ log x := le_trans hlogxa_ge12 hlogxa_le
  have hh : log xₐ - 12 * log (log xₐ) ≤ log x - 12 * log (log x) :=
    h_monotone_aux (Set.mem_Ici.mpr hlogxa_ge12) (Set.mem_Ici.mpr hlogx_ge12) hlogxa_le
  rw [← log_le_log_iff (by positivity) (by positivity)]
  have hleft : log (xₐ / log xₐ ^ 12) = log xₐ - 12 * log (log xₐ) := by
    rw [log_div hxapos.ne' (pow_ne_zero _ hlogapos.ne'), log_pow]
    ring
  have hright : log (x / log x ^ 12) = log x - 12 * log (log x) := by
    rw [log_div hxpos.ne' (pow_ne_zero _ hlogpos.ne'), log_pow]
    ring
  linarith

private lemma ratio6_bound_xa (D : RamHyp a xₐ) (x : ℝ) (hxax : xₐ ≤ x) : xₐ / log xₐ ^ 6 ≤ x / log x ^ 6 := by
  have h2xa : 2 ≤ xₐ := D.two_le
  have hxapos : 0 < xₐ := D.pos
  have hxpos : 0 < x := lt_of_lt_of_le hxapos hxax
  have h1xa : 1 < xₐ := D.one_lt
  have h1x : 1 < x := lt_of_lt_of_le h1xa hxax
  have hlogapos : 0 < log xₐ := D.log_pos
  have hlogpos : 0 < log x := log_pos h1x
  have hlogxa_le : log xₐ ≤ log x := log_le_log hxapos hxax
  have hlogxa_ge12 : 12 ≤ log xₐ := D.log_ge
  have hlogx_ge12 : 12 ≤ log x := le_trans hlogxa_ge12 hlogxa_le
  have hh : log xₐ - 6 * log (log xₐ) ≤ log x - 6 * log (log x) := by
    have hmono6 : MonotoneOn (fun y : ℝ => y - 6 * log y) (Set.Ici 6) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 6) ?_ ?_ ?_
      · exact continuousOn_id.sub (continuousOn_const.mul
          (continuousOn_log.mono (by intro y hy; exact ne_of_gt (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hy)))))
      · intro y hy
        rw [interior_Ici] at hy
        refine DifferentiableAt.differentiableWithinAt ?_
        exact ((hasDerivAt_id y).sub
          ((Real.hasDerivAt_log (show y ≠ 0 by linarith [Set.mem_Ioi.mp hy])).const_mul 6)).differentiableAt
      · intro y hy
        rw [interior_Ici] at hy
        have hypos : 0 < y := by linarith [Set.mem_Ioi.mp hy]
        have hderiv : deriv (fun y : ℝ => y - 6 * log y) y = 1 - 6 * y⁻¹ :=
          ((hasDerivAt_id y).sub
            ((Real.hasDerivAt_log (show y ≠ 0 by linarith [hypos])).const_mul 6)).deriv
        rw [hderiv]
        have hyge6 : 6 ≤ y := le_of_lt (Set.mem_Ioi.mp hy)
        have hyinv : 6 * y⁻¹ ≤ 1 := by
          have hdiv : 6 / y ≤ 1 := (div_le_iff₀ hypos).2 (by simpa using hyge6)
          simpa [div_eq_mul_inv] using hdiv
        nlinarith
    have hlogxa_ge6 : 6 ≤ log xₐ := le_trans (by norm_num) hlogxa_ge12
    have hlogx_ge6 : 6 ≤ log x := le_trans (by norm_num) hlogx_ge12
    exact hmono6 (Set.mem_Ici.mpr hlogxa_ge6) (Set.mem_Ici.mpr hlogx_ge6) hlogxa_le
  rw [← log_le_log_iff (by positivity) (by positivity)]
  have hleft : log (xₐ / log xₐ ^ 6) = log xₐ - 6 * log (log xₐ) := by
    rw [log_div hxapos.ne' (pow_ne_zero _ hlogapos.ne'), log_pow]
    ring
  have hright : log (x / log x ^ 6) = log x - 6 * log (log x) := by
    rw [log_div hxpos.ne' (pow_ne_zero _ hlogpos.ne'), log_pow]
    ring
  linarith

private lemma sqrt_bound_xa (D : RamHyp a xₐ) (x : ℝ) (hxax : xₐ ≤ x) :
    sqrt x ≤ x / log x ^ 6 * log xₐ ^ 6 / sqrt xₐ := by
  have hxapos : 0 < xₐ := D.pos
  have hxpos : 0 < x := lt_of_lt_of_le hxapos hxax
  have h1x : 1 < x :=
    lt_of_lt_of_le D.one_lt hxax
  have hlogpos : 0 < log x := log_pos h1x
  have hlogapos : 0 < log xₐ := D.log_pos
  have hr : xₐ / log xₐ ^ 12 ≤ x / log x ^ 12 := ratio_bound_xa D x hxax
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 : xₐ ≤ x * log xₐ ^ 12 / log x ^ 12 := by
    have hloga12_pos : 0 < log xₐ ^ 12 := by positivity
    have := (div_le_iff₀ hloga12_pos).mp hr
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hr' : x * xₐ ≤ x ^ 2 * log xₐ ^ 12 / log x ^ 12 := by
    have hm : x * xₐ ≤ x * (x * log xₐ ^ 12 / log x ^ 12) :=
      mul_le_mul_of_nonneg_left h1 hxpos.le
    have hmul : x * (x * log xₐ ^ 12 / log x ^ 12) = x ^ 2 * log xₐ ^ 12 / log x ^ 12 := by
      ring
    simpa [hmul] using hm
  have hsqrtxa_ne : sqrt xₐ ≠ 0 := ne_of_gt (sqrt_pos.mpr hxapos)
  have hsq' : (sqrt xₐ) ^ 2 = xₐ := by simpa [pow_two] using (sq_sqrt hxapos.le)
  have hcalc1 : (x / log x ^ 6 * log xₐ ^ 6 / sqrt xₐ) ^ 2 =
      x ^ 2 * log xₐ ^ 12 / (log x ^ 12 * (sqrt xₐ) ^ 2) := by
    field_simp [hlogpos.ne', hlogapos.ne', hsqrtxa_ne]
  rw [hcalc1, hsq']
  have : x * (log x ^ 12 * xₐ) ≤ x ^ 2 * log xₐ ^ 12 := by
    have hmul : x * xₐ * log x ^ 12 ≤ (x ^ 2 * log xₐ ^ 12 / log x ^ 12) * log x ^ 12 :=
      mul_le_mul_of_nonneg_right hr' (by positivity)
    have hlog12_ne : log x ^ 12 ≠ 0 := pow_ne_zero _ hlogpos.ne'
    have htmp : (x ^ 2 * log xₐ ^ 12 / log x ^ 12) * log x ^ 12 = x ^ 2 * log xₐ ^ 12 := by
      field_simp [hlog12_ne]
    nlinarith
  have hden_pos : 0 < log x ^ 12 * xₐ := by positivity
  exact (le_div_iff₀ hden_pos).2 <| by simpa [mul_assoc, mul_left_comm, mul_comm] using this

private lemma sqrt_term_bound_xa (D : RamHyp a xₐ) (x : ℝ) (hxax : xₐ ≤ x) :
    sqrt x / log 2 ^ 8 ≤ x / log x ^ 6 * (log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)) := by
  have hsqrt := sqrt_bound_xa D x hxax
  have := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ (log 2 ^ 8)⁻¹ by positivity)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

private lemma pi_upper_specific_h720Ia
    (x : ℝ)
    (ha_int : IntegrableOn (fun t ↦ a t / log t ^ 7) (Set.Icc 2 x) volume) :
    (720 : ℝ) * (∫ t in Set.Icc 2 x, 1 / log t ^ 7) + (∫ t in Set.Icc 2 x, a t / log t ^ 7)
      = ∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7 := by
  have hJ_int : IntegrableOn (fun t : ℝ ↦ 1 / log t ^ 7) (Set.Icc 2 x) volume :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div (ContinuousOn.pow
      (continuousOn_log.mono <| by intro t ht; exact ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1)) _) fun t ht ↦
      pow_ne_zero _ <| ne_of_gt <| log_pos <| by linarith [ht.1])
  have h720_int_mul : IntegrableOn (fun t : ℝ ↦ (720 : ℝ) * (1 / log t ^ 7)) (Set.Icc 2 x) volume :=
    hJ_int.const_mul 720
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add h720_int_mul ha_int]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc ?_
  intro t ht
  ring

private lemma pi_lower_specific_h720Ia
    (x : ℝ)
    (ha_int : IntegrableOn (fun t ↦ a t / log t ^ 7) (Set.Icc 2 x) volume) :
    (720 : ℝ) * (∫ t in Set.Icc 2 x, 1 / log t ^ 7) - (∫ t in Set.Icc 2 x, a t / log t ^ 7)
      = ∫ t in Set.Icc 2 x, (720 - a t) / log t ^ 7 := by
  have hJ_int : IntegrableOn (fun t : ℝ ↦ 1 / log t ^ 7) (Set.Icc 2 x) volume :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div (ContinuousOn.pow
      (continuousOn_log.mono <| by intro t ht; exact ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1)) _) fun t ht ↦
      pow_ne_zero _ <| ne_of_gt <| log_pos <| by linarith [ht.1])
  have h720_int_mul : IntegrableOn (fun t : ℝ ↦ (720 : ℝ) * (1 / log t ^ 7)) (Set.Icc 2 x) volume :=
    hJ_int.const_mul 720
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub h720_int_mul ha_int]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc ?_
  intro t ht
  ring

private lemma pi_upper_specific_main_le
    (x : ℝ)
    (hx2 : 2 ≤ x)
    (hpi0 :
      pi x ≤ x / log x + a x * x / log x ^ 6 + (∫ t in Set.Icc 2 x, 1 / log t ^ 2)
        + ∫ t in Set.Icc 2 x, a t / log t ^ 7)
    (hI2 :
      ∫ t in Set.Icc 2 x, 1 / log t ^ 2 =
        x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 + 120 * x / log x ^ 6
        - 2 * (∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)) + 720 * ∫ t in Set.Icc 2 x, 1 / log t ^ 7)
    (hsumx :
      x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) =
        x / log x + x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5)
    (hS_nonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)))
    (hax_le : a x ≤ a (exp 1 * xₐ))
    (h720Ia :
      (720 : ℝ) * (∫ t in Set.Icc 2 x, 1 / log t ^ 7) + (∫ t in Set.Icc 2 x, a t / log t ^ 7)
        = ∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7) :
    pi x ≤ x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
      + ((120 + a (exp 1 * xₐ)) * x / log x ^ 6)
      + (∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7) := by
  let S : ℝ := ∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)
  let J : ℝ := ∫ t in Set.Icc 2 x, 1 / log t ^ 7
  let IA : ℝ := ∫ t in Set.Icc 2 x, a t / log t ^ 7
  let Q : ℝ := x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 + 120 * x / log x ^ 6
  let P : ℝ := x / log x + x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5
  have hS_nonneg' : 0 ≤ S := by simpa [S] using hS_nonneg
  have htmp :
      pi x ≤ x / log x + a x * x / log x ^ 6
        + (x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 + 120 * x / log x ^ 6
        - 2 * S + 720 * J)
        + IA := by
    have htmp0 := hpi0
    rw [hI2] at htmp0
    simpa [S, J, IA] using htmp0
  have htmp2 :
      pi x ≤ P + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + (720 * J + IA) := by
    have haxterm : a x * x / log x ^ 6 ≤ a (exp 1 * xₐ) * x / log x ^ 6 := by
      have hxlog6_nonneg : 0 ≤ x / log x ^ 6 :=
        div_nonneg (by linarith) (pow_nonneg (log_nonneg (by linarith)) 6)
      have hmul : a x * (x / log x ^ 6) ≤ a (exp 1 * xₐ) * (x / log x ^ 6) :=
        mul_le_mul_of_nonneg_right hax_le hxlog6_nonneg
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
    have hdropS :
        Q - 2 * S + 720 * J ≤ Q + 720 * J := by
      linarith
    have htmpJ :
        pi x ≤ x / log x + a x * x / log x ^ 6 + (Q - 2 * S + 720 * J) + IA := by
      unfold Q
      simpa [J, IA] using htmp
    have hmidJ :
        x / log x + a x * x / log x ^ 6 + (Q - 2 * S + 720 * J) + IA
        ≤ x / log x + a (exp 1 * xₐ) * x / log x ^ 6 + (Q + 720 * J) + IA := by
      have h1 : x / log x + a x * x / log x ^ 6 ≤ x / log x + a (exp 1 * xₐ) * x / log x ^ 6 :=
        add_le_add_right haxterm (x / log x)
      have h2 : (Q - 2 * S + 720 * J) + IA ≤ (Q + 720 * J) + IA :=
        add_le_add_left hdropS IA
      have hsum := add_le_add h1 h2
      simpa [add_assoc] using hsum
    have htmp2raw :
        pi x ≤ x / log x + a (exp 1 * xₐ) * x / log x ^ 6 + (Q + 720 * J) + IA := le_trans htmpJ hmidJ
    have hEq :
        x / log x + a (exp 1 * xₐ) * x / log x ^ 6 + (Q + 720 * J) + IA
        = P + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + (720 * J + IA) := by
      unfold P Q
      ring
    simpa [hEq] using htmp2raw
  let G : ℝ := ∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7
  have htmp3 :
      pi x ≤ P + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + G := by
    have h720IaJ : (720 : ℝ) * J + IA = G := by
      unfold G J IA
      simpa using h720Ia
    calc
      pi x ≤ P + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + (720 * J + IA) := htmp2
      _ = P + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + G := by
        rw [h720IaJ]
  have hsum_form :
      P = x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) := by
    unfold P
    exact hsumx.symm
  calc
    pi x ≤ P + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + G := htmp3
    _ = x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
          + (120 + a (exp 1 * xₐ)) * x / log x ^ 6 + G := by
      rw [hsum_form]
    _ = x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
          + (120 + a (exp 1 * xₐ)) * x / log x ^ 6
          + (∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7) := by
      simp [G, add_assoc]

theorem pi_upper_specific (D : RamHyp a xₐ) : ∀ x > (exp 1 * xₐ), pi x < x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (((Mₐ a xₐ)) * x / log x ^ 6) := by
  intro x hx
  have h2xa : 2 ≤ xₐ := D.two_le
  have hxa_exa : xₐ ≤ (exp 1 * xₐ) := D.le_exa
  have hxax : xₐ ≤ x := le_trans hxa_exa (le_of_lt hx)
  have hx2 : 2 ≤ x := by linarith
  have hxapos : 0 < xₐ := D.pos
  have hxpos : 0 < x := by linarith
  have hexax : (exp 1 * xₐ) ≤ x := le_of_lt hx

  have htheta : ∀ t ≥ 2, |θ t - t| * log t ^ 5 ≤ t * a t := D.htheta

  have ha_int : IntegrableOn (fun t ↦ a t / log t ^ 7) (Set.Icc 2 x) volume :=
    D.hint x

  have hpi0 :
      pi x ≤ x / log x + a x * x / log x ^ 6 + (∫ t in Set.Icc 2 x, 1 / log t ^ 2)
        + ∫ t in Set.Icc 2 x, a t / log t ^ 7 :=
    pi_upper a htheta x ha_int hx2

  have hI2 :
      ∫ t in Set.Icc 2 x, 1 / log t ^ 2 =
        x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 + 120 * x / log x ^ 6
        - 2 * (∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)) + 720 * ∫ t in Set.Icc 2 x, 1 / log t ^ 7 :=
    log_2_expansion_t x hx2

  have hsumx :
      x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) =
        x / log x + x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring

  have hS_nonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)) :=
    Finset.sum_nonneg fun k _ ↦
      div_nonneg (by positivity) (pow_nonneg (log_nonneg (by norm_num)) _)

  have ha_nonneg : ∀ t ≥ 2, 0 ≤ a t := by
    intro t ht
    have hR_nonneg : 0 ≤ t * a t :=
      le_trans (mul_nonneg (abs_nonneg _)
        (pow_nonneg (log_nonneg (by linarith : (1 : ℝ) ≤ t)) 5)) (htheta t ht)
    nlinarith

  have hax_le : a x ≤ a (exp 1 * xₐ) :=
    D.anti (Set.mem_Ici.mpr hxa_exa) (Set.mem_Ici.mpr hxax) hexax

  have hJ_int : IntegrableOn (fun t : ℝ ↦ 1 / log t ^ 7) (Set.Icc 2 x) volume :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div (ContinuousOn.pow
      (continuousOn_log.mono <| by intro t ht; exact ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1)) _) fun t ht ↦
      pow_ne_zero _ <| ne_of_gt <| log_pos <| by linarith [ht.1])

  have h720_int : IntegrableOn (fun t : ℝ ↦ (720 : ℝ) / log t ^ 7) (Set.Icc 2 x) volume := by
    refine (integrableOn_congr_fun ?_ measurableSet_Icc).2 (hJ_int.const_mul 720)
    intro t _
    ring

  have h_add_int : IntegrableOn (fun t : ℝ ↦ (720 : ℝ) / log t ^ 7 + a t / log t ^ 7) (Set.Icc 2 x) volume :=
    h720_int.add ha_int

  have hG_int : IntegrableOn (fun t : ℝ ↦ (720 + a t) / log t ^ 7) (Set.Icc 2 x) volume := by
    refine (integrableOn_congr_fun ?_ measurableSet_Icc).2 h_add_int
    intro t _
    ring

  have h720Ia :
      (720 : ℝ) * (∫ t in Set.Icc 2 x, 1 / log t ^ 7) + (∫ t in Set.Icc 2 x, a t / log t ^ 7)
        = ∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7 :=
    pi_upper_specific_h720Ia x ha_int

  have hsplitG :
      ∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7 =
        (∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7) +
        (∫ t in Set.Icc xₐ x, (720 + a t) / log t ^ 7) :=
    integral_Icc_split_at_xa (fun t ↦ (720 + a t) / log t ^ 7) x h2xa hxax hG_int

  have htail_le :
      ∫ t in Set.Icc xₐ x, (720 + a t) / log t ^ 7 ≤
        (720 + a xₐ) * ∫ t in Set.Icc xₐ x, 1 / log t ^ 7 := by
    have htail_int : IntegrableOn (fun t : ℝ ↦ (720 + a t) / log t ^ 7) (Set.Icc xₐ x) volume :=
      hG_int.mono_set (by intro t ht; exact ⟨by linarith [h2xa, ht.1], ht.2⟩)
    have hconst_int : IntegrableOn (fun t : ℝ ↦ (720 + a xₐ) / log t ^ 7) (Set.Icc xₐ x) volume :=
      (ContinuousOn.integrableOn_Icc (continuousOn_const.div (ContinuousOn.pow
        (continuousOn_log.mono <| by intro t ht; exact ne_of_gt (lt_of_lt_of_le (by linarith [h2xa]) ht.1)) _)
        fun t ht ↦ pow_ne_zero _ <| ne_of_gt <| log_pos <| by linarith [h2xa, ht.1]))
    have hpt : ∀ t ∈ Set.Icc xₐ x, (720 + a t) / log t ^ 7 ≤ (720 + a xₐ) / log t ^ 7 := by
      intro t ht
      have hat : a t ≤ a xₐ :=
        D.anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.1) ht.1
      have hden_nonneg : 0 ≤ log t ^ 7 :=
        pow_nonneg (log_nonneg (by linarith [h2xa, ht.1])) 7
      have hnum : 720 + a t ≤ 720 + a xₐ := by linarith
      exact div_le_div_of_nonneg_right hnum hden_nonneg
    have := MeasureTheory.setIntegral_mono_on htail_int hconst_int measurableSet_Icc hpt
    have hconst_factor :
        ∫ t in Set.Icc xₐ x, (720 + a xₐ) / log t ^ 7 =
          (720 + a xₐ) * ∫ t in Set.Icc xₐ x, 1 / log t ^ 7 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc ?_
      intro t _
      ring
    simpa [hconst_factor] using this

  have hJtail_le :
      ∫ t in Set.Icc xₐ x, 1 / log t ^ 7 ≤ ∫ t in Set.Icc 2 x, 1 / log t ^ 7 := by
    refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
    · exact hJ_int
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
      exact one_div_nonneg.mpr (pow_nonneg (log_nonneg (by linarith [ht.1])) _)
    · exact MeasureTheory.ae_of_all _ (fun t ht ↦ ⟨by linarith [ht.1, h2xa], ht.2⟩)

  have haxa_nonneg : 0 ≤ a xₐ := ha_nonneg xₐ h2xa
  have h720axa_nonneg : 0 ≤ 720 + a xₐ := by linarith
  have h720axa_pos : 0 < 720 + a xₐ := by linarith

  have hJfull_lt :
      ∫ t in Set.Icc 2 x, 1 / log t ^ 7 <
        x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8) :=
    log_7_int_bound x hx2

  have htail_lt :
      ∫ t in Set.Icc xₐ x, (720 + a t) / log t ^ 7 <
        (720 + a xₐ) * (x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8)) := by
    have hm := mul_lt_mul_of_pos_left (lt_of_le_of_lt hJtail_le hJfull_lt) h720axa_pos
    grind

  have hI0_eq :
      ∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7 = (C₁ a xₐ) * xₐ / log xₐ ^ 6 := by
    have hlogxapos0 : 0 < log xₐ := D.log_pos
    rw [show (C₁ a xₐ) = log xₐ ^ 6 / xₐ * ∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7 from rfl]
    field_simp [hxapos.ne', hlogxapos0.ne']

  have hlogxapos : 0 < log xₐ := D.log_pos
  have hlogxpos : 0 < log x := log_pos (by linarith)
  have hlog_le : log xₐ ≤ log x := log_le_log hxapos hxax
  have hinv_log : (log x)⁻¹ ≤ (log xₐ)⁻¹ := inv_anti₀ hlogxapos hlog_le

  have hterm1 : x / log x ^ 7 ≤ x / log x ^ 6 * (1 / log xₐ) := by
    have : (1 / log x) ≤ (1 / log xₐ) := by simpa [one_div] using hinv_log
    calc
      x / log x ^ 7 = (x / log x ^ 6) * (1 / log x) := by
        field_simp [hlogxpos.ne']
      _ ≤ (x / log x ^ 6) * (1 / log xₐ) := by gcongr

  have hterm2 : 2 ^ 8 * x / log x ^ 8 ≤ x / log x ^ 6 * (2 ^ 8 / log xₐ ^ 2) := by
    have hpow2 : (log x)⁻¹ ^ 2 ≤ (log xₐ)⁻¹ ^ 2 := by
      gcongr
    have : 2 ^ 8 / log x ^ 2 ≤ 2 ^ 8 / log xₐ ^ 2 := by
      simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ (2 ^ 8 : ℝ)))
    calc
      2 ^ 8 * x / log x ^ 8 = (x / log x ^ 6) * (2 ^ 8 / log x ^ 2) := by
        field_simp [hlogxpos.ne']
      _ ≤ (x / log x ^ 6) * (2 ^ 8 / log xₐ ^ 2) := by gcongr

  have hterm3 :
      sqrt x / log 2 ^ 8 ≤ x / log x ^ 6 * (log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)) :=
    sqrt_term_bound_xa D x hxax

  have hB :
      x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8)
        ≤ x / log x ^ 6 * (B xₐ) := by
    have hterm2' : 7 * 2 ^ 8 * x / log x ^ 8 ≤ x / log x ^ 6 * (7 * 2 ^ 8 / log xₐ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ (7 : ℝ))
      ring_nf at hmul ⊢
      exact hmul
    have hsum12 : x / log x ^ 7 + 7 * 2 ^ 8 * x / log x ^ 8 ≤
        x / log x ^ 6 * (1 / log xₐ + 7 * 2 ^ 8 / log xₐ ^ 2) := by
      nlinarith
    calc
      x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8)
          ≤ x / log x ^ 7 + 7 * (x / log x ^ 6 * (log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)) + 2 ^ 8 * x / log x ^ 8) := by
        gcongr
      _ = (x / log x ^ 7 + 7 * 2 ^ 8 * x / log x ^ 8) + x / log x ^ 6 * (7 * log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)) := by
        ring
      _ ≤ x / log x ^ 6 * (1 / log xₐ + 7 * 2 ^ 8 / log xₐ ^ 2) + x / log x ^ 6 * (7 * log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)) := by
        gcongr
      _ = x / log x ^ 6 * (B xₐ) := by
        unfold B
        ring

  have hC1_nonneg : 0 ≤ (C₁ a xₐ) := by
    unfold C₁
    refine mul_nonneg ?_ ?_
    · positivity
    · apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
      exact div_nonneg (by linarith [ha_nonneg t ht.1])
        (pow_nonneg (log_nonneg (by linarith [ht.1])) 7)

  have hratio6 : xₐ / log xₐ ^ 6 ≤ x / log x ^ 6 :=
    ratio6_bound_xa D x hxax

  have hI0_le :
      ∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7 ≤ (C₁ a xₐ) * x / log x ^ 6 := by
    rw [hI0_eq]
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hratio6 hC1_nonneg

  have htail_B_lt :
      ∫ t in Set.Icc xₐ x, (720 + a t) / log t ^ 7 <
        (720 + a xₐ) * (x / log x ^ 6 * (B xₐ)) := by
    have htmp :
        (720 + a xₐ) * (x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8))
          ≤ (720 + a xₐ) * (x / log x ^ 6 * (B xₐ)) :=
      mul_le_mul_of_nonneg_left hB h720axa_nonneg
    grind

  have hG_lt :
      ∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7 <
        (C₁ a xₐ) * x / log x ^ 6 +
        (720 + a xₐ) * (x / log x ^ 6 * (B xₐ)) := by
    rw [hsplitG]
    exact add_lt_add_of_le_of_lt hI0_le htail_B_lt

  have hmain_le :
      pi x ≤ x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
        + ((120 + a (exp 1 * xₐ)) * x / log x ^ 6)
        + (∫ t in Set.Icc 2 x, (720 + a t) / log t ^ 7) :=
    pi_upper_specific_main_le x hx2 hpi0 hI2 hsumx hS_nonneg hax_le h720Ia

  have hfinal_lt :
      pi x < x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
        + (120 + a (exp 1 * xₐ)) * x / log x ^ 6
        + ((C₁ a xₐ) * x / log x ^ 6
        + (720 + a xₐ) * (x / log x ^ 6 * (B xₐ))) := by
    refine lt_of_le_of_lt hmain_le ?_
    gcongr

  have hMa_eq :
      (120 + a (exp 1 * xₐ)) * x / log x ^ 6
        + ((C₁ a xₐ) * x / log x ^ 6 + (720 + a xₐ) * (x / log x ^ 6 * (B xₐ)))
      = (Mₐ a xₐ) * x / log x ^ 6 := by
    unfold Mₐ
    ring

  linarith [hMa_eq]


private theorem C₂_abs_le_C₁ (D : RamHyp a xₐ) : |(C₂ a xₐ)| ≤ (C₁ a xₐ) := by
  unfold C₁ C₂
  have h2xa : 2 ≤ xₐ := D.two_le
  have hcoef_nonneg : 0 ≤ log xₐ ^ 6 / xₐ :=
    div_nonneg (pow_nonneg D.log_pos.le 6) D.pos.le
  have ha_int : IntegrableOn (fun t ↦ a t / log t ^ 7) (Set.Icc 2 xₐ) volume :=
    D.hint xₐ
  have hconst_int : IntegrableOn (fun t ↦ (720 : ℝ) / log t ^ 7) (Set.Icc 2 xₐ) volume := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.div ?_ ?_)
    · exact (continuousOn_log.mono (by
        intro t ht
        exact ne_of_gt (by linarith [ht.1]))).pow 7
    · intro t ht
      exact pow_ne_zero _ (ne_of_gt (log_pos (by linarith [ht.1])))
  have hminus_int : IntegrableOn (fun t ↦ (720 - a t) / log t ^ 7) (Set.Icc 2 xₐ) volume := by
    have hEq :
        (fun t ↦ (720 - a t) / log t ^ 7)
          = (fun t ↦ 720 / log t ^ 7 - a t / log t ^ 7) := by
      funext; ring
    rw [hEq]
    exact hconst_int.sub ha_int
  have hplus_int : IntegrableOn (fun t ↦ (720 + a t) / log t ^ 7) (Set.Icc 2 xₐ) volume := by
    have hEq :
        (fun t ↦ (720 + a t) / log t ^ 7)
          = (fun t ↦ 720 / log t ^ 7 + a t / log t ^ 7) := by
      funext; ring
    rw [hEq]
    exact hconst_int.add ha_int
  rw [abs_mul]
  have habs_int :
      |∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7|
        ≤ ∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7 := by
    have h0 :
        |∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7|
          ≤ ∫ t in Set.Icc 2 xₐ, |(720 - a t) / log t ^ 7| := by
      simpa using
        (MeasureTheory.abs_integral_le_integral_abs
          (f := fun t ↦ (720 - a t) / log t ^ 7)
          (μ := volume.restrict (Set.Icc 2 xₐ)))
    refine le_trans h0 ?_
    · refine MeasureTheory.setIntegral_mono_on hminus_int.norm hplus_int measurableSet_Icc ?_
      intro t ht
      have := ht.1
      have ha : 0 ≤ a t := D.a_nonneg ht.1
      have hlog : 0 < log t := log_pos (by linarith)
      rw [abs_div, abs_of_pos (pow_pos hlog 7)]
      exact div_le_div_of_nonneg_right (by grind) (pow_nonneg hlog.le 7)
  have hmul :
      |log xₐ ^ 6 / xₐ| * |∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7|
        ≤ (log xₐ ^ 6 / xₐ) * (∫ t in Set.Icc 2 xₐ, (720 + a t) / log t ^ 7) := by
    have hleftabs : |log xₐ ^ 6 / xₐ| = log xₐ ^ 6 / xₐ := abs_of_nonneg hcoef_nonneg
    rw [hleftabs]
    exact mul_le_mul_of_nonneg_left habs_int hcoef_nonneg
  simpa using hmul


theorem pi_lower_specific (D : RamHyp a xₐ) : ∀ x > xₐ, pi x > x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (((mₐ a xₐ)) * x / log x ^ 6) := by
  intro x hx
  have h2xa : 2 ≤ xₐ := D.two_le
  have hxax : xₐ ≤ x := le_of_lt hx
  have hx2 : 2 ≤ x := by linarith
  have hxapos : 0 < xₐ := D.pos
  have hlogx_pos : 0 < log x := log_pos (by linarith [D.one_lt, hx])
  have hlog_le : log xₐ ≤ log x := log_le_log hxapos hxax
  have hinv_log : (log x)⁻¹ ≤ (log xₐ)⁻¹ := inv_anti₀ D.log_pos hlog_le
  let S : ℝ := ∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)
  let J : ℝ := ∫ t in Set.Icc 2 x, 1 / log t ^ 7
  let IA : ℝ := ∫ t in Set.Icc 2 x, a t / log t ^ 7
  have ha_int : IntegrableOn (fun t ↦ a t / log t ^ 7) (Set.Icc 2 x) volume :=
    D.hint x
  have hpi0 :
      pi x ≥ x / log x - a x * x / log x ^ 6 + (∫ t in Set.Icc 2 x, 1 / log t ^ 2)
        - ∫ t in Set.Icc 2 x, a t / log t ^ 7 :=
    pi_lower a D.htheta x ha_int hx2
  have hI2 :
      ∫ t in Set.Icc 2 x, 1 / log t ^ 2 =
        x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 + 120 * x / log x ^ 6
        - 2 * (∑ k ∈ Finset.Icc 1 5, k.factorial / log 2 ^ (k + 1)) + 720 * ∫ t in Set.Icc 2 x, 1 / log t ^ 7 :=
    log_2_expansion_t x hx2
  have hsumx :
      x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
        = x / log x + x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  have haxterm : -(a x * x / log x ^ 6) ≥ -(a xₐ * x / log x ^ 6) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using neg_le_neg
      (mul_le_mul_of_nonneg_right
        (D.anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxax) hxax)
        (div_nonneg (by linarith) (pow_nonneg (log_nonneg (by linarith)) 6)))
  have h720Ia :
      (720 : ℝ) * (∫ t in Set.Icc 2 x, 1 / log t ^ 7) - (∫ t in Set.Icc 2 x, a t / log t ^ 7)
        = ∫ t in Set.Icc 2 x, (720 - a t) / log t ^ 7 :=
    pi_lower_specific_h720Ia x ha_int
  have hmain_ge :
      pi x ≥ x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1))
        + ((120 - a xₐ) * x / log x ^ 6) - 2 * S
        + (∫ t in Set.Icc 2 x, (720 - a t) / log t ^ 7) := by
    rw [hI2] at hpi0
    have hpi0' : pi x ≥ x / log x - a x * x / log x ^ 6
        + (x / log x ^ 2 + 2 * x / log x ^ 3 + 6 * x / log x ^ 4 + 24 * x / log x ^ 5
          + 120 * x / log x ^ 6 - 2 * S + 720 * J) - IA := by simpa [S, J, IA] using hpi0
    have h720JIA : 720 * J - IA = ∫ t in Set.Icc 2 x, (720 - a t) / log t ^ 7 := by
      simpa [J, IA] using h720Ia
    have hdist : (120 - a xₐ) * x / log x ^ 6 = 120 * x / log x ^ 6 - a xₐ * x / log x ^ 6 := by ring
    linarith [hpi0', haxterm, hsumx, h720JIA.le, h720JIA.ge, hdist]
  have hJ_int : IntegrableOn (fun t : ℝ ↦ 1 / log t ^ 7) (Set.Icc 2 x) volume :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div (ContinuousOn.pow
      (continuousOn_log.mono <| by intro t ht; exact ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1)) _) fun t ht ↦
      pow_ne_zero _ <| ne_of_gt <| log_pos <| by linarith [ht.1])
  have h720_int : IntegrableOn (fun t : ℝ ↦ (720 : ℝ) / log t ^ 7) (Set.Icc 2 x) volume := by
    have : (fun t : ℝ ↦ (720 : ℝ) / log t ^ 7) = (fun t ↦ 720 * (1 / log t ^ 7)) := by funext t; ring
    rw [this]; exact hJ_int.const_mul 720
  have hG_int : IntegrableOn (fun t : ℝ ↦ (720 - a t) / log t ^ 7) (Set.Icc 2 x) volume := by
    have : (fun t : ℝ ↦ (720 - a t) / log t ^ 7) =
        (fun t ↦ 720 / log t ^ 7 - a t / log t ^ 7) := by funext t; ring
    rw [this]; exact h720_int.sub ha_int
  have hsplitG :
      ∫ t in Set.Icc 2 x, (720 - a t) / log t ^ 7 =
        (∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7) +
        (∫ t in Set.Icc xₐ x, (720 - a t) / log t ^ 7) :=
    integral_Icc_split_at_xa (fun t ↦ (720 - a t) / log t ^ 7) x h2xa hxax hG_int
  have hratio6 : xₐ / log xₐ ^ 6 ≤ x / log x ^ 6 := ratio6_bound_xa D x hxax
  have hI0_ge :
      -((C₁ a xₐ) * x / log x ^ 6) ≤ ∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7 := by
    have hI0_eq : ∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7 = (C₂ a xₐ) * xₐ / log xₐ ^ 6 := by
      have : (C₂ a xₐ) = log xₐ ^ 6 / xₐ * ∫ t in Set.Icc 2 xₐ, (720 - a t) / log t ^ 7 := rfl
      rw [this]; field_simp [hxapos.ne', D.log_pos.ne']
    rw [hI0_eq]
    have h1 : -((C₁ a xₐ) * xₐ / log xₐ ^ 6) ≤ (C₂ a xₐ) * xₐ / log xₐ ^ 6 := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right (abs_le.mp (C₂_abs_le_C₁ D)).1 (by positivity : (0:ℝ) ≤ xₐ/log xₐ^6)
    have h2 : -((C₁ a xₐ) * x / log x ^ 6) ≤ -((C₁ a xₐ) * xₐ / log xₐ ^ 6) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        neg_le_neg (mul_le_mul_of_nonneg_left hratio6 (C₁_nonneg D))
    linarith
  have hS_le : 2 * S ≤ (C₃ xₐ) * x / log x ^ 6 := by
    have hS_eq : 2 * S = (C₃ xₐ) * xₐ / log xₐ ^ 6 := by
      unfold C₃ S; field_simp [hxapos.ne', D.log_pos.ne']
    rw [hS_eq]; simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hratio6 (C₃_nonneg D)
  have hJtail_le :
      ∫ t in Set.Icc xₐ x, 1 / log t ^ 7 ≤ ∫ t in Set.Icc 2 x, 1 / log t ^ 7 := by
    refine MeasureTheory.setIntegral_mono_set hJ_int ?_
      (MeasureTheory.ae_of_all _ (fun t ht ↦ ⟨by linarith [h2xa, ht.1], ht.2⟩))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    exact one_div_nonneg.mpr (pow_nonneg (log_nonneg (by linarith [ht.1])) _)
  have hB :
      x / log x ^ 7 + 7 * (sqrt x / log 2 ^ 8 + 2 ^ 8 * x / log x ^ 8)
        ≤ x / log x ^ 6 * (B xₐ) := by
    have hterm1 : x / log x ^ 7 ≤ x / log x ^ 6 * (1 / log xₐ) := by
      have h1 : (1 / log x) ≤ (1 / log xₐ) := by simpa [one_div] using hinv_log
      calc x / log x ^ 7 = (x / log x ^ 6) * (1 / log x) := by field_simp [hlogx_pos.ne']
        _ ≤ _ := by gcongr
    have hterm2 : 2 ^ 8 * x / log x ^ 8 ≤ x / log x ^ 6 * (2 ^ 8 / log xₐ ^ 2) := by
      have hdiv : (2 ^ 8 : ℝ) / log x ^ 2 ≤ 2 ^ 8 / log xₐ ^ 2 := by
        simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left (by gcongr : (log x)⁻¹ ^ 2 ≤ (log xₐ)⁻¹ ^ 2)
            (by positivity : 0 ≤ (2 ^ 8 : ℝ))
      calc 2 ^ 8 * x / log x ^ 8 = (x / log x ^ 6) * (2 ^ 8 / log x ^ 2) := by
            field_simp [hlogx_pos.ne']
        _ ≤ _ := by gcongr
    have h := add_le_add hterm1 (mul_le_mul_of_nonneg_left
      (add_le_add (sqrt_term_bound_xa D x hxax) hterm2) (by norm_num : (0:ℝ) ≤ 7))
    have : x / log x ^ 6 * (1 / log xₐ) + 7 * (x / log x ^ 6 *
        (log xₐ ^ 6 / (sqrt xₐ * log 2 ^ 8)) + x / log x ^ 6 * (2 ^ 8 / log xₐ ^ 2))
        = x / log x ^ 6 * (B xₐ) := by unfold B; ring
    linarith
  have hJtail_lt : ∫ t in Set.Icc xₐ x, 1 / log t ^ 7 < x / log x ^ 6 * (B xₐ) :=
    lt_of_le_of_lt hJtail_le (lt_of_lt_of_le (log_7_int_bound x hx2) hB)
  have hsub : Set.Icc xₐ x ⊆ Set.Icc 2 x :=
    fun t ht ↦ ⟨by linarith [h2xa, ht.1], ht.2⟩
  have htail_const_le :
      (-a xₐ) * (∫ t in Set.Icc xₐ x, 1 / log t ^ 7) ≤
        ∫ t in Set.Icc xₐ x, (720 - a t) / log t ^ 7 := by
    have hcong : ∀ t, (-a xₐ) * (1 / log t ^ 7) = (-a xₐ) / log t ^ 7 := fun t ↦ by ring
    have hconst_tail_int : IntegrableOn (fun t : ℝ ↦ (-a xₐ) / log t ^ 7) (Set.Icc xₐ x) volume :=
      (integrableOn_congr_fun (fun t _ ↦ hcong t) measurableSet_Icc).1
        ((hJ_int.mono_set hsub).const_mul (-a xₐ))
    have hmono := MeasureTheory.setIntegral_mono_on hconst_tail_int (hG_int.mono_set hsub)
      measurableSet_Icc (fun t ht ↦ div_le_div_of_nonneg_right (by
        have : a t ≤ a xₐ := D.anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.1) ht.1
        linarith) (pow_nonneg (log_nonneg (by linarith [h2xa, ht.1])) 7))
    have hcf : ∫ t in Set.Icc xₐ x, (-a xₐ) / log t ^ 7 =
        (-a xₐ) * ∫ t in Set.Icc xₐ x, 1 / log t ^ 7 := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ ↦ (hcong t).symm)
    linarith [hmono, hcf.le, hcf.ge]
  have hG_gt :
      -((C₁ a xₐ) * x / log x ^ 6) + (-a xₐ) * (x / log x ^ 6 * (B xₐ)) <
        ∫ t in Set.Icc 2 x, (720 - a t) / log t ^ 7 := by
    rw [hsplitG]
    exact add_lt_add_of_le_of_lt hI0_ge (lt_of_lt_of_le
      (mul_lt_mul_of_neg_left hJtail_lt (by simpa using neg_neg_of_pos D.a_pos)) htail_const_le)
  have hm_eq :
      x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) +
          ((120 - a xₐ) * x / log x ^ 6) - (C₃ xₐ) * x / log x ^ 6
          + (-((C₁ a xₐ) * x / log x ^ 6) + (-a xₐ) * (x / log x ^ 6 * (B xₐ)))
        = x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (mₐ a xₐ) * x / log x ^ 6 := by
    unfold mₐ; ring
  linarith [hmain_ge, hS_le, hG_gt, hm_eq.le, hm_eq.ge]



/-- **Ramanujan's inequality from an a-function**: PNT+ `ramanujan_final`, generic. Any `x₀ ≥ e xₐ` at which the
criterion inequality holds beyond works. -/
theorem ramanujan_of_RamHyp (D : RamHyp a xₐ) (x₀ : ℝ) (hx₀ : x₀ ≥ exp 1 * xₐ)
    (hcrit : ∀ ⦃x : ℝ⦄, x > x₀ → ε (Mₐ a xₐ) x - εlower (mₐ a xₐ) xₐ x < log x) :
    ∀ x > x₀, pi x ^ 2 < exp 1 * x / log x * pi (x / exp 1) :=
  criterion (mₐ a xₐ) (Mₐ a xₐ) xₐ x₀ D.one_lt (fun x hx ↦ pi_lower_specific D x hx)
    (pi_upper_specific D) hx₀ hcrit

end LeanClassics.Ramanujan
