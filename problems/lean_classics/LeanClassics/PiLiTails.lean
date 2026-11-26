import LeanClassics.PiLiFejer

/-!
# Explicit tails of the Fejér kernel

`∫_{y < −Y} W_T ≤ (2T + 8/T)/Y` and `∫_{y > Y} W_T ≤ (2T + 8/T)/Y` for `Y > 0` (from `W_T(y) ≤ (2T + 8/T)/(1 + y²)`
and `∫_{Y}^∞ dy/(1 + y²) = arctan(1/Y) ≤ 1/Y`). Rung 2 used a non-explicit tail (`PiLiIngham.tendsto_tail`);
Littlewood's rate needs the tail threshold polynomial in `T`.
-/

open MeasureTheory Set Filter Real

noncomputable section

namespace LeanClassics.PiLiTails

open LeanClassics.PiLiFejer

variable {T : ℝ}

lemma arctan_le_self {y : ℝ} (hy : 0 ≤ y) : arctan y ≤ y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · have h := lt_tan (arctan_pos.mpr hy) (arctan_lt_pi_div_two y)
    rw [tan_arctan] at h; exact h.le

lemma pi_div_two_sub_arctan_le {Y : ℝ} (hY : 0 < Y) : π / 2 - arctan Y ≤ 1 / Y := by
  rw [← arctan_inv_of_pos hY, one_div]
  exact arctan_le_self (inv_nonneg.mpr hY.le)

lemma integral_indicator_le {s : Set ℝ} (hs : MeasurableSet s) (hT : 0 < T) :
    ∫ y, s.indicator (W T) y ≤ (2 * T + 8 / T) * ∫ y in s, (1 + y ^ 2)⁻¹ := by
  rw [integral_indicator hs, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_W hT).integrableOn)
    (integrable_inv_one_add_sq.integrableOn.const_mul _) hs fun y _ => W_le_inv hT y

/-- **Left tail.** `∫_{y < −Y} W_T ≤ (2T + 8/T)/Y`. -/
theorem integral_Iio_W_le (hT : 0 < T) {Y : ℝ} (hY : 0 < Y) :
    ∫ y, (Iio (-Y)).indicator (W T) y ≤ (2 * T + 8 / T) / Y := by
  refine (integral_indicator_le measurableSet_Iio hT).trans ?_
  rw [← integral_Iic_eq_integral_Iio, integral_Iic_inv_one_add_sq, arctan_neg]
  have := pi_div_two_sub_arctan_le hY
  have hc : 0 ≤ 2 * T + 8 / T := by positivity
  calc (2 * T + 8 / T) * (-arctan Y + π / 2) ≤ (2 * T + 8 / T) * (1 / Y) := by gcongr; linarith
    _ = (2 * T + 8 / T) / Y := by ring

/-- **Right tail.** `∫_{y > Y} W_T ≤ (2T + 8/T)/Y`. -/
theorem integral_Ioi_W_le (hT : 0 < T) {Y : ℝ} (hY : 0 < Y) :
    ∫ y, (Ioi Y).indicator (W T) y ≤ (2 * T + 8 / T) / Y := by
  refine (integral_indicator_le measurableSet_Ioi hT).trans ?_
  rw [integral_Ioi_inv_one_add_sq]
  have := pi_div_two_sub_arctan_le hY
  have hc : 0 ≤ 2 * T + 8 / T := by positivity
  calc (2 * T + 8 / T) * (π / 2 - arctan Y) ≤ (2 * T + 8 / T) * (1 / Y) := by gcongr
    _ = (2 * T + 8 / T) / Y := by ring

end LeanClassics.PiLiTails
