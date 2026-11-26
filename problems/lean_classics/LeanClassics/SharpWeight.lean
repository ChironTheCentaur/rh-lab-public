import LeanClassics.TrigWeight

/-!
# The averaged alignment with the sharp factor `2(1 + η)`

`TrigWeight.sum_le_of_forall_ge` gives `Σᵢ rᵢ ≤ 3L`. The weight `∏ (1 − cos)` has mean `1` and `cos`-coefficient
`−1/2`, so the true limit of the argument is `2L`. `sum_le_two_mul_of_forall_ge`: for every `η ∈ (0, 1]`, a window
of length `X ≥ 16 · 2^{|ι|}/(η μ)` gives `Σᵢ rᵢ ≤ 2(1 + η) L`. (Loss L1 of
littlewood-sharp-2026-10-28/PLAN.md.)
-/

open MeasureTheory intervalIntegral

noncomputable section

namespace LeanClassics.SharpWeight

open LeanClassics.TrigWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g φ : ι → ℝ} {μ : ℝ}

/-- **Averaged alignment, sharp.** If `Σᵢ rᵢ cos(gᵢ v + φᵢ) ≥ −L` at every point of `[a, a + X]`, with `rᵢ ≥ 0`,
`L ≥ 0`, `0 < η ≤ 1` and `X ≥ 16 · 2^{|ι|}/(η μ)`, then `Σᵢ rᵢ ≤ 2(1 + η)L`. -/
theorem sum_le_two_mul_of_forall_ge (hμ : 0 < μ) (hs : Sep g μ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {L : ℝ}
    (hL : 0 ≤ L) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {a X : ℝ}
    (hX : 16 * 2 ^ Fintype.card ι / (η * μ) ≤ X)
    (hpt : ∀ v ∈ Set.Icc a (a + X), -L ≤ ∑ i, r i * Real.cos (g i * v + φ i)) :
    ∑ i, r i ≤ 2 * (1 + η) * L := by
  set E := 2 ^ (Fintype.card ι + 1) / μ
  have hE : E ≤ η * X / 8 := by
    have e : E = η * (16 * 2 ^ Fintype.card ι / (η * μ)) / 8 := by
      simp only [E]; rw [pow_succ]; field_simp; ring
    rw [e]; gcongr
  have hE0 : 0 ≤ E := by positivity
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hab : a ≤ a + X := by linarith
  have hb : a + X - a = X := by ring
  have hw := abs_integral_w_sub_le (φ := φ) hμ hs a (a + X)
  rw [hb] at hw
  have hwc : ∀ k, (∫ v in a..a + X, w g φ v * Real.cos (g k * v + φ k)) ≤ -(X / 2) + E := by
    intro k
    have h := abs_integral_w_cos_add_le (φ := φ) hμ hs k a (a + X)
    rw [hb] at h
    linarith [le_abs_self ((∫ v in a..a + X, w g φ v * Real.cos (g k * v + φ k)) + X / 2)]
  have hcw : ∀ k, IntervalIntegrable (fun v => w g φ v * Real.cos (g k * v + φ k)) volume a (a + X) :=
    fun k => ((continuous_w g φ).mul (by fun_prop)).intervalIntegrable _ _
  have hI : (∫ v in a..a + X, w g φ v * ∑ i, r i * Real.cos (g i * v + φ i)) =
      ∑ i, r i * ∫ v in a..a + X, w g φ v * Real.cos (g i * v + φ i) := by
    have e : (fun v => w g φ v * ∑ i, r i * Real.cos (g i * v + φ i)) =
        fun v => ∑ i, r i * (w g φ v * Real.cos (g i * v + φ i)) := by
      funext v; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, intervalIntegral.integral_finsetSum (fun i _ => (hcw i).const_mul (r i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have hup : (∫ v in a..a + X, w g φ v * ∑ i, r i * Real.cos (g i * v + φ i)) ≤
      (∑ i, r i) * (-(X / 2) + E) := by
    rw [hI, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwc i) (hr i)
  have hlow : (∫ v in a..a + X, w g φ v * -L) ≤
      ∫ v in a..a + X, w g φ v * ∑ i, r i * Real.cos (g i * v + φ i) := by
    refine intervalIntegral.integral_mono_on hab
      (((continuous_w g φ).mul continuous_const).intervalIntegrable _ _)
      (((continuous_w g φ).mul (by fun_prop)).intervalIntegrable _ _) fun v hv => ?_
    exact mul_le_mul_of_nonneg_left (hpt v hv) (w_nonneg g φ v)
  rw [intervalIntegral.integral_mul_const] at hlow
  have hwle : (∫ v in a..a + X, w g φ v) ≤ X + E := by
    linarith [le_abs_self ((∫ v in a..a + X, w g φ v) - X)]
  have hr0 : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr i
  -- `(Σ r)(X/2 − E) ≤ L (X + E)`, then `E ≤ η X/8`
  have h1 : (∑ i, r i) * (X / 2 - E) ≤ L * (X + E) := by
    have := mul_le_mul_of_nonneg_left hwle hL
    nlinarith
  have h2 : (∑ i, r i) * (X / 2 - η * X / 8) ≤ (∑ i, r i) * (X / 2 - E) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  have h3 : L * (X + E) ≤ L * (X + η * X / 8) := mul_le_mul_of_nonneg_left (by linarith) hL
  -- `(X/2 − ηX/8) · 2(1 + η) ≥ X + ηX/8` for `η ≤ 1`
  have h4 : X + η * X / 8 ≤ (X / 2 - η * X / 8) * (2 * (1 + η)) := by
    have : 0 ≤ η * X * (5 - 2 * η) / 8 := by
      have : 0 ≤ 5 - 2 * η := by linarith
      positivity
    nlinarith
  have hpos : 0 < X / 2 - η * X / 8 := by nlinarith
  have h5 : (∑ i, r i) * (X / 2 - η * X / 8) ≤ (2 * (1 + η) * L) * (X / 2 - η * X / 8) := by
    have := mul_le_mul_of_nonneg_left h4 hL
    nlinarith
  exact le_of_mul_le_mul_right h5 hpos

end LeanClassics.SharpWeight
