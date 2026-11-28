import HardyOmegaFC.Mellin
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# Rung D1, part 2: continuation of `G` to `Re s > 1/4` under `Δ(x) = O(x^{1/4})`

* `exists_bound_of_isBigO`: `Δ = O(x^{1/4})` at `∞` gives `|Δ(x)| ≤ C x^{1/4}` on all of `[1, ∞)` (`D` is monotone,
  `x log x` is bounded on `[1, X]`).
* `differentiableAt_G` (item 2): `G(s) = mellin (1_{x>1} Δ) (−s)`, so Mathlib's
  `mellin_differentiableAt_of_isBigO_rpow` makes `G` complex-differentiable on `Re s > 1/4`.
* `G_eq_of_im_ne_zero` (item 3): `G(s) = ζ(s)²/s − P(s)` for `Re s > 1/4`, `Im s ≠ 0`, by the identity theorem on the
  convex open quarter-planes `{Re s > 1/4, ±Im s > 0}`, which meet `{Re s > 1}` (item 1) and avoid `s = 1`. This
  avoids the removable singularity at `s = 1`: on each vertical line the identity holds off the single point
  `t = 0`, which is all the Plancherel step needs.
-/

open Filter Asymptotics Real Complex MeasureTheory Set Topology

noncomputable section

namespace DirichletDivisorProblem.HardyD1

/-- The divisor error `Δ = O(x^{1/4})` (the hypothesis of the continuation). -/
abbrev QuarterBigO : Prop := divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4)

lemma divisorSummatory_nonneg (x : ℝ) : 0 ≤ divisorSummatory x :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma divisorSummatory_mono : Monotone divisorSummatory := fun x y hxy =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun _ _ _ => Nat.cast_nonneg _

lemma exists_bound_of_isBigO (h : QuarterBigO) :
    ∃ C, 0 ≤ C ∧ ∀ x, 1 ≤ x → |divisorError x| ≤ C * x ^ ((1 : ℝ) / 4) := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hc
  set Y : ℝ := max X 1
  set B : ℝ := divisorSummatory Y + Y * Real.log Y + |2 * eulerMascheroniConstant - 1| * Y
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hB0 : 0 ≤ B := by
    have := divisorSummatory_nonneg Y
    have := Real.log_nonneg hY1
    positivity
  refine ⟨max c 0 + B, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hq1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx (by norm_num)
  rcases le_or_gt X x with hXx | hxX
  · have := hX x hXx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at this
    calc |divisorError x| ≤ c * x ^ ((1 : ℝ) / 4) := this
      _ ≤ (max c 0 + B) * x ^ ((1 : ℝ) / 4) := by
          gcongr; linarith [le_max_left c 0]
  · have hxY : x ≤ Y := hxX.le.trans (le_max_left _ _)
    have hD : |divisorSummatory x| ≤ divisorSummatory Y := by
      rw [abs_of_nonneg (divisorSummatory_nonneg x)]; exact divisorSummatory_mono hxY
    have hL : |x * Real.log x| ≤ Y * Real.log Y := by
      rw [abs_of_nonneg (mul_nonneg hx0.le (Real.log_nonneg hx))]
      exact mul_le_mul hxY (Real.log_le_log hx0 hxY) (Real.log_nonneg hx) (by linarith)
    have hlin : |(2 * eulerMascheroniConstant - 1) * x| ≤ |2 * eulerMascheroniConstant - 1| * Y := by
      rw [abs_mul, abs_of_pos hx0]; exact mul_le_mul_of_nonneg_left hxY (abs_nonneg _)
    have hDB : |divisorError x| ≤ B := by
      unfold divisorError
      calc |divisorSummatory x - x * Real.log x - (2 * eulerMascheroniConstant - 1) * x|
          ≤ |divisorSummatory x| + |x * Real.log x| + |(2 * eulerMascheroniConstant - 1) * x| := by
            have := abs_sub (divisorSummatory x - x * Real.log x) ((2 * eulerMascheroniConstant - 1) * x)
            have := abs_sub (divisorSummatory x) (x * Real.log x)
            linarith
        _ ≤ B := by simp only [B]; linarith
    calc |divisorError x| ≤ B := hDB
      _ ≤ B * x ^ ((1 : ℝ) / 4) := le_mul_of_one_le_right hB0 hq1
      _ ≤ (max c 0 + B) * x ^ ((1 : ℝ) / 4) := by
          gcongr; linarith [le_max_right c 0]

/-- `1_{x > 1} Δ(x)`, the function whose Mellin transform at `−s` is `G(s)`. -/
def Gf : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun x => (divisorError x : ℂ)

lemma G_eq_mellin (s : ℂ) : G s = mellin Gf (-s) := by
  rw [mellin, G]
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • Gf t =
      (Ioi (1 : ℝ)).indicator (fun x : ℝ => (divisorError x : ℂ) * (x : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [Gf, indicator_of_mem ht, smul_eq_mul]
      rw [mul_comm]; congr 2; ring
    · simp [Gf, indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.mpr zero_le_one]

lemma measurable_Gf : Measurable Gf :=
  (Complex.measurable_ofReal.comp measurable_divisorError).indicator measurableSet_Ioi

lemma locallyIntegrable_Gf (h : QuarterBigO) : LocallyIntegrable Gf := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_isBigO h
  have hg : Continuous fun y : ℝ => C * (max y 1) ^ ((1 : ℝ) / 4) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun _ => Or.inr (by norm_num))
  refine hg.locallyIntegrable.mono measurable_Gf.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hm : 0 ≤ C * (max y 1) ^ ((1 : ℝ) / 4) :=
    mul_nonneg hC0 (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
  rw [Real.norm_of_nonneg hm]
  by_cases hy : y ∈ Ioi (1 : ℝ)
  · simp only [Gf, indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs]
    have hy1 : (1 : ℝ) < y := hy
    rw [max_eq_left hy1.le]
    exact hC y hy1.le
  · simp only [Gf, indicator_of_notMem hy, norm_zero]; exact hm

/-- **Item 2.** Under `Δ = O(x^{1/4})`, `G` is complex-differentiable at every `s` with `Re s > 1/4`. -/
theorem differentiableAt_G (h : QuarterBigO) {s : ℂ} (hs : 1 / 4 < s.re) :
    DifferentiableAt ℂ G s := by
  have hG : G = fun s => mellin Gf (-s) := funext G_eq_mellin
  rw [hG]
  refine DifferentiableAt.comp (g := mellin Gf) s ?_ differentiableAt_id.neg
  refine mellin_differentiableAt_of_isBigO_rpow (a := -(1 / 4)) (b := -s.re - 1)
    ((locallyIntegrable_Gf h).locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by simp)
  · obtain ⟨c, hc⟩ := h.bound
    refine IsBigO.of_bound c ?_
    filter_upwards [hc, eventually_gt_atTop 1] with x hx hx1
    simp only [Gf, indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1), Complex.norm_real, neg_neg]
    simpa using hx
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with x hx
    have : x ∉ Ioi (1 : ℝ) := fun h' => lt_asymm hx (show (1:ℝ) < x from h')
    simp [Gf, indicator_of_notMem this]

lemma differentiableAt_rhs {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun s => riemannZeta s ^ 2 / s - P s) s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hP : DifferentiableAt ℂ P s := by
    unfold P
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
    exact ((differentiableAt_const (1 : ℂ)).div (hd.pow 2) (pow_ne_zero 2 hs1)).add
      ((differentiableAt_const _).div hd hs1)
  exact (((differentiableAt_riemannZeta h1).pow 2).div differentiableAt_id h0).sub hP

/-- Identity theorem on a convex open set inside `{Re s > 1/4} \ {1}` that meets `{Re s > 1}`. -/
lemma G_eqOn_of_convex (h : QuarterBigO) {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hU : ∀ z ∈ U, 1 / 4 < z.re ∧ z ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hz₀re : 1 < z₀.re) :
    EqOn G (fun s => riemannZeta s ^ 2 / s - P s) U := by
  have hne0 : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by
    have := (hU z hz).1; rw [h0] at this; norm_num at this
  have hG : DifferentiableOn ℂ G U := fun z hz =>
    (differentiableAt_G h (hU z hz).1).differentiableWithinAt
  have hR : DifferentiableOn ℂ (fun s => riemannZeta s ^ 2 / s - P s) U := fun z hz =>
    (differentiableAt_rhs (hne0 z hz) (hU z hz).2).differentiableWithinAt
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hUo)
    (hR.analyticOnNhd hUo) hUc.isPreconnected hz₀ ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀re] with z hz
  exact mellin_divisorError_of_one_lt hz

/-- **Item 3.** Under `Δ = O(x^{1/4})`: `G(s) = ζ(s)²/s − P(s)` for `Re s > 1/4`, `Im s ≠ 0`. -/
theorem G_eq_of_im_ne_zero (h : QuarterBigO) {s : ℂ} (hs : 1 / 4 < s.re) (him : s.im ≠ 0) :
    G s = riemannZeta s ^ 2 / s - P s := by
  rcases lt_or_gt_of_ne him with hneg | hpos
  · set U : Set ℂ := {z | 1 / 4 < z.re} ∩ {z | z.im < 0}
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hUc : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)
    refine G_eqOn_of_convex h hUo hUc (fun z hz => ⟨hz.1, fun h1 => ?_⟩)
      (z₀ := 2 - I) ⟨by simp; norm_num, by simp⟩ (by simp) ⟨hs, hneg⟩
    have := hz.2; rw [h1] at this; simp at this
  · set U : Set ℂ := {z | 1 / 4 < z.re} ∩ {z | 0 < z.im}
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
    have hUc : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)
    refine G_eqOn_of_convex h hUo hUc (fun z hz => ⟨hz.1, fun h1 => ?_⟩)
      (z₀ := 2 + I) ⟨by simp; norm_num, by simp⟩ (by simp) ⟨hs, hpos⟩
    have := hz.2; rw [h1] at this; simp at this

end DirichletDivisorProblem.HardyD1
