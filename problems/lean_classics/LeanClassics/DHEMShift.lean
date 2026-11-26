import LeanClassics.DHEMZetaTail
import Mathlib.Analysis.MellinTransform

/-!
# Euler–Maclaurin for `∑_{m ≥ M} (5m + a)^(-s)` to order 5

For `0 ≤ a`, `1 ≤ M` and `F(x) = (5x + a)^(-s)` (so `F⁽ᵏ⁾ = shF s a k`):

* `em_shift_window` (any `s`, any window `M ≤ K`):
  `∑_{M ≤ m < K} F(m) = ∫_M^K F − (F K − F M)/2 + (F' K − F' M)/12 − (F''' K − F''' M)/720 + (∫_M^K B̃₅ F⁽⁵⁾)/120`
  (the `B₂/2!` and `B₄/4!` terms; `B₃ = B₅ = 0`).
* `em_shift_tail` (`1 < Re s`): `∑'_{m} F(M + m) = shTail s a M`, where
  `shTail = (5M+a)^(1−s)/(5(s−1)) + F(M)/2 − F'(M)/12 + F'''(M)/720 + shRem/120` and
  `shRem s a M = ∫_M^∞ B̃₅(x) F⁽⁵⁾(x) dx`.
* `differentiableAt_shRem` : `shRem` is complex-differentiable on `−4 < Re s` (through Mathlib's Mellin transform).
* `norm_shRem_le` (`−4 < Re s`):
  `‖shRem‖ ≤ (7/96) · 3125 |s||s+1||s+2||s+3||s+4| · (5M+a)^(−(Re s + 4)) / (5 (Re s + 4))`.
-/

open MeasureTheory intervalIntegral Set Filter Topology Complex Asymptotics
open scoped Real

namespace LeanClassics.DavenportHeilbronn.EM

/-! ## Bernoulli values and the order-5 saw -/

lemma bernoulli_two_eq : bernoulli 2 = 1 / 6 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]

lemma bernoulli_three_eq : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)

lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

lemma bernoulli_five_eq : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)

lemma bernoulliFun_five (y : ℝ) :
    bernoulliFun 5 y = y ^ 5 - (5 / 2) * y ^ 4 + (5 / 3) * y ^ 3 - (1 / 6) * y := by
  simp only [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [bernoulli_three_eq, bernoulli_four_eq, bernoulli_five_eq, bernoulli_one, Nat.choose]
  ring

/-- `|B̃₅| ≤ 7/96`: on `[0,1)`, `B₅(y) = u (y − 1/2) (u + 1/3)` with `u = y(1−y) ∈ [0, 1/4]`. -/
lemma abs_sawBernoulli_five_le (x : ℝ) : |sawBernoulli 5 x| ≤ 7 / 96 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  set y := Int.fract x
  rw [sawBernoulli, bernoulliFun_five]
  set u := y * (1 - y) with hu
  have hu0 : 0 ≤ u := mul_nonneg h0 (by linarith)
  have hu1 : u ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hy : |y - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hfac : y ^ 5 - (5 / 2) * y ^ 4 + (5 / 3) * y ^ 3 - (1 / 6) * y = u * (y - 1 / 2) * (u + 1 / 3) := by
    rw [hu]; ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u + 1 / 3)]
  calc u * |y - 1 / 2| * (u + 1 / 3) ≤ (1 / 4) * (1 / 2) * (1 / 4 + 1 / 3) := by
        apply mul_le_mul (mul_le_mul hu1 hy (abs_nonneg _) (by norm_num)) (by linarith)
          (by linarith) (by norm_num)
    _ = 7 / 96 := by norm_num

/-! ## Derivatives of `(5x + a)^(-s)` -/

/-- `shCoeff s k = (−s)(−s−1)⋯(−s−k+1) · 5ᵏ`. -/
noncomputable def shCoeff (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => shCoeff s k * (-(s + k) * 5)

lemma shCoeff_succ (s : ℂ) (k : ℕ) : shCoeff s (k + 1) = shCoeff s k * (-(s + k) * 5) := rfl

lemma shCoeff_one (s : ℂ) : shCoeff s 1 = -5 * s := by
  simp [shCoeff]; ring

lemma shCoeff_three (s : ℂ) : shCoeff s 3 = -125 * (s * (s + 1) * (s + 2)) := by
  simp [shCoeff]; ring

lemma shCoeff_five (s : ℂ) :
    shCoeff s 5 = -3125 * (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) := by
  simp [shCoeff]; ring

lemma differentiable_shCoeff (k : ℕ) : Differentiable ℂ (fun s => shCoeff s k) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih =>
    simp only [shCoeff_succ]
    exact ih.mul ((differentiable_id.add_const _).neg.mul_const _)

/-- `shF s a k x = shCoeff s k · (5x + a)^(−s−k)`, the `k`-th derivative of `x ↦ (5x + a)^(−s)`. -/
noncomputable def shF (s : ℂ) (a : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  shCoeff s k * ((5 * x + a : ℝ) : ℂ) ^ (-s - k)

lemma hasDerivAt_base_cpow (c : ℂ) {a x : ℝ} (hx : 0 < 5 * x + a) :
    HasDerivAt (fun y : ℝ => ((5 * y + a : ℝ) : ℂ) ^ c)
      (c * ((5 * x + a : ℝ) : ℂ) ^ (c - 1) * 5) x := by
  have hb : HasDerivAt (fun z : ℂ => 5 * z + (a : ℂ)) 5 (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul (5 : ℂ)).add_const (a : ℂ)
  have hcast : (5 * (x : ℂ) + (a : ℂ)) = ((5 * x + a : ℝ) : ℂ) := by push_cast; ring
  have hslit : (5 * (x : ℂ) + (a : ℂ)) ∈ slitPlane := by
    rw [hcast]; exact ofReal_mem_slitPlane.2 hx
  have h := (hb.cpow_const (c := c) hslit).comp_ofReal
  rw [hcast] at h
  convert h using 1
  funext y; push_cast; ring_nf

lemma hasDerivAt_shF (s : ℂ) {a : ℝ} (k : ℕ) {x : ℝ} (hx : 0 < 5 * x + a) :
    HasDerivAt (shF s a k) (shF s a (k + 1) x) x := by
  have h := (hasDerivAt_base_cpow (-s - k) hx).const_mul (shCoeff s k)
  rw [show shF s a k = fun y : ℝ => shCoeff s k * ((5 * y + a : ℝ) : ℂ) ^ (-s - k) from rfl]
  convert h using 1
  simp only [shF, shCoeff_succ]
  rw [show (-s - ((k + 1 : ℕ) : ℂ)) = -s - k - 1 by push_cast; ring]
  ring

lemma norm_shF {s : ℂ} {a : ℝ} (k : ℕ) {x : ℝ} (hx : 0 < 5 * x + a) :
    ‖shF s a k x‖ = ‖shCoeff s k‖ * (5 * x + a) ^ (-s.re - k) := by
  rw [shF, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-! ## The finite window, order 5 -/

private lemma pos_of_mem {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : (M : ℝ) ≤ x) :
    0 < 5 * x + a := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- **The shifted Euler–Maclaurin formula on a finite window, order 5.** -/
theorem em_shift_window (s : ℂ) {a : ℝ} (ha : 0 ≤ a) {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) :
    (∑ m ∈ Finset.Ico M K, shF s a 0 m)
      = (∫ x in (M : ℝ)..K, shF s a 0 x) - (shF s a 0 K - shF s a 0 M) / 2
        + (shF s a 1 K - shF s a 1 M) / 12 - (shF s a 3 K - shF s a 3 M) / 720
        + (∫ x in (M : ℝ)..K, (sawBernoulli 5 x : ℂ) * shF s a 5 x) / 120 := by
  have hd : ∀ k, ∀ x ∈ Icc (M : ℝ) K, HasDerivAt (shF s a k) (shF s a (k + 1) x) x :=
    fun k x hx => hasDerivAt_shF s k (pos_of_mem ha hM hx.1)
  have hi : ∀ k, ∀ j ∈ Finset.Ico M K, IntervalIntegrable (shF s a k) volume (j : ℝ) (j + 1) := by
    intro k j hj
    rw [Finset.mem_Ico] at hj
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hjM : (M : ℝ) ≤ j := by exact_mod_cast hj.1
    rw [uIcc_of_le (by linarith)] at hx
    exact (hasDerivAt_shF s k (pos_of_mem ha hM (le_trans hjM hx.1))).continuousAt.continuousWithinAt
  have h0 : (∑ m ∈ Finset.Ico M K, shF s a 0 m)
      = (∫ x in (M : ℝ)..K, shF s a 0 x) - (shF s a 0 K - shF s a 0 M) / 2
        + ∫ x in (M : ℝ)..K, (sawBernoulli 1 x : ℂ) * shF s a 1 x :=
    euler_maclaurin_one_window_cpow M K hMK (hd 0) (hi 1)
  have h1 : (∫ x in (M : ℝ)..K, (sawBernoulli 1 x : ℂ) * shF s a 1 x)
      = (bernoulliFun 2 0 : ℂ) * (shF s a 1 K - shF s a 1 M) / 2
        - (∫ x in (M : ℝ)..K, (sawBernoulli 2 x : ℂ) * shF s a 2 x) / 2 := by
    have := em_saw_step_window_cpow (k := 1) le_rfl M K hMK _ _ (hd 1) (hi 2)
    norm_num at this ⊢; exact this
  have h2 : (∫ x in (M : ℝ)..K, (sawBernoulli 2 x : ℂ) * shF s a 2 x)
      = (bernoulliFun 3 0 : ℂ) * (shF s a 2 K - shF s a 2 M) / 3
        - (∫ x in (M : ℝ)..K, (sawBernoulli 3 x : ℂ) * shF s a 3 x) / 3 := by
    have := em_saw_step_window_cpow (k := 2) (by norm_num) M K hMK _ _ (hd 2) (hi 3)
    norm_num at this ⊢; exact this
  have h3 : (∫ x in (M : ℝ)..K, (sawBernoulli 3 x : ℂ) * shF s a 3 x)
      = (bernoulliFun 4 0 : ℂ) * (shF s a 3 K - shF s a 3 M) / 4
        - (∫ x in (M : ℝ)..K, (sawBernoulli 4 x : ℂ) * shF s a 4 x) / 4 := by
    have := em_saw_step_window_cpow (k := 3) (by norm_num) M K hMK _ _ (hd 3) (hi 4)
    norm_num at this ⊢; exact this
  have h4 : (∫ x in (M : ℝ)..K, (sawBernoulli 4 x : ℂ) * shF s a 4 x)
      = (bernoulliFun 5 0 : ℂ) * (shF s a 4 K - shF s a 4 M) / 5
        - (∫ x in (M : ℝ)..K, (sawBernoulli 5 x : ℂ) * shF s a 5 x) / 5 := by
    have := em_saw_step_window_cpow (k := 4) (by norm_num) M K hMK _ _ (hd 4) (hi 5)
    norm_num at this ⊢; exact this
  rw [h0, h1, h2, h3, h4]
  simp only [bernoulliFun_eval_zero, bernoulli_two_eq, bernoulli_three_eq, bernoulli_four_eq,
    bernoulli_five_eq]
  push_cast
  ring

/-! ## Integrability and limits -/

private lemma rpow_neg_anti {y z b : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hb : 0 ≤ b) :
    z ^ (-b) ≤ y ^ (-b) := by
  rw [Real.rpow_neg hy.le, Real.rpow_neg (hy.le.trans hyz)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hy b) (Real.rpow_le_rpow hy.le hyz hb)

private lemma aesm_shF (s : ℂ) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    AEStronglyMeasurable (shF s a k) (volume.restrict (Ioi (M : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
  exact (hasDerivAt_shF s k (pos_of_mem ha hM (le_of_lt hx))).continuousAt.continuousWithinAt

private lemma aesm_base_rpow {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) (p : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (5 * x + a) ^ p) (volume.restrict (Ioi (M : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
  exact (ContinuousAt.rpow_const (f := fun y : ℝ => 5 * y + a) (by fun_prop)
    (Or.inl (pos_of_mem ha hM (le_of_lt hx)).ne')).continuousWithinAt

/-- `(5x+a)^(−b)` is integrable on `(M, ∞)` for `1 < b`. -/
lemma integrableOn_base_rpow {b : ℝ} (hb : 1 < b) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    IntegrableOn (fun x : ℝ => (5 * x + a) ^ (-b)) (Ioi (M : ℝ)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -b) (by linarith) hM0)
    (aesm_base_rpow ha hM _) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hM0.trans hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (pos_of_mem ha hM (le_of_lt hx)).le _)]
  exact rpow_neg_anti hx0 (by linarith) (by linarith)

/-- A bounded measurable kernel times `F⁽ᵏ⁾` is integrable on `(M, ∞)` when `1 < Re s + k`. -/
lemma integrableOn_kernel_shF {s : ℂ} {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) {k : ℕ}
    (hk : 1 < s.re + k) {K : ℝ → ℂ} (hKm : AEStronglyMeasurable K (volume.restrict (Ioi (M : ℝ))))
    {B : ℝ} (hB : ∀ x, ‖K x‖ ≤ B) :
    IntegrableOn (fun x => K x * shF s a k x) (Ioi (M : ℝ)) := by
  have hg := (integrableOn_base_rpow hk ha hM).const_mul (B * ‖shCoeff s k‖)
  refine Integrable.mono' hg (hKm.mul (aesm_shF s ha hM k)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hpos := pos_of_mem ha hM (le_of_lt hx)
  rw [norm_mul, norm_shF k hpos, ← mul_assoc, show -s.re - (k : ℝ) = -(s.re + k) by ring]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  gcongr
  exact hB x

private lemma tendsto_base_atTop (a : ℝ) : Tendsto (fun x : ℝ => 5 * x + a) atTop atTop :=
  tendsto_atTop_add_const_right _ a (tendsto_id.const_mul_atTop (by norm_num))

lemma tendsto_shF_atTop {s : ℂ} (a : ℝ) {k : ℕ} (hk : 0 < s.re + k) :
    Tendsto (fun x : ℝ => shF s a k x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hev : (fun x : ℝ => ‖shF s a k x‖) =ᶠ[atTop]
      (fun x : ℝ => ‖shCoeff s k‖ * (5 * x + a) ^ (-(s.re + k))) := by
    filter_upwards [(tendsto_base_atTop a).eventually_gt_atTop 0] with x hx
    rw [norm_shF k hx, show -s.re - (k : ℝ) = -(s.re + k) by ring]
  refine Tendsto.congr' hev.symm ?_
  simpa using ((tendsto_rpow_neg_atTop hk).comp (tendsto_base_atTop a)).const_mul ‖shCoeff s k‖

private lemma integrableOn_shF_zero {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    IntegrableOn (shF s a 0) (Ioi (M : ℝ)) := by
  have := integrableOn_kernel_shF ha hM (k := 0) (by simpa using hs)
    (K := fun _ => (1 : ℂ)) aestronglyMeasurable_const (B := 1) (fun _ => by simp)
  simpa using this

/-- `∫_M^∞ (5x+a)^(−s) dx = (5M+a)^(1−s) / (5(s−1))` for `1 < Re s`. -/
lemma integral_Ioi_shF_zero {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    ∫ x in Ioi (M : ℝ), shF s a 0 x = ((5 * M + a : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.2 hs1
  set G : ℝ → ℂ := fun x => ((5 * x + a : ℝ) : ℂ) ^ (1 - s) / (5 * (1 - s)) with hG
  have hderiv : ∀ x : ℝ, 0 < 5 * x + a → HasDerivAt G (shF s a 0 x) x := by
    intro x hx
    have h := (hasDerivAt_base_cpow (1 - s) hx).div_const (5 * (1 - s))
    convert h using 1
    rw [shF, shCoeff, show (1 - s - 1 : ℂ) = -s - ((0 : ℕ) : ℂ) by push_cast; ring]
    field_simp
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h := tendsto_shF_atTop (s := s - 1) a (k := 0) (by simp; linarith)
    have h' := h.div_const (5 * (1 - s))
    rw [zero_div] at h'
    refine h'.congr (fun x => ?_)
    simp only [hG, shF, shCoeff, one_mul]
    congr 2; push_cast; ring
  have hM5 := pos_of_mem ha hM (le_refl (M : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv M hM5).continuousAt.continuousWithinAt
    (fun x hx => hderiv x (pos_of_mem ha hM (le_of_lt hx))) (integrableOn_shF_zero hs ha hM) hlim]
  simp only [hG, zero_sub]
  field_simp
  ring

/-! ## The tail on `1 < Re s` -/

/-- The order-5 Euler–Maclaurin remainder `∫_M^∞ B̃₅(x) F⁽⁵⁾(x) dx`. -/
noncomputable def shRem (s : ℂ) (a : ℝ) (M : ℕ) : ℂ :=
  ∫ x in Ioi (M : ℝ), (sawBernoulli 5 x : ℂ) * shF s a 5 x

/-- The closed form of `∑_{m ≥ M} (5m + a)^(−s)`. -/
noncomputable def shTail (s : ℂ) (a : ℝ) (M : ℕ) : ℂ :=
  ((5 * M + a : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s a 0 M / 2 - shF s a 1 M / 12
    + shF s a 3 M / 720 + shRem s a M / 120

private lemma aesm_saw (j : ℕ) (M : ℕ) :
    AEStronglyMeasurable (fun x : ℝ => (sawBernoulli j x : ℂ)) (volume.restrict (Ioi (M : ℝ))) :=
  (Complex.measurable_ofReal.comp (sawBernoulli_measurable j)).aestronglyMeasurable

lemma integrableOn_shRem {s : ℂ} (hs : -4 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    IntegrableOn (fun x => (sawBernoulli 5 x : ℂ) * shF s a 5 x) (Ioi (M : ℝ)) :=
  integrableOn_kernel_shF ha hM (by push_cast; linarith) (aesm_saw 5 M) (B := 7 / 96)
    (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_sawBernoulli_five_le x)

/-- **The shifted Euler–Maclaurin tail, `1 < Re s`:** `∑_{m ≥ M} (5m + a)^(−s) = shTail s a M`. -/
theorem em_shift_tail {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    ∑' m : ℕ, shF s a 0 ((M + m : ℕ) : ℝ) = shTail s a M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsum : Summable (fun m : ℕ => shF s a 0 ((M + m : ℕ) : ℝ)) := by
    have hg : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-s.re)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
    refine Summable.of_norm_bounded hg (fun m => ?_)
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hpos : 0 < 5 * ((M + m : ℕ) : ℝ) + a := by push_cast; linarith
    rw [norm_shF 0 hpos]
    simp only [shCoeff, norm_one, one_mul, Nat.cast_zero, sub_zero]
    exact rpow_neg_anti (by positivity) (by push_cast; linarith) (by linarith)
  have hLHS := hsum.hasSum.tendsto_sum_nat
  have hK : Tendsto (fun N : ℕ => ((N + M : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)
  have hEq : ∀ N : ℕ, (∑ m ∈ Finset.range N, shF s a 0 ((M + m : ℕ) : ℝ))
      = (∫ x in (M : ℝ)..((N + M : ℕ) : ℝ), shF s a 0 x)
        - (shF s a 0 ((N + M : ℕ) : ℝ) - shF s a 0 M) / 2
        + (shF s a 1 ((N + M : ℕ) : ℝ) - shF s a 1 M) / 12
        - (shF s a 3 ((N + M : ℕ) : ℝ) - shF s a 3 M) / 720
        + (∫ x in (M : ℝ)..((N + M : ℕ) : ℝ), (sawBernoulli 5 x : ℂ) * shF s a 5 x) / 120 := by
    intro N
    rw [← em_shift_window s ha hM (by omega : M ≤ N + M), Finset.sum_Ico_eq_sum_range,
      show N + M - M = N by omega]
  have hI := intervalIntegral_tendsto_integral_Ioi (M : ℝ) (integrableOn_shF_zero hs ha hM) hK
  have hR := intervalIntegral_tendsto_integral_Ioi (M : ℝ) (integrableOn_shRem (by linarith) ha hM) hK
  have h0 := (tendsto_shF_atTop (s := s) a (k := 0) (by simp; linarith)).comp hK
  have h1 := (tendsto_shF_atTop (s := s) a (k := 1) (by simp; linarith)).comp hK
  have h3 := (tendsto_shF_atTop (s := s) a (k := 3) (by simp; linarith)).comp hK
  have hRHS := ((((hI.sub ((h0.sub_const (shF s a 0 M)).div_const 2)).add
    ((h1.sub_const (shF s a 1 M)).div_const 12)).sub ((h3.sub_const (shF s a 3 M)).div_const 720)).add
    (hR.div_const 120))
  have hlim := tendsto_nhds_unique (hLHS.congr hEq) hRHS
  rw [hlim, shTail, shRem, ← integral_Ioi_shF_zero hs ha hM]
  ring

/-! ## Analytic continuation of the remainder to `−4 < Re s` -/

/-- `∫_M^∞ g(5x + a) dx = 5⁻¹ ∫_{5M+a}^∞ g`. -/
lemma integral_Ioi_affine (g : ℝ → ℂ) (a M : ℝ) :
    ∫ x in Ioi M, g (5 * x + a) = (5 : ℂ)⁻¹ * ∫ t in Ioi (5 * M + a), g t := by
  have h1 := integral_comp_mul_left_Ioi (fun y => g (y + a)) M (by norm_num : (0 : ℝ) < 5)
  have h2 : ∫ y in Ioi (5 * M), g (y + a) = ∫ t in Ioi (5 * M + a), g t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have : (Ioi (5 * M)).indicator (fun y => g (y + a))
        = fun y => (Ioi (5 * M + a)).indicator g (y + a) := by
      ext y
      simp only [Set.indicator, Set.mem_Ioi]
      split_ifs with h h' h' <;> first | rfl | (exfalso; linarith)
    rw [this]
    exact integral_add_right_eq_self _ _
  rw [h1, h2, Complex.real_smul]
  push_cast; ring

/-- The kernel `∫_M^∞ B̃₅(x) (5x + a)^(−w) dx`. -/
noncomputable def shKer (a : ℝ) (M : ℕ) (w : ℂ) : ℂ :=
  ∫ x in Ioi (M : ℝ), (sawBernoulli 5 x : ℂ) * ((5 * x + a : ℝ) : ℂ) ^ (-w)

/-- The function whose Mellin transform is `5 · shKer`. -/
noncomputable def shKerFun (a : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  (Ioi (5 * (M : ℝ) + a)).indicator (fun t => (sawBernoulli 5 ((t - a) / 5) : ℂ)) t

lemma shKer_eq_mellin {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) (w : ℂ) :
    shKer a M w = (5 : ℂ)⁻¹ * mellin (shKerFun a M) (1 - w) := by
  set g : ℝ → ℂ := fun t => (sawBernoulli 5 ((t - a) / 5) : ℂ) * ((t : ℝ) : ℂ) ^ (-w) with hg
  have hT : (0 : ℝ) < 5 * M + a := pos_of_mem ha hM le_rfl
  have h1 : shKer a M w = ∫ x in Ioi (M : ℝ), g (5 * x + a) := by
    rw [shKer]; congr 1; funext x
    simp only [hg]; rw [show (5 * x + a - a) / 5 = x by ring]
  rw [h1, integral_Ioi_affine]
  congr 1
  rw [mellin]
  have h2 : ∀ t : ℝ, ((t : ℂ) ^ (1 - w - 1)) • shKerFun a M t
      = (Ioi (5 * (M : ℝ) + a)).indicator g t := by
    intro t
    by_cases ht : t ∈ Ioi (5 * (M : ℝ) + a)
    · simp only [shKerFun, Set.indicator_of_mem ht, hg, smul_eq_mul]
      rw [show (1 - w - 1 : ℂ) = -w by ring]; ring
    · simp [shKerFun, Set.indicator_of_notMem ht]
  simp_rw [h2]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hT.le)]

lemma differentiableAt_shKer {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 1 < w.re) :
    DifferentiableAt ℂ (shKer a M) w := by
  have hT : (0 : ℝ) < 5 * M + a := pos_of_mem ha hM le_rfl
  have hmeas : Measurable (shKerFun a M) :=
    (Complex.measurable_ofReal.comp ((sawBernoulli_measurable 5).comp
      ((measurable_id.sub_const a).div_const 5))).indicator measurableSet_Ioi
  have hbd : ∀ t, ‖shKerFun a M t‖ ≤ 7 / 96 := by
    intro t
    by_cases ht : t ∈ Ioi (5 * (M : ℝ) + a)
    · simp only [shKerFun, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sawBernoulli_five_le _
    · norm_num [shKerFun, Set.indicator_of_notMem ht]
  have hloc : LocallyIntegrableOn (shKerFun a M) (Ioi 0) :=
    (locallyIntegrable_iff.2 fun k hk =>
      Measure.integrableOn_of_bounded hk.measure_lt_top.ne hmeas.aestronglyMeasurable
        (Eventually.of_forall hbd)).locallyIntegrableOn _
  have htop : shKerFun a M =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) :=
    IsBigO.of_bound (7 / 96) (Eventually.of_forall fun t => by
      simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hbd t)
  have hbot : shKerFun a M =O[𝓝[>] 0] (fun t : ℝ => t ^ (-((1 - w).re - 1))) := by
    have hz : shKerFun a M =ᶠ[𝓝[>] 0] (fun _ => (0 : ℂ)) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t ht
      simp [shKerFun, Set.indicator_of_notMem (show t ∉ Ioi (5 * (M : ℝ) + a) from
        fun h => lt_asymm (Set.mem_Iio.1 ht) h)]
    exact (isBigO_zero _ _).congr' hz.symm EventuallyEq.rfl
  have hm : DifferentiableAt ℂ (mellin (shKerFun a M)) (1 - w) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; linarith) hbot (by linarith)
  have hfun : shKer a M = fun w => (5 : ℂ)⁻¹ * mellin (shKerFun a M) (1 - w) :=
    funext (shKer_eq_mellin ha hM)
  rw [hfun]
  exact (hm.comp w ((differentiableAt_const _).sub differentiableAt_id)).const_mul _

lemma shRem_eq (s : ℂ) (a : ℝ) (M : ℕ) : shRem s a M = shCoeff s 5 * shKer a M (s + 5) := by
  rw [shRem, shKer, ← MeasureTheory.integral_const_mul]
  congr 1; funext x
  rw [shF, show (-s - ((5 : ℕ) : ℂ)) = -(s + 5) by push_cast; ring]
  ring

/-- **The remainder is analytic on `−4 < Re s`.** -/
theorem differentiableAt_shRem {s : ℂ} (hs : -4 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    DifferentiableAt ℂ (fun s => shRem s a M) s := by
  simp_rw [shRem_eq]
  exact (differentiable_shCoeff 5 s).mul
    ((differentiableAt_shKer ha hM (by simp; linarith)).comp s (differentiableAt_id.add_const 5))

/-! ## The explicit remainder bound -/

/-- `∫_M^∞ (5x+a)^(−b) dx = (5M+a)^(−(b−1)) / (5(b−1))` for `1 < b`. -/
lemma integral_Ioi_base_rpow {b : ℝ} (hb : 1 < b) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    ∫ x in Ioi (M : ℝ), (5 * x + a) ^ (-b) = (5 * M + a) ^ (-(b - 1)) / (5 * (b - 1)) := by
  set G : ℝ → ℝ := fun x => -((5 * x + a) ^ (-(b - 1)) / (5 * (b - 1))) with hG
  have hb1 : (b - 1) ≠ 0 := by linarith
  have hderiv : ∀ x : ℝ, 0 < 5 * x + a → HasDerivAt G ((5 * x + a) ^ (-b)) x := by
    intro x hx
    have hl : HasDerivAt (fun y : ℝ => 5 * y + a) 5 x := by
      simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).add_const a
    have h := ((hl.rpow_const (p := -(b - 1)) (Or.inl hx.ne')).div_const (5 * (b - 1))).neg
    convert h using 1
    rw [show -(b - 1) - 1 = -b by ring]
    field_simp
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < b - 1)).comp
      (tendsto_base_atTop a)).div_const (5 * (b - 1))
    simpa [hG] using h.neg
  have hM5 := pos_of_mem ha hM (le_refl (M : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv M hM5).continuousAt.continuousWithinAt
    (fun x hx => hderiv x (pos_of_mem ha hM (le_of_lt hx))) (integrableOn_base_rpow hb ha hM) hlim]
  simp [hG]

lemma norm_shCoeff_five (s : ℂ) :
    ‖shCoeff s 5‖ = 3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) := by
  rw [shCoeff_five, norm_mul, norm_neg]
  simp only [norm_mul]
  norm_num

/-- **Explicit bound for the order-5 remainder**, `−4 < Re s`:
`‖shRem s a M‖ ≤ (7/96) · 3125 |s||s+1||s+2||s+3||s+4| · (5M+a)^(−(Re s + 4)) / (5 (Re s + 4))`. -/
theorem norm_shRem_le {s : ℂ} (hs : -4 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    ‖shRem s a M‖ ≤ 7 / 96 * (3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖))
      * ((5 * M + a) ^ (-(s.re + 4)) / (5 * (s.re + 4))) := by
  have hint := integral_Ioi_base_rpow (b := s.re + 5) (by linarith) ha hM
  rw [show s.re + 5 - 1 = s.re + 4 by ring] at hint
  rw [← norm_shCoeff_five, ← hint, ← MeasureTheory.integral_const_mul, shRem]
  refine norm_integral_le_of_norm_le ((integrableOn_base_rpow (by linarith) ha hM).const_mul _) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hpos := pos_of_mem ha hM (le_of_lt hx)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_shF 5 hpos,
    show -s.re - ((5 : ℕ) : ℝ) = -(s.re + 5) by push_cast; ring, ← mul_assoc]
  gcongr
  exact abs_sawBernoulli_five_le x

end LeanClassics.DavenportHeilbronn.EM
