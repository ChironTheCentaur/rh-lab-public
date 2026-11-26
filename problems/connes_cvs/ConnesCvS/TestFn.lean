import ConnesCvS.SineForm

/-!
# Chain step L1b, part 1: the Weil test function `k = (h·1) ⋆ (g·1)` is `C²` with compact support

`cut L f = f · 1_{[−L/2, L/2]}`. For continuous `p` and `q` with `q, q' = 0` at `±L/2`, the convolution
`x ↦ ∫ cut L p (s) · cut L q (x − s) ds` is differentiable with derivative the same convolution with `q'`
(`hasDerivAt_conv`): the cut `q` is Lipschitz and differentiable off `{±L/2}`, enough for differentiation under
the integral. Two steps give `C²` (`contDiff_two_conv`), the second derivative being continuous because each
such convolution is an integral of a continuous integrand between continuous limits (`continuous_conv`).
-/

open Real intervalIntegral MeasureTheory Set Finset

namespace ConnesCvS.TestFn

open SineForm

/-- `∫ cut L p (s) · cut L q (x − s) ds`. -/
noncomputable def conv (L : ℝ) (p q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s, cut L p s * cut L q (x - s)

/-- The clamp to `[−L/2, L/2]`. -/
noncomputable def clamp (L y : ℝ) : ℝ := max (-(L / 2)) (min (L / 2) y)

lemma cut_eq_comp_clamp {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ} (h1 : q (-(L / 2)) = 0) (h2 : q (L / 2) = 0) :
    cut L q = q ∘ clamp L := by
  funext y
  simp only [Function.comp, clamp]
  by_cases hy : y ∈ Icc (-(L / 2)) (L / 2)
  · rw [cut_of_mem hy, min_eq_right hy.2, max_eq_right hy.1]
  · rw [cut_of_notMem hy]
    rcases not_and_or.1 hy with h | h
    · push_neg at h
      rw [min_eq_right (by linarith), max_eq_left h.le, h1]
    · push_neg at h
      rw [min_eq_left h.le, max_eq_right (by linarith), h2]

lemma continuous_cut {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ} (hq : Continuous q) (h1 : q (-(L / 2)) = 0)
    (h2 : q (L / 2) = 0) : Continuous (cut L q) := by
  rw [cut_eq_comp_clamp hL h1 h2]
  unfold clamp
  fun_prop

/-- Off the two end points, `cut L q` is differentiable with derivative `cut L q'`. -/
lemma hasDerivAt_cut {L : ℝ} {q q1 : ℝ → ℝ} (hq : ∀ y, HasDerivAt q (q1 y) y) {y : ℝ}
    (hy1 : y ≠ -(L / 2)) (hy2 : y ≠ L / 2) : HasDerivAt (cut L q) (cut L q1 y) y := by
  by_cases hin : y ∈ Ioo (-(L / 2)) (L / 2)
  · rw [cut_of_mem (Ioo_subset_Icc_self hin)]
    refine (hq y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hin] with z hz
    exact cut_of_mem (Ioo_subset_Icc_self hz)
  · have hout : y ∉ Icc (-(L / 2)) (L / 2) := by
      intro h
      exact hin ⟨lt_of_le_of_ne h.1 (Ne.symm hy1), lt_of_le_of_ne h.2 hy2⟩
    rw [cut_of_notMem hout]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hout] with z hz
    exact cut_of_notMem hz

lemma measurable_cut' {L : ℝ} {q : ℝ → ℝ} (hq : Continuous q) : Measurable (cut L q) := measurable_cut hq

/-- `cut L q` is Lipschitz when `q` vanishes at the end points and `|cut L q'| ≤ M`. -/
lemma dist_cut_le {L : ℝ} (hL : 0 < L) {q q1 : ℝ → ℝ} (hq : ∀ y, HasDerivAt q (q1 y) y) (hq1 : Continuous q1)
    (h1 : q (-(L / 2)) = 0) (h2 : q (L / 2) = 0) {M : ℝ} (hM : ∀ y, |cut L q1 y| ≤ M) (a b : ℝ) :
    |cut L q b - cut L q a| ≤ M * |b - a| := by
  have hc : Continuous q := continuous_iff_continuousAt.2 fun y => (hq y).continuousAt
  have hfin : ({-(L / 2), L / 2} : Set ℝ).Countable := (Set.toFinite _).countable
  have hftc := integral_eq_of_hasDerivAt_off_countable (cut L q) (cut L q1) (a := a) (b := b) hfin
    (continuous_cut hL hc h1 h2).continuousOn
    (fun y hy => hasDerivAt_cut hq (fun h => hy.2 (by simp [h])) (fun h => hy.2 (by simp [h])))
    ((integrable_cut hq1).intervalIntegrable)
  rw [← hftc]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := cut L q1) (C := M)
    (fun y _ => by rw [Real.norm_eq_abs]; exact hM y)
  rw [Real.norm_eq_abs] at this
  linarith [abs_sub_comm a b]

/-- **Differentiation under the integral.** `p` continuous; `q` differentiable with continuous derivative `q1`,
`q = 0` at `±L/2`. Then `conv L p q` has derivative `conv L p q1`. -/
theorem hasDerivAt_conv {L : ℝ} (hL : 0 < L) {p q q1 : ℝ → ℝ} (hp : Continuous p)
    (hq : ∀ y, HasDerivAt q (q1 y) y) (hq1 : Continuous q1) (h1 : q (-(L / 2)) = 0) (h2 : q (L / 2) = 0)
    (x₀ : ℝ) : HasDerivAt (conv L p q) (conv L p q1 x₀) x₀ := by
  have hc : Continuous q := continuous_iff_continuousAt.2 fun y => (hq y).continuousAt
  obtain ⟨M, hM0, hM⟩ := cut_bound (L := L) hq1
  obtain ⟨P, hP0, hP⟩ := cut_bound (L := L) hp
  have hmeas : ∀ x, AEStronglyMeasurable (fun s => cut L p s * cut L q (x - s)) volume := fun x =>
    ((measurable_cut hp).mul ((measurable_cut hc).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  obtain ⟨Q, hQ0, hQ⟩ := cut_bound (L := L) hc
  have hsh : ∀ x, Measurable (fun s => cut L q (x - s)) := fun x =>
    (measurable_cut hc).comp (measurable_const.sub measurable_id)
  have hint : Integrable (fun s => cut L p s * cut L q (x₀ - s)) :=
    (integrable_cut hp).mul_bdd (c := Q) (hsh x₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hQ _)
  have hF' : AEStronglyMeasurable (fun s => cut L p s * cut L q1 (x₀ - s)) volume :=
    ((measurable_cut hp).mul ((measurable_cut hq1).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hbound : Integrable (fun s => |cut L p s| * M) := ((integrable_cut hp).abs).mul_const M
  have hlip : ∀ᵐ s ∂volume, LipschitzOnWith (Real.nnabs (|cut L p s| * M))
      (fun x => cut L p s * cut L q (x - s)) univ := by
    refine Filter.Eventually.of_forall fun s => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    have := dist_cut_le hL hq hq1 h1 h2 hM (y - s) (x - s)
    calc |cut L p s| * |cut L q (x - s) - cut L q (y - s)| ≤ |cut L p s| * (M * |x - s - (y - s)|) := by
          gcongr
      _ = |cut L p s| * M * |x - y| := by rw [sub_sub_sub_cancel_right]; ring
  have hdiff : ∀ᵐ s ∂volume, HasDerivAt (fun x => cut L p s * cut L q (x - s))
      (cut L p s * cut L q1 (x₀ - s)) x₀ := by
    have h0 : volume ({x₀ + L / 2, x₀ - L / 2} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
    have e1 : x₀ - s ≠ -(L / 2) := fun h => hs (by
      simp only [mem_insert_iff, mem_singleton_iff]; first | (left; linarith) | (right; linarith))
    have e2 : x₀ - s ≠ L / 2 := fun h => hs (by
      simp only [mem_insert_iff, mem_singleton_iff]; first | (left; linarith) | (right; linarith))
    have := (hasDerivAt_cut hq e1 e2).comp x₀ ((hasDerivAt_id x₀).sub_const s)
    simpa using this.const_mul (cut L p s)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem
    (Filter.Eventually.of_forall hmeas) hint hF' hlip hbound hdiff).2

/-- The convolution as an integral of a continuous integrand between `lo = max(−L/2, x − L/2)` and
`max lo (min(L/2, x + L/2))`. -/
lemma conv_eq {L : ℝ} (p q : ℝ → ℝ) (x : ℝ) :
    conv L p q x = ∫ s in (max (-(L / 2)) (x - L / 2))..(max (max (-(L / 2)) (x - L / 2))
      (min (L / 2) (x + L / 2))), p s * q (x - s) := by
  set lo := max (-(L / 2)) (x - L / 2)
  set hi := min (L / 2) (x + L / 2)
  have hpt : (fun s => cut L p s * cut L q (x - s)) = (Icc lo hi).indicator (fun s => p s * q (x - s)) := by
    funext s
    by_cases hs : s ∈ Icc lo hi
    · have h1 := hs.1; have h2 := hs.2
      simp only [lo, hi, max_le_iff, le_min_iff] at h1 h2
      rw [Set.indicator_of_mem hs, cut_of_mem ⟨h1.1, h2.1⟩, cut_of_mem ⟨by linarith, by linarith⟩]
    · rw [Set.indicator_of_notMem hs]
      simp only [lo, hi, Set.mem_Icc, max_le_iff, le_min_iff, not_and_or, not_le] at hs
      rcases hs with (h | h) | (h | h)
      · rw [cut_of_notMem (fun h' => by linarith [h'.1])]; ring
      · rw [cut_of_notMem (x := x - s) (fun h' => by linarith [h'.2])]; ring
      · rw [cut_of_notMem (fun h' => by linarith [h'.2])]; ring
      · rw [cut_of_notMem (x := x - s) (fun h' => by linarith [h'.1])]; ring
  unfold conv
  rw [hpt, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  rcases le_or_gt lo hi with hab | hab
  · rw [max_eq_right hab, intervalIntegral.integral_of_le hab]
  · rw [max_eq_left hab.le, intervalIntegral.integral_same, Ioc_eq_empty (not_lt.2 hab.le),
      Measure.restrict_empty, integral_zero_measure]

/-- `conv L p q` is continuous for continuous `p`, `q`. -/
theorem continuous_conv {L : ℝ} {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    Continuous (conv L p q) := by
  have hG := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) (f := fun x s => p s * q (x - s))
    (by simp only [Function.uncurry_def]; fun_prop)
  have hlo : Continuous fun x : ℝ => max (-(L / 2)) (x - L / 2) := by fun_prop
  have hhi : Continuous fun x : ℝ => max (max (-(L / 2)) (x - L / 2)) (min (L / 2) (x + L / 2)) := by
    fun_prop
  have e : conv L p q = fun x =>
      (∫ s in (0 : ℝ)..(max (max (-(L / 2)) (x - L / 2)) (min (L / 2) (x + L / 2))), p s * q (x - s)) -
      ∫ s in (0 : ℝ)..(max (-(L / 2)) (x - L / 2)), p s * q (x - s) := by
    funext x
    rw [conv_eq, intervalIntegral.integral_interval_sub_left]
    all_goals exact (by fun_prop : Continuous fun s => p s * q (x - s)).intervalIntegrable _ _
  rw [e]
  exact (hG.comp (continuous_id.prodMk hhi)).sub (hG.comp (continuous_id.prodMk hlo))

/-- **`C²`.** `p` continuous; `q` twice differentiable with `q2 = q''` continuous and `q = q' = 0` at `±L/2`. -/
theorem contDiff_two_conv {L : ℝ} (hL : 0 < L) {p q q1 q2 : ℝ → ℝ} (hp : Continuous p)
    (hq : ∀ y, HasDerivAt q (q1 y) y) (hq1 : ∀ y, HasDerivAt q1 (q2 y) y) (hq2 : Continuous q2)
    (h1 : q (-(L / 2)) = 0) (h2 : q (L / 2) = 0) (h3 : q1 (-(L / 2)) = 0) (h4 : q1 (L / 2) = 0) :
    ContDiff ℝ 2 (conv L p q) := by
  have hq1c : Continuous q1 := continuous_iff_continuousAt.2 fun y => (hq1 y).continuousAt
  have hd1 : ∀ x, HasDerivAt (conv L p q) (conv L p q1 x) x := hasDerivAt_conv hL hp hq hq1c h1 h2
  have hd2 : ∀ x, HasDerivAt (conv L p q1) (conv L p q2 x) x := hasDerivAt_conv hL hp hq1 hq2 h3 h4
  have e1 : deriv (conv L p q) = conv L p q1 := funext fun x => (hd1 x).deriv
  have e2 : deriv (conv L p q1) = conv L p q2 := funext fun x => (hd2 x).deriv
  have hc1 : ContDiff ℝ 1 (conv L p q1) :=
    contDiff_one_iff_deriv.2 ⟨fun x => (hd2 x).differentiableAt, by rw [e2]; exact continuous_conv hp hq2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hd1 x).differentiableAt, by simp, by rw [e1]; exact hc1⟩

/-- `conv L p q` vanishes outside `[−L, L]`. -/
lemma conv_eq_zero {L : ℝ} (p q : ℝ → ℝ) {x : ℝ} (hx : x ∉ Icc (-L) L) : conv L p q x = 0 := by
  unfold conv
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)).trans (integral_zero ℝ ℝ)
  by_cases hs : s ∈ Icc (-(L / 2)) (L / 2)
  · have : x - s ∉ Icc (-(L / 2)) (L / 2) := by
      rintro ⟨h1, h2⟩
      exact hx ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [cut_of_notMem this, mul_zero, Pi.zero_apply]
  · simp only [cut_of_notMem hs, zero_mul, Pi.zero_apply]

lemma hasCompactSupport_conv (L : ℝ) (p q : ℝ → ℝ) : HasCompactSupport (conv L p q) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx => conv_eq_zero p q hx

lemma cosPoly_half {L : ℝ} (hL : 0 < L) (N : ℕ) (b : ℕ → ℝ) :
    cosPoly L N b (L / 2) = ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * b n ∧
      cosPoly L N b (-(L / 2)) = ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * b n := by
  constructor <;> (unfold cosPoly; refine sum_congr rfl fun n _ => ?_)
  · rw [cc_mul_half' L hL.ne', cos_nat_mul_pi]; ring
  · rw [cc_mul_half L hL.ne', cos_neg, cos_nat_mul_pi]; ring

lemma sinPoly_half {L : ℝ} (hL : 0 < L) (N : ℕ) (b : ℕ → ℝ) :
    sinPoly L N b (L / 2) = 0 ∧ sinPoly L N b (-(L / 2)) = 0 := by
  constructor <;> (unfold sinPoly; refine sum_eq_zero fun n _ => ?_)
  · rw [cc_mul_half' L hL.ne', sin_nat_mul_pi]; ring
  · rw [cc_mul_half L hL.ne', sin_neg, sin_nat_mul_pi]; ring

/-- **The concrete test function.** For cosine polynomials `h = Σ a_n cos(c_n y)`, `g = Σ b_n cos(c_n y)` with
`Σ (−1)^n b_n = 0` (so `g(±L/2) = g'(±L/2) = 0`), `k = (h·1) ⋆ (g·1)` is `C²` with support in `[−L, L]`. -/
theorem testFn_contDiff {L : ℝ} (hL : 0 < L) (N : ℕ) (a b : ℕ → ℝ)
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * b n = 0) :
    ContDiff ℝ 2 (conv L (cosPoly L N a) (cosPoly L N b)) ∧
      HasCompactSupport (conv L (cosPoly L N a) (cosPoly L N b)) := by
  refine ⟨contDiff_two_conv hL (continuous_cosPoly L N a) (hasDerivAt_cosPoly L N b)
    (q2 := fun y => -∑ n ∈ range (N + 1), b n * cc L n ^ 2 * cos (cc L n * y))
    (fun y => (hasDerivAt_sinPoly L N b y).neg) (by fun_prop) ?_ ?_ ?_ ?_,
    hasCompactSupport_conv L _ _⟩
  · rw [(cosPoly_half hL N b).2, hS]
  · rw [(cosPoly_half hL N b).1, hS]
  · simp [(sinPoly_half hL N b).2]
  · simp [(sinPoly_half hL N b).1]

end ConnesCvS.TestFn
