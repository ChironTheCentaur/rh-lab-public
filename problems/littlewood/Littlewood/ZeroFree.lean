import Littlewood.Defs

/-!
# The zero-free case: `lhs g = 0`

If `g` is holomorphic and zero-free on an open box `(p, q) × (r, s)` containing `[a, b] × [c, d]`,
then `Littlewood.lhs g a b c d = 0`.

Route: `logDeriv g` has a primitive `H` on the box (a wedge integral, as in Mathlib's disc version
of Morera's theorem, `Complex.IsConservativeOn.isExactOn_ball`, here on a box); then
`log ‖g‖ = Re H + const`, and `lhs g` reduces to `− Im` of the Cauchy rectangle integral of `H`.
-/

open Complex Set MeasureTheory intervalIntegral Metric Topology

open scoped Interval

namespace Littlewood

/-- The open box `(p, q) × (r, s)` in `ℂ`. -/
def box (p q r s : ℝ) : Set ℂ := Ioo p q ×ℂ Ioo r s

variable {p q r s : ℝ}

lemma mem_box {z : ℂ} : z ∈ box p q r s ↔ z.re ∈ Ioo p q ∧ z.im ∈ Ioo r s := Iff.rfl

lemma add_mul_I_mem_box {x y : ℝ} : (x : ℂ) + y * I ∈ box p q r s ↔ x ∈ Ioo p q ∧ y ∈ Ioo r s := by
  simp [mem_box]

lemma isOpen_box : IsOpen (box p q r s) := isOpen_Ioo.reProdIm isOpen_Ioo

lemma rectangle_subset_box {z w : ℂ} (hz : z ∈ box p q r s) (hw : w ∈ box p q r s) :
    Rectangle z w ⊆ box p q r s := by
  intro u hu
  exact ⟨ordConnected_Ioo.uIcc_subset hz.1 hw.1 hu.1, ordConnected_Ioo.uIcc_subset hz.2 hw.2 hu.2⟩

lemma convex_box : Convex ℝ (box p q r s) := by
  have : box p q r s = ({z : ℂ | p < z.re} ∩ {z | z.re < q}) ∩ ({z | r < z.im} ∩ {z | z.im < s}) := by
    ext z; simp [mem_box, and_assoc]
  rw [this]
  exact ((convex_halfSpace_re_gt p).inter (convex_halfSpace_re_lt q)).inter
    ((convex_halfSpace_im_gt r).inter (convex_halfSpace_im_lt s))

variable {G : ℂ → ℂ}

lemma continuousOn_horiz (hG : ContinuousOn G (box p q r s)) {x₁ x₂ y : ℝ}
    (h₁ : (x₁ : ℂ) + y * I ∈ box p q r s) (h₂ : (x₂ : ℂ) + y * I ∈ box p q r s) :
    ContinuousOn (fun x : ℝ => G (x + y * I)) [[x₁, x₂]] := by
  rw [add_mul_I_mem_box] at h₁ h₂
  refine hG.comp (by fun_prop) fun x hx => ?_
  exact add_mul_I_mem_box.2 ⟨ordConnected_Ioo.uIcc_subset h₁.1 h₂.1 hx, h₁.2⟩

lemma continuousOn_vert (hG : ContinuousOn G (box p q r s)) {x y₁ y₂ : ℝ}
    (h₁ : (x : ℂ) + y₁ * I ∈ box p q r s) (h₂ : (x : ℂ) + y₂ * I ∈ box p q r s) :
    ContinuousOn (fun y : ℝ => G (x + y * I)) [[y₁, y₂]] := by
  rw [add_mul_I_mem_box] at h₁ h₂
  refine hG.comp (by fun_prop) fun y hy => ?_
  exact add_mul_I_mem_box.2 ⟨h₁.1, ordConnected_Ioo.uIcc_subset h₁.2 h₂.2 hy⟩

lemma intervalIntegrable_horiz (hG : ContinuousOn G (box p q r s)) {x₁ x₂ y : ℝ}
    (h₁ : (x₁ : ℂ) + y * I ∈ box p q r s) (h₂ : (x₂ : ℂ) + y * I ∈ box p q r s) :
    IntervalIntegrable (fun x : ℝ => G (x + y * I)) volume x₁ x₂ := by
  rw [add_mul_I_mem_box] at h₁ h₂
  refine ContinuousOn.intervalIntegrable (hG.comp (by fun_prop) fun x hx => ?_)
  exact add_mul_I_mem_box.2 ⟨ordConnected_Ioo.uIcc_subset h₁.1 h₂.1 hx, h₁.2⟩

lemma intervalIntegrable_vert (hG : ContinuousOn G (box p q r s)) {x y₁ y₂ : ℝ}
    (h₁ : (x : ℂ) + y₁ * I ∈ box p q r s) (h₂ : (x : ℂ) + y₂ * I ∈ box p q r s) :
    IntervalIntegrable (fun y : ℝ => G (x + y * I)) volume y₁ y₂ := by
  rw [add_mul_I_mem_box] at h₁ h₂
  refine ContinuousOn.intervalIntegrable (hG.comp (by fun_prop) fun y hy => ?_)
  exact add_mul_I_mem_box.2 ⟨h₁.1, ordConnected_Ioo.uIcc_subset h₁.2 h₂.2 hy⟩

/-- Wedge integrals from a base point are additive inside a box. -/
lemma wedgeIntegral_sub_wedgeIntegral (hG : DifferentiableOn ℂ G (box p q r s)) {c z w : ℂ}
    (hc : c ∈ box p q r s) (hz : z ∈ box p q r s) (hw : w ∈ box p q r s) :
    wedgeIntegral c w G - wedgeIntegral c z G = wedgeIntegral z w G := by
  have hGc := hG.continuousOn
  have m : ∀ {x y : ℝ}, x ∈ Ioo p q → y ∈ Ioo r s → (x : ℂ) + y * I ∈ box p q r s :=
    fun hx hy => add_mul_I_mem_box.2 ⟨hx, hy⟩
  have hc' := (mem_box.1 hc); have hz' := (mem_box.1 hz); have hw' := (mem_box.1 hw)
  have hI₁ : (∫ x in c.re..w.re, G (x + c.im * I)) =
      (∫ x in c.re..z.re, G (x + c.im * I)) + ∫ x in z.re..w.re, G (x + c.im * I) :=
    (integral_add_adjacent_intervals (intervalIntegrable_horiz hGc (m hc'.1 hc'.2) (m hz'.1 hc'.2))
      (intervalIntegrable_horiz hGc (m hz'.1 hc'.2) (m hw'.1 hc'.2))).symm
  have hI₂ : (∫ y in c.im..w.im, G (w.re + y * I)) =
      (∫ y in c.im..z.im, G (w.re + y * I)) + ∫ y in z.im..w.im, G (w.re + y * I) :=
    (integral_add_adjacent_intervals (intervalIntegrable_vert hGc (m hw'.1 hc'.2) (m hw'.1 hz'.2))
      (intervalIntegrable_vert hGc (m hw'.1 hz'.2) (m hw'.1 hw'.2))).symm
  have hrect : Rectangle ((z.re : ℂ) + c.im * I) ((w.re : ℂ) + z.im * I) ⊆ box p q r s :=
    rectangle_subset_box (m hz'.1 hc'.2) (m hw'.1 hz'.2)
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn G
    ((z.re : ℂ) + c.im * I) ((w.re : ℂ) + z.im * I) (hG.mono hrect)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hcauchy
  simp only [wedgeIntegral, smul_eq_mul] at hcauchy ⊢
  rw [hI₁, hI₂]
  linear_combination hcauchy

/-- A holomorphic function on a box has a primitive there (Morera on a box). -/
theorem exists_primitive_box (hG : DifferentiableOn ℂ G (box p q r s)) {c : ℂ}
    (hc : c ∈ box p q r s) :
    ∃ H : ℂ → ℂ, ∀ z ∈ box p q r s, HasDerivAt H (G z) z := by
  refine ⟨fun w => wedgeIntegral c w G, fun z hz => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_box z hz
  have hcons : IsConservativeOn G (ball z ε) := (hG.mono hball).isConservativeOn
  have hd := hcons.hasDerivAt_wedgeIntegral (hG.continuousOn.mono hball) (mem_ball_self hε)
  refine (hd.const_add (wedgeIntegral c z G)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z hε] with w hw
  rw [← wedgeIntegral_sub_wedgeIntegral hG hc hz (hball hw)]
  ring

lemma integral_re_eq {F : ℝ → ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) :
    ∫ t in a..b, (F t).re = (∫ t in a..b, F t).re := by
  simpa using reCLM.intervalIntegral_comp_comm hF

lemma integral_im_eq {F : ℝ → ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) :
    ∫ t in a..b, (F t).im = (∫ t in a..b, F t).im := by
  simpa using imCLM.intervalIntegral_comp_comm hF

/-- **Zero-free case.** `g` holomorphic and zero-free on a box containing `[a, b] × [c, d]`. -/
theorem lhs_eq_zero_of_ne_zero {g : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc a b ×ℂ Icc c d ⊆ box p q r s) (hg : DifferentiableOn ℂ g (box p q r s))
    (hg0 : ∀ z ∈ box p q r s, g z ≠ 0) : lhs g a b c d = 0 := by
  set V := box p q r s with hV
  have hVo : IsOpen V := isOpen_box
  have mR : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc c d → (x : ℂ) + y * I ∈ V := fun hx hy =>
    hsub (by simp [mem_reProdIm, hx, hy])
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hd : d ∈ Icc c d := ⟨hcd, le_rfl⟩
  -- the log-derivative and its primitive
  have hgan := hg.analyticOnNhd hVo
  have hGd : DifferentiableOn ℂ (logDeriv g) V := by
    have : logDeriv g = fun z => deriv g z / g z := rfl
    rw [this]
    exact hgan.deriv.differentiableOn.div hg hg0
  obtain ⟨H, hH⟩ := exists_primitive_box hGd (mR ha hc)
  have hHd : DifferentiableOn ℂ H V := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  -- `g · exp (-H)` is constant on the box
  set k : ℂ → ℂ := fun z => g z * exp (-H z) with hk
  have hkd : ∀ z ∈ V, HasDerivAt k 0 z := by
    intro z hz
    have h1 := (hg.differentiableAt (hVo.mem_nhds hz)).hasDerivAt
    have h2 := ((hH z hz).neg).cexp
    convert h1.mul h2 using 1
    have : logDeriv g z = deriv g z / g z := rfl
    rw [this]
    field_simp [hg0 z hz]
    ring
  have hkc : ∀ z ∈ V, k z = k ((a : ℂ) + c * I) := fun z hz =>
    hVo.is_const_of_deriv_eq_zero convex_box.isPreconnected
      (fun w hw => (hkd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hkd w hw).deriv) hz (mR ha hc)
  set K := k ((a : ℂ) + c * I)
  have hlog : ∀ z ∈ V, Real.log ‖g z‖ = Real.log ‖K‖ + (H z).re := by
    intro z hz
    have hgz : g z = K * exp (H z) := by
      rw [← hkc z hz, hk]; simp only; rw [mul_assoc, ← Complex.exp_add]; simp
    have hK : K ≠ 0 := by
      intro h0; apply hg0 z hz; rw [hgz, h0, zero_mul]
    rw [hgz, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.2 hK) (Real.exp_pos _).ne',
      Real.log_exp]
  -- integrability along the four edges
  have hHc := hHd.continuousOn
  have hGc := hGd.continuousOn
  have mV : ∀ {x y : ℝ}, x ∈ [[a, b]] → y ∈ [[c, d]] → (x : ℂ) + y * I ∈ V := fun hx hy =>
    mR (by rwa [uIcc_of_le hab] at hx) (by rwa [uIcc_of_le hcd] at hy)
  have iHv : ∀ x ∈ Icc a b, IntervalIntegrable (fun t : ℝ => H (x + t * I)) volume c d :=
    fun x hx => intervalIntegrable_vert hHc (mR hx hc) (mR hx hd)
  have iHh : ∀ y ∈ Icc c d, IntervalIntegrable (fun x : ℝ => H (x + y * I)) volume a b :=
    fun y hy => intervalIntegrable_horiz hHc (mR ha hy) (mR hb hy)
  -- the vertical log integrals
  have hT : ∀ x ∈ Icc a b, (∫ t in c..d, Real.log ‖g (x + t * I)‖) =
      (d - c) * Real.log ‖K‖ + (∫ t in c..d, H (x + t * I)).re := by
    intro x hx
    have hre : IntervalIntegrable (fun t : ℝ => (H (x + t * I)).re) volume c d :=
      (continuous_re.comp_continuousOn (continuousOn_vert hHc (mR hx hc) (mR hx hd))).intervalIntegrable
    rw [integral_congr (g := fun t : ℝ => Real.log ‖K‖ + (H (x + t * I)).re)
      (fun t ht => hlog _ (mV (by rw [uIcc_of_le hab]; exact hx) ht)),
      intervalIntegral.integral_add intervalIntegrable_const hre, intervalIntegral.integral_const,
      smul_eq_mul, integral_re_eq (iHv x hx)]
  -- the right edge: FTC for `t ↦ H (b + t I)`
  have hE1 : (∫ t in c..d, (logDeriv g (b + t * I)).re) =
      (H (b + d * I)).im - (H (b + c * I)).im := by
    have hder : ∀ t ∈ [[c, d]], HasDerivAt (fun t : ℝ => H (b + t * I))
        (logDeriv g (b + t * I) * I) t := by
      intro t ht
      have hin : HasDerivAt (fun w : ℂ => (b : ℂ) + w * I) I (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (b : ℂ)
      exact ((hH _ (mV (by rw [uIcc_of_le hab]; exact hb) ht)).comp (t : ℂ) hin).comp_ofReal
    have hGi := intervalIntegrable_vert hGc (mR hb hc) (mR hb hd)
    have hftc := integral_eq_sub_of_hasDerivAt hder (hGi.mul_const I)
    rw [intervalIntegral.integral_mul_const] at hftc
    rw [integral_re_eq hGi]
    have := congrArg Complex.im hftc
    simpa using this
  -- the horizontal weighted integrals: integration by parts
  have hE2 : ∀ y ∈ Icc c d, (∫ x in a..b, (x - a) * (logDeriv g (x + y * I)).im) =
      (b - a) * (H (b + y * I)).im - (∫ x in a..b, H (x + y * I)).im := by
    intro y hy
    have hu : ∀ x ∈ [[a, b]], HasDerivAt (fun x : ℝ => ((x - a : ℝ) : ℂ)) ((1 : ℝ) : ℂ) x :=
      fun x _ => ((hasDerivAt_id x).sub_const a).ofReal_comp
    have hv : ∀ x ∈ [[a, b]], HasDerivAt (fun x : ℝ => H (x + y * I)) (logDeriv g (x + y * I)) x := by
      intro x hx
      have hin : HasDerivAt (fun w : ℂ => w + (y : ℂ) * I) 1 (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
      simpa using ((hH _ (mV hx (by rw [uIcc_of_le hcd]; exact hy))).comp (x : ℂ) hin).comp_ofReal
    have hGi := intervalIntegrable_horiz hGc (mR ha hy) (mR hb hy)
    have hibp := integral_mul_deriv_eq_deriv_mul hu hv intervalIntegrable_const hGi
    have hprod : IntervalIntegrable (fun x : ℝ => ((x - a : ℝ) : ℂ) * logDeriv g (x + y * I))
        volume a b :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_horiz hGc (mR ha hy) (mR hb hy))).intervalIntegrable
    rw [integral_congr (g := fun x : ℝ => (((x - a : ℝ) : ℂ) * logDeriv g (x + y * I)).im)
      (fun x _ => by simp), integral_im_eq hprod, hibp]
    simp
  -- Cauchy for `H` on the rectangle
  have hrect : Rectangle ((a : ℂ) + c * I) ((b : ℂ) + d * I) ⊆ V := by
    intro u hu
    apply hsub
    simpa [Rectangle, mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd] using hu
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn H
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) (hHd.mono hrect)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hcauchy
  have him := congrArg Complex.im hcauchy
  simp only [sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, zero_im] at him
  simp only [lhs]
  rw [hT a ha, hT b hb, hE1, hE2 d hd, hE2 c hc]
  linear_combination (-1 : ℝ) * him

end Littlewood
