/-
Hall–Hayman (2000): the gaps between consecutive ordinates of zeta zeros are at most
(π/2 + o(1)) / log log log T, unconditionally. Equivalently, for every ε > 0 and all large T, ζ has a
zero ρ with 0 < Re ρ < 1 and |Im ρ − T| ≤ (π/4 + ε) / log log log T
(R. R. Hall and W. K. Hayman, J. reine angew. Math. 526 (2000), 35–59, Theorem 1; re-derived for
general L-functions by T. Zhao, arXiv:2511.13898, Theorem 1). Littlewood's constant was 32; the
earlier formalization `ZeroGapsRate` has an existential constant (its proof gives 3·22 log(1/α) ≈ 98).

Proof (Siegel's maximum-principle form of the hyperbolic-distance argument, no Riemann mapping).
Suppose ζ has no zero with 0 < Re ρ < 1 and |Im ρ − T| ≤ δ, and let b < δ.
* On the open rectangle U = (1/8, 3) × (T − δ, T + δ) ζ is holomorphic and zero-free, so it has a
  holomorphic logarithm J with J(2 + iT) = 0 (`exists_log_rect`, built from Mathlib's wedge
  integral, extending `DifferentiableOn.isExactOn_ball` from discs to rectangles).
* Re J ≤ 3 log T + log 3 on Re s ≥ 1/4 (`ZeroGaps.upper_bound`), so φ = J/(2U' − J) has |φ| ≤ 1
  on the closed rectangle R = [1/4, σ₀] × [T − b, T + b], σ₀ = 1 + η. On the right edge
  |J| ≤ M₀ (|ζ'/ζ| is bounded on Re s ≥ σ₀), so |φ| ≤ ε = M₀/U'.
* Two-constants step (`siegel`): with H = Re sinh(π(s − 1/4 − iT)/(2b)) / sinh(π(σ₀ − 1/4)/(2b)),
  harmonic, 0 on the left, top and bottom edges and in [0, 1] on the right edge, the maximum
  modulus principle for φ·exp(−log ε · sinh(…)/sinh(…)) gives |φ| ≤ ε^H on R.
* Near 1/2 + iT, H ≥ exp(−π(1 + 2η)/(4b))/12, so |J| ≤ (b/8) log T on the disc of radius b/2 as soon
  as exp(−π(1 + 2η)/(4b)) · log log T ≫ log(1/b), i.e. b ≥ (π(1 + 2η)/4 + o(1)) / log log log T.
* The Γ-side contradiction is `ZeroGapsRate.gamma_contra` (Re ζ'/ζ(1/2 + it) ≈ −(1/2) log t).
-/
import LeanClassics.ZeroGapsRate
import LeanClassics.ZetaLogDerivReal

open Complex Real Set Filter Topology Metric
open scoped Interval

noncomputable section

namespace LeanClassics.HallHayman

open LeanClassics.ZeroGaps

/-! ### Primitives on open rectangles -/

section Rect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma mem_rect {a b c d : ℝ} {z : ℂ} :
    z ∈ (Ioo a b ×ℂ Ioo c d) ↔ z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d := Iff.rfl

lemma isOpen_rect (a b c d : ℝ) : IsOpen (Ioo a b ×ℂ Ioo c d) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

lemma convex_rect (a b c d : ℝ) : Convex ℝ (Ioo a b ×ℂ Ioo c d) :=
  ((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo c d).linear_preimage Complex.imLm)

lemma re_add_im_mem_rect {a b c d : ℝ} {p q : ℂ} (hp : p ∈ (Ioo a b ×ℂ Ioo c d))
    (hq : q ∈ (Ioo a b ×ℂ Ioo c d)) : (p.re : ℂ) + q.im * I ∈ (Ioo a b ×ℂ Ioo c d) := by
  rw [mem_rect] at *
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  exact ⟨hp.1, hq.2⟩

lemma horiz_subset_rect {a b c d : ℝ} {x₁ x₂ y : ℝ}
    (h₁ : (x₁ : ℂ) + y * I ∈ (Ioo a b ×ℂ Ioo c d)) (h₂ : (x₂ : ℂ) + y * I ∈ (Ioo a b ×ℂ Ioo c d)) :
    (fun x : ℝ => (x : ℂ) + y * I) '' [[x₁, x₂]] ⊆ (Ioo a b ×ℂ Ioo c d) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_rect] at *
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at *
  refine ⟨?_, h₁.2⟩
  exact (ordConnected_Ioo.uIcc_subset h₁.1 h₂.1) hx

lemma vert_subset_rect {a b c d : ℝ} {x y₁ y₂ : ℝ}
    (h₁ : (x : ℂ) + y₁ * I ∈ (Ioo a b ×ℂ Ioo c d)) (h₂ : (x : ℂ) + y₂ * I ∈ (Ioo a b ×ℂ Ioo c d)) :
    (fun y : ℝ => (x : ℂ) + y * I) '' [[y₁, y₂]] ⊆ (Ioo a b ×ℂ Ioo c d) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_rect] at *
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at *
  exact ⟨h₁.1, (ordConnected_Ioo.uIcc_subset h₁.2 h₂.2) hy⟩

lemma rectangle_subset_rect {a b c d : ℝ} {z w : ℂ} (hz : z ∈ (Ioo a b ×ℂ Ioo c d))
    (hw : w ∈ (Ioo a b ×ℂ Ioo c d)) : Rectangle z w ⊆ (Ioo a b ×ℂ Ioo c d) := by
  intro p hp
  rw [Rectangle, mem_reProdIm] at hp
  rw [mem_rect] at *
  exact ⟨ordConnected_Ioo.uIcc_subset hz.1 hw.1 hp.1, ordConnected_Ioo.uIcc_subset hz.2 hw.2 hp.2⟩

set_option linter.style.whitespace false in
/-- Additivity of the wedge integral inside an open rectangle. -/
lemma wedge_sub_rect {a b c d : ℝ} {f : ℂ → E} (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d))
    {z₀ z : ℂ} (hz₀ : z₀ ∈ (Ioo a b ×ℂ Ioo c d)) (hz : z ∈ (Ioo a b ×ℂ Ioo c d)) :
    ∀ᶠ w in 𝓝 z, wedgeIntegral z₀ w f - wedgeIntegral z₀ z f = wedgeIntegral z w f := by
  set U := (Ioo a b ×ℂ Ioo c d) with hU
  have f_cont : ContinuousOn f U := hf.continuousOn
  filter_upwards [(isOpen_rect a b c d).mem_nhds hz] with w hw
  set I₁ :=     ∫ x in z₀.re..w.re, f (x + z₀.im * I)
  set I₂ := I • ∫ y in z₀.im..w.im, f (w.re + y * I)
  set I₃ :=     ∫ x in z₀.re..z.re, f (x + z₀.im * I)
  set I₄ := I • ∫ y in z₀.im..z.im, f (z.re + y * I)
  set I₅ :=     ∫ x in z.re..w.re, f (x + z.im * I)
  set I₆ := I • ∫ y in z.im..w.im, f (w.re + y * I)
  set I₇ :=     ∫ x in z.re..w.re, f (x + z₀.im * I)
  set I₈ := I • ∫ y in z₀.im..z.im, f (w.re + y * I)
  have integrableHoriz (a₁ a₂ y : ℝ) (ha₁ : (a₁ : ℂ) + y * I ∈ U) (ha₂ : (a₂ : ℂ) + y * I ∈ U) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) MeasureTheory.volume a₁ a₂ :=
    ((f_cont.mono (horiz_subset_rect ha₁ ha₂)).comp (by fun_prop)
      (mapsTo_image _ _)).intervalIntegrable
  have integrableVert (x b₁ b₂ : ℝ) (hb₁ : (x : ℂ) + b₁ * I ∈ U) (hb₂ : (x : ℂ) + b₂ * I ∈ U) :
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) MeasureTheory.volume b₁ b₂ :=
    ((f_cont.mono (vert_subset_rect hb₁ hb₂)).comp (by fun_prop)
      (mapsTo_image _ _)).intervalIntegrable
  have hz₀' : (z₀.re : ℂ) + z₀.im * I ∈ U := by simpa using hz₀
  have hw' : (w.re : ℂ) + w.im * I ∈ U := by simpa using hw
  have hz' : (z.re : ℂ) + z.im * I ∈ U := by simpa using hz
  have hI₁ : I₁ = I₃ + I₇ := by
    rw [intervalIntegral.integral_add_adjacent_intervals] <;> apply integrableHoriz
    · exact hz₀'
    · exact re_add_im_mem_rect hz hz₀
    · exact re_add_im_mem_rect hz hz₀
    · exact re_add_im_mem_rect hw hz₀
  have hI₂ : I₂ = I₈ + I₆ := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals] <;> apply integrableVert
    · exact re_add_im_mem_rect hw hz₀
    · exact re_add_im_mem_rect hw hz
    · exact re_add_im_mem_rect hw hz
    · exact hw'
  have hI₀ : I₇ - I₅ + I₈ - I₄ = 0 := by
    have hR : Rectangle (z.re + z₀.im * I) (w.re + z.im * I) ⊆ U :=
      rectangle_subset_rect (re_add_im_mem_rect hz hz₀) (re_add_im_mem_rect hw hz)
    simpa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] using
      (hf.mono hR).isConservativeOn (z.re + z₀.im * I) (w.re + z.im * I) subset_rfl
  grind [wedgeIntegral]

variable [CompleteSpace E]

/-- **Primitives on an open rectangle.** A holomorphic function on an open rectangle has a
primitive there (the wedge integral from any base point). -/
theorem hasDerivAt_wedge_rect {a b c d : ℝ} {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d)) {z₀ z : ℂ} (hz₀ : z₀ ∈ (Ioo a b ×ℂ Ioo c d))
    (hz : z ∈ (Ioo a b ×ℂ Ioo c d)) :
    HasDerivAt (fun w => wedgeIntegral z₀ w f) (f z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_rect a b c d) z hz
  have hfb : DifferentiableOn ℂ f (ball z r) := hf.mono hball
  have h1 : HasDerivAt (fun w => wedgeIntegral z w f) (f z) z :=
    IsConservativeOn.hasDerivAt_wedgeIntegral hfb.continuousOn (mem_ball_self hr)
      hfb.isConservativeOn
  have h2 := h1.const_add (wedgeIntegral z₀ z f)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [wedge_sub_rect hf hz₀ hz] with w hw
  rw [← hw]
  abel

end Rect

/-- **A holomorphic logarithm on an open rectangle.** If `B` is holomorphic and zero-free on an
open rectangle `U` and `z₀ ∈ U`, there is `J` with `J' = B'/B` on `U`, `J z₀ = 0` and
`exp (J z) = B z / B z₀` on `U`. -/
theorem exists_log_rect {a b c d : ℝ} {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B (Ioo a b ×ℂ Ioo c d)) (hne : ∀ z ∈ (Ioo a b ×ℂ Ioo c d), B z ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (Ioo a b ×ℂ Ioo c d)) :
    ∃ J : ℂ → ℂ, (∀ z ∈ (Ioo a b ×ℂ Ioo c d), HasDerivAt J (deriv B z / B z) z) ∧ J z₀ = 0 ∧
      ∀ z ∈ (Ioo a b ×ℂ Ioo c d), Complex.exp (J z) = B z / B z₀ := by
  set U := (Ioo a b ×ℂ Ioo c d) with hU
  have hUo : IsOpen U := isOpen_rect a b c d
  set f : ℂ → ℂ := fun z => deriv B z / B z with hf
  have hfd : DifferentiableOn ℂ f U := (hB.deriv hUo).div hB hne
  set J : ℂ → ℂ := fun w => wedgeIntegral z₀ w f - wedgeIntegral z₀ z₀ f with hJ
  have hJd : ∀ z ∈ U, HasDerivAt J (f z) z := fun z hz =>
    (hasDerivAt_wedge_rect hfd hz₀ hz).sub_const _
  refine ⟨J, hJd, by simp [hJ], ?_⟩
  set H : ℂ → ℂ := fun z => Complex.exp (J z) / B z with hH
  have hBd : ∀ z ∈ U, HasDerivAt B (deriv B z) z := fun z hz =>
    ((hB z hz).differentiableAt (hUo.mem_nhds hz)).hasDerivAt
  have hHd : ∀ z ∈ U, HasDerivAt H 0 z := by
    intro z hz
    have := ((Complex.hasDerivAt_exp _).comp z (hJd z hz)).div (hBd z hz) (hne z hz)
    refine this.congr_deriv ?_
    have hz' := hne z hz
    simp only [hf, Function.comp_apply]
    field_simp
    ring
  have hHdiff : DifferentiableOn ℂ H U := fun z hz =>
    (hHd z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ U, H z = H z₀ := by
    intro z hz
    refine (convex_rect a b c d).is_const_of_fderivWithin_eq_zero hHdiff ?_ hz hz₀
    intro x hx
    rw [fderivWithin_of_isOpen hUo hx, ← ContinuousLinearMap.toSpanSingleton_zero]
    exact (hHd x hx).hasFDerivAt.fderiv
  intro z hz
  have h := hconst z hz
  simp only [hH, hJ, sub_self, Complex.exp_zero] at h
  have hz0 := hne z₀ hz₀
  have hzz := hne z hz
  field_simp at h ⊢
  simpa [hJ, mul_comm] using h

/-! ### The two-constants step with the sinh majorant -/

lemma re_sinh (x y : ℝ) : (Complex.sinh ((x : ℂ) + y * I)).re = Real.sinh x * Real.cos y := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.sinh_ofReal_re, Complex.cos_ofReal_re]

/-- The harmonic majorant `Re sinh(πz/(2h)) / sinh(πX/(2h))` on the rectangle `[0, X] × [−h, h]`. -/
def Hm (X h : ℝ) (z : ℂ) : ℝ :=
  Real.sinh (π * z.re / (2 * h)) * Real.cos (π * z.im / (2 * h)) / Real.sinh (π * X / (2 * h))

lemma closure_box {X h : ℝ} (hX : 0 < X) (hh : 0 < h) :
    closure (Ioo 0 X ×ℂ Ioo (-h) h) = (Icc 0 X ×ℂ Icc (-h) h) := by
  rw [closure_reProdIm, closure_Ioo hX.ne, closure_Ioo (by linarith : -h ≠ h)]

/-- **Two-constants lemma (Siegel 1945, Lemma 11 shape).** If `|f| ≤ 1` on the closed rectangle
`[0, X] × [−h, h]` and `|f| ≤ ε` on its right edge, then `|f(z)| ≤ ε ^ Hm X h z` there. -/
theorem siegel {f : ℂ → ℂ} {X h ε : ℝ} (hX : 0 < X) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hf : DiffContOnCl ℂ f (Ioo 0 X ×ℂ Ioo (-h) h))
    (hle : ∀ z ∈ (Icc 0 X ×ℂ Icc (-h) h), ‖f z‖ ≤ 1)
    (hright : ∀ y ∈ Icc (-h) h, ‖f ((X : ℂ) + y * I)‖ ≤ ε) :
    ∀ z ∈ (Icc 0 X ×ℂ Icc (-h) h), ‖f z‖ ≤ ε ^ Hm X h z := by
  set V := (Ioo 0 X ×ℂ Ioo (-h) h) with hV
  set S : ℝ := Real.sinh (π * X / (2 * h)) with hS
  have hS0 : 0 < S := Real.sinh_pos_iff.mpr (by positivity)
  set c : ℝ := -Real.log ε / S with hc
  set g : ℂ → ℂ := fun z => f z * Complex.exp ((c : ℂ) * Complex.sinh (π * z / (2 * h))) with hg
  have hsplit : ∀ z : ℂ, (π * z / (2 * h) : ℂ) =
      ((π * z.re / (2 * h) : ℝ) : ℂ) + ((π * z.im / (2 * h) : ℝ) : ℂ) * I := by
    intro z
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im]
  have hnormg : ∀ z, ‖g z‖ = ‖f z‖ * Real.exp (-Real.log ε * Hm X h z) := by
    intro z
    simp only [hg, norm_mul, Complex.norm_exp]
    congr 2
    rw [Complex.re_ofReal_mul, hsplit z, re_sinh, Hm, hc]
    ring
  have hdiff : DiffContOnCl ℂ g V := by
    have hE : Differentiable ℂ fun z : ℂ => Complex.exp ((c : ℂ) * Complex.sinh (π * z / (2 * h))) := by
      fun_prop
    exact ⟨hf.1.mul hE.differentiableOn, hf.2.mul hE.continuous.continuousOn⟩
  have hfront : ∀ z ∈ frontier V, ‖g z‖ ≤ 1 := by
    intro z hz
    rw [hV, frontier_reProdIm, closure_Ioo hX.ne, closure_Ioo (by linarith : -h ≠ h),
      frontier_Ioo hX, frontier_Ioo (by linarith : -h < h)] at hz
    have hcl : z ∈ (Icc 0 X ×ℂ Icc (-h) h) := by
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨h1, ?_⟩
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff] at h2; rcases h2 with h2 | h2 <;> rw [mem_preimage, h2] <;>
          constructor <;> linarith
      · refine ⟨?_, h2⟩
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff] at h1; rcases h1 with h1 | h1 <;> rw [mem_preimage, h1] <;>
          constructor <;> linarith
    rw [hnormg]
    rcases hz with ⟨_, h2⟩ | ⟨h1, h2⟩
    · -- top or bottom edge: cos(±π/2) = 0
      have hH : Hm X h z = 0 := by
        rw [Hm]
        simp only [mem_preimage, mem_insert_iff, mem_singleton_iff] at h2; rcases h2 with h2 | h2 <;> rw [h2]
        · have : π * -h / (2 * h) = -(π / 2) := by field_simp
          rw [this, Real.cos_neg, Real.cos_pi_div_two]; simp
        · have : π * h / (2 * h) = π / 2 := by field_simp
          rw [this, Real.cos_pi_div_two]; simp
      rw [hH, mul_zero, Real.exp_zero, mul_one]
      exact hle z hcl
    · simp only [mem_preimage, mem_insert_iff, mem_singleton_iff] at h1
      rcases h1 with h1 | h1
      · have hH : Hm X h z = 0 := by rw [Hm, h1]; simp
        rw [hH, mul_zero, Real.exp_zero, mul_one]
        exact hle z hcl
      · -- right edge
        have hz' : z = (X : ℂ) + z.im * I := by
          apply Complex.ext <;> simp [h1]
        have hfz : ‖f z‖ ≤ ε := by rw [hz']; exact hright _ h2
        have hcos0 : 0 ≤ Real.cos (π * z.im / (2 * h)) := by
          apply Real.cos_nonneg_of_mem_Icc
          constructor
          · rw [le_div_iff₀ (by positivity)]; nlinarith [h2.1, Real.pi_pos]
          · rw [div_le_iff₀ (by positivity)]; nlinarith [h2.2, Real.pi_pos]
        have hH : Hm X h z = Real.cos (π * z.im / (2 * h)) := by
          rw [Hm, h1, ← hS]; field_simp
        have hH1 : Hm X h z ≤ 1 := hH ▸ Real.cos_le_one _
        have hH0 : 0 ≤ Hm X h z := hH ▸ hcos0
        have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
        calc ‖f z‖ * Real.exp (-Real.log ε * Hm X h z)
            ≤ ε * Real.exp (-Real.log ε * Hm X h z) :=
              mul_le_mul_of_nonneg_right hfz (Real.exp_pos _).le
          _ = Real.exp (Real.log ε * (1 - Hm X h z)) := by
              rw [← Real.exp_log hε0, ← Real.exp_add, Real.log_exp]; ring_nf
          _ ≤ 1 := by
              rw [Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg hlog (by linarith)
  have hbdd : Bornology.IsBounded V :=
    (Metric.isBounded_Ioo (0 : ℝ) X).reProdIm (Metric.isBounded_Ioo (-h) h)
  intro z hz
  have hzcl : z ∈ closure V := by rw [hV, closure_box hX hh]; exact hz
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hdiff hfront hzcl
  rw [hnormg] at h1
  rw [Real.rpow_def_of_pos hε0]
  have hE := Real.exp_pos (-Real.log ε * Hm X h z)
  have : ‖f z‖ ≤ 1 / Real.exp (-Real.log ε * Hm X h z) := by
    rw [le_div_iff₀ hE]; exact h1
  rw [one_div, ← Real.exp_neg] at this
  convert this using 2; ring


/-! ### ζ'/ζ on Re s ≥ σ₀ > 1 -/

section LogDeriv

open ArithmeticFunction LSeries
open scoped LSeries.notation

/-- `|ζ'/ζ(σ + it)| ≤ |ζ'/ζ(σ₀)|` for `1 < σ₀ ≤ σ`. -/
lemma norm_logDeriv_le_of_le {σ₀ σ : ℝ} (hσ₀ : 1 < σ₀) (hσ : σ₀ ≤ σ) (t : ℝ) :
    ‖deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ≤
      ‖deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)‖ := by
  refine (ZetaLogDerivReal.norm_logDeriv_le (by linarith : 1 < σ) t).trans ?_
  have hs : 1 < (σ : ℂ).re := by simp; linarith
  have hs0 : 1 < (σ₀ : ℂ).re := by simpa using hσ₀
  rw [← norm_neg, neg_div', ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    ← norm_neg (deriv riemannZeta (σ₀ : ℂ) / _), neg_div',
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0]
  have hsum := (LSeriesSummable_vonMangoldt hs).norm
  have hsum0 := (LSeriesSummable_vonMangoldt hs0).norm
  have hL0 : LSeries ↗Λ (σ₀ : ℂ) = ((∑' n, ‖term ↗Λ (σ₀ : ℂ) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have := ZetaLogDerivReal.term_real (σ := σ₀) 0 n
    simpa using this
  rw [hL0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (fun n => ?_) hsum0)
  rw [norm_term_eq, norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [if_neg hn, if_neg hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  apply div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by linarith) _)
  simp only [ofReal_re]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hσ

end LogDeriv

/-! ### The majorant near 1/2 + iT -/

lemma cos_ge_half {x : ℝ} (hx : |x| ≤ π / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) hx

lemma sinh_ge {A : ℝ} (hA : 1 ≤ A) : Real.exp A / 4 ≤ Real.sinh A := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 2 ≤ Real.exp A := by
    have := Real.add_one_le_exp A; linarith
  linarith

lemma sinh_le {B : ℝ} : Real.sinh B ≤ Real.exp B / 2 := by
  rw [Real.sinh_eq]; linarith [Real.exp_pos (-B)]

/-- Near `1/2 + iT` (shifted coordinates `z = 1/4 + w`, `‖w‖ ≤ b/2`, so `Re z ≥ 1/4 − b/2`) the majorant is at least
`exp(−π(1 + 2η)/(4b))/12`. -/
lemma Hm_lower {b η : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 16) (hη : 0 < η) {z : ℂ}
    (hre1 : 1 / 4 - b / 2 ≤ z.re) (him : |z.im| ≤ b / 2) :
    Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 12 ≤ Hm (3 / 4 + η) b z := by
  have hπ := Real.pi_pos
  set A := π * z.re / (2 * b) with hA
  set B := π * (3 / 4 + η) / (2 * b) with hB
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hcos : 1 / 2 ≤ Real.cos (π * z.im / (2 * b)) := by
    apply cos_ge_half
    rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos (by positivity : (0 : ℝ) < 2 * b),
      div_le_iff₀ (by positivity)]
    nlinarith
  have hsB : 0 < Real.sinh B := Real.sinh_pos_iff.mpr (by positivity)
  have hAB : -(π * (1 + 2 * η) / (4 * b)) - π / 4 ≤ A - B := by
    rw [hA, hB]
    have : -(π * (1 + 2 * η) / (4 * b)) - π / 4 = π * (1 / 4 - b / 2 - (3 / 4 + η)) / (2 * b) := by
      field_simp; ring
    rw [this, ← sub_div, ← mul_sub]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hπ.le
    linarith
  have hpi4 : Real.exp (-(π / 4)) ≥ 1 / 3 := by
    have h1 : -(π / 4) ≥ -1 := by linarith [Real.pi_lt_four]
    have h2 := Real.add_one_le_exp (-(π / 4))
    have h3 : Real.exp (-1) ≥ 1 / 3 := by
      have := Real.exp_one_lt_d9
      rw [Real.exp_neg, ge_iff_le, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    exact h3.trans (Real.exp_le_exp.mpr h1)
  have key : Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 12 ≤ Real.exp (A - B) / 4 := by
    have : Real.exp (-(π * (1 + 2 * η) / (4 * b))) * Real.exp (-(π / 4)) ≤ Real.exp (A - B) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hE := Real.exp_pos (-(π * (1 + 2 * η) / (4 * b)))
    nlinarith
  rw [Hm]
  rw [← hA, ← hB, le_div_iff₀ hsB]
  have hsA := sinh_ge hA1
  have hsB' := sinh_le (B := B)
  have hexpAB : Real.exp (A - B) * Real.exp B = Real.exp A := by
    rw [← Real.exp_add]; ring_nf
  have hEA := Real.exp_pos A
  have hEB := Real.exp_pos B
  calc Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 12 * Real.sinh B
      ≤ Real.exp (A - B) / 4 * (Real.exp B / 2) := by
        apply mul_le_mul key hsB' hsB.le (by positivity)
    _ = Real.exp A / 4 * (1 / 2) := by rw [← hexpAB]; ring
    _ ≤ Real.sinh A * Real.cos (π * z.im / (2 * b)) := by
        apply mul_le_mul hsA hcos (by norm_num) (by linarith)

/-! ### The core contradiction -/

lemma norm_le_of_re_le {J : ℂ} {V : ℝ} (hJ : J.re ≤ V) (hV : 0 ≤ V) :
    ‖J‖ ≤ ‖(2 * V : ℂ) - J‖ := by
  have h1 : ‖J‖ ^ 2 ≤ ‖(2 * V : ℂ) - J‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hre : ((2 * V : ℂ) - J).re = 2 * V - J.re := by simp
    have him : ((2 * V : ℂ) - J).im = -J.im := by simp
    rw [hre, him]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

set_option maxHeartbeats 1000000 in
/-- **Core.** For fixed `η ∈ (0, 1]` there are `T₀, K` such that a zero-free window
`|Im ρ − T| ≤ δ` is impossible once some `b < δ ≤ 1/16` satisfies
`log(256/b) ≤ exp(−π(1 + 2η)/(4b))/12 · (log log T − K)`. -/
theorem core {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ T₀ K : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ δ b : ℝ, 0 < b → b < δ → δ ≤ 1 / 16 → NoZeroNear T δ →
      Real.log (256 / b) ≤ Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 12 *
        (Real.log (Real.log T) - K) → False := by
  obtain ⟨T₁, hT₁5, hT₁⟩ := upper_bound
  obtain ⟨T₂, hT₂⟩ := ZeroGapsRate.gamma_contra
  set σ₀ : ℝ := 1 + η with hσ₀
  set C₀ : ℝ := ‖deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)‖ with hC₀
  set M₀ : ℝ := 2 * C₀ + 1 with hM₀
  have hC₀0 : 0 ≤ C₀ := norm_nonneg _
  have hM₀pos : 0 < M₀ := by positivity
  refine ⟨max (max T₁ T₂) (Real.exp (M₀ + 1)), Real.log M₀, ?_⟩
  intro T hT δ b hb0 hbδ hδ hH hcond
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT5 : 5 ≤ T := hT₁5.trans hTT₁
  set L : ℝ := Real.log T with hLdef
  have hL : M₀ + 1 ≤ L := by
    rw [hLdef, ← Real.log_exp (M₀ + 1)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hL1 : 1 ≤ L := by linarith
  have hδ0 : 0 < δ := hb0.trans hbδ
  have hb16 : b ≤ 1 / 16 := by linarith
  -- the open rectangle where ζ is holomorphic and zero-free
  set U := (Ioo (1 / 8 : ℝ) 3 ×ℂ Ioo (T - δ) (T + δ)) with hU
  have hζd : DifferentiableOn ℂ riemannZeta U := by
    intro s hs
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro h1
    have := hs.2.1
    rw [h1] at this
    simp at this
    linarith
  have hζne : ∀ s ∈ U, riemannZeta s ≠ 0 := by
    intro s hs
    refine zeta_ne_zero_near hH (by linarith [hs.1.1]) ?_
    rw [abs_le]; constructor <;> linarith [hs.2.1, hs.2.2]
  set c : ℂ := (2 : ℂ) + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  have hcU : c ∈ U := by
    rw [hU, Complex.mem_reProdIm, hcre, hcim]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨J, hJd, hJ0, hJexp⟩ := exists_log_rect hζd hζne hcU
  have hJre : ∀ s ∈ U, (J s).re = Real.log ‖riemannZeta s‖ - Real.log ‖riemannZeta c‖ := by
    intro s hs
    have h := congrArg norm (hJexp s hs)
    rw [Complex.norm_exp, norm_div] at h
    rw [← Real.log_div (norm_ne_zero_iff.mpr (hζne s hs)) (norm_ne_zero_iff.mpr (hζne c hcU)),
      ← h, Real.log_exp]
  have hlogc : -Real.log ‖riemannZeta c‖ ≤ Real.log 3 := by
    have := abs_log_norm_zeta_le (s := c) (by simp [hc])
    linarith [(abs_le.mp this).1]
  -- the closed rectangle R, in the coordinate z = s − (1/4 + iT)
  set X : ℝ := 3 / 4 + η with hX
  have hX0 : 0 < X := by positivity
  set sh : ℂ → ℂ := fun z => ((1 / 4 : ℝ) : ℂ) + T * I + z with hsh
  have hsh_re : ∀ z, (sh z).re = 1 / 4 + z.re := fun z => by simp [hsh]
  have hsh_im : ∀ z, (sh z).im = T + z.im := fun z => by simp [hsh]
  have hboxU : ∀ z ∈ (Icc 0 X ×ℂ Icc (-b) b), sh z ∈ U := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    rw [hU, Complex.mem_reProdIm, hsh_re, hsh_im]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  set U' : ℝ := 3 * L + Real.log 3 + 1 with hU'
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3' : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hU'pos : 0 < U' := by positivity
  have hJup : ∀ z ∈ (Icc 0 X ×ℂ Icc (-b) b), (J (sh z)).re ≤ U' - 1 := by
    intro z hz
    rw [hJre _ (hboxU z hz)]
    rw [Complex.mem_reProdIm] at hz
    have := hT₁ T hTT₁ (sh z) (by rw [hsh_re]; linarith [hz.1.1])
      (by rw [hsh_im, abs_le]; constructor <;> linarith [hz.2.1, hz.2.2])
    linarith
  have hden : ∀ z ∈ (Icc 0 X ×ℂ Icc (-b) b), (2 * U' : ℂ) - J (sh z) ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    simp at this
    linarith [hJup z hz]
  -- the right edge
  have hJright : ∀ y ∈ Icc (-b) b, ‖J (sh ((X : ℂ) + y * I))‖ ≤ M₀ := by
    intro y hy
    set S := (Icc σ₀ (5 / 2) ×ℂ Icc (T - b) (T + b)) with hS
    have hSU : S ⊆ U := by
      intro s hs
      rw [hS, Complex.mem_reProdIm] at hs
      rw [hU, Complex.mem_reProdIm]
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    have hSconv : Convex ℝ S :=
      ((convex_Icc _ _).linear_preimage Complex.reLm).inter
        ((convex_Icc _ _).linear_preimage Complex.imLm)
    have hdiff : ∀ x ∈ S, DifferentiableAt ℂ J x := fun x hx => (hJd x (hSU hx)).differentiableAt
    have hbound : ∀ x ∈ S, ‖deriv J x‖ ≤ C₀ := by
      intro x hx
      rw [(hJd x (hSU hx)).deriv]
      rw [hS, Complex.mem_reProdIm] at hx
      have := norm_logDeriv_le_of_le (σ₀ := σ₀) (σ := x.re) (by linarith) hx.1.1 x.im
      rwa [Complex.re_add_im] at this
    have hcS : c ∈ S := by
      rw [hS, Complex.mem_reProdIm, hcre, hcim]
      exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
    have hsS : sh ((X : ℂ) + y * I) ∈ S := by
      rw [hS, Complex.mem_reProdIm, hsh_re, hsh_im]
      have e1 : ((X : ℂ) + y * I).re = X := by simp
      have e2 : ((X : ℂ) + y * I).im = y := by simp
      rw [e1, e2, hX]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have h := hSconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound hcS hsS
    rw [hJ0, sub_zero] at h
    have hdist : ‖sh ((X : ℂ) + y * I) - c‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (sh ((X : ℂ) + y * I) - c).re = η - 1 := by
        simp [hsh, hc, hX]; ring
      have e2 : (sh ((X : ℂ) + y * I) - c).im = y := by simp [hsh, hc]
      rw [e1, e2]
      have h1 : |η - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith
    calc ‖J (sh ((X : ℂ) + y * I))‖ ≤ C₀ * ‖sh ((X : ℂ) + y * I) - c‖ := h
      _ ≤ C₀ * 2 := mul_le_mul_of_nonneg_left hdist hC₀0
      _ ≤ M₀ := by linarith
  -- φ = J/(2U' − J) in the shifted coordinate
  set f : ℂ → ℂ := fun z => J (sh z) / ((2 * U' : ℂ) - J (sh z)) with hf
  set ε : ℝ := M₀ / U' with hε
  have hε0 : 0 < ε := by positivity
  have hM₀U' : M₀ ≤ U' := by linarith
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hU'pos]; exact hM₀U'
  have hbox : closure (Ioo 0 X ×ℂ Ioo (-b) b) = (Icc 0 X ×ℂ Icc (-b) b) := closure_box hX0 hb0
  have hfd : DiffContOnCl ℂ f (Ioo 0 X ×ℂ Ioo (-b) b) := by
    apply DifferentiableOn.diffContOnCl
    rw [hbox]
    intro z hz
    have hJz : DifferentiableAt ℂ (fun z => J (sh z)) z := by
      have h1 : DifferentiableAt ℂ J (sh z) := (hJd _ (hboxU z hz)).differentiableAt
      exact h1.comp z (by simp only [hsh]; fun_prop)
    exact (hJz.div ((differentiableAt_const _).sub hJz) (hden z hz)).differentiableWithinAt
  have hfle : ∀ z ∈ (Icc 0 X ×ℂ Icc (-b) b), ‖f z‖ ≤ 1 := by
    intro z hz
    simp only [hf, norm_div]
    rw [div_le_one (norm_pos_iff.mpr (hden z hz))]
    exact norm_le_of_re_le (by linarith [hJup z hz]) hU'pos.le
  have hfright : ∀ y ∈ Icc (-b) b, ‖f ((X : ℂ) + y * I)‖ ≤ ε := by
    intro y hy
    have hJy := hJright y hy
    have hmem : (X : ℂ) + y * I ∈ (Icc 0 X ×ℂ Icc (-b) b) := by
      have e1 : ((X : ℂ) + y * I).re = X := by simp
      have e2 : ((X : ℂ) + y * I).im = y := by simp
      rw [Complex.mem_reProdIm, e1, e2]
      exact ⟨⟨hX0.le, le_rfl⟩, hy⟩
    have hd := hden _ hmem
    simp only [hf, norm_div]
    have hlow : U' ≤ ‖(2 * U' : ℂ) - J (sh ((X : ℂ) + y * I))‖ := by
      have := norm_sub_norm_le ((2 * U' : ℂ)) (J (sh ((X : ℂ) + y * I)))
      have h2 : ‖(2 * U' : ℂ)‖ = 2 * U' := by
        rw [show ((2 * U' : ℂ)) = ((2 * U' : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    rw [div_le_iff₀ (norm_pos_iff.mpr hd), hε]
    calc ‖J (sh ((X : ℂ) + y * I))‖ ≤ M₀ := hJy
      _ = M₀ / U' * U' := by field_simp
      _ ≤ M₀ / U' * ‖(2 * U' : ℂ) - J (sh ((X : ℂ) + y * I))‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hsieg := siegel hX0 hb0 hε0 hε1 hfd hfle hfright
  -- the bound near 1/2 + iT
  set Hlow : ℝ := Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 12 with hHlow
  have hHlow0 : 0 < Hlow := by positivity
  have hεH : ε ^ Hlow ≤ b / 256 := by
    rw [Real.rpow_def_of_pos hε0]
    have hlogε : Real.log ε ≤ Real.log M₀ - Real.log L := by
      rw [hε, Real.log_div hM₀pos.ne' hU'pos.ne']
      have : Real.log L ≤ Real.log U' := Real.log_le_log (by linarith) (by linarith)
      linarith
    have h1 : Real.log ε * Hlow ≤ -Real.log (256 / b) := by
      have h2 : Real.log ε * Hlow ≤ (Real.log M₀ - Real.log L) * Hlow :=
        mul_le_mul_of_nonneg_right hlogε hHlow0.le
      have h3 : Real.log (256 / b) ≤ Hlow * (Real.log L - Real.log M₀) := hcond
      nlinarith
    calc Real.exp (Real.log ε * Hlow) ≤ Real.exp (-Real.log (256 / b)) := Real.exp_le_exp.mpr h1
      _ = b / 256 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hJnear : ∀ w : ℂ, ‖w‖ ≤ b / 2 →
      ‖J (((1 / 2 : ℝ) : ℂ) + T * I + w)‖ ≤ b / 8 * Real.log T := by
    intro w hw
    set z : ℂ := ((1 / 4 : ℝ) : ℂ) + w with hz
    have hwre := Complex.abs_re_le_norm w
    have hwim := Complex.abs_im_le_norm w
    have hzre : z.re = 1 / 4 + w.re := by simp [hz]
    have hzim : z.im = w.im := by simp [hz]
    have hzbox : z ∈ (Icc 0 X ×ℂ Icc (-b) b) := by
      rw [Complex.mem_reProdIm, hzre, hzim]
      have a1 := abs_le.mp (hwre.trans hw)
      have a2 := abs_le.mp (hwim.trans hw)
      exact ⟨⟨by linarith [a1.1], by linarith [a1.2]⟩, ⟨by linarith [a2.1], by linarith [a2.2]⟩⟩
    have hHm : Hlow ≤ Hm X b z := by
      apply Hm_lower hb0 hb16 hη0
      · rw [hzre]; linarith [(abs_le.mp (hwre.trans hw)).1]
      · rw [hzim]; exact hwim.trans hw
    have hfz : ‖f z‖ ≤ b / 256 :=
      (hsieg z hzbox).trans ((Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hHm).trans hεH)
    have hshz : sh z = ((1 / 2 : ℝ) : ℂ) + T * I + w := by
      simp only [hsh, hz]; push_cast; ring
    rw [← hshz]
    have hd := hden z hzbox
    have hrel : J (sh z) * (1 + f z) = (2 * U' : ℂ) * f z := by
      simp only [hf]; field_simp; ring
    have h1f : (1 / 2 : ℝ) ≤ ‖1 + f z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-f z)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    have h2U : ‖(2 * U' : ℂ)‖ = 2 * U' := by
      rw [show ((2 * U' : ℂ)) = ((2 * U' : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hmain : ‖J (sh z)‖ * ‖1 + f z‖ = 2 * U' * ‖f z‖ := by
      rw [← norm_mul, hrel, norm_mul, h2U]
    have hJle : ‖J (sh z)‖ ≤ 4 * U' * ‖f z‖ := by
      have hpos : 0 < ‖1 + f z‖ := by linarith
      nlinarith [norm_nonneg (J (sh z)), norm_nonneg (f z)]
    have hU'8 : U' ≤ 8 * L := by linarith
    calc ‖J (sh z)‖ ≤ 4 * U' * ‖f z‖ := hJle
      _ ≤ 4 * U' * (b / 256) := mul_le_mul_of_nonneg_left hfz (by positivity)
      _ ≤ b / 8 * L := by nlinarith
  -- Γ-side contradiction
  have hHb : NoZeroNear T b := fun ρ hρ h0 h1 => hbδ.trans (hH ρ hρ h0 h1)
  set J' : ℂ → ℂ := fun w => J (((1 / 2 : ℝ) : ℂ) + T * I + w) with hJ'
  have hmemU : ∀ w : ℂ, ‖w‖ < b → ((1 / 2 : ℝ) : ℂ) + T * I + w ∈ U := by
    intro w hw
    have hwre := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le))
    have hwim := (abs_le.mp ((Complex.abs_im_le_norm w).trans hw.le))
    have e1 : (((1 / 2 : ℝ) : ℂ) + T * I + w).re = 1 / 2 + w.re := by simp
    have e2 : (((1 / 2 : ℝ) : ℂ) + T * I + w).im = T + w.im := by simp
    rw [hU, Complex.mem_reProdIm, e1, e2]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hJ'd : ∀ w : ℂ, ‖w‖ < b → HasDerivAt J' (deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I + w) /
      riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I + w)) w := by
    intro w hw
    exact (hJd _ (hmemU w hw)).comp_const_add _ w
  have hJ'an : AnalyticOnNhd ℂ J' (Metric.ball 0 b) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    exact (hJ'd w (mem_ball_zero_iff.mp hw)).differentiableAt.differentiableWithinAt
  exact hT₂ T hTT₂ b hb0 (by linarith) hHb J' hJ'an
    (fun w hw => (hJ'd w (by have := mem_closedBall_zero_iff.mp hw; linarith)).deriv)
    hJnear

/-! ### The asymptotic statements -/

/-- **Hall–Hayman, distance form.** For every `ε > 0` and all large `T`, ζ has a zero `ρ` with
`0 < Re ρ < 1` and `|Im ρ − T| ≤ (π/4 + ε) / log log log T`. -/
theorem eventually_zero_near_hallHayman {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im - T| ≤ (π / 4 + ε) / Real.log (Real.log (Real.log T)) := by
  have hπ := Real.pi_pos
  set η : ℝ := ε / (2 * π + ε) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hπη : π * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨T₀, K, hcore⟩ := core hη0 hη1
  set k : ℝ := π / 4 + ε / 2 with hk
  have hk0 : 0 < k := by positivity
  set ρ : ℝ := π * (1 + 2 * η) / (4 * k) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; nlinarith
  have hρ0 : 0 < ρ := by positivity
  set τ : ℝ := (1 - ρ) / 2 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  set C : ℝ := 24 * 256 / (k * τ) with hC
  have hlam : Tendsto (fun T : ℝ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have e1 : ∀ᶠ T in atTop, T₀ ≤ T := eventually_ge_atTop T₀
  have e2 : ∀ᶠ T : ℝ in atTop, max (2 * K) 1 ≤ Real.log (Real.log T) := hlam.eventually_ge_atTop _
  have e3 : ∀ᶠ T : ℝ in atTop, 16 * (π / 4 + ε) ≤ Real.log (Real.log (Real.log T)) :=
    ZeroGapsRate.tendsto_logloglog.eventually_ge_atTop _
  have e4 : ∀ᶠ T : ℝ in atTop, C ≤ Real.log (Real.log T) ^ τ :=
    ((tendsto_rpow_atTop hτ0).comp hlam).eventually_ge_atTop C
  filter_upwards [e1, e2, e3, e4] with T hT0 hT2 hT3 hT4
  set lam : ℝ := Real.log (Real.log T) with hlamdef
  set ℓ : ℝ := Real.log lam with hℓdef
  have hlam1 : 1 ≤ lam := (le_max_right _ _).trans hT2
  have hlamK : 2 * K ≤ lam := (le_max_left _ _).trans hT2
  have hlam0 : 0 < lam := by linarith
  have hℓ0 : 0 < ℓ := by
    have : 0 < 16 * (π / 4 + ε) := by positivity
    linarith
  set δ : ℝ := (π / 4 + ε) / ℓ with hδdef
  set b : ℝ := k / ℓ with hbdef
  have hb0 : 0 < b := div_pos hk0 hℓ0
  have hbδ : b < δ := div_lt_div_of_pos_right (by linarith) hℓ0
  have hδ : δ ≤ 1 / 16 := by rw [hδdef, div_le_iff₀ hℓ0]; linarith
  by_contra hno
  have hH : NoZeroNear T δ := by
    intro ρ' h0 h1 h2
    by_contra hle
    push Not at hle
    exact hno ⟨ρ', h0, h1, h2, hle⟩
  apply hcore T hT0 δ b hb0 hbδ hδ hH
  set P : ℝ := lam ^ τ with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hlam0 _
  have hexp : Real.exp (-(π * (1 + 2 * η) / (4 * b))) = lam ^ (-ρ) := by
    rw [Real.rpow_def_of_pos hlam0]
    congr 1
    rw [hbdef, hρ, ← hℓdef]
    field_simp
  have hlamρ : lam ^ (-ρ) * lam = P * P := by
    calc lam ^ (-ρ) * lam = lam ^ (-ρ) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = lam ^ (-ρ + 1) := (Real.rpow_add hlam0 _ _).symm
      _ = lam ^ (τ + τ) := by congr 1; rw [hτ]; ring
      _ = P * P := Real.rpow_add hlam0 _ _
  have h1 : Real.log (256 / b) ≤ 256 * ℓ / k := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 256 / b)
    rw [hbdef] at this ⊢
    have e : 256 / (k / ℓ) = 256 * ℓ / k := by field_simp
    rw [e] at this ⊢
    linarith
  have h2 : ℓ ≤ P / τ := Real.log_le_rpow_div hlam0.le hτ0
  have h3 : 256 * ℓ / k ≤ 256 * P / (k * τ) := by
    rw [div_le_div_iff₀ hk0 (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 256 * k)
    rw [le_div_iff₀ hτ0] at h2
    nlinarith
  have h4 : 256 * P / (k * τ) ≤ P * P / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : C ≤ P := hT4
    rw [hC, div_le_iff₀ (by positivity)] at this
    nlinarith
  have h5 : P * P / 24 ≤ lam ^ (-ρ) / 12 * (lam - K) := by
    have hq : 0 ≤ lam ^ (-ρ) := (Real.rpow_pos_of_pos hlam0 _).le
    rw [← hlamρ]
    nlinarith
  rw [hexp]
  linarith

/-- **Hall–Hayman (2000), window form.** For every `ε > 0` there is `T₀` such that for all
`T ≥ T₀`, ζ has a zero `ρ` with `0 < Re ρ < 1` and `T < Im ρ ≤ T + (π/2 + ε) / log log log T`. -/
theorem riemannZeta_zero_in_window_hallHayman {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      T < ρ.im ∧ ρ.im ≤ T + (π / 2 + ε) / Real.log (Real.log (Real.log T)) := by
  have hπ := Real.pi_pos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (eventually_zero_near_hallHayman (ε := ε / 4)
    (by positivity))
  have h2 : ∀ᶠ T : ℝ in atTop, 1 < T := eventually_gt_atTop 1
  have h3 : ∀ᶠ T : ℝ in atTop, 1 < Real.log T := Real.tendsto_log_atTop.eventually_gt_atTop 1
  have h3' : ∀ᶠ T : ℝ in atTop, 1 < Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 1
  have h4 : ∀ᶠ T : ℝ in atTop, 0 < Real.log (Real.log (Real.log T)) :=
    ZeroGapsRate.tendsto_logloglog.eventually_gt_atTop 0
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((((eventually_ge_atTop T₁).and h2).and
    (h3.and h3')).and h4)
  refine ⟨T₂, fun T hT => ?_⟩
  obtain ⟨⟨⟨hTT₁, hT1⟩, hlog1, hlog2⟩, hℓ0⟩ := hT₂ T hT
  set ℓ : ℝ := Real.log (Real.log (Real.log T)) with hℓdef
  set d : ℝ := (π / 4 + ε / 2) / ℓ with hd
  have hd0 : 0 < d := by positivity
  set T' : ℝ := T + d with hT'
  have hmono : ℓ ≤ Real.log (Real.log (Real.log T')) := by
    have a1 : Real.log T ≤ Real.log T' := Real.log_le_log (by linarith) (by linarith)
    have a2 : Real.log (Real.log T) ≤ Real.log (Real.log T') := Real.log_le_log (by linarith) a1
    exact Real.log_le_log (by linarith) a2
  obtain ⟨ρ, h0, hre0, hre1, him⟩ := hT₁ T' (by linarith)
  have hd' : (π / 4 + ε / 4) / Real.log (Real.log (Real.log T')) ≤ (π / 4 + ε / 4) / ℓ :=
    div_le_div_of_nonneg_left (by positivity) hℓ0 hmono
  have hlt : (π / 4 + ε / 4) / ℓ < d := div_lt_div_of_pos_right (by linarith) hℓ0
  have him' := abs_le.mp (him.trans hd')
  refine ⟨ρ, h0, hre0, hre1, by linarith [him'.1], ?_⟩
  have e : (π / 2 + ε) / ℓ = d + (π / 4 + ε / 4) / ℓ + (ε / 4) / ℓ := by
    rw [hd]; field_simp; ring
  have : 0 ≤ (ε / 4) / ℓ := by positivity
  linarith [him'.2]

/-- **Hall–Hayman (2000), consecutive-ordinate form.** For every `ε > 0`,
`γ' − γ ≤ (π/2 + ε) / log log log γ` for consecutive ordinates `γ < γ'` of zeros in the critical
strip, once `γ` is large. -/
theorem riemannZeta_zero_gap_hallHayman {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T₀ ≤ ρ.im →
      ∃ ρ' : ℂ, riemannZeta ρ' = 0 ∧ 0 < ρ'.re ∧ ρ'.re < 1 ∧ ρ.im < ρ'.im ∧
        ρ'.im ≤ ρ.im + (π / 2 + ε) / Real.log (Real.log (Real.log ρ.im)) := by
  obtain ⟨T₀, hT₀⟩ := riemannZeta_zero_in_window_hallHayman hε
  exact ⟨T₀, fun ρ _ _ _ hρ => hT₀ ρ.im hρ⟩

end LeanClassics.HallHayman
