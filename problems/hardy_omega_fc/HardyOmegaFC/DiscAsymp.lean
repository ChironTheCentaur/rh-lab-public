import HardyOmegaFC.DiscFourier
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gauss circle problem, rung C4: the asymptotic of the disc transform `I`

`HardyC3.I t = 2 ∫_{-1}^{1} √(1-y²) cos(2πty) dy` (`= J₁(2πt)/t`, numerically only). Main result:

* `abs_I_sub_main_le : ∀ t ≥ 1, |I t - π⁻¹ t^{-3/2} cos(2πt - 3π/4)| ≤ 40 t^{-5/2}`,
  and `I_asymp`, the `∃ C` form asked for in PLAN_C.md.

Route (contour, Watson): `f(z) = √(1-z) √(1+z) e^{-2πitz}` (principal branches, `csq`) is continuous on the closed
rectangle `[-1,1] × [-1,0]` and holomorphic inside, so Cauchy–Goursat moves `∫_{-1}^{1}` onto the two vertical sides
`±1 - i[0,1]` and the bottom side `[-1,1] - i`. On the right side `√(1-z) = √s e^{iπ/4}` and on the left
`√(1+z) = √s e^{-iπ/4}`; replacing `√(2 ∓ is)` by `√2` costs `|√w - √2| ≤ |w-2|/√2 = s/√2`. The bottom side is
`O(e^{-2πt})`. What is left is `∫_0^1 √s e^{-2πts} ds = Γ(3/2)(2πt)^{-3/2} + O(t^{-5/2})` (Mathlib's
`integral_rpow_mul_exp_neg_mul_Ioi`). No limit in the height is taken (height 1 suffices).
-/

open Real MeasureTheory Set intervalIntegral
open scoped FourierTransform

namespace HardyC4

/-! ## The principal square root -/

/-- Principal square root `z ^ (1/2)`. -/
noncomputable def csq (z : ℂ) : ℂ := z ^ (((1:ℝ) / 2 : ℝ) : ℂ)

theorem csq_sq (z : ℂ) : csq z ^ 2 = z := by
  unfold csq
  have : (((1:ℝ) / 2 : ℝ) : ℂ) = ((2:ℕ) : ℂ)⁻¹ := by push_cast; ring
  rw [this]; exact Complex.cpow_nat_inv_pow z two_ne_zero

theorem norm_csq (z : ℂ) : ‖csq z‖ = √‖z‖ := by
  unfold csq; rw [Complex.norm_cpow_real, Real.sqrt_eq_rpow]

theorem re_csq_nonneg (z : ℂ) : 0 ≤ (csq z).re := by
  unfold csq; rw [Complex.cpow_ofReal_re]
  apply mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, Real.pi_pos]

theorem csq_ofReal {x : ℝ} (hx : 0 ≤ x) : csq x = ((√x : ℝ) : ℂ) := by
  unfold csq; rw [← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

/-- `|√w - √2| ≤ |w - 2| / √2` (the real part of a principal root is `≥ 0`). -/
theorem norm_csq_sub_le (w : ℂ) : ‖csq w - ((√2 : ℝ) : ℂ)‖ ≤ ‖w - 2‖ / √2 := by
  have h2 : csq w ^ 2 = w := csq_sq w
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : w - 2 = (csq w - ((√2 : ℝ) : ℂ)) * (csq w + ((√2 : ℝ) : ℂ)) := by
    linear_combination -h2 + hs2
  have hlow : √2 ≤ ‖csq w + ((√2 : ℝ) : ℂ)‖ := by
    calc √2 ≤ (csq w + ((√2 : ℝ) : ℂ)).re := by
            simp only [Complex.add_re, Complex.ofReal_re]; linarith [re_csq_nonneg w]
      _ ≤ _ := Complex.re_le_norm _
  rw [le_div_iff₀ (by positivity), hfac, norm_mul]
  exact mul_le_mul_of_nonneg_left hlow (norm_nonneg _)

theorem continuousAt_csq {z : ℂ} (hz : 0 ≤ z.re ∨ z.im ≠ 0) : ContinuousAt csq z :=
  Complex.continuousAt_cpow_const_of_re_pos hz (by simp)

theorem differentiableAt_csq {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ csq z :=
  (differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hz) :)

/-- `√(s i) = √s e^{iπ/4}` for `s ≥ 0`. -/
theorem csq_mul_I {s : ℝ} (hs : 0 ≤ s) :
    csq (s * Complex.I) = ((√s : ℝ) : ℂ) * Complex.exp (π / 4 * Complex.I) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [csq]
  unfold csq
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hs.ne') Complex.I_ne_zero),
    Complex.log_ofReal_mul hs Complex.I_ne_zero, Complex.log_I, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `√(-s i) = √s e^{-iπ/4}` for `s ≥ 0`. -/
theorem csq_mul_neg_I {s : ℝ} (hs : 0 ≤ s) :
    csq (s * -Complex.I) = ((√s : ℝ) : ℂ) * Complex.exp (-(π / 4) * Complex.I) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [csq]
  unfold csq
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hs.ne') (neg_ne_zero.2 Complex.I_ne_zero)),
    Complex.log_ofReal_mul hs (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ## The contour shift -/

/-- `f(z) = √(1-z) √(1+z) e^{-2πitz}`. -/
noncomputable def F (t : ℝ) (z : ℂ) : ℂ :=
  csq (1 - z) * csq (1 + z) * Complex.exp (-(2 * π * t * Complex.I) * z)

theorem F_continuousAt (t : ℝ) {z : ℂ} (h1 : 0 ≤ (1 - z).re ∨ (1 - z).im ≠ 0)
    (h2 : 0 ≤ (1 + z).re ∨ (1 + z).im ≠ 0) : ContinuousAt (F t) z := by
  unfold F
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (by fun_prop)
  · exact (continuousAt_csq h1).comp (by fun_prop : ContinuousAt (fun z : ℂ => 1 - z) z)
  · exact (continuousAt_csq h2).comp (by fun_prop : ContinuousAt (fun z : ℂ => 1 + z) z)

theorem F_differentiableAt (t : ℝ) {z : ℂ} (h1 : 0 < (1 - z).re) (h2 : 0 < (1 + z).re) :
    DifferentiableAt ℂ (F t) z := by
  unfold F
  refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) (by fun_prop)
  · exact (differentiableAt_csq h1).comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z)
  · exact (differentiableAt_csq h2).comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 + z) z)

/-- Cauchy–Goursat on `[-1,1] × [-1,0]`, with the vertical sides written as `±1 - is`, `s ∈ [0,1]`. -/
theorem contour (t : ℝ) :
    ∫ x in (-1:ℝ)..1, F t x = (∫ x in (-1:ℝ)..1, F t (x - Complex.I))
      + Complex.I * (∫ s in (0:ℝ)..1, F t (1 - s * Complex.I))
      - Complex.I * (∫ s in (0:ℝ)..1, F t (-1 - s * Complex.I)) := by
  have H := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn (F t)
    (-1 : ℂ) (1 - Complex.I) ?_ ?_
  · simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
      Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im, zero_sub,
      Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at H
    have hR : ∫ s in (0:ℝ)..1, F t (1 - s * Complex.I)
        = -∫ y in (0:ℝ)..(-1), F t (((1:ℝ):ℂ) + y * Complex.I) := by
      rw [integral_symm (f := fun y : ℝ => F t (((1:ℝ):ℂ) + y * Complex.I)) (-1:ℝ) 0, neg_neg]
      have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
        (fun y : ℝ => F t (((1:ℝ):ℂ) + y * Complex.I))
      simp only [neg_zero] at this
      rw [← this]
      refine integral_congr fun s _ => ?_
      show F t _ = F t _; congr 1; push_cast; ring
    have hL : ∫ s in (0:ℝ)..1, F t (-1 - s * Complex.I)
        = -∫ y in (0:ℝ)..(-1), F t (((-1:ℝ):ℂ) + y * Complex.I) := by
      rw [integral_symm (f := fun y : ℝ => F t (((-1:ℝ):ℂ) + y * Complex.I)) (-1:ℝ) 0, neg_neg]
      have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
        (fun y : ℝ => F t (((-1:ℝ):ℂ) + y * Complex.I))
      simp only [neg_zero] at this
      rw [← this]
      refine integral_congr fun s _ => ?_
      show F t _ = F t _; congr 1; push_cast; ring
    have hB : ∫ x in (-1:ℝ)..1, F t (x - Complex.I) = ∫ x in (-1:ℝ)..1, F t (x + (-1:ℝ) * Complex.I) := by
      refine integral_congr fun s _ => ?_
      show F t _ = F t _; congr 1; push_cast; ring
    rw [hR, hL, hB]
    push_cast at H ⊢
    linear_combination H
  · intro z hz
    rw [Complex.mem_reProdIm] at hz
    simp only [Complex.neg_re, Complex.one_re, Complex.sub_re, Complex.I_re, sub_zero,
      Complex.neg_im, Complex.one_im, neg_zero, Complex.sub_im, Complex.I_im, zero_sub] at hz
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_ge (by norm_num)] at hz
    refine (F_continuousAt t ?_ ?_).continuousWithinAt
    · left; simp only [Complex.sub_re, Complex.one_re]; linarith [hz.1.2]
    · left; simp only [Complex.add_re, Complex.one_re]; linarith [hz.1.1]
  · intro z hz
    rw [Complex.mem_reProdIm] at hz
    simp only [Complex.neg_re, Complex.one_re, Complex.sub_re, Complex.I_re, sub_zero,
      Complex.neg_im, Complex.one_im, neg_zero, Complex.sub_im, Complex.I_im, zero_sub] at hz
    norm_num at hz
    refine (F_differentiableAt t ?_ ?_).differentiableWithinAt
    · simp only [Complex.sub_re, Complex.one_re]; linarith [hz.1.2]
    · simp only [Complex.add_re, Complex.one_re]; linarith [hz.1.1]

/-- On the real segment, `f` is the integrand of C3's `integral_sqrt_mul_exp`. -/
theorem integral_F_real (t : ℝ) : ∫ x in (-1:ℝ)..1, F t x = ((HardyC3.I t / 2 : ℝ) : ℂ) := by
  rw [← HardyC3.integral_sqrt_mul_exp]
  refine integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  simp only [F]
  rw [show (1:ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    show (1:ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; ring,
    csq_ofReal (by linarith [hx.2]), csq_ofReal (by linarith [hx.1]),
    ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith [hx.2]), Real.fourierChar_apply]
  congr 2
  · ring_nf
  · push_cast; ring

/-! ## Laplace integrals on `[0,1]` -/

theorem rpow_three_half {s : ℝ} (hs : 0 < s) : s ^ ((5:ℝ) / 2 - 1) = s * √s := by
  rw [show (5:ℝ) / 2 - 1 = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]

theorem rpow_one_half {s : ℝ} (_hs : 0 < s) : s ^ ((3:ℝ) / 2 - 1) = √s := by
  rw [show (3:ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

theorem integrableOn_laplace {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s ^ (b - 1) * rexp (-(a * s))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b - 1) (p := 1) (b := a) (by linarith) one_pos ha
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

theorem integrableOn_s32 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s * √s * rexp (-(a * s))) (Ioi 0) :=
  (integrableOn_laplace (b := 5 / 2) (by norm_num) ha).congr_fun
    (fun s hs => by beta_reduce; rw [rpow_three_half hs]) measurableSet_Ioi

theorem integrableOn_s12 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => √s * rexp (-(a * s))) (Ioi 0) :=
  (integrableOn_laplace (b := 3 / 2) (by norm_num) ha).congr_fun
    (fun s hs => by beta_reduce; rw [rpow_one_half hs]) measurableSet_Ioi

theorem integral_Ioi_s32 {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi 0, s * √s * rexp (-(a * s)) = (1 / a) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [rpow_three_half hs]

theorem integral_Ioi_s12 {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi 0, √s * rexp (-(a * s)) = (1 / a) ^ ((3:ℝ) / 2) * Real.Gamma (3 / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [rpow_one_half hs]

/-- `∫_0^1 s^{3/2} e^{-as} ds ≤ Γ(5/2) a^{-5/2}`. -/
theorem laplace32_le {a : ℝ} (ha : 0 < a) :
    ∫ s in (0:ℝ)..1, s * √s * rexp (-(a * s)) ≤ (1 / a) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) := by
  rw [integral_of_le zero_le_one, ← integral_Ioi_s32 ha]
  refine setIntegral_mono_set (integrableOn_s32 ha) ?_ (Ioc_subset_Ioi_self.eventuallyLE)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have : (0:ℝ) < s := hs
  positivity

/-- `|∫_0^1 s^{1/2} e^{-as} ds - Γ(3/2) a^{-3/2}| ≤ Γ(5/2) a^{-5/2}`. -/
theorem laplace12_sub {a : ℝ} (ha : 0 < a) :
    |(∫ s in (0:ℝ)..1, √s * rexp (-(a * s))) - (1 / a) ^ ((3:ℝ) / 2) * Real.Gamma (3 / 2)|
      ≤ (1 / a) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) := by
  have hsplit : ∫ s in Ioi 0, √s * rexp (-(a * s))
      = (∫ s in Ioc 0 1, √s * rexp (-(a * s))) + ∫ s in Ioi 1, √s * rexp (-(a * s)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_s12 ha).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_s12 ha).mono_set (Ioi_subset_Ioi zero_le_one)), Ioc_union_Ioi_eq_Ioi zero_le_one]
  have htail_nn : 0 ≤ ∫ s in Ioi 1, √s * rexp (-(a * s)) :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity
  have htail_le : ∫ s in Ioi 1, √s * rexp (-(a * s)) ≤ (1 / a) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) := by
    rw [← integral_Ioi_s32 ha]
    calc ∫ s in Ioi 1, √s * rexp (-(a * s)) ≤ ∫ s in Ioi 1, s * √s * rexp (-(a * s)) := by
          refine setIntegral_mono_on ((integrableOn_s12 ha).mono_set (Ioi_subset_Ioi zero_le_one))
            ((integrableOn_s32 ha).mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun s hs => ?_
          have h1 : (1:ℝ) < s := hs
          have := Real.sqrt_nonneg s
          have := Real.exp_pos (-(a * s))
          nlinarith [mul_nonneg this.le (Real.sqrt_nonneg s)]
      _ ≤ ∫ s in Ioi 0, s * √s * rexp (-(a * s)) := by
          refine setIntegral_mono_set (integrableOn_s32 ha) ?_
            ((Ioi_subset_Ioi zero_le_one).eventuallyLE)
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
          have : (0:ℝ) < s := hs
          positivity
  rw [integral_of_le zero_le_one, ← integral_Ioi_s12 ha, hsplit, abs_le]
  constructor <;> linarith

/-! ## The three sides -/

/-- `e^{iπ/4}`, `e^{-iπ/4}`, `e^{-2πit}`, `e^{2πit}`. -/
noncomputable def ωp : ℂ := Complex.exp ((π / 4 : ℝ) * Complex.I)
noncomputable def ωm : ℂ := Complex.exp ((-(π / 4) : ℝ) * Complex.I)
noncomputable def cp (t : ℝ) : ℂ := Complex.exp ((-(2 * π * t) : ℝ) * Complex.I)
noncomputable def cm (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

/-- The Laplace integral left after the contour shift. -/
noncomputable def A (t : ℝ) : ℝ := ∫ s in (0:ℝ)..1, √s * rexp (-(2 * π * t * s))

theorem norm_ωp : ‖ωp‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem norm_ωm : ‖ωm‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem norm_cp (t : ℝ) : ‖cp t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem norm_cm (t : ℝ) : ‖cm t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem F_right (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    F t (1 - s * Complex.I)
      = (((√s : ℝ) : ℂ) * ωp * cp t * ((rexp (-(2 * π * t * s)) : ℝ) : ℂ)) * csq (2 - s * Complex.I) := by
  unfold F ωp cp
  rw [show (1:ℂ) - (1 - s * Complex.I) = s * Complex.I by ring, csq_mul_I hs,
    show (1:ℂ) + (1 - s * Complex.I) = 2 - s * Complex.I by ring, Complex.ofReal_exp]
  have : Complex.exp (-(2 * π * t * Complex.I) * (1 - s * Complex.I))
      = Complex.exp ((-(2 * π * t) : ℝ) * Complex.I) * Complex.exp ((-(2 * π * t * s) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; linear_combination (2 * π * t * s) * Complex.I_sq
  rw [this]; push_cast; ring

theorem F_left (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    F t (-1 - s * Complex.I)
      = (((√s : ℝ) : ℂ) * ωm * cm t * ((rexp (-(2 * π * t * s)) : ℝ) : ℂ)) * csq (2 + s * Complex.I) := by
  unfold F ωm cm
  rw [show (1:ℂ) - (-1 - s * Complex.I) = 2 + s * Complex.I by ring,
    show (1:ℂ) + (-1 - s * Complex.I) = s * -Complex.I by ring, csq_mul_neg_I hs, Complex.ofReal_exp]
  have : Complex.exp (-(2 * π * t * Complex.I) * (-1 - s * Complex.I))
      = Complex.exp ((2 * π * t : ℝ) * Complex.I) * Complex.exp ((-(2 * π * t * s) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; linear_combination (2 * π * t * s) * Complex.I_sq
  rw [this]; push_cast; ring

theorem side_bound {s : ℝ} (hs : 0 ≤ s) (ω c : ℂ) (hω : ‖ω‖ = 1) (hc : ‖c‖ = 1) (e : ℝ) (he : 0 ≤ e) (w : ℂ)
    (hw : ‖w - 2‖ = s) :
    ‖(((√s : ℝ) : ℂ) * ω * c * (e : ℂ)) * csq w - (((√2 : ℝ) : ℂ) * ω * c) * ((√s * e : ℝ) : ℂ)‖
      ≤ s * √s * e := by
  have : (((√s : ℝ) : ℂ) * ω * c * (e : ℂ)) * csq w - (((√2 : ℝ) : ℂ) * ω * c) * ((√s * e : ℝ) : ℂ)
      = (((√s : ℝ) : ℂ) * ω * c * (e : ℂ)) * (csq w - ((√2 : ℝ) : ℂ)) := by push_cast; ring
  rw [this, norm_mul, norm_mul, norm_mul, norm_mul, hω, hc, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg he]
  have h1 := norm_csq_sub_le w
  rw [hw] at h1
  have h2 : s / √2 ≤ s := div_le_self hs (Real.one_le_sqrt.2 (by norm_num))
  have h3 : 0 ≤ √s * e := mul_nonneg (Real.sqrt_nonneg _) he
  calc √s * 1 * 1 * e * ‖csq w - ((√2 : ℝ) : ℂ)‖ = (√s * e) * ‖csq w - ((√2 : ℝ) : ℂ)‖ := by ring
    _ ≤ (√s * e) * s := mul_le_mul_of_nonneg_left (h1.trans h2) h3
    _ = s * √s * e := by ring

theorem continuous_right (t : ℝ) : Continuous fun s : ℝ => F t (1 - s * Complex.I) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  refine ContinuousAt.comp (g := F t) (F_continuousAt t ?_ ?_) (by fun_prop)
  · left; simp
  · left; simp

theorem continuous_left (t : ℝ) : Continuous fun s : ℝ => F t (-1 - s * Complex.I) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  refine ContinuousAt.comp (g := F t) (F_continuousAt t ?_ ?_) (by fun_prop)
  · left; simp
  · left; simp

/-- One vertical side: `|∫_0^1 f(±1 - is) ds - √2 ω c A(t)| ≤ Γ(5/2)(2πt)^{-5/2}`. -/
theorem vertical_bound {t : ℝ} (ht : 0 < t) (g : ℝ → ℂ) (hg : Continuous g) (ω c : ℂ) (hω : ‖ω‖ = 1)
    (hc : ‖c‖ = 1) (w : ℝ → ℂ) (hw : ∀ s, 0 ≤ s → ‖w s - 2‖ = s)
    (hgs : ∀ s, 0 ≤ s → g s = (((√s : ℝ) : ℂ) * ω * c * ((rexp (-(2 * π * t * s)) : ℝ) : ℂ)) * csq (w s)) :
    ‖(∫ s in (0:ℝ)..1, g s) - (((√2 : ℝ) : ℂ) * ω * c) * (A t : ℂ)‖
      ≤ (1 / (2 * π * t)) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) := by
  have ha : 0 < 2 * π * t := by positivity
  have hA : (((√2 : ℝ) : ℂ) * ω * c) * (A t : ℂ)
      = ∫ s in (0:ℝ)..1, (((√2 : ℝ) : ℂ) * ω * c) * ((√s * rexp (-(2 * π * t * s)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, A]
  rw [hA, ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (laplace32_le ha)
  refine Filter.Eventually.of_forall fun s hs => ?_
  have hs0 : 0 ≤ s := hs.1.le
  rw [hgs s hs0]
  exact side_bound hs0 ω c hω hc _ (Real.exp_pos _).le (w s) (hw s hs0)

theorem right_bound {t : ℝ} (ht : 0 < t) :
    ‖(∫ s in (0:ℝ)..1, F t (1 - s * Complex.I)) - (((√2 : ℝ) : ℂ) * ωp * cp t) * (A t : ℂ)‖
      ≤ (1 / (2 * π * t)) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) :=
  vertical_bound ht _ (continuous_right t) ωp (cp t) norm_ωp (norm_cp t) (fun s => 2 - s * Complex.I)
    (fun s hs => by simp [abs_of_nonneg hs]) (fun s hs => F_right t hs)

theorem left_bound {t : ℝ} (ht : 0 < t) :
    ‖(∫ s in (0:ℝ)..1, F t (-1 - s * Complex.I)) - (((√2 : ℝ) : ℂ) * ωm * cm t) * (A t : ℂ)‖
      ≤ (1 / (2 * π * t)) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2) :=
  vertical_bound ht _ (continuous_left t) ωm (cm t) norm_ωm (norm_cm t) (fun s => 2 + s * Complex.I)
    (fun s hs => by simp [abs_of_nonneg hs]) (fun s hs => F_left t hs)

/-- The bottom side `[-1,1] - i` is `O(e^{-2πt})`. -/
theorem bottom_bound (t : ℝ) :
    ‖∫ x in (-1:ℝ)..1, F t (x - Complex.I)‖ ≤ 8 * rexp (-(2 * π * t)) := by
  have hsq : ∀ w : ℂ, ‖w‖ ≤ 3 → ‖csq w‖ ≤ 2 := by
    intro w hw
    rw [norm_csq, Real.sqrt_le_iff]; constructor <;> norm_num; linarith
  have hpt : ∀ x ∈ Ioc (-1:ℝ) 1, ‖F t (x - Complex.I)‖ ≤ 4 * rexp (-(2 * π * t)) := by
    intro x hx
    have h1 : ‖csq (1 - (x - Complex.I))‖ ≤ 2 := by
      refine hsq _ ?_
      rw [show (1:ℂ) - (x - Complex.I) = ((1 - x : ℝ) : ℂ) + Complex.I by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
      linarith [hx.1]
    have h2 : ‖csq (1 + (x - Complex.I))‖ ≤ 2 := by
      refine hsq _ ?_
      rw [show (1:ℂ) + (x - Complex.I) = ((1 + x : ℝ) : ℂ) - Complex.I by push_cast; ring]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have h3 : ‖Complex.exp (-(2 * π * t * Complex.I) * (x - Complex.I))‖ = rexp (-(2 * π * t)) := by
      rw [Complex.norm_exp]; congr 1; simp
    unfold F
    rw [norm_mul, norm_mul, h3]
    have := Real.exp_pos (-(2 * π * t))
    calc ‖csq (1 - (↑x - Complex.I))‖ * ‖csq (1 + (↑x - Complex.I))‖ * rexp (-(2 * π * t))
        ≤ 2 * 2 * rexp (-(2 * π * t)) := by gcongr
      _ = 4 * rexp (-(2 * π * t)) := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Filter.Eventually.of_forall hpt) intervalIntegrable_const).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; linarith

/-! ## Assembly -/

/-- `Γ(5/2) (2πt)^{-5/2}`, the unit of the remainder. -/
noncomputable def G5 (t : ℝ) : ℝ := (1 / (2 * π * t)) ^ ((5:ℝ) / 2) * Real.Gamma (5 / 2)

/-- The complex main term is real: `i√2 A (e^{-iθ} - e^{iθ}) = 2√2 A sin θ`, `θ = 2πt - π/4`. -/
theorem main_complex (t : ℝ) :
    Complex.I * ((((√2 : ℝ) : ℂ) * ωp * cp t) * (A t : ℂ))
      - Complex.I * ((((√2 : ℝ) : ℂ) * ωm * cm t) * (A t : ℂ))
      = ((2 * √2 * A t * Real.sin (2 * π * t - π / 4) : ℝ) : ℂ) := by
  set θ : ℝ := 2 * π * t - π / 4 with hθ
  have hp : ωp * cp t = Complex.exp (-(θ : ℂ) * Complex.I) := by
    unfold ωp cp; rw [← Complex.exp_add]; congr 1; rw [hθ]; push_cast; ring
  have hm : ωm * cm t = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold ωm cm; rw [← Complex.exp_add]; congr 1; rw [hθ]; push_cast; ring
  have key : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)
      = -2 * Complex.I * Complex.sin θ := by
    rw [Complex.sin]
    linear_combination (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_sq
  have : Complex.I * ((((√2 : ℝ) : ℂ) * ωp * cp t) * (A t : ℂ))
      - Complex.I * ((((√2 : ℝ) : ℂ) * ωm * cm t) * (A t : ℂ))
      = Complex.I * ((√2 : ℝ) : ℂ) * (A t : ℂ) * (ωp * cp t - ωm * cm t) := by ring
  rw [this, hp, hm, key, ← Complex.ofReal_sin]; push_cast
  linear_combination (-2 * ((√2 : ℝ) : ℂ) * (A t : ℂ) * (Complex.sin θ)) * Complex.I_sq

/-- `|I(t)/2 - 2√2 A(t) sin(2πt - π/4)| ≤ 8 e^{-2πt} + 2 Γ(5/2)(2πt)^{-5/2}`. -/
theorem half_bound {t : ℝ} (ht : 0 < t) :
    |HardyC3.I t / 2 - 2 * √2 * A t * Real.sin (2 * π * t - π / 4)| ≤ 8 * rexp (-(2 * π * t)) + 2 * G5 t := by
  have hJ := contour t
  rw [integral_F_real] at hJ
  have hdiff : ((HardyC3.I t / 2 - 2 * √2 * A t * Real.sin (2 * π * t - π / 4) : ℝ) : ℂ)
      = (∫ x in (-1:ℝ)..1, F t (x - Complex.I))
        + Complex.I * ((∫ s in (0:ℝ)..1, F t (1 - s * Complex.I)) - (((√2 : ℝ) : ℂ) * ωp * cp t) * (A t : ℂ))
        - Complex.I * ((∫ s in (0:ℝ)..1, F t (-1 - s * Complex.I)) - (((√2 : ℝ) : ℂ) * ωm * cm t) * (A t : ℂ)) := by
    rw [Complex.ofReal_sub, hJ, ← main_complex]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  set X := ∫ x in (-1:ℝ)..1, F t (x - Complex.I)
  set Y := (∫ s in (0:ℝ)..1, F t (1 - s * Complex.I)) - (((√2 : ℝ) : ℂ) * ωp * cp t) * (A t : ℂ)
  set Z := (∫ s in (0:ℝ)..1, F t (-1 - s * Complex.I)) - (((√2 : ℝ) : ℂ) * ωm * cm t) * (A t : ℂ)
  have n1 := norm_sub_le (X + Complex.I * Y) (Complex.I * Z)
  have n2 := norm_add_le X (Complex.I * Y)
  rw [norm_mul, Complex.norm_I, one_mul] at n1 n2
  have h1 := bottom_bound t
  have h2 := right_bound ht
  have h3 := left_bound ht
  unfold G5; linarith

theorem Gamma_three_half : Real.Gamma (3 / 2) = √π / 2 := by
  rw [show (3:ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

theorem Gamma_five_half_le : Real.Gamma (5 / 2) ≤ 3 / 2 := by
  rw [show (5:ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_three_half]
  have : √π ≤ 2 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  linarith

theorem rpow_neg_three_half {t : ℝ} (ht : 0 < t) : t ^ (-(3:ℝ) / 2) = (t * √t)⁻¹ := by
  rw [show -(3:ℝ) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- The main term: `4√2 Γ(3/2) (2πt)^{-3/2} sin(2πt - π/4) = π⁻¹ t^{-3/2} cos(2πt - 3π/4)`. -/
theorem main_real {t : ℝ} (ht : 0 < t) :
    4 * √2 * ((1 / (2 * π * t)) ^ ((3:ℝ) / 2) * Real.Gamma (3 / 2)) * Real.sin (2 * π * t - π / 4)
      = π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4) := by
  have ha : 0 < 2 * π * t := by positivity
  rw [show 2 * π * t - 3 * π / 4 = (2 * π * t - π / 4) - π / 2 by ring, Real.cos_sub_pi_div_two,
    rpow_neg_three_half ht, Gamma_three_half,
    show (3:ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_div' _ ha.le, Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have h2 : 0 < √2 := by positivity
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have htt : 0 < √t := Real.sqrt_pos.2 ht
  field_simp
  ring

theorem exp_le_rpow {t : ℝ} (ht : 1 ≤ t) : rexp (-(2 * π * t)) ≤ t ^ (-(5:ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  rw [Real.exp_neg, show -(5:ℝ) / 2 = -(5 / 2) by ring, Real.rpow_neg ht0.le]
  refine inv_anti₀ (by positivity) ?_
  have h1 : t ^ ((5:ℝ) / 2) ≤ t ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h2 : (2 * π * t) ^ 3 / Nat.factorial 3 ≤ rexp (2 * π * t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 3
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h1
  have h3 : t ^ 3 ≤ (2 * π * t) ^ 3 / Nat.factorial 3 := by
    rw [mul_pow, mul_pow]; norm_num [Nat.factorial]
    have : (4:ℝ) ^ 3 ≤ (2 * π) ^ 3 := by
      gcongr; linarith [Real.two_le_pi]
    nlinarith [pow_pos ht0 3]
  linarith

theorem G5_le {t : ℝ} (ht : 1 ≤ t) : G5 t ≤ 3 / 2 * t ^ (-(5:ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  unfold G5
  have h1 : (1 / (2 * π * t)) ^ ((5:ℝ) / 2) ≤ t ^ (-(5:ℝ) / 2) := by
    rw [show -(5:ℝ) / 2 = -(5 / 2) by ring, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [one_div]; refine inv_anti₀ ht0 ?_
    nlinarith [Real.two_le_pi]
  have h2 := Gamma_five_half_le
  have h3 : 0 ≤ (1 / (2 * π * t)) ^ ((5:ℝ) / 2) := by positivity
  have h4 : 0 ≤ Real.Gamma (5 / 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have h5 : 0 ≤ t ^ (-(5:ℝ) / 2) := by positivity
  nlinarith

/-- **Rung C4.** `|I t - π⁻¹ t^{-3/2} cos(2πt - 3π/4)| ≤ 40 t^{-5/2}` for `t ≥ 1`. -/
theorem abs_I_sub_main_le {t : ℝ} (ht : 1 ≤ t) :
    |HardyC3.I t - π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)| ≤ 40 * t ^ (-(5:ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  have hh := half_bound ht0
  have hA := laplace12_sub (a := 2 * π * t) (by positivity)
  rw [← A] at hA
  have hm := main_real ht0
  set S := Real.sin (2 * π * t - π / 4)
  set G3 := (1 / (2 * π * t)) ^ ((3:ℝ) / 2) * Real.Gamma (3 / 2)
  have hS : |S| ≤ 1 := Real.abs_sin_le_one _
  have hdecomp : HardyC3.I t - π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)
      = 2 * (HardyC3.I t / 2 - 2 * √2 * A t * S) + 4 * √2 * S * (A t - G3) := by
    rw [← hm]; ring
  have hG5 : G5 t ≤ 3 / 2 * t ^ (-(5:ℝ) / 2) := G5_le ht
  have he := exp_le_rpow ht
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hAG : |A t - G3| ≤ G5 t := hA
  have hprod : |4 * √2 * S * (A t - G3)| ≤ 4 * √2 * G5 t := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * √2)]
    have : |S| * |A t - G3| ≤ 1 * G5 t :=
      mul_le_mul hS hAG (abs_nonneg _) zero_le_one
    nlinarith [Real.sqrt_nonneg 2]
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  have h0 : 0 ≤ G5 t := by unfold G5; positivity
  nlinarith [Real.sqrt_nonneg 2]

/-- **Rung C4**, the form in PLAN_C.md. -/
theorem I_asymp : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    |HardyC3.I t - π⁻¹ * t ^ (-(3:ℝ) / 2) * Real.cos (2 * π * t - 3 * π / 4)| ≤ C * t ^ (-(5:ℝ) / 2) :=
  ⟨40, fun _ ht => abs_I_sub_main_le ht⟩

end HardyC4
