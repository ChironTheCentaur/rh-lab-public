import HardyOmegaFC.Circle
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gauss circle problem, rung C3: the Fourier transform of a disc

For `ρ > 0` and `ξ ∈ ℝ²` (`ℝ² = EuclideanSpace ℝ (Fin 2)`, formal-conjectures' notation, as in C1),
with Mathlib's additive character `𝐞 t = exp(2πit)`:

* `disc_ft : ∫ x in closedBall 0 ρ, 𝐞(-⟪x, ξ⟫) = ρ² · I(ρ‖ξ‖)`,
  `I t := 2 ∫_{-1}^{1} √(1-y²) cos(2πty) dy` (real; `I t = J₁(2πt)/t`, checked numerically in
  `controls/disc_ft_check.py`, not used here);
* `fourier_indicator_ball`: the same identity in Mathlib's `𝓕` form;
* `I_zero : I 0 = π`, `abs_I_le : |I t| ≤ π`, `I_neg : I (-t) = I t`, `continuous_I`.

Route: rotate `ξ` onto the first axis (an orthonormal basis with first vector `ξ/‖ξ‖`; `b.repr` is a linear isometry,
so it preserves volume and the disc), pass to `ℝ × ℝ`, Fubini (the vertical section of the disc at `a` has length
`2√(ρ²-a²)`, which is `0` off `[-ρ, ρ]` because `√` of a negative is `0`), scale `a = ρy`, and fold the odd sine part.
-/

open Real MeasureTheory Set intervalIntegral
open scoped EuclideanGeometry FourierTransform

namespace HardyC3

/-- `I t = 2 ∫_{-1}^{1} √(1-y²) cos(2πty) dy`, so that `\hat{1_{B_ρ}}(ξ) = ρ² I(ρ‖ξ‖)`. -/
noncomputable def I (t : ℝ) : ℝ := 2 * ∫ y in (-1:ℝ)..1, √(1 - y ^ 2) * cos (2 * π * t * y)

/-! ## Elementary properties of `I` -/

theorem I_zero : I 0 = π := by
  unfold I
  simp only [mul_zero, zero_mul, cos_zero, mul_one]
  rw [integral_sqrt_one_sub_sq]
  ring

theorem I_neg (t : ℝ) : I (-t) = I t := by
  unfold I
  congr 1
  refine integral_congr fun y _ => ?_
  rw [show 2 * π * -t * y = -(2 * π * t * y) by ring, cos_neg]

theorem abs_I_le (t : ℝ) : |I t| ≤ π := by
  have hle : |∫ y in (-1:ℝ)..1, √(1 - y ^ 2) * cos (2 * π * t * y)| ≤ π / 2 := by
    rw [← integral_sqrt_one_sub_sq]
    refine (abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine integral_mono_on (by norm_num) ?_ ?_ ?_
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · intro y _
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
  rw [I, abs_mul, abs_two]
  linarith

theorem continuous_I : Continuous I := by
  unfold I
  refine continuous_const.mul ?_
  exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-! ## The one-dimensional integral -/

theorem e_add_e_neg (x : ℝ) : (𝐞 x : ℂ) + 𝐞 (-x) = 2 * ((cos (2 * π * x) : ℝ) : ℂ) := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.ofReal_cos, Complex.cos]
  have : ((2 * π * (-x) : ℝ) : ℂ) = -((2 * π * x : ℝ) : ℂ) := by push_cast; ring
  rw [this, neg_mul]; ring

/-- The odd sine part drops out: `∫_{-1}^{1} √(1-y²) e(-ty) dy = I t / 2`. -/
theorem integral_sqrt_mul_exp (t : ℝ) :
    ∫ y in (-1:ℝ)..1, ((√(1 - y ^ 2) : ℝ) : ℂ) * (𝐞 (-(t * y)) : ℂ) = ((I t / 2 : ℝ) : ℂ) := by
  set h : ℝ → ℂ := fun y => ((√(1 - y ^ 2) : ℝ) : ℂ) * (𝐞 (-(t * y)) : ℂ) with hh
  have hc : Continuous h := by
    simp only [hh, Real.fourierChar_apply]
    fun_prop
  have hneg : ∫ y in (-1:ℝ)..1, h (-y) = ∫ y in (-1:ℝ)..1, h y := by
    rw [integral_comp_neg]; norm_num
  have hpt : ∀ y : ℝ, h y + h (-y) = (((2 * (√(1 - y ^ 2) * cos (2 * π * t * y))) : ℝ) : ℂ) := by
    intro y
    simp only [hh]
    rw [neg_sq, show -(t * -y) = t * y by ring, ← mul_add, add_comm, e_add_e_neg,
      show 2 * π * (t * y) = 2 * π * t * y by ring]
    push_cast; ring
  have hi2 : IntervalIntegrable (fun y => h (-y)) volume (-1) 1 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  have hsum := integral_add (hc.intervalIntegrable (-1) 1) hi2
  simp_rw [hpt, hneg] at hsum
  rw [integral_ofReal] at hsum
  have : (2 : ℂ) * ∫ y in (-1:ℝ)..1, h y = ((I t : ℝ) : ℂ) := by
    rw [two_mul, ← hsum, I, intervalIntegral.integral_const_mul]
  rw [show ((I t / 2 : ℝ) : ℂ) = ((I t : ℝ) : ℂ) / 2 by push_cast; ring, ← this]
  ring

/-! ## Sections of the disc and Fubini on the plane -/

theorem volume_real_sq_le (c : ℝ) : volume.real {b : ℝ | b ^ 2 ≤ c} = 2 * √c := by
  rcases lt_or_ge c 0 with hc | hc
  · have : {b : ℝ | b ^ 2 ≤ c} = ∅ := by
      ext b; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc (sq_nonneg b)
    rw [this, sqrt_eq_zero_of_nonpos hc.le]; simp
  · have : {b : ℝ | b ^ 2 ≤ c} = Icc (-√c) √c := by
      ext b
      simp only [mem_ofPred_eq, mem_Icc]
      exact Real.sq_le hc
    rw [this, Real.volume_real_Icc]
    have := sqrt_nonneg c
    rw [max_eq_left (by linarith)]; ring

/-- The disc in `ℝ × ℝ` coordinates. -/
def discP (ρ : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ ρ ^ 2}

theorem measurableSet_discP (ρ : ℝ) : MeasurableSet (discP ρ) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- Fubini: `∫_{disc} F(p.1) = ∫_ℝ F(a) · 2√(ρ²-a²) da` for continuous `F`. -/
theorem integral_discP (ρ : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    ∫ p : ℝ × ℝ, (discP ρ).indicator (fun p => F p.1) p =
      ∫ a : ℝ, ((2 * √(ρ ^ 2 - a ^ 2) : ℝ) : ℂ) * F a := by
  have hsub : discP ρ ⊆ Icc (-|ρ|) |ρ| ×ˢ Icc (-|ρ|) |ρ| := by
    rintro ⟨a, b⟩ h
    simp only [discP, mem_ofPred_eq] at h
    simp only [mem_prod, mem_Icc, ← abs_le]
    constructor <;> apply sq_le_sq.mp <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_abs ρ]
  have hint : Integrable ((discP ρ).indicator (fun p : ℝ × ℝ => F p.1)) := by
    refine IntegrableOn.integrable_indicator ?_ (measurableSet_discP ρ)
    exact ((hF.comp continuous_fst).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  refine (integral_prod _ hint).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only
  have hset : ∀ b : ℝ, (discP ρ).indicator (fun p : ℝ × ℝ => F p.1) (a, b) =
      {b : ℝ | b ^ 2 ≤ ρ ^ 2 - a ^ 2}.indicator (fun _ => F a) b := by
    intro b
    by_cases hb : b ^ 2 ≤ ρ ^ 2 - a ^ 2
    · rw [indicator_of_mem (show (a, b) ∈ discP ρ by simp only [discP, mem_ofPred_eq]; linarith),
        indicator_of_mem (show b ∈ {b : ℝ | b ^ 2 ≤ ρ ^ 2 - a ^ 2} from hb)]
    · rw [indicator_of_notMem (show (a, b) ∉ discP ρ by simp only [discP, mem_ofPred_eq]; linarith),
        indicator_of_notMem (show b ∉ {b : ℝ | b ^ 2 ≤ ρ ^ 2 - a ^ 2} from hb)]
  simp_rw [hset]
  rw [integral_indicator_const _ (measurableSet_le (by fun_prop) (by fun_prop)), volume_real_sq_le,
    Complex.real_smul]

/-! ## The disc along the first axis -/

/-- `x ↦ (x 0, x 1)`, a volume-preserving equivalence `ℝ² ≃ᵐ ℝ × ℝ`. -/
noncomputable def toProd : ℝ² ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem toProd_apply (x : ℝ²) : toProd x = (x 0, x 1) := rfl

theorem toProd_mp : MeasurePreserving toProd :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

theorem mem_closedBall_iff (ρ : ℝ) (hρ : 0 ≤ ρ) (x : ℝ²) :
    x ∈ Metric.closedBall (0 : ℝ²) ρ ↔ toProd x ∈ discP ρ := by
  rw [Metric.mem_closedBall, dist_zero_right, toProd_apply, discP, mem_ofPred_eq,
    ← sq_le_sq₀ (norm_nonneg _) hρ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

/-- The disc integral of a function of the first coordinate. -/
theorem integral_ball_fst (ρ : ℝ) (hρ : 0 ≤ ρ) {F : ℝ → ℂ} (hF : Continuous F) :
    ∫ x in Metric.closedBall (0 : ℝ²) ρ, F (x 0) = ∫ a : ℝ, ((2 * √(ρ ^ 2 - a ^ 2) : ℝ) : ℂ) * F a := by
  rw [← integral_discP ρ hF, ← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← toProd_mp.integral_comp' ((discP ρ).indicator (fun p => F p.1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ²) ρ
  · rw [indicator_of_mem hx, indicator_of_mem ((mem_closedBall_iff ρ hρ x).mp hx), toProd_apply]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((mem_closedBall_iff ρ hρ x).mpr h))]

/-- Scaling `a = ρy`: `∫_ℝ 2√(ρ²-a²) e(-sa) da = ρ² I(ρs)`. -/
theorem integral_section_exp (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) :
    ∫ a : ℝ, ((2 * √(ρ ^ 2 - a ^ 2) : ℝ) : ℂ) * (𝐞 (-(s * a)) : ℂ) = ((ρ ^ 2 * I (ρ * s) : ℝ) : ℂ) := by
  set G : ℝ → ℂ := fun a => ((2 * √(ρ ^ 2 - a ^ 2) : ℝ) : ℂ) * (𝐞 (-(s * a)) : ℂ) with hG
  have hzero : ∀ a, a ∉ Ioc (-ρ) ρ → G a = 0 := by
    intro a ha
    have : ρ ^ 2 - a ^ 2 ≤ 0 := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ha
      rcases ha with h | h <;> nlinarith
    simp [hG, sqrt_eq_zero_of_nonpos this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_of_le (by linarith)]
  have hscale : ∫ y in (-1:ℝ)..1, G (ρ * y) = ρ⁻¹ • ∫ a in -ρ..ρ, G a := by
    rw [integral_comp_mul_left (fun y => G y) hρ.ne']; norm_num
  have hGy : ∀ y : ℝ, G (ρ * y) = ((2 * ρ : ℝ) : ℂ) *
      (((√(1 - y ^ 2) : ℝ) : ℂ) * (𝐞 (-((ρ * s) * y)) : ℂ)) := by
    intro y
    have : √(ρ ^ 2 - (ρ * y) ^ 2) = ρ * √(1 - y ^ 2) := by
      rw [show ρ ^ 2 - (ρ * y) ^ 2 = ρ ^ 2 * (1 - y ^ 2) by ring, sqrt_mul (sq_nonneg ρ),
        sqrt_sq hρ.le]
    simp only [hG, this]
    rw [show -(s * (ρ * y)) = -(ρ * s * y) by ring]
    push_cast; ring
  simp_rw [hGy] at hscale
  rw [intervalIntegral.integral_const_mul, integral_sqrt_mul_exp] at hscale
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have := congrArg (fun z : ℂ => (ρ : ℂ) * z) hscale
  simp only [Complex.real_smul, Complex.ofReal_inv] at this
  rw [mul_inv_cancel_left₀ hρ'] at this
  rw [← this]; push_cast; ring

/-- The disc transform along the first axis. -/
theorem disc_ft_axis (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) :
    ∫ x in Metric.closedBall (0 : ℝ²) ρ, (𝐞 (-(s * x 0)) : ℂ) = ((ρ ^ 2 * I (ρ * s) : ℝ) : ℂ) := by
  rw [integral_ball_fst ρ hρ.le (F := fun a => (𝐞 (-(s * a)) : ℂ)) (by
    simp only [Real.fourierChar_apply]; fun_prop)]
  exact integral_section_exp ρ hρ s

/-! ## Rotation invariance -/

/-- An orthonormal basis of `ℝ²` whose first vector is `u` (for a unit vector `u`). -/
theorem exists_basis_first (u : ℝ²) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ ℝ², b 0 = u := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict (fun _ : Fin 2 => u)) := by
    refine ⟨fun i => by simpa using hu, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((i.2.trans j.2.symm))) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp) (s := {0})
  exact ⟨b, hb 0 rfl⟩

/-- **C3.** The Fourier transform of the disc of radius `ρ`: `∫_{‖x‖ ≤ ρ} e(-⟪x, ξ⟫) dx = ρ² I(ρ‖ξ‖)`. -/
theorem disc_ft (ρ : ℝ) (hρ : 0 < ρ) (ξ : ℝ²) :
    ∫ x in Metric.closedBall (0 : ℝ²) ρ, (𝐞 (-inner ℝ x ξ) : ℂ) = ((ρ ^ 2 * I (ρ * ‖ξ‖) : ℝ) : ℂ) := by
  rw [← disc_ft_axis ρ hρ ‖ξ‖]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  obtain ⟨b, hb⟩ := exists_basis_first (‖ξ‖⁻¹ • ξ) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  have hrep : ∀ x : ℝ², inner ℝ x ξ = ‖ξ‖ * b.repr x 0 := by
    intro x
    rw [b.repr_apply_apply, hb, inner_smul_left, real_inner_comm, RCLike.conj_to_real, ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul]
  have hball : ∀ x : ℝ², b.repr x ∈ Metric.closedBall (0 : ℝ²) ρ ↔ x ∈ Metric.closedBall (0 : ℝ²) ρ := by
    intro x; simp only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  rw [← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← b.measurePreserving_measurableEquiv.integral_comp'
      ((Metric.closedBall (0 : ℝ²) ρ).indicator (fun x => (𝐞 (-(‖ξ‖ * x 0)) : ℂ)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hbx : b.measurableEquiv x = b.repr x := rfl
  simp only [hbx]
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ²) ρ
  · rw [indicator_of_mem hx, indicator_of_mem ((hball x).mpr hx), hrep]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hball x).mp h))]

/-- C3 in Mathlib's Fourier-transform form (what C2's Poisson step consumes). -/
theorem fourier_indicator_ball (ρ : ℝ) (hρ : 0 < ρ) (ξ : ℝ²) :
    𝓕 ((Metric.closedBall (0 : ℝ²) ρ).indicator (fun _ => (1 : ℂ))) ξ =
      ((ρ ^ 2 * I (ρ * ‖ξ‖) : ℝ) : ℂ) := by
  rw [← disc_ft ρ hρ ξ, Real.fourier_eq,
    ← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ²) ρ
  · simp [indicator_of_mem hx, Circle.smul_def]
  · simp [indicator_of_notMem hx]

end HardyC3
