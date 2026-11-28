import HardyOmegaFC.CirclePoisson
import HardyOmegaFC.DiscAsymp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Gauss circle problem, rung C5: the smoothed Voronoi expansion

`smoothedVoronoiC : HardyC1.SmoothedVoronoiC`, no hypothesis. With `f(ρ) = φ_δ(ρ - R)` and `l = ‖k‖`:

* **C5a** `integral_phi_cos`: `∫ φ_δ(u) cos(a u + b) du = e^{-δ²a²/(4π)} cos b` (Mathlib `integral_cexp_quadratic`).
* **C5b** `abs_What_sub_le`: for `k ≠ 0`, `R ≥ 2`, `0 < δ ≤ 1`,
  `|Ŵ(k) - (√R/π) w(k)| ≤ 130 l^{-5/2}`. Write `ρ² I(ρl) = res + π⁻¹ l^{-3/2} √ρ cos(2πlρ - 3π/4)` for `ρ > 0`;
  `|res| ≤ 5 l^{-2}` on `(0, 1/l]` and `≤ 40 l^{-5/2} ρ^{-1/2}` beyond (C4), and `∫ f ρ^{-1/2} ≤ 3`
  (`phi_sqrt_inv`). The rest is `π⁻¹ l^{-3/2} ∫ f (√ρ - √R) cos(…)` plus `π⁻¹ l^{-3/2} √R ∫ f cos(…)`; the second is the
  main term exactly (C5a), the first is `O(1/l)` by one integration by parts (`abs_integral_mul_cos_le`, which allows
  the kink of `√ρ` at `0`), using `|√ρ - √R| ≤ |ρ - R|` and `∫ φ_δ u² = δ²/(2π)`.
* **C5c** `What_zero_sub` (`k = 0`: the area, up to a Gaussian tail `≤ 4`), `summable_q5`
  (`∑ ‖k‖^{-5/2} < ∞` via Mathlib's Eisenstein-series lattice sum), `summable_w_all`, `integrable_phi_N`,
  and the assembly with C2's `smoothed_poisson`. Constant `C = 4 + 130 ∑ ‖k‖^{-5/2}`, `R₀ = 2`.
-/

open MeasureTheory Real Set Filter Topology GaussCircleProblem
open HardyC1

noncomputable section

namespace HardyC5

section Gauss

open Complex

theorem phi_cos_eq (δ a b u : ℝ) :
    phi δ u * Real.cos (a * u + b) =
      ((δ⁻¹ : ℝ) * cexp (((-(π / δ ^ 2) : ℝ) : ℂ) * (u:ℂ) ^ 2 + (a * I) * u + b * I)).re := by
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  have h1 : (((-(π / δ ^ 2) : ℝ) : ℂ) * (u:ℂ) ^ 2 + (a * I) * u + b * I).re = -π * u ^ 2 / δ ^ 2 := by
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have h2 : (((-(π / δ ^ 2) : ℝ) : ℂ) * (u:ℂ) ^ 2 + (a * I) * u + b * I).im = a * u + b := by
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [h1, h2, phi]; ring

/-- **C5a.** The Gaussian average of a cosine: `∫ φ_δ(u) cos(a u + b) du = e^{-δ²a²/(4π)} cos b`. -/
theorem integral_phi_cos {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∫ u, phi δ u * Real.cos (a * u + b) = Real.exp (-(δ ^ 2 * a ^ 2) / (4 * π)) * Real.cos b := by
  have hb : (((-(π / δ ^ 2) : ℝ) : ℂ)).re < 0 := by
    rw [Complex.ofReal_re]; have : 0 < π / δ ^ 2 := by positivity
    linarith
  have hint := (integrable_cexp_quadratic' hb (a * I) (b * I)).const_mul ((δ⁻¹ : ℝ) : ℂ)
  simp_rw [phi_cos_eq]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [hre, integral_const_mul, integral_cexp_quadratic hb]
  have hδ2 : π / -(((-(π / δ ^ 2) : ℝ) : ℂ)) = ((δ ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp
  have hsq : ((δ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (δ : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hδ.le]
  have hexp : b * I - (a * I) ^ 2 / (4 * (((-(π / δ ^ 2) : ℝ) : ℂ))) =
      ((-(δ ^ 2 * a ^ 2) / (4 * π) : ℝ) : ℂ) + b * I := by
    push_cast
    have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    field_simp
    ring_nf; rw [Complex.I_sq]; ring
  rw [hδ2, hsq, hexp, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne', Complex.ofReal_one, one_mul,
    Complex.exp_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp

end Gauss

/-- One integration by parts against `cos`, allowing one non-differentiable point (`0`). -/
theorem abs_integral_mul_cos_le {F F' : ℝ → ℝ} (hc : Continuous F) (hd : ∀ x ≠ 0, HasDerivAt F (F' x) x)
    (hF : Integrable F) (hF' : Integrable F') {l : ℝ} (hl : 0 < l) (c : ℝ) :
    |∫ x, F x * Real.cos (2 * π * l * x + c)| ≤ (∫ x, |F' x|) / (2 * π * l) := by
  set ω := 2 * π * l with hω
  have hω0 : 0 < ω := by positivity
  set G : ℝ → ℝ := fun x => F x * Real.sin (ω * x + c)
  set G' : ℝ → ℝ := fun x => F' x * Real.sin (ω * x + c) + F x * (Real.cos (ω * x + c) * ω)
  have hG : ∀ x ≠ 0, HasDerivAt G (G' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => ω * x + c) ω x := by
      simpa using ((hasDerivAt_id x).const_mul ω).add_const c
    exact (hd x hx).mul h1.sin
  have hGc : Continuous G := hc.mul (by fun_prop)
  have hmeas_s : Continuous fun x => Real.sin (ω * x + c) := by fun_prop
  have hmeas_c : Continuous fun x => Real.cos (ω * x + c) := by fun_prop
  have iFs : Integrable fun x => F' x * Real.sin (ω * x + c) :=
    hF'.norm.mono' (hF'.aestronglyMeasurable.mul hmeas_s.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_sin_le_one _))
  have iFc : Integrable fun x => F x * Real.cos (ω * x + c) :=
    hF.norm.mono' (hF.aestronglyMeasurable.mul hmeas_c.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one _))
  have iG : Integrable G :=
    hF.norm.mono' (hF.aestronglyMeasurable.mul hmeas_s.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simp only [G]
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_sin_le_one _))
  have iG' : Integrable G' := by
    have : Integrable fun x => F x * Real.cos (ω * x + c) * ω := iFc.mul_const ω
    refine (iFs.add this).congr (Eventually.of_forall fun x => ?_)
    simp only [G', Pi.add_apply]; ring
  have hIoi : ∫ x in Ioi (0:ℝ), G' x = 0 - G 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hGc.continuousWithinAt
      (fun x hx => hG x (ne_of_gt hx)) iG'.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x hx => hG x (ne_of_gt hx))
        iG'.integrableOn iG.integrableOn)
  have hIic : ∫ x in Iic (0:ℝ), G' x = G 0 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto hGc.continuousWithinAt
      (fun x hx => hG x (ne_of_lt hx)) iG'.integrableOn
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -1)
        (fun x hx => hG x (by have : x ≤ -1 := hx; linarith)) iG'.integrableOn iG.integrableOn)
  have h0 : ∫ x, G' x = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi iG'.integrableOn iG'.integrableOn, hIoi, hIic]; ring
  have hsplit : ∫ x, G' x = (∫ x, F' x * Real.sin (ω * x + c)) + ω * ∫ x, F x * Real.cos (ω * x + c) := by
    rw [← integral_const_mul, ← integral_add iFs (iFc.const_mul ω)]
    congr 1; funext x; simp only [G']; ring
  have hkey : ω * ∫ x, F x * Real.cos (ω * x + c) = -∫ x, F' x * Real.sin (ω * x + c) := by
    linarith
  have hbd : |∫ x, F' x * Real.sin (ω * x + c)| ≤ ∫ x, |F' x| := by
    refine (abs_integral_le_integral_abs).trans (integral_mono iFs.abs hF'.abs fun x => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have : (fun x => F x * Real.cos (2 * π * l * x + c)) = fun x => F x * Real.cos (ω * x + c) := rfl
  rw [this, le_div_iff₀ hω0, ← abs_of_pos hω0, ← abs_mul, abs_of_pos hω0, mul_comm, hkey, abs_neg]
  exact hbd

theorem phi_shift_le_one {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) {ρ : ℝ} (hρ : ρ ≤ 1) :
    phi δ (ρ - R) ≤ 1 := by
  unfold phi
  have h1 : 1 ≤ (ρ - R) ^ 2 := by nlinarith
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h2 : -π * (ρ - R) ^ 2 / δ ^ 2 ≤ -(π / δ ^ 2) := by
    rw [div_le_iff₀ hδ2, show -(π / δ ^ 2) * δ ^ 2 = -π by field_simp]
    nlinarith [Real.pi_pos]
  have h3 : π / δ ^ 2 ≤ rexp (π / δ ^ 2) := by
    have := Real.add_one_le_exp (π / δ ^ 2); linarith
  have h4 : δ⁻¹ ≤ π / δ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hδ hδ2]; nlinarith [Real.pi_gt_three]
  calc δ⁻¹ * rexp (-π * (ρ - R) ^ 2 / δ ^ 2) ≤ δ⁻¹ * rexp (-(π / δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
    _ ≤ rexp (π / δ ^ 2) * rexp (-(π / δ ^ 2)) :=
        mul_le_mul_of_nonneg_right (h4.trans h3) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem hasDerivAt_two_sqrt {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => 2 * √x) ((√x)⁻¹) x := by
  have := (Real.hasDerivAt_sqrt hx.ne').const_mul 2
  convert this using 1
  have : 0 < √x := Real.sqrt_pos.mpr hx
  field_simp

theorem integral_sqrt_inv : ∫ x in (0:ℝ)..1, (√x)⁻¹ = 2 ∧ IntervalIntegrable (fun x => (√x)⁻¹) volume 0 1 := by
  have hc : ContinuousOn (fun x : ℝ => 2 * √x) (uIcc 0 1) := by fun_prop
  have hd : ∀ x ∈ Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt (fun x => 2 * √x) ((√x)⁻¹) x := by
    intro x hx; simp at hx; exact hasDerivAt_two_sqrt hx.1
  have hi := intervalIntegral.intervalIntegrable_deriv_of_nonneg hc hd (fun x _ => by positivity)
  refine ⟨?_, hi⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (by simpa using hc)
    (fun x hx => hasDerivAt_two_sqrt hx.1) hi]
  simp

/-- `∫ φ_δ(ρ-R) ρ^{-1/2} dρ ≤ 3` (the `ρ^{-1/2}` singularity sits where `φ_δ(ρ - R) ≤ 1`). -/
theorem phi_sqrt_inv {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) :
    Integrable (fun ρ => phi δ (ρ - R) * (√ρ)⁻¹) ∧ ∫ ρ, phi δ (ρ - R) * (√ρ)⁻¹ ≤ 3 := by
  obtain ⟨hI, hII⟩ := integral_sqrt_inv
  have hIon : IntegrableOn (fun x : ℝ => (√x)⁻¹) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hII
  have hphi : Integrable fun ρ => phi δ (ρ - R) := (integrable_phi hδ).comp_sub_right R
  set M : ℝ → ℝ := fun ρ => (Ioc (0:ℝ) 1).indicator (fun x => (√x)⁻¹) ρ + phi δ (ρ - R)
  have hM : Integrable M := (hIon.integrable_indicator measurableSet_Ioc).add hphi
  have hmeas : AEStronglyMeasurable (fun ρ => phi δ (ρ - R) * (√ρ)⁻¹) volume :=
    ((HardyC2.continuous_phi δ).comp (continuous_sub_right R)).aestronglyMeasurable.mul
      (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable)
  have hpt : ∀ ρ, phi δ (ρ - R) * (√ρ)⁻¹ ≤ M ρ := by
    intro ρ
    have h0 := phi_nonneg hδ (ρ - R)
    simp only [M]
    rcases le_or_gt ρ 0 with h | h
    · rw [Real.sqrt_eq_zero'.mpr h, inv_zero, mul_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) h0
    rcases le_or_gt ρ 1 with h1 | h1
    · rw [indicator_of_mem (show ρ ∈ Ioc (0:ℝ) 1 from ⟨h, h1⟩)]
      have := phi_shift_le_one hδ hδ1 hR h1
      have hs : 0 ≤ (√ρ)⁻¹ := by positivity
      nlinarith
    · rw [indicator_of_notMem (show ρ ∉ Ioc (0:ℝ) 1 from fun hh => by linarith [hh.2]), zero_add]
      have : (√ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) h.le]; linarith)
      exact mul_le_of_le_one_right h0 this
  have hint : Integrable (fun ρ => phi δ (ρ - R) * (√ρ)⁻¹) :=
    hM.mono' hmeas (Eventually.of_forall fun ρ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg hδ _) (by positivity))]; exact hpt ρ)
  refine ⟨hint, (integral_mono hint hM hpt).trans ?_⟩
  simp only [M]
  rw [integral_add (hIon.integrable_indicator measurableSet_Ioc) hphi, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, hI, integral_sub_right_eq_self (phi δ) R, integral_phi hδ]
  norm_num

/-- `∫ φ_δ u² = δ²/(2π)` (one integration by parts). -/
theorem integral_phi_mul_sq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ u, phi δ u * u ^ 2 = δ ^ 2 / (2 * π) := by
  have hd : ∀ u, HasDerivAt (phi δ) (phi δ u * (-(2 * π * u / δ ^ 2))) u := by
    intro u
    have h1 : HasDerivAt (fun u => -π * u ^ 2 / δ ^ 2) (-(2 * π * u / δ ^ 2)) u := by
      have := ((hasDerivAt_pow 2 u).const_mul (-π)).div_const (δ ^ 2)
      convert this using 1; push_cast; ring
    have := (h1.exp).const_mul δ⁻¹
    rw [show phi δ = fun y => δ⁻¹ * rexp (-π * y ^ 2 / δ ^ 2) from rfl]
    convert this using 1
    ring
  have hG : ∀ u, HasDerivAt (fun u => u * phi δ u) (phi δ u - (2 * π / δ ^ 2) * (phi δ u * u ^ 2)) u := by
    intro u
    convert (hasDerivAt_id u).mul (hd u) using 1
    · rfl
    · simp only [id]; ring
  have i2 := HardyC2.integrable_phi_mul_sq hδ hδ1
  have i0 := integrable_phi hδ
  have iG : Integrable fun u => u * phi δ u := by
    refine (i0.add i2).mono' ((continuous_id.mul (HardyC2.continuous_phi δ))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    have h0 := phi_nonneg hδ u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Pi.add_apply]
    nlinarith [abs_nonneg u, sq_abs u, sq_nonneg (|u| - 1)]
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hG (i0.sub (i2.const_mul _)) iG
  rw [integral_sub i0 (i2.const_mul _), integral_const_mul, integral_phi hδ] at h
  have hδ2 : 0 < δ ^ 2 := by positivity
  field_simp at h ⊢
  linarith

theorem hasDerivAt_phi (δ u : ℝ) : HasDerivAt (phi δ) (phi δ u * (-(2 * π * u / δ ^ 2))) u := by
  have h1 : HasDerivAt (fun u => -π * u ^ 2 / δ ^ 2) (-(2 * π * u / δ ^ 2)) u := by
    have := ((hasDerivAt_pow 2 u).const_mul (-π)).div_const (δ ^ 2)
    convert this using 1; push_cast; ring
  have := (h1.exp).const_mul δ⁻¹
  rw [show phi δ = fun y => δ⁻¹ * rexp (-π * y ^ 2 / δ ^ 2) from rfl]
  convert this using 1
  ring

theorem abs_sqrt_sub_le {ρ R : ℝ} (hR : 1 ≤ R) : |√ρ - √R| ≤ |ρ - R| := by
  have hr : 1 ≤ √R := by rw [Real.le_sqrt zero_le_one (by linarith)]; simpa using hR
  have hrR : √R ^ 2 = R := Real.sq_sqrt (by linarith)
  rcases le_or_gt ρ 0 with h | h
  · rw [Real.sqrt_eq_zero'.mpr h, zero_sub, abs_neg, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    nlinarith
  · have hs : 0 ≤ √ρ := Real.sqrt_nonneg _
    have hsρ : √ρ ^ 2 = ρ := Real.sq_sqrt h.le
    have : |ρ - R| = |√ρ - √R| * (√ρ + √R) := by
      rw [show ρ - R = (√ρ - √R) * (√ρ + √R) by linear_combination (-1 : ℝ) * hsρ + hrR, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ √ρ + √R)]
    rw [this]
    have := abs_nonneg (√ρ - √R)
    nlinarith

theorem rpow_neg_five_half {t : ℝ} (ht : 0 < t) : t ^ (-(5:ℝ) / 2) = (t ^ 2 * √t)⁻¹ := by
  rw [show (-(5:ℝ) / 2) = -((2:ℕ) + 1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

theorem lnorm_ge_one {k : ℤ × ℤ} (hk : k ≠ 0) : 1 ≤ lnorm k := by
  have h1 : (1:ℝ) ≤ (nn k : ℝ) := by
    have : nn k ≠ 0 := fun h => hk (nn_eq_zero.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [lnorm, ← nn_cast]
  exact Real.le_sqrt_of_sq_le (by simpa using h1)

/-- The residual of the disc transform after its `J₁` main term, `ρ > 0`. -/
def resF (l ρ : ℝ) : ℝ :=
  ρ ^ 2 * HardyC3.I (ρ * l) - π⁻¹ * (l * √l)⁻¹ * √ρ * Real.cos (2 * π * l * ρ + -(3 * π / 4))

def res (l ρ : ℝ) : ℝ := if 0 < ρ then resF l ρ else 0

theorem continuous_resF (l : ℝ) : Continuous (resF l) := by
  have := HardyC3.continuous_I
  unfold resF; fun_prop

theorem res_eq_indicator (l : ℝ) : res l = (Ioi 0).indicator (resF l) := by
  funext ρ; simp [res, indicator_apply]

theorem abs_res_small {l ρ : ℝ} (hl : 1 ≤ l) (h0 : 0 < ρ) (h1 : ρ ≤ l⁻¹) : |res l ρ| ≤ 5 * (l ^ 2)⁻¹ := by
  rw [res, if_pos h0, resF]
  have hl0 : 0 < l := by linarith
  have hsl : 0 < √l := Real.sqrt_pos.mpr hl0
  have hI := HardyC3.abs_I_le (ρ * l)
  have hρ2 : ρ ^ 2 ≤ (l ^ 2)⁻¹ := by rw [← inv_pow]; exact pow_le_pow_left₀ h0.le h1 2
  have hsρ : √ρ ≤ (√l)⁻¹ := by rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt h1
  have hB : (l * √l)⁻¹ * √ρ ≤ (l ^ 2)⁻¹ := by
    calc (l * √l)⁻¹ * √ρ ≤ (l * √l)⁻¹ * (√l)⁻¹ := mul_le_mul_of_nonneg_left hsρ (by positivity)
      _ = (l ^ 2)⁻¹ := by
        rw [← mul_inv, mul_assoc, Real.mul_self_sqrt hl0.le, sq]
  have hcos := Real.abs_cos_le_one (2 * π * l * ρ + -(3 * π / 4))
  have hpi : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hpi0 : 0 < π⁻¹ := by positivity
  have hq : 0 ≤ (l ^ 2)⁻¹ := by positivity
  have hBn : 0 ≤ (l * √l)⁻¹ * √ρ := by positivity
  have e1 : |ρ ^ 2 * HardyC3.I (ρ * l)| ≤ (l ^ 2)⁻¹ * π := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ρ ^ 2)]
    exact mul_le_mul hρ2 hI (abs_nonneg _) hq
  have e2 : |π⁻¹ * (l * √l)⁻¹ * √ρ * Real.cos (2 * π * l * ρ + -(3 * π / 4))| ≤ (l ^ 2)⁻¹ := by
    rw [abs_mul, show π⁻¹ * (l * √l)⁻¹ * √ρ = π⁻¹ * ((l * √l)⁻¹ * √ρ) by ring,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ π⁻¹ * ((l * √l)⁻¹ * √ρ))]
    calc π⁻¹ * ((l * √l)⁻¹ * √ρ) * |Real.cos (2 * π * l * ρ + -(3 * π / 4))| ≤ 1 * (l ^ 2)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul hpi hB hBn zero_le_one) hcos (abs_nonneg _) (by positivity)
      _ = (l ^ 2)⁻¹ := by ring
  have := abs_sub (ρ ^ 2 * HardyC3.I (ρ * l)) (π⁻¹ * (l * √l)⁻¹ * √ρ * Real.cos (2 * π * l * ρ + -(3 * π / 4)))
  nlinarith [Real.pi_lt_four]

theorem abs_res_large {l ρ : ℝ} (hl : 1 ≤ l) (h1 : l⁻¹ ≤ ρ) :
    |res l ρ| ≤ 40 * (l ^ 2 * √l)⁻¹ * (√ρ)⁻¹ := by
  have hl0 : 0 < l := by linarith
  have h0 : 0 < ρ := lt_of_lt_of_le (inv_pos.mpr hl0) h1
  have ht : 1 ≤ ρ * l := by
    have := mul_le_mul_of_nonneg_right h1 hl0.le
    rwa [inv_mul_cancel₀ hl0.ne'] at this
  have ht0 : 0 < ρ * l := by positivity
  have hC := HardyC4.abs_I_sub_main_le ht
  rw [HardyC4.rpow_neg_three_half ht0, rpow_neg_five_half ht0] at hC
  have hsρ : 0 < √ρ := Real.sqrt_pos.mpr h0
  have hsl : 0 < √l := Real.sqrt_pos.mpr hl0
  have hst : √(ρ * l) = √ρ * √l := Real.sqrt_mul h0.le l
  have hρ : √ρ * √ρ = ρ := Real.mul_self_sqrt h0.le
  have hl' : √l * √l = l := Real.mul_self_sqrt hl0.le
  have heq : res l ρ = ρ ^ 2 *
      (HardyC3.I (ρ * l) - π⁻¹ * (ρ * l * √(ρ * l))⁻¹ * Real.cos (2 * π * (ρ * l) - 3 * π / 4)) := by
    rw [res, if_pos h0, resF, hst]
    have hc : Real.cos (2 * π * l * ρ + -(3 * π / 4)) = Real.cos (2 * π * (ρ * l) - 3 * π / 4) := by
      congr 1; ring
    rw [hc]
    have key : ∀ s : ℝ, 0 < s →
        π⁻¹ * (l * √l)⁻¹ * s = (s * s) ^ 2 * (π⁻¹ * ((s * s) * l * (s * √l))⁻¹) := by
      intro s hs; field_simp
    have k2 := key (√ρ) hsρ
    rw [hρ] at k2
    rw [k2]; ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ρ ^ 2)]
  calc ρ ^ 2 * |_| ≤ ρ ^ 2 * (40 * ((ρ * l) ^ 2 * √(ρ * l))⁻¹) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 40 * (l ^ 2 * √l)⁻¹ * (√ρ)⁻¹ := by
        rw [hst]; field_simp


theorem What_shift (δ R : ℝ) (k : ℤ × ℤ) : HardyC2.What δ R k =
    ∫ ρ, phi δ (ρ - R) * (if 0 < ρ then ρ ^ 2 * HardyC3.I (ρ * lnorm k) else 0) := by
  unfold HardyC2.What
  have := integral_add_left_eq_self (μ := volume)
    (fun ρ => phi δ (ρ - R) * (if 0 < ρ then ρ ^ 2 * HardyC3.I (ρ * lnorm k) else 0)) R
  simp only [add_sub_cancel_left] at this
  exact this

/-- **C5b, per-term bound.** For `k ≠ 0`, `R ≥ 2`, `0 < δ ≤ 1`:
`|Ŵ(k) - (√R/π) w(k)| ≤ 130 ‖k‖^{-5/2}`. -/
theorem abs_What_sub_le {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) {k : ℤ × ℤ} (hk : k ≠ 0) :
    |HardyC2.What δ R k - √R / π * w δ R k| ≤ 130 * (lnorm k ^ 2 * √(lnorm k))⁻¹ := by
  have hl : 1 ≤ lnorm k := lnorm_ge_one hk
  have hw : w δ R k = lnorm k ^ (-(3/2 : ℝ)) * rexp (-π * δ ^ 2 * lnorm k ^ 2) *
      Real.cos (2 * π * R * lnorm k - 3 * π / 4) := by
    rw [w, if_neg hk]
  rw [What_shift, hw]
  generalize lnorm k = l at hl ⊢
  have hl0 : 0 < l := by linarith
  have hsl : 0 < √l := Real.sqrt_pos.mpr hl0
  rw [show (-(3/2 : ℝ)) = -(3:ℝ) / 2 by norm_num, HardyC4.rpow_neg_three_half hl0]
  set A := π⁻¹ * (l * √l)⁻¹ with hA
  set q := (l ^ 2 * √l)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  set cs : ℝ → ℝ := fun ρ => Real.cos (2 * π * l * ρ + -(3 * π / 4)) with hcs
  set F : ℝ → ℝ := fun ρ => phi δ (ρ - R) * (√ρ - √R) with hF
  set F' : ℝ → ℝ := fun ρ => phi δ (ρ - R) * (-(2 * π * (ρ - R) / δ ^ 2)) * (√ρ - √R) +
    phi δ (ρ - R) * (1 / (2 * √ρ)) with hF'
  have hcont_f : Continuous fun ρ => phi δ (ρ - R) := (HardyC2.continuous_phi δ).comp (continuous_sub_right R)
  have hint_f : Integrable fun ρ => phi δ (ρ - R) := (integrable_phi hδ).comp_sub_right R
  have hint_f2 : Integrable fun ρ => phi δ (ρ - R) * (ρ - R) ^ 2 :=
    (HardyC2.integrable_phi_mul_sq hδ hδ1).comp_sub_right R
  obtain ⟨hint_s, hval_s⟩ := phi_sqrt_inv hδ hδ1 hR
  have hR1 : (1:ℝ) ≤ R := by linarith
  -- the pointwise decomposition
  have hpt : (fun ρ => phi δ (ρ - R) * (if 0 < ρ then ρ ^ 2 * HardyC3.I (ρ * l) else 0)) =
      fun ρ => (phi δ (ρ - R) * res l ρ + A * (F ρ * cs ρ)) + A * √R * (phi δ (ρ - R) * cs ρ) := by
    funext ρ
    simp only [res, resF, F, cs, hA]
    split_ifs with h
    · ring
    · rw [Real.sqrt_eq_zero'.mpr (not_lt.mp h)]; ring
  have hcs_cont : Continuous cs := by simp only [hcs]; fun_prop
  have hcs_le : ∀ ρ, |cs ρ| ≤ 1 := fun ρ => Real.abs_cos_le_one _
  -- integrability
  have iC : Integrable fun ρ => phi δ (ρ - R) * cs ρ :=
    hint_f.mono' (hcont_f.mul hcs_cont).aestronglyMeasurable (Eventually.of_forall fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg hδ _)]
      exact mul_le_of_le_one_right (phi_nonneg hδ _) (hcs_le ρ))
  have hFle : ∀ ρ, |F ρ| ≤ phi δ (ρ - R) + phi δ (ρ - R) * (ρ - R) ^ 2 := by
    intro ρ
    simp only [F]
    rw [abs_mul, abs_of_nonneg (phi_nonneg hδ _)]
    have h1 := abs_sqrt_sub_le (ρ := ρ) hR1
    have h2 : |ρ - R| ≤ 1 + (ρ - R) ^ 2 := by nlinarith [abs_nonneg (ρ - R), sq_abs (ρ - R)]
    have h0 := phi_nonneg hδ (ρ - R)
    nlinarith
  have hcont_F : Continuous F := hcont_f.mul (Real.continuous_sqrt.sub continuous_const)
  have iF : Integrable F :=
    (hint_f.add hint_f2).mono' hcont_F.aestronglyMeasurable (Eventually.of_forall fun ρ => by
      rw [Real.norm_eq_abs]; exact hFle ρ)
  have iFc : Integrable fun ρ => F ρ * cs ρ :=
    iF.norm.mono' (hcont_F.mul hcs_cont).aestronglyMeasurable (Eventually.of_forall fun ρ => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using hcs_le ρ))
  -- the residual
  set Mr : ℝ → ℝ := fun ρ => 5 * (l ^ 2)⁻¹ * (Ioc 0 l⁻¹).indicator (fun _ => (1:ℝ)) ρ +
    40 * q * (phi δ (ρ - R) * (√ρ)⁻¹) with hMr
  have iInd : Integrable ((Ioc (0:ℝ) l⁻¹).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have iMr : Integrable Mr := (iInd.const_mul _).add (hint_s.const_mul _)
  have hlinv : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hMr_pt : ∀ ρ, |phi δ (ρ - R) * res l ρ| ≤ Mr ρ := by
    intro ρ
    have h0 := phi_nonneg hδ (ρ - R)
    have hn1 : 0 ≤ 5 * (l ^ 2)⁻¹ * (Ioc 0 l⁻¹).indicator (fun _ => (1:ℝ)) ρ :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have hn2 : 0 ≤ 40 * q * (phi δ (ρ - R) * (√ρ)⁻¹) := by positivity
    rw [abs_mul, abs_of_nonneg h0]
    simp only [Mr]
    rcases le_or_gt ρ 0 with h | h
    · rw [show res l ρ = 0 by simp [res, not_lt.mpr h], abs_zero, mul_zero]; linarith
    rcases le_or_gt ρ l⁻¹ with h1 | h1
    · rw [indicator_of_mem (show ρ ∈ Ioc 0 l⁻¹ from ⟨h, h1⟩), mul_one]
      have hp1 := phi_shift_le_one hδ hδ1 hR (h1.trans hlinv)
      have := abs_res_small hl h h1
      have : phi δ (ρ - R) * |res l ρ| ≤ 1 * (5 * (l ^ 2)⁻¹) :=
        mul_le_mul hp1 this (abs_nonneg _) zero_le_one
      linarith
    · have := abs_res_large hl h1.le
      have : phi δ (ρ - R) * |res l ρ| ≤ phi δ (ρ - R) * (40 * q * (√ρ)⁻¹) :=
        mul_le_mul_of_nonneg_left this h0
      nlinarith
  have hres_meas : AEStronglyMeasurable (res l) volume := by
    rw [res_eq_indicator]; exact (continuous_resF l).aestronglyMeasurable.indicator measurableSet_Ioi
  have iR : Integrable fun ρ => phi δ (ρ - R) * res l ρ :=
    iMr.mono' (hcont_f.aestronglyMeasurable.mul hres_meas) (Eventually.of_forall fun ρ => by
      rw [Real.norm_eq_abs]; exact hMr_pt ρ)
  have hsl_le : √l ≤ l := by
    calc √l ≤ √(l ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = l := Real.sqrt_sq hl0.le
  have hMr_val : ∫ ρ, Mr ρ ≤ 125 * q := by
    simp only [Mr]
    rw [integral_add (iInd.const_mul _) (hint_s.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator_const _ measurableSet_Ioc, volume_real_Ioc_of_le (by positivity), smul_eq_mul,
      mul_one, sub_zero]
    have h3 : (l ^ 2)⁻¹ * l⁻¹ ≤ q := by
      rw [hq, ← mul_inv]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by simpa using hsl_le) (by positivity))
    have : 40 * q * ∫ ρ, phi δ (ρ - R) * (√ρ)⁻¹ ≤ 40 * q * 3 := mul_le_mul_of_nonneg_left hval_s (by positivity)
    nlinarith
  have hres_bd : |∫ ρ, phi δ (ρ - R) * res l ρ| ≤ 125 * q :=
    (abs_integral_le_integral_abs).trans ((integral_mono iR.abs iMr hMr_pt).trans hMr_val)
  -- the oscillatory term
  have hd : ∀ x ≠ 0, HasDerivAt F (F' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun ρ => phi δ (ρ - R)) (phi δ (x - R) * (-(2 * π * (x - R) / δ ^ 2))) x := by
      have h := (hasDerivAt_phi δ (x - R)).comp x ((hasDerivAt_id x).sub_const R)
      convert h using 1
      · rfl
      · ring
    have h2 : HasDerivAt (fun ρ => √ρ - √R) (1 / (2 * √x)) x := (Real.hasDerivAt_sqrt hx).sub_const _
    exact h1.mul h2
  have hF'le : ∀ ρ, |F' ρ| ≤ (2 * π / δ ^ 2) * (phi δ (ρ - R) * (ρ - R) ^ 2) +
      1 / 2 * (phi δ (ρ - R) * (√ρ)⁻¹) := by
    intro ρ
    simp only [F']
    have h0 := phi_nonneg hδ (ρ - R)
    have h1 := abs_sqrt_sub_le (ρ := ρ) hR1
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
        abs_of_pos (by positivity : (0:ℝ) < δ ^ 2)]
      have hd2 : 0 < δ ^ 2 := by positivity
      calc phi δ (ρ - R) * (2 * π * |ρ - R| / δ ^ 2) * |√ρ - √R|
          ≤ phi δ (ρ - R) * (2 * π * |ρ - R| / δ ^ 2) * |ρ - R| :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * π / δ ^ 2 * (phi δ (ρ - R) * (ρ - R) ^ 2) := by
            rw [← sq_abs (ρ - R)]; ring
    · rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * √ρ))]
      rw [one_div, mul_inv]; ring_nf; rfl
  have hmeas_F' : AEStronglyMeasurable F' volume := by
    have m1 : Measurable fun ρ : ℝ => 1 / (2 * √ρ) :=
      measurable_const.div (measurable_const.mul Real.continuous_sqrt.measurable)
    exact ((hcont_f.mul (by fun_prop : Continuous fun ρ : ℝ => -(2 * π * (ρ - R) / δ ^ 2))).mul
      (Real.continuous_sqrt.sub continuous_const)).aestronglyMeasurable.add
      (hcont_f.aestronglyMeasurable.mul m1.aestronglyMeasurable)
  have iMF : Integrable fun ρ => (2 * π / δ ^ 2) * (phi δ (ρ - R) * (ρ - R) ^ 2) +
      1 / 2 * (phi δ (ρ - R) * (√ρ)⁻¹) := (hint_f2.const_mul _).add (hint_s.const_mul _)
  have iF' : Integrable F' := iMF.mono' hmeas_F' (Eventually.of_forall fun ρ => by
    rw [Real.norm_eq_abs]; exact hF'le ρ)
  have hF'val : ∫ ρ, |F' ρ| ≤ 5 / 2 := by
    refine (integral_mono iF'.abs iMF hF'le).trans ?_
    rw [integral_add (hint_f2.const_mul _) (hint_s.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun u => phi δ u * u ^ 2) R, integral_phi_mul_sq hδ hδ1]
    have hd2 : 0 < δ ^ 2 := by positivity
    have : 2 * π / δ ^ 2 * (δ ^ 2 / (2 * π)) = 1 := by field_simp
    nlinarith
  have hJ := abs_integral_mul_cos_le hcont_F hd iF iF' hl0 (-(3 * π / 4))
  have hJ' : |∫ ρ, F ρ * cs ρ| ≤ (5 / 2) / (2 * π * l) :=
    hJ.trans (div_le_div_of_nonneg_right hF'val (by positivity))
  -- the Gaussian main term
  have hG : ∫ ρ, phi δ (ρ - R) * cs ρ = rexp (-π * δ ^ 2 * l ^ 2) * Real.cos (2 * π * R * l - 3 * π / 4) := by
    have h := integral_sub_right_eq_self (μ := volume)
      (fun u => phi δ u * Real.cos ((2 * π * l) * u + (2 * π * l * R + -(3 * π / 4)))) R
    have e : (fun ρ => phi δ (ρ - R) * cs ρ) =
        fun ρ => phi δ (ρ - R) * Real.cos ((2 * π * l) * (ρ - R) + (2 * π * l * R + -(3 * π / 4))) := by
      funext ρ; simp only [cs]; congr 2; ring
    rw [e, h, integral_phi_cos hδ]
    congr 1
    · congr 1; field_simp; ring
    · congr 1; ring
  -- assemble
  have s1 := integral_add (iR.add (iFc.const_mul A)) (iC.const_mul (A * √R))
  have s2 := integral_add iR (iFc.const_mul A)
  simp only [Pi.add_apply] at s1
  rw [hpt, s1, s2, integral_const_mul, integral_const_mul, hG]
  have hAJ : A * ((5 / 2) / (2 * π * l)) ≤ q := by
    rw [hA, hq]
    have e : π⁻¹ * (l * √l)⁻¹ * (5 / 2 / (2 * π * l)) = (5 / (4 * π ^ 2)) * (l ^ 2 * √l)⁻¹ := by
      field_simp; ring
    rw [e]
    have : 5 / (4 * π ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    exact mul_le_of_le_one_left (by positivity) this
  have hA0 : 0 ≤ A := by positivity
  have hAJ2 : |A * ∫ ρ, F ρ * cs ρ| ≤ q := by
    rw [abs_mul, abs_of_nonneg hA0]
    exact (mul_le_mul_of_nonneg_left hJ' hA0).trans hAJ
  have e2 : √R / π * ((l * √l)⁻¹ * rexp (-π * δ ^ 2 * l ^ 2) * Real.cos (2 * π * R * l - 3 * π / 4)) =
      A * √R * (rexp (-π * δ ^ 2 * l ^ 2) * Real.cos (2 * π * R * l - 3 * π / 4)) := by
    rw [hA]; ring
  rw [e2, add_sub_cancel_right]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `‖k‖^{-5/2}` on `ℤ²` (zero at `k = 0`). -/
def q5 (k : ℤ × ℤ) : ℝ := (lnorm k ^ 2 * √(lnorm k))⁻¹

theorem q5_nonneg (k : ℤ × ℤ) : 0 ≤ q5 k := by
  unfold q5 lnorm; positivity

theorem summable_q5 : Summable q5 := by
  have hs := EisensteinSeries.summable_one_div_norm_rpow (k := 5 / 2) (by norm_num)
  rw [← HardyC2.e2.summable_iff]
  refine Summable.of_nonneg_of_le (fun x => q5_nonneg _) (fun x => ?_) hs
  simp only [Function.comp_apply]
  rcases eq_or_ne x 0 with h | h
  · subst h
    have : lnorm (HardyC2.e2 0) = 0 := by simp [lnorm, HardyC2.e2]
    rw [q5, this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_zero,
      mul_zero, inv_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · have hx : 0 < ‖x‖ := norm_pos_iff.mpr h
    have hle : ‖x‖ ≤ lnorm (HardyC2.e2 x) := by
      refine (pi_norm_le_iff_of_nonneg (by unfold lnorm; positivity)).mpr fun i => ?_
      rw [Int.norm_eq_abs, show HardyC2.e2 x = (x 0, x 1) from rfl, lnorm]
      dsimp only
      fin_cases i
      · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg ((x 1 : ℤ) : ℝ)])
      · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg ((x 0 : ℤ) : ℝ)])
    have hl0 : 0 < lnorm (HardyC2.e2 x) := lt_of_lt_of_le hx hle
    rw [q5, ← rpow_neg_five_half hl0, show (-(5:ℝ) / 2) = -(5 / 2) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos hx hle (by norm_num)

theorem abs_w_le_q5 {δ : ℝ} (hδ : 0 < δ) (R : ℝ) (k : ℤ × ℤ) : |w δ R k| ≤ (π * δ ^ 2)⁻¹ * q5 k := by
  rcases eq_or_ne k 0 with h | h
  · subst h; simp [w]; exact mul_nonneg (by positivity) (q5_nonneg 0)
  have hl := lnorm_ge_one h
  rw [w, if_neg h, q5]
  generalize lnorm k = l at hl ⊢
  have hl0 : 0 < l := by linarith
  rw [show (-(3/2 : ℝ)) = -(3:ℝ) / 2 by norm_num, HardyC4.rpow_neg_three_half hl0]
  set x := π * δ ^ 2 * l ^ 2
  have hx : 0 < x := by positivity
  have he : rexp (-π * δ ^ 2 * l ^ 2) ≤ x⁻¹ := by
    rw [show -π * δ ^ 2 * l ^ 2 = -x by ring, Real.exp_neg]
    exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])
  have hxl : x⁻¹ ≤ (π * δ ^ 2 * l)⁻¹ := inv_anti₀ (by positivity) (by
    simp only [x]; have : l ≤ l ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity))
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (l * √l)⁻¹), abs_of_pos (Real.exp_pos _)]
  calc (l * √l)⁻¹ * rexp (-π * δ ^ 2 * l ^ 2) * |Real.cos (2 * π * R * l - 3 * π / 4)|
      ≤ (l * √l)⁻¹ * (π * δ ^ 2 * l)⁻¹ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (he.trans hxl) (by positivity)) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by positivity)
    _ = (π * δ ^ 2)⁻¹ * (l ^ 2 * √l)⁻¹ := by
        have : 0 < √l := Real.sqrt_pos.mpr hl0
        field_simp

theorem summable_w_all {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : Summable (w δ R) :=
  Summable.of_norm_bounded (summable_q5.mul_left _) (fun k => by
    rw [Real.norm_eq_abs]; exact abs_w_le_q5 hδ R k)

/-- the fourth moment is at most `4`. -/
theorem M4_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : HardyC2.M4 δ ≤ 4 := by
  have i4 := HardyC2.integrable_phi_mul_pow4 hδ hδ1
  have ig : Integrable fun u => 300 * δ⁻¹ * rexp (-(π / (2 * δ ^ 2)) * u ^ 2) := by
    simpa [mul_assoc] using (integrable_gauss_scaled hδ two_pos).const_mul (300 * δ⁻¹)
  have h := integral_mono (i4.const_mul 120) ig fun u => by
    have h1 := phi_poly_le hδ hδ1 u
    have h2 := phi_nonneg hδ u
    simp only
    nlinarith [mul_nonneg h2 (sq_nonneg u)]
  rw [integral_const_mul, integral_const_mul, integral_gauss_scaled hδ two_pos] at h
  unfold HardyC2.M4
  have hs : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have : 300 * δ⁻¹ * (√2 * δ) = 300 * √2 := by field_simp
  nlinarith


theorem lnorm_zero : lnorm 0 = 0 := by simp [lnorm]

theorem integrable_phi_shift_sq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (R : ℝ) :
    Integrable fun u => phi δ u * (R + u) ^ 2 := by
  refine (((integrable_phi hδ).const_mul (2 * R ^ 2)).add ((HardyC2.integrable_phi_mul_sq hδ hδ1).const_mul 2)).mono'
    ((HardyC2.continuous_phi δ).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have h0 := phi_nonneg hδ u
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (R - u), mul_nonneg h0 (sq_nonneg (R - u))]

/-- **C5c, `k = 0`.** `Ŵ(0)` is the smoothed area up to a Gaussian tail: `|Ŵ(0) - π ∫ φ_δ(u)(R+u)²| ≤ 4`. -/
theorem What_zero_sub {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 2 ≤ R) :
    |HardyC2.What δ R 0 - π * ∫ u, phi δ u * (R + u) ^ 2| ≤ 4 := by
  have ip := integrable_phi_shift_sq hδ hδ1 R
  set h : ℝ → ℝ := (Iic (-R)).indicator (fun u => π * (phi δ u * (R + u) ^ 2)) with hh
  have ih : Integrable h := (ip.const_mul π).indicator measurableSet_Iic
  have hW : HardyC2.What δ R 0 = ∫ u, (π * (phi δ u * (R + u) ^ 2) - h u) := by
    unfold HardyC2.What
    congr 1; funext u
    rw [lnorm_zero, mul_zero, HardyC3.I_zero]
    by_cases hu : 0 < R + u
    · rw [if_pos hu, hh, indicator_of_notMem (show u ∉ Iic (-R) from fun h' => by simp at h'; linarith)]
      ring
    · rw [if_neg hu, hh, indicator_of_mem (show u ∈ Iic (-R) from by simp; linarith)]
      ring
  rw [hW, integral_sub (ip.const_mul π) ih, integral_const_mul, sub_sub_cancel_left, abs_neg]
  have i4 := HardyC2.integrable_phi_mul_pow4 hδ hδ1
  have hR0 : 0 < R := by linarith
  have hpt : ∀ u, h u ≤ π / R ^ 2 * (phi δ u * u ^ 4) := by
    intro u
    have h0 := phi_nonneg hδ u
    simp only [hh, indicator_apply, mem_Iic]
    split_ifs with hu
    · have hu2 : (R + u) ^ 2 * R ^ 2 ≤ u ^ 4 := by
        have a1 : (R + u) ^ 2 ≤ u ^ 2 := by nlinarith
        have a2 : R ^ 2 ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg (R + u)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hu2 (mul_nonneg Real.pi_pos.le h0)
      nlinarith
    · positivity
  have hnn : 0 ≤ ∫ u, h u := integral_nonneg fun u => by
    simp only [hh, indicator_apply]; split_ifs
    · exact mul_nonneg Real.pi_pos.le (mul_nonneg (phi_nonneg hδ u) (sq_nonneg _))
    · exact le_rfl
  rw [abs_of_nonneg hnn]
  refine (integral_mono ih (i4.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  have hM := M4_le hδ hδ1
  have hM0 := HardyC2.M4_nonneg hδ
  unfold HardyC2.M4 at hM hM0
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  calc π / R ^ 2 * ∫ u, phi δ u * u ^ 4 ≤ π / 4 * 4 := by
        apply mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hR2) hM hM0 (by positivity)
    _ ≤ 4 := by nlinarith [Real.pi_lt_four]

theorem N_mono : Monotone fun r : ℝ => (N r : ℝ) := by
  intro a b hab
  simp only [Nat.cast_le]
  refine Set.ncard_le_ncard (fun p hp => ?_) (HardyC2.finite_N_set b)
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hp ⊢
  linarith

theorem integrable_phi_N {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (R : ℝ) :
    Integrable fun u => phi δ u * (N (R + u) : ℝ) := by
  set B := 2 * (2 * |R| + 3) ^ 2
  refine (((integrable_phi hδ).const_mul B).add ((HardyC2.integrable_phi_mul_sq hδ hδ1).const_mul 8)).mono'
    (((HardyC2.continuous_phi δ).measurable.mul (N_mono.measurable.comp (measurable_const_add R))).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  have h0 := phi_nonneg hδ u
  have hN := HardyC1.N_le (R + u)
  have hN0 : (0:ℝ) ≤ N (R + u) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hN0)]
  simp only [Pi.add_apply]
  have h1 : |R + u| ≤ |R| + |u| := abs_add_le R u
  have h2 : (2 * |R + u| + 3) ^ 2 ≤ B + 8 * u ^ 2 := by
    have : 0 ≤ 2 * |R + u| + 3 := by positivity
    have h3 : 2 * |R + u| + 3 ≤ (2 * |R| + 3) + 2 * |u| := by linarith
    have h4 : (2 * |R + u| + 3) ^ 2 ≤ ((2 * |R| + 3) + 2 * |u|) ^ 2 := pow_le_pow_left₀ this h3 2
    nlinarith [sq_nonneg ((2 * |R| + 3) - 2 * |u|), sq_abs u]
  have := mul_le_mul_of_nonneg_left (hN.trans h2) h0
  nlinarith

theorem integral_phi_E {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (R : ℝ) :
    ∫ u, phi δ u * E (R + u) = (∫ u, phi δ u * (N (R + u) : ℝ)) - π * ∫ u, phi δ u * (R + u) ^ 2 := by
  have : (fun u => phi δ u * E (R + u)) = fun u => phi δ u * (N (R + u) : ℝ) - π * (phi δ u * (R + u) ^ 2) := by
    funext u; simp only [E]; ring
  rw [this, integral_sub (integrable_phi_N hδ hδ1 R) ((integrable_phi_shift_sq hδ hδ1 R).const_mul π),
    integral_const_mul]

/-- **Rung C5.** The smoothed Voronoi expansion `HardyC1.SmoothedVoronoiC` holds (with `R₀ = 2`,
`C = 4 + 130 ∑ ‖k‖^{-5/2}`). -/
theorem smoothedVoronoiC : SmoothedVoronoiC := by
  refine ⟨4 + 130 * ∑' k, q5 k, 2, fun R hR δ hδl hδ1 => ?_⟩
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hδ : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hlog) hδl
  set D : ℤ × ℤ → ℝ := fun k => HardyC2.What δ R k - √R / π * w δ R k with hD
  have hDb : ∀ k, |D k| ≤ 130 * q5 k + (if k = 0 then |D 0| else 0) := by
    intro k; rcases eq_or_ne k 0 with h | h
    · subst h; simp only [if_true]
      have := q5_nonneg 0; linarith
    · rw [if_neg h, add_zero]; exact abs_What_sub_le hδ hδ1 hR h
  have hDs : Summable D := Summable.of_norm_bounded
    ((summable_q5.mul_left 130).add (hasSum_ite_eq (0 : ℤ × ℤ) |D 0|).summable)
    (fun k => by rw [Real.norm_eq_abs]; exact hDb k)
  have hws := summable_w_all hδ R
  have hWs : Summable (HardyC2.What δ R) :=
    (hDs.add (hws.mul_left (√R / π))).congr fun k => by simp [D]
  have hP := HardyC2.smoothed_poisson hδ hδ1 hWs
  rw [integral_phi_E hδ hδ1, hP]
  have hsplit : ∑' k, HardyC2.What δ R k = ∑' k, D k + √R / π * ∑' k, w δ R k := by
    rw [← tsum_mul_left, ← hDs.tsum_add (hws.mul_left _)]; congr 1; funext k; simp [D]
  rw [hsplit, hDs.tsum_eq_add_tsum_ite 0]
  have hw0 : w δ R 0 = 0 := by simp [w]
  have h0 := What_zero_sub hδ hδ1 hR
  have hrest : |∑' k, (if k = 0 then 0 else D k)| ≤ 130 * ∑' k, q5 k := by
    have := tsum_of_norm_bounded (summable_q5.mul_left 130).hasSum
      (f := fun k => if k = 0 then 0 else D k) (fun k => by
        rcases eq_or_ne k 0 with h | h
        · subst h; simp only [if_true, norm_zero]; exact mul_nonneg (by norm_num) (q5_nonneg 0)
        · rw [if_neg h, Real.norm_eq_abs]; exact abs_What_sub_le hδ hδ1 hR h)
    rw [Real.norm_eq_abs] at this
    rwa [tsum_mul_left] at this
  have hD0 : D 0 = HardyC2.What δ R 0 := by simp [D, hw0]
  have hsqrt : 1 ≤ √R := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hS0 : 0 ≤ ∑' k, q5 k := tsum_nonneg q5_nonneg
  rw [hD0]
  have e : HardyC2.What δ R 0 + ∑' k, (if k = 0 then 0 else D k) + √R / π * ∑' k, w δ R k -
      π * (∫ u, phi δ u * (R + u) ^ 2) - √R / π * ∑' k, w δ R k =
      (HardyC2.What δ R 0 - π * ∫ u, phi δ u * (R + u) ^ 2) + ∑' k, (if k = 0 then 0 else D k) := by ring
  rw [e]
  calc _ ≤ |HardyC2.What δ R 0 - π * ∫ u, phi δ u * (R + u) ^ 2| + |∑' k, (if k = 0 then 0 else D k)| :=
        abs_add_le _ _
    _ ≤ 4 + 130 * ∑' k, q5 k := add_le_add h0 hrest
    _ ≤ (4 + 130 * ∑' k, q5 k) * √R := le_mul_of_one_le_right (by positivity) hsqrt

end HardyC5

end
