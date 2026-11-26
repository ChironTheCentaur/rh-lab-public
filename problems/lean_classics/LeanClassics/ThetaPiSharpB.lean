/-
**Sharp π on every line: Θ ≤ b ⇒ π(x) = Li(x) + O(x^b log x).** The ε-free π form of `UnifyPsi`'s row,
from the sharp ψ bound `PsiSharpB` (the θ form θ(x) = x + O(x^b log² x) is `PrimeGapsB.theta_sub_isBigO_of_zeroFreeRight`;
`theta_sharp_global_b` here is its explicit global version, which the π proof needs). At b = 1/2 this is `PiSharp`'s von
Koch bound; with `QuasiRH.OAIQuasiRH` it gives π(x) = Li(x) + O(x^{7/8} log x), and the same at Liu's `bLiu`.

Proof. `PiSharp`'s argument with √t replaced by t^b. θ: `PsiSharpB.psi_sharp_explicit_b` and Mathlib's
ψ − θ ≤ C√x ≤ C x^b (b ≥ 1/2). π: the identity π − Li = (θ − x)/log x + ∫₂ˣ (θ(t) − t)/(t log² t) dt + 2/log 2
(`PiCriterion`); the integrand is ≤ C t^{b−1}, whose integral is ≤ (C/b) x^b. For b > 1 the bounds at
min b 1 are stronger.
-/
import LeanClassics.PsiSharpB
import LeanClassics.PiSharp

open Filter Asymptotics MeasureTheory Set
open LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.ThetaPiSharpB

variable {b : ℝ}

lemma g_mono (hb0 : 0 ≤ b) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    s ^ b * Real.log s ^ 2 ≤ t ^ b * Real.log t ^ 2 := by
  have hl : 0 ≤ Real.log s := Real.log_nonneg hs
  have hl' : Real.log s ≤ Real.log t := Real.log_le_log (by linarith) hst
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) hst hb0) (pow_le_pow_left₀ hl hl' 2) (sq_nonneg _)
    (Real.rpow_nonneg (by linarith) _)

lemma g_two_pos : 0 < (2 : ℝ) ^ b * Real.log 2 ^ 2 := by
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  positivity

lemma sqrt_le_rpow (hb : 1 / 2 ≤ b) {t : ℝ} (ht : 1 ≤ t) : Real.sqrt t ≤ t ^ b := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le ht hb

/-- If ζ has no zero with Re s > b, b ≤ 1, then `|θ(t) − t| ≤ C t^b log² t` for all `t ≥ 2`. -/
theorem theta_sharp_global_b (hb : ZeroFreeRight b) (hb1 : b ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
      |Chebyshev.theta t - t| ≤ C * (t ^ b * Real.log t ^ 2) := by
  have h12 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  obtain ⟨Cψ, hψ⟩ := PsiSharpB.psi_sharp_explicit_b hb hb1
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set B := Chebyshev.theta 16 + 16 with hB
  set f2 := (2 : ℝ) ^ b * Real.log 2 ^ 2 with hf2
  have hf2 : 0 < f2 := g_two_pos
  have hB0 : 0 ≤ B := by have := Chebyshev.theta_nonneg 16; linarith
  refine ⟨|Cψ| + |C₁| + B / f2, by positivity, fun t ht => ?_⟩
  have hft : 0 ≤ t ^ b * Real.log t ^ 2 := by
    have : 0 ≤ t ^ b := Real.rpow_nonneg (by linarith) _
    positivity
  rcases le_or_gt 16 t with h16 | h16
  · have h1 := hψ t h16
    have h2 := hC₁ t
    have h3 := Chebyshev.theta_le_psi t
    have hlog : 1 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hsq : Real.sqrt t ≤ t ^ b * Real.log t ^ 2 :=
      (sqrt_le_rpow h12 (by linarith)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (one_le_pow₀ hlog))
    have hC₁' : C₁ * Real.sqrt t ≤ |C₁| * (t ^ b * Real.log t ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
    have hCψ : Cψ * (t ^ b * Real.log t ^ 2) ≤ |Cψ| * (t ^ b * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hft
    have hBt : 0 ≤ B / f2 * (t ^ b * Real.log t ^ 2) := by positivity
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [abs_nonneg C₁]
  · have hθ := Chebyshev.theta_mono h16.le
    have hθ0 := Chebyshev.theta_nonneg t
    have hbound : |Chebyshev.theta t - t| ≤ B := by
      rw [abs_le]; constructor <;> linarith
    have hmono : f2 ≤ t ^ b * Real.log t ^ 2 := g_mono (by linarith) (by norm_num) ht
    have : B ≤ B / f2 * (t ^ b * Real.log t ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hf2]
      exact mul_le_mul_of_nonneg_left hmono hB0
    have hrest : 0 ≤ (|Cψ| + |C₁|) * (t ^ b * Real.log t ^ 2) := by positivity
    nlinarith

/-- If ζ has no zero with Re s > b, b ≤ 1, then `|π(x) − Li(x)| ≤ K x^b log x` for all `x ≥ 2`. -/
theorem primeCounting_sharp_explicit_b (hb : ZeroFreeRight b) (hb1 : b ≤ 1) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ K * (x ^ b * Real.log x) := by
  have h12 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have hb0 : 0 < b := by linarith
  obtain ⟨C, hC0, hC⟩ := theta_sharp_global_b hb hb1
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  refine ⟨C + C / b / l2 + 2 / l2 ^ 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := hl20.trans_le hlx
  have hxb : 1 ≤ x ^ b := Real.one_le_rpow (by linarith) hb0.le
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num)
    (by linarith)
  have hid : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / l2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, PiCriterion.Li_eq hx,
      intervalIntegral.integral_sub hθi hi2, sub_div]
    ring
  rw [hid]
  refine (PiCriterion.abs_add3_le _ _ _).trans ?_
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C * (x ^ b * Real.log x) := by
    rw [abs_div, abs_of_pos hlx0, div_le_iff₀ hlx0]
    calc |Chebyshev.theta x - x| ≤ C * (x ^ b * Real.log x ^ 2) := hC x hx
      _ = C * (x ^ b * Real.log x) * Real.log x := by ring
  have hB : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2)|
      ≤ C / b * x ^ b := by
    have := PiCriterion.integral_bound (C := C) (r := b - 1) (by linarith) hC0 hx
      (hθi.sub hi2) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt0 : 0 < Real.log t := hl20.trans_le (Real.log_le_log (by norm_num) ht.1)
        have e : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
            = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
        have e2 : t ^ (b - 1) = t ^ b / t := Real.rpow_sub_one ht0.ne' b
        rw [e, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity), e2,
          div_le_iff₀ (by positivity)]
        calc |Chebyshev.theta t - t| ≤ C * (t ^ b * Real.log t ^ 2) := hC t ht.1
          _ = C * (t ^ b / t) * (t * Real.log t ^ 2) := by field_simp)
    rwa [sub_add_cancel] at this
  have hB' : C / b * x ^ b ≤ C / b / l2 * (x ^ b * Real.log x) := by
    rw [div_mul_eq_mul_div (C / b), le_div_iff₀ hl20]
    have : 0 ≤ C / b * x ^ b := by positivity
    calc C / b * x ^ b * l2 ≤ C / b * x ^ b * Real.log x := mul_le_mul_of_nonneg_left hlx this
      _ = C / b * (x ^ b * Real.log x) := by ring
  have hC2 : |2 / l2| ≤ 2 / l2 ^ 2 * (x ^ b * Real.log x) := by
    rw [abs_of_pos (by positivity)]
    have : l2 ≤ x ^ b * Real.log x := by nlinarith
    calc 2 / l2 = 2 / l2 ^ 2 * l2 := by field_simp
      _ ≤ 2 / l2 ^ 2 * (x ^ b * Real.log x) := mul_le_mul_of_nonneg_left this (by positivity)
  have e : (C + C / b / l2 + 2 / l2 ^ 2) * (x ^ b * Real.log x)
      = C * (x ^ b * Real.log x) + C / b / l2 * (x ^ b * Real.log x)
        + 2 / l2 ^ 2 * (x ^ b * Real.log x) := by ring
  rw [e]; linarith

lemma zeroFreeRight_min_one (hb : ZeroFreeRight b) : ZeroFreeRight (min b 1) := by
  rcases le_total b 1 with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; exact zeroFreeRight_of_one_le le_rfl

/-- **Θ ≤ b ⇒ π(x) = Li(x) + O(x^b log x)**, `Li(x) = ∫₂ˣ dt/log t`, for every real b. -/
theorem primeCounting_sub_Li_isBigO_of_zeroFreeRight (hb : ZeroFreeRight b) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ b * Real.log x := by
  obtain ⟨K, hK⟩ := primeCounting_sharp_explicit_b (zeroFreeRight_min_one hb) (min_le_right _ _)
  refine IsBigO.of_bound (max K 0) ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx1 : 1 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ K * (x ^ (min b 1) * Real.log x) := hK x hx
    _ ≤ max K 0 * (x ^ (min b 1) * Real.log x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max K 0 * (x ^ b * Real.log x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _)) hl) (le_max_right _ _)

/-- **Unconditional modulo OpenAI's theorem:** π(x) = Li(x) + O(x^{7/8} log x). -/
theorem primeCounting_sharp_of_oai (H : QuasiRH.OAIQuasiRH) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (7 / 8 : ℝ) * Real.log x :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_oai H)

/-- The same at Liu's exponent `bLiu` = 874957019420098947/10^18. -/
theorem primeCounting_sharp_of_liu (H : QuasiRH.LiuHalfPlane) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ QuasiRH.bLiu * Real.log x :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_liu H)

/-- Regression check: at b = 1/2 the π statement is von Koch's (`PiSharp`), with `√x` as `x ^ (1/2)`. -/
theorem primeCounting_sharp_half_of_riemannHypothesis (hRH : RiemannHypothesis) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) * Real.log x :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight (riemannHypothesis_iff_zeroFreeRight_half.1 hRH)

end LeanClassics.ThetaPiSharpB
