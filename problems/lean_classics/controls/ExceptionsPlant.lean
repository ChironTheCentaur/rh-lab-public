import LeanClassics.SekatskiiLine
import LeanClassics.UnifyArtifacts
-- Control for SekatskiiLine/UnifyArtifacts: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_exceptions.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Real LeanClassics.SBMGen LeanClassics.SekatskiiLine LeanClassics.UnifyArtifacts LeanClassics.LiGeneral

-- 1. Sekatskii on the diagonal a = b
example (b : ℝ) : ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b b n :=
  zeroFreeRight_iff_liCoeffLine_nonneg (le_refl b)
-- 2. focus on the wrong side (a > b) for the half-plane right of b
example {a b : ℝ} (h : b < a) : ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n :=
  zeroFreeRight_iff_liCoeffLine_nonneg h
-- 3. Sekatskii's b = 1/2 foci a, 1 − a used on the line b
example {a b : ℝ} (h : a < b) : ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffGen a n :=
  zeroFreeRight_iff_liCoeffLine_nonneg h
-- 4. the diagonal coefficients are 1, not 0
example (b : ℝ) (n : ℕ) : liCoeffLine b b n = 1 :=
  liCoeffLine_diag b n
-- 5. the reflected family claimed for the half-plane right of b
example {a b : ℝ} (h : b < a) : ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n :=
  zeroFreeRight_one_sub_iff_liCoeffLine_nonneg h
-- 6. |ξ| decreasing on the closed half-line (−∞, 1 − b]
example (b : ℝ) : ZeroFreeRight b ↔
    ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖LeanClassics.Lagarias.ξ ((σ : ℂ) + t * I)‖) (Set.Iic (1 - b)) :=
  zeroFreeRight_iff_strictAntiOn_norm_xi_left b
-- 7. |ξ| decreasing left of b instead of 1 − b
example (b : ℝ) : ZeroFreeRight b ↔
    ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖LeanClassics.Lagarias.ξ ((σ : ℂ) + t * I)‖) (Set.Iio b) :=
  zeroFreeRight_iff_strictAntiOn_norm_xi_left b
-- 8. SBM Theorem 2 with + log(a − b + 1)
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / π * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta₁ ((a : ℂ) + b)‖ + Real.log (a - b + 1) :=
  zeroFreeRight_iff_sbm_zeta₁ ha hb hb1
-- 9. SBM Theorem 2 left of 1/2 (dropped 1/2 ≤ b)
example {a b : ℝ} (ha : 0 < a) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / π * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta₁ ((a : ℂ) + b)‖ - Real.log (a - b + 1) :=
  zeroFreeRight_iff_sbm_zeta₁ ha hb1
-- 10. the diagonal right side is Lean's log 0 = 0
example {b : ℝ} : Real.log ‖riemannZeta₁ (((1 - b : ℝ) : ℂ) + b)‖ - Real.log ((1 - b) - b + 1) = 0 :=
  sbm_zeta₁_rhs_diag
-- 11. one-sided Bombieri–Lagarias with Re z ≥ 1/4
example {ι : Type} {m : ι → ℝ} {z : ι → ℂ} (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, z i ≠ 0)
    (hre : ∀ i, 1 / 4 ≤ (z i).re) (n : ℕ) : 0 ≤ blSum m z n :=
  blSum_nonneg_of_half_le hm hz hre n

-- Positive controls
example {a b : ℝ} (h : a < b) : ZeroFreeRight b ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n :=
  zeroFreeRight_iff_liCoeffLine_nonneg h
example {a b : ℝ} (h : b < a) : ZeroFreeRight (1 - b) ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n :=
  zeroFreeRight_one_sub_iff_liCoeffLine_nonneg h
example (b : ℝ) (n : ℕ) : liCoeffLine b b n = 0 := liCoeffLine_diag b n
example (a : ℝ) (n : ℕ) : liCoeffLine (1 / 2) a n = liCoeffGen a n := liCoeffLine_half a n
example (b : ℝ) : ZeroFreeRight b ↔
    ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖LeanClassics.Lagarias.ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 - b)) :=
  zeroFreeRight_iff_strictAntiOn_norm_xi_left b
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / π * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta₁ ((a : ℂ) + b)‖ - Real.log (a - b + 1) :=
  zeroFreeRight_iff_sbm_zeta₁ ha hb hb1
example : RiemannHypothesis ↔ ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0 :=
  riemannHypothesis_iff_bsy_of_sbm_zeta₁
