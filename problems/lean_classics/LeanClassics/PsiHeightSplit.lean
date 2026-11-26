/-
# The zero sum split by height (explicit-PNT E3b step S3a)

For the quintic-ramp test function `VonKochQ.k a η` and `h = paperFT k`, Weil's explicit formula (`VonKochQ.ef_identity`)
carries the zero sum `∑_ρ m_ρ h(γ_ρ)`. Here it is bounded with the zeros split at height `T`:

* zeros with `|Im ρ| ≤ T` lie on the critical line (`RHUpToC T`, certified numerically for `T = 12800` by
  problems/certb/RHUPTO.md), so `γ_ρ` is real and `|h(γ_ρ)| ≤ ‖k′‖₁ / |Im ρ|` (no growth factor, θ = 0);
* zeros above `T` only need `Re ρ ≤ b` (`ZeroFreeRight b`, e.g. Liu's `b = 7/8`), costing
  `e^{(b − 1/2)(a + η)} ‖k″‖₁ / |Im ρ|²` (θ = 1).

`zero_sum_split`: ‖∑ m h(γ)‖ ≤ ‖k′‖₁ · ∑_{|Im ρ| ≤ T} m/|Im ρ| + e^{(b−1/2)(a+η)} ‖k″‖₁ · ∑_{|Im ρ| > T} m/|Im ρ|².
The two zero sums stay named quantities here; S3b bounds the second from the Riemann–von Mangoldt count, and S3c the
first from the certificate.
-/
import LeanClassics.VonKochQSharp
import LeanClassics.PsiSharpB

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochQ LeanClassics.SBMGen LeanClassics.Abscissa
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

noncomputable section

namespace LeanClassics.PsiHeightSplit

local notation "C" => zetaZeroConfig.carrier

/-- **RH up to height T**, on the carrier of nontrivial zeros: every zero with `|Im ρ| ≤ T` has `Re ρ = 1/2`. -/
def RHUpToC (T : ℝ) : Prop := ∀ ρ : C, |(ρ : ℂ).im| ≤ T → (ρ : ℂ).re = 1 / 2

/-- The low part of the zero sum: `m_ρ / |Im ρ|` for `|Im ρ| ≤ T`, else `0`. -/
def lowTerm (T : ℝ) (ρ : C) : ℝ := if |(ρ : ℂ).im| ≤ T then (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| else 0

/-- The high part: `m_ρ / |Im ρ|²` for `|Im ρ| > T`, else `0`. -/
def highTerm (T : ℝ) (ρ : C) : ℝ := if |(ρ : ℂ).im| ≤ T then 0 else (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 2

lemma lowTerm_nonneg (T : ℝ) (ρ : C) : 0 ≤ lowTerm T ρ := by
  unfold lowTerm; split_ifs <;> positivity
lemma highTerm_nonneg (T : ℝ) (ρ : C) : 0 ≤ highTerm T ρ := by
  unfold highTerm; split_ifs <;> positivity

lemma summable_sq : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (2 : ℝ) :=
  summable_carrier_rpow (by norm_num)

lemma rpow_two_eq (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma summable_highTerm (T : ℝ) : Summable (highTerm T) := by
  refine Summable.of_nonneg_of_le (highTerm_nonneg T) (fun ρ => ?_) summable_sq
  unfold highTerm; rw [rpow_two_eq]; split_ifs
  · positivity
  · exact le_rfl

lemma summable_lowTerm {T : ℝ} (hT : 0 ≤ T) : Summable (lowTerm T) := by
  refine Summable.of_nonneg_of_le (lowTerm_nonneg T) (fun ρ => ?_) (summable_sq.mul_left T)
  unfold lowTerm; rw [rpow_two_eq]; split_ifs with h
  · have hp : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
    rw [mul_div_assoc', div_le_div_iff₀ hp (by positivity)]
    have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hm hp.le)]
  · exact mul_nonneg hT (by positivity)

/-! ### Decay of h with the growth factor (copy of `PsiSharpB.norm_h_le_interp_c` for `VonKochQ.k`) -/

section decay

variable {a η : ℝ} (hη : 0 < η)
include hη

lemma norm_h_le_interp_c {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hrz : r ≤ ‖z‖) :
    ‖Zeta23.paperFT (k a η) z‖ ≤ Real.exp (|z.im| * (a + η)) * ((∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
      * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) / r ^ (1 + θ) := by
  set W := Real.exp (|z.im| * (a + η))
  set I1 := ∫ u, ‖deriv (k a η) u‖
  set I2 := ∫ u, ‖deriv (deriv (k a η)) u‖
  have hW : 0 < W := Real.exp_pos _
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  have h0 := norm_nonneg (Zeta23.paperFT (k a η) z)
  have h1 : ‖Zeta23.paperFT (k a η) z‖ * r ≤ W * I1 :=
    (mul_le_mul_of_nonneg_left hrz h0).trans
      (Zeta23.Taper.norm_paperFT_mul_le ((contDiff_k (a := a) (η := η)).of_le (by norm_num)) (k_supp hη) z)
  have h2 : ‖Zeta23.paperFT (k a η) z‖ * r ^ 2 ≤ W * I2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrz 2) h0).trans
      (Zeta23.norm_paperFT_mul_sq_le (contDiff_k (a := a) (η := η)) (k_supp hη) z)
  have h := interp h0 hr hθ0 hθ1 h1 h2
  have e : (W * I1) ^ (1 - θ) * (W * I2) ^ θ = W * (I1 ^ (1 - θ) * I2 ^ θ) := by
    rw [Real.mul_rpow hW.le hI1, Real.mul_rpow hW.le hI2, mul_mul_mul_comm, ← Real.rpow_add hW]
    norm_num
  rwa [e] at h

end decay

/-! ### The split -/

variable {b T a η : ℝ}

lemma gammaOf_im_eq (ρ : C) : (gammaOf (ρ : ℂ)).im = 1 / 2 - (ρ : ℂ).re := by
  unfold gammaOf; rw [Complex.div_I]; simp

/-- Per-zero bound: a zero below `T` costs `‖k′‖₁ · m/|Im ρ|`, a zero above `T` costs
`e^{(b−1/2)(a+η)} ‖k″‖₁ · m/|Im ρ|²`. -/
lemma term_le (hb : ZeroFreeRight b) (hT : RHUpToC T) (hη : 0 < η) (ha : 0 ≤ a) (ρ : C) :
    ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      (∫ u, ‖deriv (k a η) u‖) * lowTerm T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖) * highTerm T ρ := by
  rw [norm_mul, Complex.norm_natCast]
  have hr : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
  have hrz := LeanClassics.PsiSharpB.abs_im_le_norm_gammaOf ρ
  have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hI1 : 0 ≤ ∫ u, ‖deriv (k a η) u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ ∫ u, ‖deriv (deriv (k a η)) u‖ := integral_nonneg fun _ => norm_nonneg _
  unfold lowTerm highTerm
  split_ifs with hlow
  · have hre := hT ρ hlow
    have him : (gammaOf (ρ : ℂ)).im = 0 := by rw [gammaOf_im_eq, hre]; norm_num
    have h := norm_h_le_interp_c (a := a) hη le_rfl zero_le_one (gammaOf (ρ : ℂ)) hr hrz
    rw [him, abs_zero, zero_mul, Real.exp_zero, one_mul, sub_zero, Real.rpow_one, Real.rpow_zero,
      mul_one, add_zero, Real.rpow_one] at h
    rw [mul_zero, add_zero]
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (k a η) (gammaOf (ρ : ℂ))‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * ((∫ u, ‖deriv (k a η) u‖) / |(ρ : ℂ).im|) :=
          mul_le_mul_of_nonneg_left h hm
      _ = (∫ u, ‖deriv (k a η) u‖) * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|) := by ring
  · have h := norm_h_le_interp_c (a := a) hη zero_le_one le_rfl (gammaOf (ρ : ℂ)) hr hrz
    rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one] at h
    have hW : Real.exp (|(gammaOf (ρ : ℂ)).im| * (a + η)) ≤ Real.exp ((b - 1 / 2) * (a + η)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (LeanClassics.PsiSharpB.abs_im_gammaOf_le hb ρ)
        (by linarith))
    have e2 : |(ρ : ℂ).im| ^ ((1 : ℝ) + 1) = |(ρ : ℂ).im| ^ 2 := by
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e2] at h
    rw [mul_zero, zero_add]
    have h' : ‖paperFT (k a η) (gammaOf (ρ : ℂ))‖ ≤
        Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖) / |(ρ : ℂ).im| ^ 2 :=
      h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hI2) (by positivity))
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (k a η) (gammaOf (ρ : ℂ))‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖)
            / |(ρ : ℂ).im| ^ 2) := mul_le_mul_of_nonneg_left h' hm
      _ = Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖)
            * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 2) := by ring

/-- **The zero sum split at height T.** -/
theorem zero_sum_split (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT0 : 0 ≤ T) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      (∫ u, ‖deriv (k a η) u‖) * ∑' ρ : C, lowTerm T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖) * ∑' ρ : C, highTerm T ρ := by
  have hs1 := (summable_lowTerm hT0).mul_left (∫ u, ‖deriv (k a η) u‖)
  have hs2 := (summable_highTerm T).mul_left
    (Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖))
  have hs := hs1.add hs2
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_le hb hT hη ha) hs
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
  exact hns.tsum_le_tsum (term_le hb hT hη ha) hs

end LeanClassics.PsiHeightSplit
