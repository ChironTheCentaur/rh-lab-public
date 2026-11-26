/-
# The zero sum split by height, third order (θ-sharpening rung S1c, part 1)

Copy of `PsiHeightSplit` for the septic-ramp test function `VonKochS.k a η` (C³), with two changes:

* `norm_paperFT_mul_cube_le`: third-order decay `‖h_f(z)‖ · ‖z‖³ ≤ e^{|Im z| Λ} ‖f‴‖₁` for `f ∈ C³` with
  `supp f ⊆ [−Λ, Λ]` (three integrations by parts, from Zeta23's `paperFT_deriv`);
* zeros with `|Im ρ| ≤ T` (on the critical line by `RHUpToC T`) cost `m · min(‖k′‖₁/|γ|, ‖k″‖₁/|γ|², ‖k‴‖₁/|γ|³)`;
  zeros above `T` (only `Re ρ ≤ b`) cost `e^{(b − 1/2)(a + η)} ‖k‴‖₁ · m/|γ|³`.

`zero_sum_split_S`: ‖∑ m h(γ)‖ ≤ ∑_{|Im ρ| ≤ T} m·w(|Im ρ|) + e^{(b−1/2)(a+η)} ‖k‴‖₁ · ∑_{|Im ρ| > T} m/|Im ρ|³,
`w(t) = min(‖k′‖₁/t, min(‖k″‖₁/t², ‖k‴‖₁/t³))`.
-/
import LeanClassics.VonKochSSharp
import LeanClassics.PsiHeightSplit

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochS LeanClassics.SBMGen LeanClassics.Abscissa
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

noncomputable section

namespace LeanClassics.PsiHeightSplitS

local notation "C" => zetaZeroConfig.carrier

/-! ### Third-order decay of the paper Fourier transform -/

/-- [eq:hfbound], third order: `supp f ⊆ [−Λ, Λ]`, `f ∈ C³` ⇒ `‖h_f(z)‖ · ‖z‖³ ≤ e^{|Im z| Λ} ‖f‴‖₁`. -/
theorem norm_paperFT_mul_cube_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 3 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ^ 3 ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv (deriv (deriv f)) u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := hf.deriv'.deriv'
  have hsupp3 : ∀ u, deriv (deriv (deriv f)) u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f :=
      tsupport_deriv_subset (tsupport_deriv_subset (support_deriv_subset (Function.mem_support.mpr hu)))
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv (deriv (deriv f))) :=
    (h2.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv.deriv.deriv
  have := norm_paperFT_le hint hsupp3 z
  rw [paperFT_deriv h2 hcs.deriv.deriv, paperFT_deriv_deriv (hf.of_le (by norm_num)) hcs] at this
  rw [norm_mul, norm_neg, norm_mul, norm_I, one_mul, norm_mul, norm_neg, norm_pow] at this
  calc ‖paperFT f z‖ * ‖z‖ ^ 3 = ‖z‖ * (‖z‖ ^ 2 * ‖paperFT f z‖) := by ring
    _ ≤ _ := this

/-! ### The split -/

open LeanClassics.PsiHeightSplit (RHUpToC rpow_two_eq)

/-- The weight of a zero on the line at height `t`: the best of the three decay orders. -/
def w (I1 I2 I3 t : ℝ) : ℝ := min (I1 / t) (min (I2 / t ^ 2) (I3 / t ^ 3))

/-- The low part of the zero sum: `m_ρ · w(|Im ρ|)` for `|Im ρ| ≤ T`, else `0`. -/
def lowW (I1 I2 I3 T : ℝ) (ρ : C) : ℝ :=
  if |(ρ : ℂ).im| ≤ T then (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 |(ρ : ℂ).im| else 0

/-- The high part, third order: `m_ρ / |Im ρ|³` for `|Im ρ| > T`, else `0`. -/
def highTerm3 (T : ℝ) (ρ : C) : ℝ :=
  if |(ρ : ℂ).im| ≤ T then 0 else (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 3

lemma highTerm3_nonneg (T : ℝ) (ρ : C) : 0 ≤ highTerm3 T ρ := by
  unfold highTerm3; split_ifs <;> positivity

lemma w_nonneg {I1 I2 I3 t : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (ht : 0 ≤ t) :
    0 ≤ w I1 I2 I3 t := by
  unfold w; exact le_min (by positivity) (le_min (by positivity) (by positivity))

lemma lowW_nonneg {I1 I2 I3 : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (T : ℝ) (ρ : C) :
    0 ≤ lowW I1 I2 I3 T ρ := by
  unfold lowW; split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg h1 h2 h3 (abs_nonneg _))
  · exact le_rfl

lemma rpow_three_eq (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma summable_highTerm3 (T : ℝ) : Summable (highTerm3 T) := by
  refine Summable.of_nonneg_of_le (highTerm3_nonneg T) (fun ρ => ?_)
    (summable_carrier_rpow (s := 3) (by norm_num))
  unfold highTerm3; rw [rpow_three_eq]; split_ifs
  · positivity
  · exact le_rfl

lemma summable_lowW {I1 I2 I3 T : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (hT : 0 ≤ T) :
    Summable (lowW I1 I2 I3 T) := by
  refine Summable.of_nonneg_of_le (lowW_nonneg h1 h2 h3 T) (fun ρ => ?_)
    ((summable_carrier_rpow (s := 2) (by norm_num)).mul_left (I1 * T))
  unfold lowW; rw [rpow_two_eq]; split_ifs with h
  · have hp : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
    have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    have hw : w I1 I2 I3 |(ρ : ℂ).im| ≤ I1 / |(ρ : ℂ).im| := min_le_left _ _
    have : I1 / |(ρ : ℂ).im| ≤ I1 * T / |(ρ : ℂ).im| ^ 2 := by
      rw [div_le_div_iff₀ hp (by positivity)]
      have : I1 * |(ρ : ℂ).im| ^ 2 ≤ I1 * T * |(ρ : ℂ).im| := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left h (mul_nonneg h1 hp.le) |>.trans_eq (by ring)
      linarith
    calc (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 |(ρ : ℂ).im| ≤ (zeroMult (ρ : ℂ) : ℝ) * (I1 * T / |(ρ : ℂ).im| ^ 2) :=
          mul_le_mul_of_nonneg_left (hw.trans this) hm
      _ = I1 * T * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 2) := by ring
  · exact mul_nonneg (mul_nonneg h1 hT) (by positivity)

variable {b T a η : ℝ}

/-- Per-zero bound. -/
lemma term_le_S (hb : ZeroFreeRight b) (hT : RHUpToC T) (hη : 0 < η) (ha : 0 ≤ a) (ρ : C) :
    ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      lowW (∫ u, ‖deriv (k a η) u‖) (∫ u, ‖deriv (deriv (k a η)) u‖)
          (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) * highTerm3 T ρ := by
  set I1 := ∫ u, ‖deriv (k a η) u‖
  set I2 := ∫ u, ‖deriv (deriv (k a η)) u‖
  set I3 := ∫ u, ‖deriv (deriv (deriv (k a η))) u‖
  rw [norm_mul, Complex.norm_natCast]
  have hr : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
  have hrz := LeanClassics.PsiSharpB.abs_im_le_norm_gammaOf ρ
  have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hI3 : 0 ≤ I3 := integral_nonneg fun _ => norm_nonneg _
  have h0 := norm_nonneg (paperFT (k a η) (gammaOf (ρ : ℂ)))
  set z := gammaOf (ρ : ℂ)
  set r := |(ρ : ℂ).im|
  have hz : r ≤ ‖z‖ := hrz
  -- the three decay bounds, multiplied out
  have d1 : ‖paperFT (k a η) z‖ * ‖z‖ ≤ Real.exp (|z.im| * (a + η)) * I1 :=
    Zeta23.Taper.norm_paperFT_mul_le ((contDiff_k (a := a) (η := η)).of_le (by norm_num)) (k_supp hη) z
  have d2 : ‖paperFT (k a η) z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (a + η)) * I2 :=
    Zeta23.norm_paperFT_mul_sq_le (contDiff_k (a := a) (η := η)) (k_supp hη) z
  have d3 : ‖paperFT (k a η) z‖ * ‖z‖ ^ 3 ≤ Real.exp (|z.im| * (a + η)) * I3 :=
    norm_paperFT_mul_cube_le (contDiff_k3 a η) (k_supp hη) z
  have e1 : ‖paperFT (k a η) z‖ * r ≤ ‖paperFT (k a η) z‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz h0
  have e2 : ‖paperFT (k a η) z‖ * r ^ 2 ≤ ‖paperFT (k a η) z‖ * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 2) h0
  have e3 : ‖paperFT (k a η) z‖ * r ^ 3 ≤ ‖paperFT (k a η) z‖ * ‖z‖ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 3) h0
  unfold lowW highTerm3
  split_ifs with hlow
  · have hre := hT ρ hlow
    have him : z.im = 0 := by
      simp only [z]; rw [LeanClassics.PsiHeightSplit.gammaOf_im_eq, hre]; norm_num
    rw [him, abs_zero, zero_mul, Real.exp_zero, one_mul] at d1 d2 d3
    rw [mul_zero, add_zero]
    have b1 : ‖paperFT (k a η) z‖ ≤ I1 / r := by rw [le_div_iff₀ hr]; linarith
    have b2 : ‖paperFT (k a η) z‖ ≤ I2 / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have b3 : ‖paperFT (k a η) z‖ ≤ I3 / r ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_left (le_min b1 (le_min b2 b3)) hm
  · have hW : Real.exp (|z.im| * (a + η)) ≤ Real.exp ((b - 1 / 2) * (a + η)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (LeanClassics.PsiSharpB.abs_im_gammaOf_le hb ρ)
        (by linarith))
    rw [zero_add]
    have b3 : ‖paperFT (k a η) z‖ ≤ Real.exp ((b - 1 / 2) * (a + η)) * I3 / r ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hW hI3]
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (k a η) z‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (Real.exp ((b - 1 / 2) * (a + η)) * I3 / r ^ 3) :=
          mul_le_mul_of_nonneg_left b3 hm
      _ = Real.exp ((b - 1 / 2) * (a + η)) * I3 * ((zeroMult (ρ : ℂ) : ℝ) / r ^ 3) := by ring

/-- **The zero sum split at height T, third order.** -/
theorem zero_sum_split_S (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT0 : 0 ≤ T) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      ∑' ρ : C, lowW (∫ u, ‖deriv (k a η) u‖) (∫ u, ‖deriv (deriv (k a η)) u‖)
          (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (deriv (k a η))) u‖)
          * ∑' ρ : C, highTerm3 T ρ := by
  have h1 : 0 ≤ ∫ u, ‖deriv (k a η) u‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ u, ‖deriv (deriv (k a η)) u‖ := integral_nonneg fun _ => norm_nonneg _
  have h3 : 0 ≤ ∫ u, ‖deriv (deriv (deriv (k a η))) u‖ := integral_nonneg fun _ => norm_nonneg _
  have hs1 := summable_lowW h1 h2 h3 hT0
  have hs2 := (summable_highTerm3 T).mul_left
    (Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (deriv (k a η))) u‖))
  have hs := hs1.add hs2
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_le_S hb hT hη ha) hs
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left, ← hs1.tsum_add hs2]
  exact hns.tsum_le_tsum (term_le_S hb hT hη ha) hs

end LeanClassics.PsiHeightSplitS
