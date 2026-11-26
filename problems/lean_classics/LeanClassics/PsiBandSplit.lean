/-
**The zero sum split by height with a first-order band above `T`** (banded θ pipeline, rung B1).

`PsiHeightSplitS.zero_sum_split_S` charges every zero above the certificate height `T` at third order,
`e^{(b − 1/2)(a + η)} ‖k‴‖₁ · m/|γ|³`. The per-zero bound behind it (`term_le_S`) gives the off-line factor
`e^{(b − 1/2)(a + η)}` to the first- and second-order decay bounds too, so the zeros above `T` can take the best of the
three orders, exactly as the zeros below `T` do:

* `term_le_band`: `‖m h(γ)‖ ≤ lowW … T ρ + e^{(b−1/2)(a+η)} · highW I1 I2 I3 T ρ`, `highW = m · w(|γ|)` above `T`;
* `zero_sum_split_band`: the carrier sum of these;
* `tsum_band1_le`: `∑_{T < |γ| ≤ T 2^n} m/|γ| ≤ 2 · bandB1 T n` (dyadic windows counted by
  `PsiHighTail.count_window_T`, i.e. `RvMExplicit.Ncount_sub_F`; factor 2 = conjugation), with
  `bandB1 T n = n ell1(T)/(2π) + (log 2/(2π)) n²/2 + 2(220 log T + 110 log 2 + 2)/T + 2 · 220 log 2/T`;
* `zero_sum_band_bound`: for `T ≥ 12`, `U = T 2^n`, `V = U 2^m`, the high part is at most
  `e^{(b−1/2)(a+η)} (I1 · 2 bandB1 T n + I2 · 2 tailB U + I3 · 2 tailB3 V)`.

In the large-`x` regime this turns the `x^{-(1-b)/3}` decay of the third-order tail into `x^{-(1-b)} log² x`
(float No hypothesis beyond `ZeroFreeRight b` and
`RHUpToC T`; the counts are unconditional.
-/
import LeanClassics.PsiHighTailS
import LeanClassics.PsiHeightSplitS
import LeanClassics.PsiHighTail

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochS LeanClassics.SBMGen LeanClassics.Abscissa
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

noncomputable section

namespace LeanClassics.PsiBandSplit

open LeanClassics.PsiHeightSplitS (w lowW highTerm3 w_nonneg lowW_nonneg summable_lowW summable_highTerm3
  highTerm3_nonneg)
open LeanClassics.PsiHeightSplit (RHUpToC rpow_two_eq)

local notation "C" => zetaZeroConfig.carrier

/-! ### The per-zero bound with the best order above `T` -/

/-- The high part, best order: `m_ρ · w(|Im ρ|)` for `|Im ρ| > T`, else `0`. -/
def highW (I1 I2 I3 T : ℝ) (ρ : C) : ℝ :=
  if |(ρ : ℂ).im| ≤ T then 0 else (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 |(ρ : ℂ).im|

lemma highW_nonneg {I1 I2 I3 : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (T : ℝ) (ρ : C) :
    0 ≤ highW I1 I2 I3 T ρ := by
  unfold highW; split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (w_nonneg h1 h2 h3 (abs_nonneg _))

lemma highW_le_three {I1 I2 I3 : ℝ} (T : ℝ) (ρ : C) : highW I1 I2 I3 T ρ ≤ I3 * highTerm3 T ρ := by
  unfold highW highTerm3; split_ifs with h
  · simp
  · have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    have hw : w I1 I2 I3 |(ρ : ℂ).im| ≤ I3 / |(ρ : ℂ).im| ^ 3 :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 |(ρ : ℂ).im|
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (I3 / |(ρ : ℂ).im| ^ 3) := mul_le_mul_of_nonneg_left hw hm
      _ = I3 * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 3) := by ring

lemma summable_highW {I1 I2 I3 : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (T : ℝ) :
    Summable (highW I1 I2 I3 T) :=
  Summable.of_nonneg_of_le (highW_nonneg h1 h2 h3 T) (highW_le_three T)
    ((summable_highTerm3 T).mul_left I3)

variable {b T a η : ℝ}

/-- Per-zero bound, best order on both sides of `T`. -/
lemma term_le_band (hb : ZeroFreeRight b) (hT : RHUpToC T) (hη : 0 < η) (ha : 0 ≤ a) (ρ : C) :
    ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      lowW (∫ u, ‖deriv (k a η) u‖) (∫ u, ‖deriv (deriv (k a η)) u‖)
          (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * highW (∫ u, ‖deriv (k a η) u‖)
          (∫ u, ‖deriv (deriv (k a η)) u‖) (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ := by
  set I1 := ∫ u, ‖deriv (k a η) u‖
  set I2 := ∫ u, ‖deriv (deriv (k a η)) u‖
  set I3 := ∫ u, ‖deriv (deriv (deriv (k a η))) u‖
  rw [norm_mul, Complex.norm_natCast]
  have hr : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
  have hrz := LeanClassics.PsiSharpB.abs_im_le_norm_gammaOf ρ
  have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  have hI3 : 0 ≤ I3 := integral_nonneg fun _ => norm_nonneg _
  have h0 := norm_nonneg (paperFT (k a η) (gammaOf (ρ : ℂ)))
  set z := gammaOf (ρ : ℂ)
  set r := |(ρ : ℂ).im|
  have hz : r ≤ ‖z‖ := hrz
  have d1 : ‖paperFT (k a η) z‖ * ‖z‖ ≤ Real.exp (|z.im| * (a + η)) * I1 :=
    Zeta23.Taper.norm_paperFT_mul_le ((contDiff_k (a := a) (η := η)).of_le (by norm_num)) (k_supp hη) z
  have d2 : ‖paperFT (k a η) z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (a + η)) * I2 :=
    Zeta23.norm_paperFT_mul_sq_le (contDiff_k (a := a) (η := η)) (k_supp hη) z
  have d3 : ‖paperFT (k a η) z‖ * ‖z‖ ^ 3 ≤ Real.exp (|z.im| * (a + η)) * I3 :=
    PsiHeightSplitS.norm_paperFT_mul_cube_le (contDiff_k3 a η) (k_supp hη) z
  have e1 : ‖paperFT (k a η) z‖ * r ≤ ‖paperFT (k a η) z‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz h0
  have e2 : ‖paperFT (k a η) z‖ * r ^ 2 ≤ ‖paperFT (k a η) z‖ * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 2) h0
  have e3 : ‖paperFT (k a η) z‖ * r ^ 3 ≤ ‖paperFT (k a η) z‖ * ‖z‖ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 3) h0
  unfold lowW highW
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
  · set E := Real.exp ((b - 1 / 2) * (a + η))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hW : Real.exp (|z.im| * (a + η)) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (LeanClassics.PsiSharpB.abs_im_gammaOf_le hb ρ)
        (by linarith))
    rw [zero_add]
    have b1 : ‖paperFT (k a η) z‖ ≤ E * (I1 / r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr]; nlinarith [mul_le_mul_of_nonneg_right hW hI1]
    have b2 : ‖paperFT (k a η) z‖ ≤ E * (I2 / r ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right hW hI2]
    have b3 : ‖paperFT (k a η) z‖ ≤ E * (I3 / r ^ 3) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right hW hI3]
    have bw : ‖paperFT (k a η) z‖ ≤ E * w I1 I2 I3 r := by
      unfold w
      rw [mul_min_of_nonneg _ _ hE, mul_min_of_nonneg _ _ hE]
      exact le_min b1 (le_min b2 b3)
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT (k a η) z‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (E * w I1 I2 I3 r) := mul_le_mul_of_nonneg_left bw hm
      _ = E * ((zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 r) := by ring

/-- **The zero sum split at height `T`, best order on both sides.** -/
theorem zero_sum_split_band (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT0 : 0 ≤ T) (hη : 0 < η)
    (ha : 0 ≤ a) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      ∑' ρ : C, lowW (∫ u, ‖deriv (k a η) u‖) (∫ u, ‖deriv (deriv (k a η)) u‖)
          (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * ∑' ρ : C, highW (∫ u, ‖deriv (k a η) u‖)
          (∫ u, ‖deriv (deriv (k a η)) u‖) (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ := by
  have h1 : 0 ≤ ∫ u, ‖deriv (k a η) u‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ u, ‖deriv (deriv (k a η)) u‖ := integral_nonneg fun _ => norm_nonneg _
  have h3 : 0 ≤ ∫ u, ‖deriv (deriv (deriv (k a η))) u‖ := integral_nonneg fun _ => norm_nonneg _
  have hs1 := summable_lowW h1 h2 h3 hT0
  have hs2 := (summable_highW h1 h2 h3 T).mul_left (Real.exp ((b - 1 / 2) * (a + η)))
  have hs := hs1.add hs2
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_le_band hb hT hη ha) hs
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left, ← hs1.tsum_add hs2]
  exact hns.tsum_le_tsum (term_le_band hb hT hη ha) hs

/-! ### The first-order band `T < |γ| ≤ U` -/

/-- The band weight: `m_ρ/|Im ρ|` for `T < |Im ρ| ≤ U`, else `0`. -/
def band1 (T U : ℝ) (ρ : C) : ℝ :=
  if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ U then (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| else 0

lemma band1_nonneg (T U : ℝ) (ρ : C) : 0 ≤ band1 T U ρ := by
  unfold band1; split_ifs <;> positivity

lemma summable_band1 {T U : ℝ} (hU : 0 ≤ U) : Summable (band1 T U) := by
  refine Summable.of_nonneg_of_le (band1_nonneg T U) (fun ρ => ?_)
    ((summable_carrier_rpow (s := 2) (by norm_num)).mul_left U)
  unfold band1; rw [rpow_two_eq]; split_ifs with h
  · have hp : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
    have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_iff₀ hp]
    have : U * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ 2) * |(ρ : ℂ).im|
        = (zeroMult (ρ : ℂ) : ℝ) * (U / |(ρ : ℂ).im|) := by field_simp
    rw [this]
    have hq : 1 ≤ U / |(ρ : ℂ).im| := by rw [le_div_iff₀ hp]; linarith [h.2]
    nlinarith
  · exact mul_nonneg hU (by positivity)

open LeanClassics.RvM LeanClassics.PsiHighTail

/-- The weight `m_ρ/γ`. -/
def w1 (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) / ρ.im

/-- One window of `∑ m_ρ/γ`: a term `A + B j` plus a term of a `j r^j` series with `r = 1/2`. -/
lemma W1_window {T : ℝ} (hT : 4 ≤ T) (j : ℕ) :
    W w1 (Uj T j) (Uj T (j + 1)) ≤
      (ell1 T / (2 * Real.pi) + Real.log 2 / (2 * Real.pi) * j)
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T + 220 * Real.log 2 / T * j) * (1 / 2 : ℝ) ^ j := by
  have hT0 : 0 < T := by linarith
  have hU0 : 0 < Uj T j := Uj_pos hT0 j
  have hle : W w1 (Uj T j) (Uj T (j + 1)) ≤ (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) / Uj T j := by
    rw [Ncount_eq_sum, Finset.sum_div, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    unfold w1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU0 hρ.2.1.le
  have hN := count_window_T hT j
  rw [ell1_Uj hT0, log_Uj hT0] at hN
  refine hle.trans ?_
  calc (Zeta23.Ncount (Uj T j) (Uj T (j + 1)) : ℝ) / Uj T j
      ≤ (Uj T j * (ell1 T + Real.log 2 * j) / (2 * Real.pi)
          + (220 * (Real.log T + Real.log 2 * j) + 110 * Real.log 2 + 2)) / Uj T j :=
        div_le_div_of_nonneg_right hN hU0.le
    _ = _ := by
        unfold Uj
        rw [div_pow, one_pow]
        field_simp
        ring

/-- The band bound: `∑_{T < γ ≤ T 2^n} m_ρ/γ ≤ bandB1 T n` over the upper zeros. -/
def bandB1 (T : ℝ) (n : ℕ) : ℝ :=
  n * ell1 T / (2 * Real.pi) + Real.log 2 / (2 * Real.pi) * ((n : ℝ) ^ 2 / 2)
    + 2 * ((220 * Real.log T + 110 * Real.log 2 + 2) / T) + 2 * (220 * Real.log 2 / T)

lemma sum_lin_le {A B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∑ j ∈ Finset.range n, (A + B * j) ≤ n * A + B * ((n : ℝ) ^ 2 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast
    nlinarith

lemma W1_le {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : W w1 T (Uj T n) ≤ bandB1 T n := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell := ell1_nonneg hT
  have hsum : W w1 T (Uj T n) ≤ ∑ j ∈ Finset.range n,
      ((ell1 T / (2 * Real.pi) + Real.log 2 / (2 * Real.pi) * j)
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T + 220 * Real.log 2 / T * j) * (1 / 2 : ℝ) ^ j) := by
    induction n with
    | zero =>
      rw [Uj_zero, Finset.sum_range_zero]
      unfold W
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      exact absurd hρ.2.2 (not_le.mpr hρ.2.1)
    | succ n ih =>
      rw [W_add w1 (b := Uj T n) (le_Uj hT0.le n) (by rw [Uj_succ]; linarith [Uj_pos hT0 n]),
        Finset.sum_range_succ]
      have := W1_window (by linarith : (4 : ℝ) ≤ T) n
      linarith
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib]
  have g1 := sum_lin_le (A := ell1 T / (2 * Real.pi)) (B := Real.log 2 / (2 * Real.pi))
    (by positivity) n
  have g2 := sum_geom_le (r := 1 / 2) (by norm_num) (by norm_num)
    (A := (220 * Real.log T + 110 * Real.log 2 + 2) / T) (B := 220 * Real.log 2 / T)
    (by positivity) (by positivity) n
  have e : bandB1 T n = (n * (ell1 T / (2 * Real.pi)) + Real.log 2 / (2 * Real.pi) * ((n : ℝ) ^ 2 / 2))
      + ((220 * Real.log T + 110 * Real.log 2 + 2) / T * (1 - 1 / 2)⁻¹
        + 220 * Real.log 2 / T * ((1 / 2) / (1 - 1 / 2) ^ 2)) := by
    unfold bandB1
    norm_num
    ring
  rw [e]
  exact add_le_add g1 g2

section upper

open LeanClassics.InghamLayers

/-- The band weight on `ℂ`: `1/|γ|` for `T < |γ| ≤ U`, else 0. -/
def phiB (T U : ℝ) (z : ℂ) : ℝ := if T < |z.im| ∧ |z.im| ≤ U then 1 / |z.im| else 0

lemma phiB_nonneg (T U : ℝ) (z : ℂ) : 0 ≤ phiB T U z := by
  unfold phiB; split_ifs <;> positivity

lemma phiB_conj (T U : ℝ) (z : ℂ) : phiB T U (conj z) = phiB T U z := by
  unfold phiB; rw [Complex.conj_im, abs_neg]

lemma tsum_upper_band_le {T : ℝ} (hT : 12 ≤ T) (n : ℕ) :
    ∑' ρ : UZ, um ρ * phiB T (Uj T n) ρ.1 ≤ bandB1 T n := by
  have hT0 : 0 < T := by linarith
  have hB0 : 0 ≤ bandB1 T n := by
    refine le_trans ?_ (W1_le hT n)
    unfold W
    exact Finset.sum_nonneg fun ρ hρ => by
      rw [Set.Finite.mem_toFinset] at hρ
      unfold w1
      have : 0 < ρ.im := by linarith [hρ.2.1]
      positivity
  refine tsum_le_of_sum_le' hB0 (fun F => ?_)
  have hterm : ∀ ρ : UZ, um ρ * phiB T (Uj T n) ρ.1 =
      if T < ρ.1.im ∧ ρ.1.im ≤ Uj T n then w1 ρ.1 else 0 := fun ρ => by
    have hpos := ρ.2.2.2.2
    unfold phiB w1 um
    rw [abs_of_pos hpos]
    split_ifs
    · unfold zeroMult; ring
    · simp
  have hsub : (F.filter fun ρ : UZ => T < ρ.1.im ∧ ρ.1.im ≤ Uj T n).map (Function.Embedding.subtype _) ⊆
      (zerosIn_finite T (Uj T n)).toFinset := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [Finset.mem_filter] at hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨(mem_zerosIn_of_upper x hx.2.2).1, hx.2.1, hx.2.2⟩
  have hnn : ∀ z ∈ (zerosIn_finite T (Uj T n)).toFinset, 0 ≤ w1 z := fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz
    unfold w1
    have : 0 < z.im := by linarith [hz.2.1]
    positivity
  calc ∑ ρ ∈ F, um ρ * phiB T (Uj T n) ρ.1
      = ∑ ρ ∈ F.filter (fun ρ : UZ => T < ρ.1.im ∧ ρ.1.im ≤ Uj T n), w1 ρ.1 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ => hterm ρ
    _ = ∑ z ∈ (F.filter fun ρ : UZ => T < ρ.1.im ∧ ρ.1.im ≤ Uj T n).map
          (Function.Embedding.subtype _), w1 z := by
        rw [Finset.sum_map]; rfl
    _ ≤ W w1 T (Uj T n) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z h _ => hnn z h)
    _ ≤ bandB1 T n := W1_le hT n

/-- **The first-order band**: `∑_{T < |γ| ≤ T 2^n} m_ρ/|γ| ≤ 2 · bandB1 T n` for `T ≥ 12`. Unconditional. -/
theorem tsum_band1_le {T : ℝ} (hT : 12 ≤ T) (n : ℕ) :
    ∑' ρ : C, band1 T (Uj T n) ρ ≤ 2 * bandB1 T n := by
  have hU : 0 ≤ Uj T n := (Uj_pos (by linarith) n).le
  have he : ∀ ρ : C, band1 T (Uj T n) ρ = (zeroMult (ρ : ℂ) : ℝ) * phiB T (Uj T n) ρ := fun ρ => by
    unfold band1 phiB
    split_ifs <;> simp [div_eq_mul_inv]
  have hs : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * phiB T (Uj T n) ρ :=
    (summable_band1 hU).congr he
  rw [tsum_congr he]
  calc ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * phiB T (Uj T n) ρ
      ≤ 2 * ∑' ρ : UZ, um ρ * phiB T (Uj T n) ρ.1 :=
        tsum_carrier_le_two_upper (phiB T (Uj T n)) (phiB_nonneg T (Uj T n)) (phiB_conj T (Uj T n)) hs
    _ ≤ 2 * bandB1 T n := by linarith [tsum_upper_band_le hT n]

end upper

/-! ### The high part, three bands -/

/-- Per zero: the best-order weight above `T` is at most the first-order band to `U`, the second-order tail above
`U` and the third-order tail above `V`. -/
lemma highW_le_bands {I1 I2 I3 T U V : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (ρ : C) :
    highW I1 I2 I3 T ρ ≤ I1 * band1 T U ρ + I2 * PsiHeightSplit.highTerm U ρ + I3 * highTerm3 V ρ := by
  have hm : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have hp : 0 < |(ρ : ℂ).im| := abs_pos.mpr (im_ne_zero ρ)
  have n1 : 0 ≤ I1 * band1 T U ρ := mul_nonneg h1 (band1_nonneg T U ρ)
  have n2 : 0 ≤ I2 * PsiHeightSplit.highTerm U ρ := by
    unfold PsiHeightSplit.highTerm; split_ifs <;> positivity
  have n3 : 0 ≤ I3 * highTerm3 V ρ := mul_nonneg h3 (highTerm3_nonneg V ρ)
  unfold highW
  split_ifs with hT
  · linarith
  set r := |(ρ : ℂ).im|
  have hw1 : w I1 I2 I3 r ≤ I1 / r := min_le_left _ _
  have hw2 : w I1 I2 I3 r ≤ I2 / r ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw3 : w I1 I2 I3 r ≤ I3 / r ^ 3 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hU : r ≤ U
  · have hb : band1 T U ρ = (zeroMult (ρ : ℂ) : ℝ) / r := by
      unfold band1; simp [not_le.mp hT, hU, r]
    have : (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 r ≤ I1 * band1 T U ρ := by
      rw [hb]; calc _ ≤ (zeroMult (ρ : ℂ) : ℝ) * (I1 / r) := mul_le_mul_of_nonneg_left hw1 hm
        _ = _ := by ring
    linarith
  by_cases hV : r ≤ V
  · have hb : PsiHeightSplit.highTerm U ρ = (zeroMult (ρ : ℂ) : ℝ) / r ^ 2 := by
      unfold PsiHeightSplit.highTerm; simp [hU, r]
    have : (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 r ≤ I2 * PsiHeightSplit.highTerm U ρ := by
      rw [hb]; calc _ ≤ (zeroMult (ρ : ℂ) : ℝ) * (I2 / r ^ 2) := mul_le_mul_of_nonneg_left hw2 hm
        _ = _ := by ring
    linarith
  · have hb : highTerm3 V ρ = (zeroMult (ρ : ℂ) : ℝ) / r ^ 3 := by
      unfold highTerm3; simp [hV, r]
    have : (zeroMult (ρ : ℂ) : ℝ) * w I1 I2 I3 r ≤ I3 * highTerm3 V ρ := by
      rw [hb]; calc _ ≤ (zeroMult (ρ : ℂ) : ℝ) * (I3 / r ^ 3) := mul_le_mul_of_nonneg_left hw3 hm
        _ = _ := by ring
    linarith

/-- **The high part in three bands**: for `T ≥ 12`, `U = T 2^n`, `V = U 2^m`,
`∑_{|γ| > T} m w(|γ|) ≤ I1 · 2 bandB1 T n + I2 · 2 tailB U + I3 · 2 tailB3 V`. Unconditional. -/
theorem tsum_highW_le {I1 I2 I3 T : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) (hT : 12 ≤ T) (n m : ℕ) :
    ∑' ρ : C, highW I1 I2 I3 T ρ ≤
      I1 * (2 * bandB1 T n) + I2 * (2 * tailB (Uj T n)) + I3 * (2 * PsiHighTailS.tailB3 (Uj (Uj T n) m)) := by
  have hT0 : 0 < T := by linarith
  have hU12 : 12 ≤ Uj T n := le_trans hT (le_Uj hT0.le n)
  have hV12 : 12 ≤ Uj (Uj T n) m := le_trans hU12 (le_Uj (by linarith) m)
  have sb := (summable_band1 (T := T) (by linarith : (0 : ℝ) ≤ Uj T n)).mul_left I1
  have s2 := (PsiHeightSplit.summable_highTerm (Uj T n)).mul_left I2
  have s3 := (summable_highTerm3 (Uj (Uj T n) m)).mul_left I3
  calc ∑' ρ : C, highW I1 I2 I3 T ρ
      ≤ ∑' ρ : C, (I1 * band1 T (Uj T n) ρ + I2 * PsiHeightSplit.highTerm (Uj T n) ρ
          + I3 * highTerm3 (Uj (Uj T n) m) ρ) :=
        (summable_highW h1 h2 h3 T).tsum_le_tsum (highW_le_bands h1 h2 h3) ((sb.add s2).add s3)
    _ = I1 * ∑' ρ : C, band1 T (Uj T n) ρ + I2 * ∑' ρ : C, PsiHeightSplit.highTerm (Uj T n) ρ
          + I3 * ∑' ρ : C, highTerm3 (Uj (Uj T n) m) ρ := by
        rw [(sb.add s2).tsum_add s3, sb.tsum_add s2, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ ≤ _ := by
        have t1 := mul_le_mul_of_nonneg_left (tsum_band1_le hT n) h1
        have t2 := mul_le_mul_of_nonneg_left (tsum_highTerm_le hU12) h2
        have t3 := mul_le_mul_of_nonneg_left (PsiHighTailS.tsum_highTerm3_le hV12) h3
        linarith

/-- **The zero sum with a first-order band above the certificate height.** For `T ≥ 12` with `RHUpToC T`,
`U = T 2^n`, `V = U 2^m`:
`‖∑ m h(γ)‖ ≤ ∑ lowW … T + e^{(b−1/2)(a+η)} (I1 · 2 bandB1 T n + I2 · 2 tailB U + I3 · 2 tailB3 V)`. -/
theorem zero_sum_band_bound (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT12 : 12 ≤ T) (hη : 0 < η)
    (ha : 0 ≤ a) (n m : ℕ) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      ∑' ρ : C, lowW (∫ u, ‖deriv (k a η) u‖) (∫ u, ‖deriv (deriv (k a η)) u‖)
          (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) *
          ((∫ u, ‖deriv (k a η) u‖) * (2 * bandB1 T n)
            + (∫ u, ‖deriv (deriv (k a η)) u‖) * (2 * tailB (Uj T n))
            + (∫ u, ‖deriv (deriv (deriv (k a η))) u‖) * (2 * PsiHighTailS.tailB3 (Uj (Uj T n) m))) := by
  have h1 : 0 ≤ ∫ u, ‖deriv (k a η) u‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ u, ‖deriv (deriv (k a η)) u‖ := integral_nonneg fun _ => norm_nonneg _
  have h3 : 0 ≤ ∫ u, ‖deriv (deriv (deriv (k a η))) u‖ := integral_nonneg fun _ => norm_nonneg _
  refine (zero_sum_split_band hb hT (by linarith) hη ha).trans ?_
  have := tsum_highW_le h1 h2 h3 hT12 n m
  have hE := (Real.exp_pos ((b - 1 / 2) * (a + η))).le
  nlinarith [mul_le_mul_of_nonneg_left this hE]

end LeanClassics.PsiBandSplit
