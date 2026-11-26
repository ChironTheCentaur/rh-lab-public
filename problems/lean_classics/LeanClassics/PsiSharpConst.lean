/-
**A sharper named ψ constant: the zero sum from the explicit Riemann–von Mangoldt count.** For `b ≤ 1` with
`ZeroFreeRight b` (no zero of ζ with `Re s > b`) and `NoLowZeros` (no zero with `0 < Im ρ ≤ 12`):

    ∀ x ≥ 16,  |ψ(x) − x| ≤ Cpsi2 · x^b (log x)²,   Cpsi2 = 4 + 168 (64·13 + 286) · 960² = 173098598404.

`PsiExplicit.psi_explicit` has `Cpsi = 4 + 168 (64·13 + 72·540000000) · 960² ≈ 6.0 · 10^18`. Its zero-sum constant
`K₀ = 72·540000000` came from zeta23's local count `N(t, t+1] ≤ 540000000 log(|t| + 3)` summed window by window.
Here the zero sum `∑_ρ m_ρ/|γ|^{1+θ}` is bounded on the dyadic windows `(12·2^j, 12·2^{j+1}]` by
`RvMExplicit.Ncount_sub_F` (`|N(t₁,t₂] − (F t₂ − F t₁)| ≤ (110 log t₁ + 1) + (110 log t₂ + 1)`): the main term
`F(2T) − F(T) = T·ell1(T)/(2π)` gives a geometric series in `2^{−θ}` (`≤ 2(1 + log 2)/(π θ²)`), and the count error
gives a series in `1/2^j` with no `θ` loss. Result: `∑_ρ m_ρ/|γ|^{1+θ} ≤ 286/θ²` (`carrier_le_sharp`), so the
zero sum now costs less than the Γ-term (`Kg = 832`).

`NoLowZeros` is a Prop hypothesis. It is a theorem of this repository in another package:
`Speiser.LowZeros.twelve_lt_abs_im` (problems/speiser, every zero of `riemannXi` has `12 < |Im ρ|`), which is built
on PNT+'s Mathlib and cannot be imported here. It replaces zeta23's crude count of the zeros below height 12, which
would otherwise cost `~7·10^10` in the constant.
-/
import LeanClassics.PsiExplicit
import LeanClassics.RvMExplicit

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.VonKochSharp LeanClassics.SBMGen LeanClassics.Abscissa
open LeanClassics.PsiSharpB LeanClassics.PsiExplicit

noncomputable section

namespace LeanClassics.PsiSharpConst

/-- **No low zeros**: ζ has no zero in the critical strip with `0 < Im ρ ≤ 12` (the first zero has `γ ≈ 14.13`).
Proved in this repository as `Speiser.LowZeros.twelve_lt_abs_im` (problems/speiser, on PNT+'s Mathlib). -/
def NoLowZeros : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → 12 < ρ.im

/-! ### The dyadic windows -/

section windows

open Zeta23 LeanClassics.RvM

/-- Dyadic heights `T_j = 12 · 2^j`. -/
def Tj (j : ℕ) : ℝ := 12 * 2 ^ j

lemma Tj_succ (j : ℕ) : Tj (j + 1) = 2 * Tj j := by unfold Tj; ring

lemma twelve_le_Tj (j : ℕ) : 12 ≤ Tj j := by
  unfold Tj
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  linarith

lemma Tj_pos (j : ℕ) : 0 < Tj j := by linarith [twelve_le_Tj j]

lemma W_window_le {a t u : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    W (wa a) t u ≤ (Zeta23.Ncount t u : ℝ) / t ^ a := by
  rw [Ncount_eq_sum, Finset.sum_div, W]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  unfold wa
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact Real.rpow_le_rpow ht.le hρ.2.1.le ha

/-- The explicit count on a dyadic window. -/
lemma count_window (j : ℕ) :
    (Zeta23.Ncount (Tj j) (Tj (j + 1)) : ℝ) ≤ Tj j * ell1 (Tj j) / (2 * Real.pi)
      + (220 * Real.log (Tj j) + 110 * Real.log 2 + 2) := by
  have hT := twelve_le_Tj j
  have hT0 := Tj_pos j
  have h := LeanClassics.RvMExplicit.Ncount_sub_F (t₁ := Tj j) (t₂ := 2 * Tj j) (by linarith)
    (by linarith)
  rw [F_two_mul_sub hT0] at h
  rw [Tj_succ]
  have hl : Real.log (2 * Tj j) = Real.log 2 + Real.log (Tj j) :=
    Real.log_mul (by norm_num) hT0.ne'
  rw [hl] at h
  have := (abs_le.mp h).2
  linarith

lemma log_two_lt : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith

lemma log_two_gt : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith

lemma ell1_Tj_le (j : ℕ) : ell1 (Tj j) ≤ (3 * Real.log 2 - 1) + Real.log 2 * j := by
  have e : Tj j / (2 * Real.pi) = (6 / Real.pi) * 2 ^ j := by unfold Tj; field_simp; ring
  unfold ell1 l
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h6 : Real.log (6 / Real.pi) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three])
  linarith

lemma ell1_Tj_nonneg (j : ℕ) : 0 ≤ ell1 (Tj j) := by
  have e : Tj j / (2 * Real.pi) = (6 / Real.pi) * 2 ^ j := by unfold Tj; field_simp; ring
  unfold ell1 l
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h6 : 0 ≤ Real.log (6 / Real.pi) :=
    Real.log_nonneg (by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four])
  have := log_two_gt
  have hj : (0 : ℝ) ≤ j * Real.log 2 := by positivity
  linarith

lemma log_Tj_le (j : ℕ) : Real.log (Tj j) ≤ Real.log 2 * (4 + j) := by
  have h : Tj j ≤ 2 ^ (4 + j) := by unfold Tj; rw [pow_add]; norm_num
  have := Real.log_le_log (Tj_pos j) h
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- `T_j^θ ≥ (2^θ)^j`. -/
lemma rpow_Tj_ge {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) : ((2 : ℝ) ^ θ) ^ j ≤ Tj j ^ θ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  apply Real.rpow_le_rpow (by positivity) _ hθ
  unfold Tj; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := j) (by norm_num)]

/-- One dyadic window: `W(wa(1+θ)) (T_j, T_{j+1}] ≤ ell1(T_j)/(2π) · r^j + E_j/T_j`, `r = 2^{−θ}`. -/
lemma W_dyadic_le {θ : ℝ} (hθ0 : 0 < θ) (j : ℕ) :
    W (wa (1 + θ)) (Tj j) (Tj (j + 1)) ≤ ell1 (Tj j) / (2 * Real.pi) * (((2 : ℝ) ^ θ)⁻¹) ^ j
      + (220 * Real.log (Tj j) + 110 * Real.log 2 + 2) / Tj j := by
  set T := Tj j with hTd
  have hT0 : 0 < T := Tj_pos j
  have hT12 : 12 ≤ T := twelve_le_Tj j
  set E := 220 * Real.log T + 110 * Real.log 2 + 2 with hE
  have hE0 : 0 ≤ E := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)
    have := log_two_gt
    rw [hE]; positivity
  have hl0 := ell1_Tj_nonneg j
  rw [← hTd] at hl0
  have hTθ1 : 1 ≤ T ^ θ := Real.one_le_rpow (by linarith) hθ0.le
  have hTθ : ((2 : ℝ) ^ θ) ^ j ≤ T ^ θ := rpow_Tj_ge hθ0.le j
  have h2θ : 0 < ((2 : ℝ) ^ θ) ^ j := by positivity
  have hW := W_window_le (a := 1 + θ) (t := T) (u := Tj (j + 1)) (by linarith) hT0
  have hN := count_window j
  rw [← hTd] at hN
  have hsplit : T ^ (1 + θ) = T * T ^ θ := by
    rw [Real.rpow_add hT0, Real.rpow_one]
  refine hW.trans ?_
  rw [hsplit, inv_pow, ← div_eq_mul_inv]
  have hTT : 0 < T * T ^ θ := by positivity
  calc (Zeta23.Ncount T (Tj (j + 1)) : ℝ) / (T * T ^ θ)
      ≤ (T * ell1 T / (2 * Real.pi) + E) / (T * T ^ θ) := div_le_div_of_nonneg_right hN hTT.le
    _ = ell1 T / (2 * Real.pi) / T ^ θ + E / T / T ^ θ := by field_simp
    _ ≤ ell1 T / (2 * Real.pi) / ((2 : ℝ) ^ θ) ^ j + E / T / 1 := by
        gcongr
    _ = _ := by rw [div_one]

/-- `1/(1 − 2^{−θ}) ≤ 1 + 1/(θ log 2)`. -/
lemma inv_one_sub_le {θ : ℝ} (hθ0 : 0 < θ) :
    (1 - ((2 : ℝ) ^ θ)⁻¹)⁻¹ ≤ 1 + 1 / (θ * Real.log 2) := by
  have hl := log_two_gt
  have hy : 0 < θ * Real.log 2 := by positivity
  have h2 : (2 : ℝ) ^ θ = Real.exp (θ * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hge : 1 + θ * Real.log 2 ≤ (2 : ℝ) ^ θ := by
    rw [h2]; have := Real.add_one_le_exp (θ * Real.log 2); linarith
  have hp : 0 < (2 : ℝ) ^ θ := by positivity
  have e : 1 - ((2 : ℝ) ^ θ)⁻¹ = ((2 : ℝ) ^ θ - 1) / (2 : ℝ) ^ θ := by field_simp
  have hpos : 0 < (2 : ℝ) ^ θ - 1 := by linarith
  rw [e, inv_div, div_le_iff₀ hpos]
  have e2 : (1 + 1 / (θ * Real.log 2)) * ((2 : ℝ) ^ θ - 1)
      = ((2 : ℝ) ^ θ - 1) + ((2 : ℝ) ^ θ - 1) / (θ * Real.log 2) := by ring
  rw [e2]
  have : 1 ≤ ((2 : ℝ) ^ θ - 1) / (θ * Real.log 2) := by
    rw [le_div_iff₀ hy]; linarith
  linarith

/-- The sum of the dyadic bounds, any `n`: at most `143/θ²`. -/
lemma sum_dyadic_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (ell1 (Tj j) / (2 * Real.pi) * (((2 : ℝ) ^ θ)⁻¹) ^ j
      + (220 * Real.log (Tj j) + 110 * Real.log 2 + 2) / Tj j) ≤ 143 / θ ^ 2 := by
  set l := Real.log 2 with hld
  have hl0 := log_two_gt
  have hl1 := log_two_lt
  rw [← hld] at hl0 hl1
  set r := ((2 : ℝ) ^ θ)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]; apply inv_lt_one_of_one_lt₀
    exact Real.one_lt_rpow (by norm_num) hθ0
  set q := (1 - r)⁻¹ with hq
  have hq1 : q ≤ 1 + 1 / (θ * l) := inv_one_sub_le hθ0
  have hq0 : 0 ≤ q := by rw [hq]; exact inv_nonneg.mpr (by linarith)
  -- geometric sums
  have hG1 : ∑ j ∈ Finset.range n, r ^ j ≤ q :=
    sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one hr0 hr1)
  have hG2 : ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤ r / (1 - r) ^ 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    exact sum_le_hasSum _ (fun _ _ => by positivity) h
  have hrq : r / (1 - r) ^ 2 ≤ q ^ 2 := by
    rw [hq, inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by nlinarith)
  have hH1 : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
    have h := hasSum_geometric_two
    exact sum_le_hasSum _ (fun _ _ => by positivity) h
  have hH2 : ∑ j ∈ Finset.range n, (j : ℝ) * ((1 : ℝ) / 2) ^ j ≤ 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
    rw [e] at h
    exact sum_le_hasSum _ (fun _ _ => by positivity) h
  -- termwise
  have hterm : ∀ j ∈ Finset.range n,
      ell1 (Tj j) / (2 * Real.pi) * r ^ j + (220 * Real.log (Tj j) + 110 * l + 2) / Tj j
        ≤ ((3 * l - 1) * r ^ j + l * ((j : ℝ) * r ^ j)) / (2 * Real.pi)
          + ((990 * l + 2) * ((1 : ℝ) / 2) ^ j + 220 * l * ((j : ℝ) * ((1 : ℝ) / 2) ^ j)) / 12 := by
    intro j _
    have h1 := ell1_Tj_le j
    have h2 := log_Tj_le j
    rw [← hld] at h1 h2
    have hrj : 0 ≤ r ^ j := by positivity
    have hA : ell1 (Tj j) / (2 * Real.pi) * r ^ j
        ≤ ((3 * l - 1) * r ^ j + l * ((j : ℝ) * r ^ j)) / (2 * Real.pi) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hTj : Tj j = 12 * 2 ^ j := rfl
    have hB : (220 * Real.log (Tj j) + 110 * l + 2) / Tj j
        ≤ ((990 * l + 2) * ((1 : ℝ) / 2) ^ j + 220 * l * ((j : ℝ) * ((1 : ℝ) / 2) ^ j)) / 12 := by
      rw [hTj, div_le_div_iff₀ (by positivity) (by norm_num)]
      have e : ((990 * l + 2) * ((1 : ℝ) / 2) ^ j + 220 * l * ((j : ℝ) * ((1 : ℝ) / 2) ^ j))
          * (12 * 2 ^ j) = 12 * ((990 * l + 2) + 220 * l * j) := by
        rw [div_pow, one_pow]; field_simp
      rw [e]
      rw [hTj] at h2
      nlinarith
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hl3 : 0 ≤ 3 * l - 1 := by linarith
  -- the main (geometric) part
  have hθl : 0 < θ * l := by positivity
  have hq' : q ≤ (1 + 1 / l) / θ := by
    have : 1 + 1 / (θ * l) ≤ (1 + 1 / l) / θ := by
      rw [le_div_iff₀ hθ0]
      have e1 : (1 + 1 / (θ * l)) * θ = θ + 1 / l := by field_simp
      rw [e1]
      linarith
    linarith
  have hmain : ((3 * l - 1) * ∑ j ∈ Finset.range n, r ^ j
      + l * ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j) / (2 * Real.pi) ≤ (114 / 100) / θ ^ 2 := by
    have hpi := Real.pi_gt_three
    have h1 : (3 * l - 1) * ∑ j ∈ Finset.range n, r ^ j ≤ (3 * l - 1) * ((1 + 1 / l) / θ) :=
      mul_le_mul_of_nonneg_left (hG1.trans hq') hl3
    have h2 : l * ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤ l * ((1 + 1 / l) / θ) ^ 2 :=
      mul_le_mul_of_nonneg_left (hG2.trans (hrq.trans (pow_le_pow_left₀ hq0 hq' 2))) (by linarith)
    have h1' : (3 * l - 1) * ((1 + 1 / l) / θ) ≤ (3 * l - 1) * (1 + 1 / l) / θ ^ 2 := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have e : (3 * l - 1) * (1 + 1 / l) / θ ^ 2 + l * ((1 + 1 / l) / θ) ^ 2
        = 4 * (l + 1) / θ ^ 2 := by
      field_simp; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsum : (3 * l - 1) * ∑ j ∈ Finset.range n, r ^ j + l * ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j
        ≤ 4 * (l + 1) / θ ^ 2 := by linarith
    have hθ2 : 0 < θ ^ 2 := by positivity
    rw [le_div_iff₀ hθ2] at hsum
    nlinarith
  have hsec : ((990 * l + 2) * ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j
      + 220 * l * ∑ j ∈ Finset.range n, (j : ℝ) * ((1 : ℝ) / 2) ^ j) / 12 ≤ (1418 / 10) / θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hH1 (by positivity : (0 : ℝ) ≤ 990 * l + 2)
    have h2 := mul_le_mul_of_nonneg_left hH2 (by positivity : (0 : ℝ) ≤ 220 * l)
    have hθ2 : 0 < θ ^ 2 := by positivity
    have hθ21 : θ ^ 2 ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) hθ2]
    have hpos : 0 ≤ (990 * l + 2) * ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j
        + 220 * l * ∑ j ∈ Finset.range n, (j : ℝ) * ((1 : ℝ) / 2) ^ j := by
      have : 0 ≤ ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      have : 0 ≤ ∑ j ∈ Finset.range n, (j : ℝ) * ((1 : ℝ) / 2) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      positivity
    nlinarith
  have e : (143 : ℝ) / θ ^ 2 = (114 / 100) / θ ^ 2 + (1418 / 10) / θ ^ 2 + (6 / 100) / θ ^ 2 := by
    ring
  have h6 : 0 ≤ (6 / 100 : ℝ) / θ ^ 2 := by positivity
  linarith

end windows

/-! ### The zero sum -/

section carrier

open Zeta23 LeanClassics.RvM

lemma W_low_eq_zero (hlow : NoLowZeros) (a : ℝ) : W (wa a) 0 12 = 0 := by
  unfold W
  apply Finset.sum_eq_zero
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  have hu := upper_of_mem_zerosIn le_rfl hρ
  have := hlow ρ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  exact absurd hρ.2.2 (not_le.mpr this)

lemma W_Tj_le (hlow : NoLowZeros) {θ : ℝ} (hθ0 : 0 < θ) (n : ℕ) :
    W (wa (1 + θ)) 0 (Tj n) ≤ ∑ j ∈ Finset.range n,
      (ell1 (Tj j) / (2 * Real.pi) * (((2 : ℝ) ^ θ)⁻¹) ^ j
        + (220 * Real.log (Tj j) + 110 * Real.log 2 + 2) / Tj j) := by
  induction n with
  | zero =>
    have e : Tj 0 = 12 := by unfold Tj; norm_num
    rw [e, W_low_eq_zero hlow, Finset.sum_range_zero]
  | succ n ih =>
    rw [W_add (wa (1 + θ)) (b := Tj n) (Tj_pos n).le (by rw [Tj_succ]; linarith [Tj_pos n]),
      Finset.sum_range_succ]
    have := W_dyadic_le hθ0 n
    linarith

lemma tsum_upper_le_sharp (hlow : NoLowZeros) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ (1 + θ)
      ≤ 143 / θ ^ 2 := by
  set a : ℝ := 1 + θ with ha
  have hfin : ∀ u : Finset UpperZero,
      ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) / x.1.im ^ a ≤ 143 / θ ^ 2 := by
    intro u
    set n : ℕ := ⌈∑ x ∈ u, x.1.im⌉₊ with hn
    have hnT : (n : ℝ) ≤ Tj n := by
      have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
      unfold Tj; linarith
    have hsub : u.map (Function.Embedding.subtype _) ⊆
        (zerosIn_finite 0 (Tj n)).toFinset := by
      intro ρ hρ
      rw [Finset.mem_map] at hρ
      obtain ⟨x, hx, rfl⟩ := hρ
      rw [Set.Finite.mem_toFinset]
      refine mem_zerosIn_of_upper x ?_
      have h1 : x.1.im ≤ ∑ y ∈ u, y.1.im :=
        Finset.single_le_sum (f := fun y : UpperZero => y.1.im) (fun y _ => y.2.2.2.2.le) hx
      have h2 : ∑ y ∈ u, y.1.im ≤ n := Nat.le_ceil _
      linarith
    have hnn' : ∀ ρ ∈ (zerosIn_finite 0 (Tj n)).toFinset, 0 ≤ wa a ρ := fun ρ hρ => by
      rw [Set.Finite.mem_toFinset] at hρ
      have := (upper_of_mem_zerosIn le_rfl hρ).2.2.2
      unfold wa; positivity
    calc ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) / x.1.im ^ a
        = ∑ ρ ∈ u.map (Function.Embedding.subtype _), wa a ρ := by
          rw [Finset.sum_map]; rfl
      _ ≤ W (wa a) 0 (Tj n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ h _ => hnn' ρ h)
      _ ≤ _ := W_Tj_le hlow hθ0 n
      _ ≤ 143 / θ ^ 2 := sum_dyadic_le hθ0 hθ1 n
  exact tsum_le_of_sum_le' (by positivity) hfin

end carrier

section carrier2

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- The sharpened zero-sum constant. -/
def K₀s : ℝ := 286

/-- **`∑_ρ m_ρ/|γ|^{1+θ} ≤ 286/θ²`** for `0 < θ ≤ 1`, given `NoLowZeros`. -/
lemma carrier_le_sharp (hlow : NoLowZeros) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) ≤ K₀s / θ ^ 2 := by
  have h1 := tsum_carrier_le (s := 1 + θ) (by linarith)
  have h2 := tsum_upper_le_sharp hlow hθ0 hθ1
  have e : K₀s / θ ^ 2 = 2 * (143 / θ ^ 2) := by unfold K₀s; ring
  rw [e]
  linarith

end carrier2

/-! ### The named constant and the bound -/

/-- **The sharpened ψ constant**: `Cpsi2 = 4 + 168 (Kg + K₀s) c²`, `Kg = 832`, `K₀s = 286`, `c = 960`. -/
def Cpsi2 : ℝ := 4 + 168 * (Kg + K₀s) * RampExplicit.rampC ^ 2

lemma Cpsi2_eq : Cpsi2 = 173098598404 := by
  norm_num [Cpsi2, Kg, Cd, K₀s, RampExplicit.rampC]

variable {b : ℝ}

/-- **Explicit ψ bound with the sharpened constant.** If ζ has no zero with `Re s > b` (`b ≤ 1`) and none with
`0 < Im ρ ≤ 12`, then `|ψ(x) − x| ≤ Cpsi2 · x^b (log x)²` for every `x ≥ 16`, `Cpsi2 = 173098598404`. -/
theorem psi_explicit_sharp (hb : ZeroFreeRight b) (hb1 : b ≤ 1) (hlow : NoLowZeros) :
    ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ Cpsi2 * (x ^ b * Real.log x ^ 2) := by
  have hKg : (0 : ℝ) ≤ Kg := by norm_num [Kg, Cd]
  have hK₀ : (0 : ℝ) ≤ K₀s := by norm_num [K₀s]
  have herr := err_bound_b_of hb hKg gamma_term_bound_explicit hK₀
    (fun θ h0 h1 => carrier_le_sharp hlow h0 h1)
  have h := psi_bound_of hb hb1 RampExplicit.ramp_bound_explicit.1 RampExplicit.ramp_bound_explicit.2
    (by positivity) herr
  intro x hx
  have := h x hx
  have e : Cpsi2 = 4 + 168 * (Kg + K₀s) * RampExplicit.rampC ^ 2 := rfl
  rw [e]; exact this

/-- At Liu's exponent `bLiu = 0.874957019420098947`, conditional on `QuasiRH.LiuHalfPlane` (Liu,
arXiv:2610.12234, not yet refereed; its ζ statement is formally verified in Lean) and `NoLowZeros`. -/
theorem psi_explicit_sharp_liu (H : QuasiRH.LiuHalfPlane) (hlow : NoLowZeros) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cpsi2 * (x ^ QuasiRH.bLiu * Real.log x ^ 2) :=
  psi_explicit_sharp (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu]) hlow

/-- At `7/8`, conditional on `QuasiRH.OAIQuasiRH` and `NoLowZeros`. -/
theorem psi_explicit_sharp_oai (H : QuasiRH.OAIQuasiRH) (hlow : NoLowZeros) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cpsi2 * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) :=
  psi_explicit_sharp (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) hlow

/-- Under RH (and `NoLowZeros`): `|ψ(x) − x| ≤ Cpsi2 · √x (log x)²` for `x ≥ 16`. -/
theorem psi_explicit_sharp_rh (hRH : RiemannHypothesis) (hlow : NoLowZeros) :
    ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cpsi2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) :=
  psi_explicit_sharp (riemannHypothesis_iff_zeroFreeRight_half.1 hRH) (by norm_num) hlow

end LeanClassics.PsiSharpConst
