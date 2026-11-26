import Mathlib
import LeanClassics.HorocycleRate

/-!
# Horocycle tangent, rung H4 (converse): the `φ(c)/c` rate at `b` forces no zero right of `b`

`zeroFreeRight_of_phiRate`: if `HorocycleRate.PhiRate b` holds (`0 ≤ b`), ζ has no zero with `Re s > b`. With
`HorocycleRate.phiRate_of_zeroFreeRight` this gives `phiRate_iff_zeroFreeRight` for `0 ≤ b < 1`.

Route. For a test weight `W` apply the rate to `g(u) = u W(u)`: `T_g(X) = X⁻¹ S_W(X)`, so
`S_W(X) = c₁ X² + c₀ X + O(X^{b+ε})`. The extra `c₀ X` term is not allowed by H1's hypothesis, so it is removed by a
dilation: `V(u) = W(u) − ½ W(u/2)` has `S_V(X) = S_W(X) − ½ S_W(2X) = −c₁ X² + O(X^{b+ε})`. Landau's step from H1
(`mellin_vanish_one`, the per-weight form of `HorocycleTotient.mellin_vanish`, same proof) gives `𝓜V(ρ) = 0` at a zero
`ρ` with `b < Re ρ < 1`, and `𝓜V(ρ) = 𝓜W(ρ)(1 − 2^{ρ−1})` with `|2^{ρ−1}| < 1`, so `𝓜W(ρ) = 0` for every test weight:
contradiction with `exists_testWeight_mellin_ne_zero`. Nothing here is claimed new.
-/

open Complex Real Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleTotient

variable {b : ℝ}

/-- `mellin_vanish` with the rate for one weight only. -/
lemma mellin_vanish_one {W : ℝ → ℝ} (hW : TestWeight W) (c : ℝ)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε)) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hbρ : b < ρ.re) (hρ1 : ρ.re < 1) (hb0 : 0 ≤ b) :
    mellin (Wc W) ρ = 0 := by
  obtain ⟨a, A, ha, hbc, -⟩ := Wc_bounds hW
  set U : Set ℂ := {z | b < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ (g W c) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (g_differentiableAt c hW hR hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ riemannZeta₁ z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hMA : ∀ z, AnalyticAt ℂ (mellin (Wc W)) z := fun z =>
    (show Differentiable ℂ (mellin (Wc W)) from
      fun w => mellin_differentiableAt_of_bounds (Wc_continuous hW) ha hbc w).analyticAt z
  set Φ : ℂ → ℂ := fun z => (z - 1) * riemannZeta₁ (z - 1) * mellin (Wc W) z -
      riemannZeta₁ z * ((z - 2) * g W c z + c) with hΦ
  have hΦA : AnalyticOnNhd ℂ Φ U := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun z => riemannZeta₁ (z - 1)) z :=
      (differentiable_riemannZeta₁.comp (differentiable_id.sub_const 1)).analyticAt z
    exact (((analyticAt_id.sub analyticAt_const).mul h1).mul (hMA z)).sub
      ((hhA z).mul (((analyticAt_id.sub analyticAt_const).mul (hgA z hz)).add analyticAt_const))
  have hΦ0 : Φ =ᶠ[𝓝 3] 0 := by
    have : {z : ℂ | 2 < z.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [this] with z hz
    have hz : 2 < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    have hz2 : z - 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hz1' : z - 1 ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hgz := g_eq c hW hR (by linarith) hz
    rw [SigmaTotientLSeries.LSeries_totient hz] at hgz
    simp only [hΦ, Pi.zero_apply, hgz, riemannZeta₁_eq' hz1, riemannZeta₁_eq' hz1']
    field_simp
    ring
  have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected
    (show (3 : ℂ) ∈ U by simp [hU]; linarith) hΦ0
  have hρU : ρ ∈ U := hbρ
  have hΦρ := hEq hρU
  have hρ1' : ρ ≠ 1 := by rintro rfl; simp at hρ1
  have hh0 : riemannZeta₁ ρ = 0 := by rw [riemannZeta₁_eq' hρ1', hz, mul_zero]
  simp only [hΦ, Pi.zero_apply, hh0, zero_mul, sub_zero] at hΦρ
  have hρ2 : ρ - 1 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [riemannZeta₁_eq' hρ2] at hΦρ
  have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1'
  have hne2 : ρ - 1 - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne3 := zeta_sub_one_ne_zero (ρ := ρ) (by linarith) hρ1
  have hprod : (ρ - 1) * ((ρ - 1 - 1) * riemannZeta (ρ - 1)) ≠ 0 :=
    mul_ne_zero hne1 (mul_ne_zero hne2 hne3)
  rcases mul_eq_zero.mp hΦρ with h1 | h1
  · exact absurd h1 hprod
  · exact h1


section converse

open LeanClassics.HorocycleRate

variable {W : ℝ → ℝ}

/-- The dilation difference `V(u) = W(u) − ½ W(u/2)`. -/
def dil (W : ℝ → ℝ) : ℝ → ℝ := fun u => W u - (1 / 2) * W (u / 2)

lemma dil_bounds {a A : ℝ} (ha : 0 < a) (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) :
    ∀ x, dil W x ≠ 0 → a ≤ x ∧ x ≤ 2 * A := by
  intro x hx
  unfold dil at hx
  by_cases h1 : W x = 0
  · rw [h1] at hx
    have h2 : W (x / 2) ≠ 0 := by intro h; apply hx; rw [h]; ring
    obtain ⟨h3, h4⟩ := hb _ h2
    constructor <;> linarith
  · obtain ⟨h3, h4⟩ := hb _ h1
    constructor <;> linarith

lemma testWeight_dil (hW : TestWeight W) : TestWeight (dil W) := by
  obtain ⟨a, A, ha, hA, hb⟩ := hW.exists_bounds
  have hbd := dil_bounds ha hb
  have hsupp : Function.support (dil W) ⊆ Icc a (2 * A) := fun x hx => hbd x hx
  have hts : tsupport (dil W) ⊆ Icc a (2 * A) := closure_minimal hsupp isClosed_Icc
  refine ⟨?_, ?_, ?_⟩
  · exact hW.smooth.sub (contDiff_const.mul (hW.smooth.comp (contDiff_id.div_const 2)))
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  · exact fun x hx => lt_of_lt_of_le ha (hts hx).1

lemma S_dil (hW : TestWeight W) {X : ℝ} (hX : 0 < X) :
    S (dil W) X = S W X - (1 / 2) * S W (2 * X) := by
  obtain ⟨a, A, ha, hA, hb⟩ := hW.exists_bounds
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A * X)
  have h1 : A * X < N := by nlinarith
  have h2 : A * (2 * X) < N := by linarith
  have h3 : 2 * A * X < N := hN
  rw [S_eq_sum (dil_bounds ha hb) hX (by linarith), S_eq_sum hb hX h1,
    S_eq_sum hb (by linarith) h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold dil
  rw [div_div, mul_comm X 2]
  ring

lemma S_eq_X_mul_T (W : ℝ → ℝ) {X : ℝ} (hX : 0 < X) :
    S W X = X * T (fun u => u * W u) X := by
  unfold S T
  rw [← tsum_mul_left]
  congr 1; funext c
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

lemma rate_of_phiRate (h : PhiRate b) (hW : TestWeight W) :
    ∃ c₁ c₀ : ℝ, ∀ ε > 0,
      (fun X : ℝ => S W X - c₁ * X ^ 2 - c₀ * X) =O[atTop] fun X : ℝ => X ^ (b + ε) := by
  obtain ⟨c₁, c₀, hc⟩ := h (fun u => u * W u) (contDiff_id.mul hW.smooth) hW.compact.mul_left
  refine ⟨c₁, c₀, fun ε hε => ?_⟩
  have hprod := (isBigO_refl (fun X : ℝ => X) atTop).mul (hc ε hε)
  refine hprod.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [S_eq_X_mul_T W hX]; ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show b + ε = 1 + (b - 1 + ε) by ring, Real.rpow_add hX 1 (b - 1 + ε), Real.rpow_one]

lemma rate_dil (hW : TestWeight W) {c₁ c₀ : ℝ}
    (hE : ∀ ε > 0, (fun X : ℝ => S W X - c₁ * X ^ 2 - c₀ * X) =O[atTop] fun X : ℝ => X ^ (b + ε)) :
    ∀ ε > 0, (fun X : ℝ => S (dil W) X - (-c₁) * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε) := by
  intro ε hε
  have h1 := hE ε hε
  have h2 : (fun X : ℝ => S W (2 * X) - c₁ * (2 * X) ^ 2 - c₀ * (2 * X)) =O[atTop]
      fun X : ℝ => X ^ (b + ε) := by
    have := h1.comp_tendsto (tendsto_id.const_mul_atTop two_pos)
    refine this.trans ?_
    refine IsBigO.of_bound ((2:ℝ) ^ (b + ε)) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    simp only [Function.comp, id]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), Real.mul_rpow (by norm_num) hX.le]
  refine (h1.sub (h2.const_mul_left (1 / 2))).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [S_dil hW hX]; ring

lemma mellin_dil (hW : TestWeight W) (ρ : ℂ) :
    mellin (Wc (dil W)) ρ = mellin (Wc W) ρ * (1 - (1 / 2 : ℂ) ^ (1 - ρ)) := by
  obtain ⟨a, A, ha, hbc, -⟩ := Wc_bounds hW
  have hc := Wc_continuous hW
  have hconv1 : MellinConvergent (Wc W) ρ := mellinConvergent_of_bounds hc ha hbc ρ
  have hdil : mellin (fun t => Wc W ((1 / 2 : ℝ) * t)) ρ = ((1 / 2 : ℝ) : ℂ) ^ (-ρ) • mellin (Wc W) ρ :=
    mellin_comp_mul_left (Wc W) ρ (by norm_num)
  have hconv2 : MellinConvergent (fun t => Wc W ((1 / 2 : ℝ) * t)) ρ :=
    (MellinConvergent.comp_mul_left (by norm_num)).mpr hconv1
  have heq : Wc (dil W) = fun t => Wc W t - (1 / 2 : ℂ) • Wc W ((1 / 2 : ℝ) * t) := by
    funext t; simp only [Wc, dil, smul_eq_mul]; push_cast; ring_nf
  rw [heq]
  unfold mellin
  simp_rw [smul_sub]
  rw [integral_sub hconv1 ((hconv2.const_smul (1 / 2 : ℂ)).congr_fun ?_ measurableSet_Ioi)]
  · simp_rw [smul_comm _ (1 / 2 : ℂ)]
    rw [integral_smul]
    have := hdil; unfold mellin at this
    rw [this]
    have h2 : ((1 / 2 : ℝ) : ℂ) ^ (-ρ) * (1 / 2 : ℂ) = (1 / 2 : ℂ) ^ (1 - ρ) := by
      push_cast
      rw [show (1 - ρ) = -ρ + 1 by ring, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    simp only [smul_eq_mul]
    rw [← h2]; ring
  · intro t _; simp only [smul_comm _ (1 / 2 : ℂ)]

lemma one_sub_half_cpow_ne_zero {ρ : ℂ} (hρ1 : ρ.re < 1) : 1 - (1 / 2 : ℂ) ^ (1 - ρ) ≠ 0 := by
  intro h
  have h1 : (1 / 2 : ℂ) ^ (1 - ρ) = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖((1 / 2 : ℝ) : ℂ) ^ (1 - ρ)‖ = (1 / 2 : ℝ) ^ (1 - ρ).re :=
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) _
  push_cast at h2
  rw [h1, norm_one] at h2
  have h3 : (1 / 2 : ℝ) ^ (1 - ρ).re < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by simp; linarith)
  linarith

/-- **H4 (converse).** The `φ(c)/c` rate at `b ≥ 0` forces ζ to have no zero with `Re s > b`. -/
theorem zeroFreeRight_of_phiRate (hb0 : 0 ≤ b) (h : PhiRate b) : ZeroFreeRight b := by
  intro ρ hz
  by_contra hlt
  push Not at hlt
  have hρ1 : ρ.re < 1 := by
    by_contra h1
    push Not at h1
    exact riemannZeta_ne_zero_of_one_le_re h1 hz
  obtain ⟨W, hW, hne⟩ := exists_testWeight_mellin_ne_zero ρ
  obtain ⟨c₁, c₀, hE⟩ := rate_of_phiRate h hW
  have hv := mellin_vanish_one (testWeight_dil hW) (-c₁) (rate_dil hW hE) hz hlt hρ1 hb0
  rw [mellin_dil hW] at hv
  rcases mul_eq_zero.mp hv with h1 | h1
  · exact hne h1
  · exact one_sub_half_cpow_ne_zero hρ1 h1

/-- **The `φ(c)/c` criterion** (H4 forward + converse): for `0 ≤ b < 1`, ζ has no zero with `Re s > b` iff every
smooth compactly supported `g` has `∑ (φ(c)/c) g(c/X) = c₁ X + c₀ + O(X^{b−1+ε})`. -/
theorem zeroFreeRight_iff_phiRate (hb0 : 0 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔ PhiRate b :=
  ⟨fun h => phiRate_of_zeroFreeRight h hb1, zeroFreeRight_of_phiRate hb0⟩

end converse

end LeanClassics.HorocycleTotient
