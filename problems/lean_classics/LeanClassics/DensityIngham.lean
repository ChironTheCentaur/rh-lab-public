import LeanClassics.DensityMu
import LeanClassics.CarlsonMean

/-!
# Ingham's zero-density theorem from a sup bound: `N(σ, T) ≪ T^{2(1+2μ)(1−σ)+ε}`

`Nsigma_isBigO_ingham_of_mu`: if `0 ≤ μ ≤ 1/2` and `ζ(1/2 + it) ≪_ε |t|^{μ+ε}` for every `ε > 0`, then
for every `σ` and every `ε > 0`, `N(σ; 0, T) = O(T^{2(1+2μ)(1−σ)+ε})` (Ingham 1940, Theorem 1;
Titchmarsh §9.19).

`Nsigma_isBigO_ingham`: with Lindelöf's convexity bound (`μ = 1/4`), `N(σ; 0, T) = O(T^{3(1−σ)+ε})`
unconditionally. The exponent is below `1` for `σ > 2/3`.

`DensityMu.Nsigma_isBigO_of_mu` gives only `2(1−σ) + 2μ`: its right line sits at `Re s = 4 + 240/ε`, where
the decay `T^{9−2A}` makes the interpolation slope `−2` everywhere. Here the right line is `Re s = 1 + δ`,
`δ = ε/16`, where the mean square of `ζ M_N − 1` over a window of length `≍ T` is bounded independently
of `T` (`N ≥ T`):
* `hasSum_fN`: `ζ(s) M_N(s) − 1 = ∑_{n>N} c_n n^{−s}` on `Re s > 1`, `|c_n| ≤ d(n)` (`norm_cf_le`).
* `integral_fN_right_le`: on `Re s = α ≥ 1 + δ`, `∫_a^b |ζM_N − 1|² ≤ (b − a) S/N + 52 S`,
  `S = ((1 + 2δ)/(2δ))⁴`: Montgomery–Vaughan (`Carlson.integral_norm_sq_coeff_le'`) on partial sums,
  `∑ d(n)² n^{−1−2δ} ≤ S` (`CarlsonMean.sum_sigma_sq_rpow_le`), and dominated convergence.
* `J2_le_ingham`: the weighted function on `Re s = 1 + δ` has window mean square `≤ 432 e⁸ S T²`.
* `fN_window_le_ingham`: interpolating against `J1_le` (left line `1/2 + ε/16`, `T^{3+2μ+ε/8}`), the
  window mean square of `f_N` on `[σ − ε/8, 11]` is `≤ C T^{2(1+2μ)(1−σ)+ε}`.
* `Nsigma_dyadic_le_ingham`, then dyadic summation.
-/

open Complex Real Set Filter Topology Asymptotics MeasureTheory
open LSeries
open Zeta23

noncomputable section

namespace LeanClassics.DensityIngham

open LeanClassics.Density LeanClassics.DensityHyp LeanClassics.DensityMu

/-! ### `ζ M_N − 1` as a Dirichlet series on `Re s > 1` -/

section Series

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

/-- The coefficients of `ζ M_N − 1`: `0` for `n ≤ N`, `∑_{d ∣ n, d ≤ N} μ(d)` for `n > N`. -/
def cf (N n : ℕ) : ℂ := if n ≤ N then 0 else (↗ζ ⍟ muTrunc N) n

lemma cf_of_le {N n : ℕ} (h : n ≤ N) : cf N n = 0 := if_pos h

lemma norm_cf_le (N n : ℕ) : ‖cf N n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  unfold cf
  split_ifs
  · simp
  · rw [conv_apply]
    calc ‖∑ d ∈ n.divisors, muTrunc N d‖ ≤ ∑ d ∈ n.divisors, ‖muTrunc N d‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold muTrunc
          split_ifs
          · rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
          · simp
      _ = (ArithmeticFunction.sigma 0 n : ℝ) := by simp [sigma_zero_apply]

/-- **`ζ(s) M_N(s) − 1 = ∑ c_n n^{−s}` for `Re s > 1`.** -/
lemma hasSum_fN {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (term (cf N) s) (fN N s) := by
  have hζ : LSeriesSummable ↗ζ s := LSeriesSummable_zeta_iff.mpr hs
  have hprod : riemannZeta s * moll N s = LSeries (↗ζ ⍟ muTrunc N) s := by
    rw [LSeries_convolution' hζ (LSeriesSummable_muTrunc N s), LSeries_zeta_eq_riemannZeta hs,
      LSeries_muTrunc]
  have hδ : HasSum (term δ s) 1 := by
    have : term δ s = fun n => if n = 1 then 1 else 0 := funext fun n => term_delta s n
    rw [this]; exact hasSum_ite_eq 1 1
  have h1 : HasSum (term (↗ζ ⍟ muTrunc N) s) (LSeries (↗ζ ⍟ muTrunc N) s) :=
    (hζ.convolution (LSeriesSummable_muTrunc N s)).LSeriesHasSum
  have hsum := h1.sub hδ
  rw [← hprod] at hsum
  have heq : term (cf N) s = fun n => term (↗ζ ⍟ muTrunc N) s n - term δ s n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    rcases le_or_gt n N with hnN | hnN
    · have h1 : term (↗ζ ⍟ muTrunc N) s n = term δ s n := by
        rw [term_of_ne_zero hn0.ne', term_of_ne_zero hn0.ne', conv_of_le hnN, delta]
      rw [h1, sub_self, term_of_ne_zero hn0.ne', cf_of_le hnN, zero_div]
    · have hn1 : n ≠ 1 := by omega
      rw [term_delta, if_neg hn1, sub_zero, term_of_ne_zero hn0.ne', term_of_ne_zero hn0.ne', cf,
        if_neg (by omega)]
  rw [heq]
  exact hsum

end Series

lemma sum_range_succ_term (f : ℕ → ℂ) (s : ℂ) (L : ℕ) :
    ∑ n ∈ Finset.range (L + 1), term f s n =
      ∑ n ∈ Finset.range L, f (n + 1) / ((n : ℂ) + 1) ^ s := by
  rw [Finset.sum_range_succ', term_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast; rfl

/-! ### The mean square on `Re s ≥ 1 + δ` -/

/-- `S = ((1 + 2δ)/(2δ))⁴ ≥ ∑ d(n)² n^{−1−2δ}`. -/
def Sd (δ : ℝ) : ℝ := ((1 + 2 * δ) / (2 * δ)) ^ 4

lemma Sd_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ Sd δ := by unfold Sd; positivity

/-- Partial sums: Montgomery–Vaughan with `∑ d(n)² n^{−1−2δ} ≤ S`. -/
lemma integral_partial_le {N : ℕ} (hN : 1 ≤ N) {δ α : ℝ} (hδ : 0 < δ) (hα : 1 + δ ≤ α) (L : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖∑ n ∈ Finset.range L, cf N (n + 1) / ((n : ℂ) + 1) ^ ((α : ℂ) + t * I)‖ ^ 2 ≤
      (b - a) * (Sd δ / N) + 52 * Sd δ := by
  have hmv := Carlson.integral_norm_sq_coeff_le' α L (fun n => cf N (n + 1)) (a := a) (b := b)
  set s : ℝ := 1 + 2 * δ with hsdef
  have hs : 1 < s := by rw [hsdef]; linarith
  have hS : ∑ m ∈ Finset.Icc 1 L, (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-s) ≤ Sd δ := by
    have h := CarlsonMean.sum_sigma_sq_rpow_le hs L
    have e : s / (s - 1) = (1 + 2 * δ) / (2 * δ) := by rw [hsdef]; ring_nf
    rwa [e] at h
  have hS' : ∑ n ∈ Finset.range L, (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s) ≤ Sd δ := by
    rw [← CarlsonMean.sum_range_succ_eq_Icc
      (fun m => (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-s))] at hS
    simpa using hS
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- the diagonal
  have hd : ∀ n : ℕ, ‖cf N (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)) ≤
      (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s) / N := by
    intro n
    have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rcases le_or_gt (n + 1) N with hnN | hnN
    · rw [cf_of_le hnN, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]; positivity
    · have hc := norm_cf_le N (n + 1)
      have hc2 : ‖cf N (n + 1)‖ ^ 2 ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      have hNn : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnN.le
      have hp : ((n : ℝ) + 1) ^ (-(2 * α)) ≤ ((n : ℝ) + 1) ^ (-s) / N := by
        rw [le_div_iff₀ (by linarith)]
        calc ((n : ℝ) + 1) ^ (-(2 * α)) * N ≤ ((n : ℝ) + 1) ^ (-(2 * α)) * ((n : ℝ) + 1) := by
              gcongr
          _ = ((n : ℝ) + 1) ^ (-(2 * α) + 1) := by
              rw [Real.rpow_add (by linarith), Real.rpow_one]
          _ ≤ ((n : ℝ) + 1) ^ (-s) :=
              Real.rpow_le_rpow_of_exponent_le hm1 (show -(2 * α) + 1 ≤ -s by rw [hsdef]; linarith)
      calc ‖cf N (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α))
          ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * (((n : ℝ) + 1) ^ (-s) / N) :=
            mul_le_mul hc2 hp (by positivity) (by positivity)
        _ = _ := by ring
  -- the off-diagonal
  have ho : ∀ n : ℕ, ‖cf N (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)) * ((n : ℝ) + 2) ≤
      2 * ((ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s)) := by
    intro n
    have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc2 : ‖cf N (n + 1)‖ ^ 2 ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_cf_le N (n + 1)) 2
    have hp : ((n : ℝ) + 1) ^ (-(2 * α)) * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ (-s) := by
      calc ((n : ℝ) + 1) ^ (-(2 * α)) * ((n : ℝ) + 2)
          ≤ ((n : ℝ) + 1) ^ (-(2 * α)) * (2 * ((n : ℝ) + 1)) := by gcongr; linarith
        _ = 2 * ((n : ℝ) + 1) ^ (-(2 * α) + 1) := by
            rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
        _ ≤ 2 * ((n : ℝ) + 1) ^ (-s) := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1
              (show -(2 * α) + 1 ≤ -s by rw [hsdef]; linarith)) (by norm_num)
    calc ‖cf N (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)) * ((n : ℝ) + 2)
        = ‖cf N (n + 1)‖ ^ 2 * (((n : ℝ) + 1) ^ (-(2 * α)) * ((n : ℝ) + 2)) := by ring
      _ ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * (2 * ((n : ℝ) + 1) ^ (-s)) :=
          mul_le_mul hc2 hp (by positivity) (by positivity)
      _ = _ := by ring
  have hD : ∑ n ∈ Finset.range L, ‖cf N (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)) ≤ Sd δ / N := by
    calc _ ≤ ∑ n ∈ Finset.range L, (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s) / N :=
          Finset.sum_le_sum fun n _ => hd n
      _ = (∑ n ∈ Finset.range L, (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s)) / N := by
          rw [Finset.sum_div]
      _ ≤ Sd δ / N := by gcongr
  have hO : ∑ n ∈ Finset.range L, ‖cf N (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)) *
      ((n : ℝ) + 2) ≤ 2 * Sd δ := by
    calc _ ≤ ∑ n ∈ Finset.range L, 2 * ((ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s)) :=
          Finset.sum_le_sum fun n _ => ho n
      _ = 2 * ∑ n ∈ Finset.range L, (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-s) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Sd δ := by gcongr
  have hba : 0 ≤ b - a := by linarith
  calc _ ≤ _ := hmv
    _ ≤ (b - a) * (Sd δ / N) + 26 * (2 * Sd δ) := by
        gcongr
    _ = (b - a) * (Sd δ / N) + 52 * Sd δ := by ring

/-- `|∑_{n ≤ L} c_n n^{−s}| ≤ (α/(α − 1))²` on `Re s = α > 1`. -/
lemma norm_partial_le {N : ℕ} {α : ℝ} (hα : 1 < α) (L : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.range (L + 1), term (cf N) ((α : ℂ) + t * I) n‖ ≤ (α / (α - 1)) ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.range (L + 1), ‖term (cf N) ((α : ℂ) + t * I) n‖ ≤
      (ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-α) := by
    intro n _
    rw [norm_term_eq]
    split_ifs with hn
    · subst hn; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero]
      rw [Real.rpow_neg hn0.le, div_eq_mul_inv]
      gcongr
      exact norm_cf_le N n
  refine (Finset.sum_le_sum hpt).trans ?_
  have h := CarlsonMean.sum_sigma_rpow_le hα L
  rw [Finset.sum_range_succ', ← CarlsonMean.sum_range_succ_eq_Icc
    (fun m => (ArithmeticFunction.sigma 0 m : ℝ) * (m : ℝ) ^ (-α))] at *
  simpa using h

/-- **The mean square of `ζ M_N − 1` on `Re s = α ≥ 1 + δ`.** -/
theorem integral_fN_right_le {N : ℕ} (hN : 1 ≤ N) {δ α : ℝ} (hδ : 0 < δ) (hα : 1 + δ ≤ α)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖fN N ((α : ℂ) + t * I)‖ ^ 2 ≤ (b - a) * (Sd δ / N) + 52 * Sd δ := by
  have hα1 : 1 < α := by linarith
  set F : ℕ → ℝ → ℝ := fun L t =>
    ‖∑ n ∈ Finset.range (L + 1), term (cf N) ((α : ℂ) + t * I) n‖ ^ 2 with hFdef
  have hFle : ∀ L, ∫ t in a..b, F L t ≤ (b - a) * (Sd δ / N) + 52 * Sd δ := by
    intro L
    simp only [hFdef, sum_range_succ_term]
    exact integral_partial_le hN hδ hα L hab
  have hcontL : ∀ L, Continuous (F L) := by
    intro L
    simp only [hFdef, sum_range_succ_term]
    refine (continuous_finset_sum _ fun n _ => ?_).norm.pow 2
    refine continuous_const.div ((by fun_prop : Continuous fun t : ℝ => (α : ℂ) + t * I).const_cpow
      (Or.inl (Nat.cast_add_one_ne_zero n))) fun t => Complex.natCast_add_one_cpow_ne_zero n _
  have hlim : ∀ t : ℝ, Tendsto (fun L => F L t) atTop (𝓝 (‖fN N ((α : ℂ) + t * I)‖ ^ 2)) := by
    intro t
    have hs : 1 < ((α : ℂ) + t * I).re := by simpa using hα1
    have h := (hasSum_fN hN hs).tendsto_sum_nat
    exact ((h.comp (tendsto_add_atTop_nat 1)).norm.pow 2)
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := a) (b := b) (l := atTop) (F := F)
    (f := fun t => ‖fN N ((α : ℂ) + t * I)‖ ^ 2) (fun _ => ((α / (α - 1)) ^ 2) ^ 2)
    (Eventually.of_forall fun L => (hcontL L).aestronglyMeasurable)
    (Eventually.of_forall fun L => Eventually.of_forall fun t _ => by
      simp only [hFdef, norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_partial_le hα1 L t) 2)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => hlim t)
  exact le_of_tendsto' hT hFle

/-! ### The right line `Re s = 1 + δ` -/

/-- `|s − 1|² |G(s)|² ≤ 8 e⁸ T²` on `Re s = A ∈ [1, 2]`, `T₀ = 3T/2`, `W = T ≥ 1`. -/
lemma weight_le {T A u : ℝ} (hT : 1 ≤ T) (hA1 : 1 ≤ A) (hA2 : A ≤ 2) :
    ‖(A : ℂ) + u * I - 1‖ ^ 2 * ‖gW (3 * T / 2) T ((A : ℂ) + u * I)‖ ^ 2 ≤
      8 * Real.exp 8 * T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hs1 : ‖(A : ℂ) + u * I - 1‖ ^ 2 ≤ 1 + u ^ 2 := by
    have e : (A : ℂ) + u * I - 1 = ((A - 1 : ℝ) : ℂ) + u * I := by push_cast; ring
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    nlinarith
  rw [norm_gW _ _ A u hT0.ne']
  set q : ℝ := (u - 3 * T / 2) ^ 2 / T ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hg : Real.exp ((A ^ 2 - (u - 3 * T / 2) ^ 2) / T ^ 2) ^ 2 =
      Real.exp (2 * (A ^ 2 / T ^ 2)) / Real.exp (2 * q) := by
    rw [← Real.exp_sub, sq, ← Real.exp_add, hq]
    congr 1; field_simp; ring
  rw [hg]
  have hA : 2 * (A ^ 2 / T ^ 2) ≤ 8 := by
    have : A ^ 2 / T ^ 2 ≤ A ^ 2 := div_le_self (by positivity) (by nlinarith)
    nlinarith
  have hexp : Real.exp (2 * (A ^ 2 / T ^ 2)) ≤ Real.exp 8 := Real.exp_le_exp.mpr hA
  have hq1 : 1 + 2 * q ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
  have hu : u ^ 2 ≤ 2 * q * T ^ 2 + 9 / 2 * T ^ 2 := by
    have : q * T ^ 2 = (u - 3 * T / 2) ^ 2 := by rw [hq]; field_simp
    nlinarith [sq_nonneg (u - 3 * T / 2 - 3 * T / 2)]
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hE : 0 < Real.exp (2 * q) := Real.exp_pos _
  have hnum : 1 + u ^ 2 ≤ 11 / 2 * T ^ 2 * Real.exp (2 * q) := by
    have : 1 + u ^ 2 ≤ T ^ 2 * (1 + 2 * q) + 9 / 2 * T ^ 2 := by nlinarith
    have h2 : T ^ 2 * (1 + 2 * q) ≤ T ^ 2 * Real.exp (2 * q) := by gcongr
    have h3 : 9 / 2 * T ^ 2 ≤ 9 / 2 * T ^ 2 * Real.exp (2 * q) := by
      have : 1 ≤ Real.exp (2 * q) := Real.one_le_exp (by positivity)
      nlinarith
    linarith
  calc ‖(A : ℂ) + u * I - 1‖ ^ 2 * (Real.exp (2 * (A ^ 2 / T ^ 2)) / Real.exp (2 * q))
      ≤ (1 + u ^ 2) * (Real.exp 8 / Real.exp (2 * q)) := by gcongr
    _ ≤ (11 / 2 * T ^ 2 * Real.exp (2 * q)) * (Real.exp 8 / Real.exp (2 * q)) := by gcongr
    _ = 11 / 2 * Real.exp 8 * T ^ 2 := by field_simp
    _ ≤ 8 * Real.exp 8 * T ^ 2 := by gcongr; norm_num

lemma continuous_fN_right (N : ℕ) {A : ℝ} (hA : 1 < A) :
    Continuous fun u : ℝ => ‖fN N ((A : ℂ) + u * I)‖ ^ 2 := by
  rw [continuous_iff_continuousAt]
  intro u
  have hne : (A : ℂ) + u * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ContinuousAt (fun u : ℝ => (A : ℂ) + u * I) u := by fun_prop
  exact (ContinuousAt.comp (g := fN N) (f := fun u : ℝ => (A : ℂ) + u * I)
    (differentiableAt_fN N hne).continuousAt h1).norm.pow 2

/-- **Right line.** On `Re s = 1 + δ`, `0 < δ ≤ 1`, every translate of the window has
`∫ |Fw|² ≤ 432 e⁸ S T²`. -/
theorem J2_le_ingham {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : ℝ} (hT : 14 ≤ T) (τ : ℝ) :
    ∫ t in (T - 7)..(2 * T + 7),
        ‖Fw ⌈T⌉₊ (3 * T / 2) T (((1 + δ : ℝ) : ℂ) + ((t : ℂ) + τ) * I)‖ ^ 2 ≤
      (432 * Real.exp 8 * Sd δ) * T ^ 2 := by
  set N := ⌈T⌉₊
  set A : ℝ := 1 + δ with hAdef
  have hTpos : 0 < T := by linarith
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr hTpos
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hA1 : 1 < A := by rw [hAdef]; linarith
  set P : ℝ := 8 * Real.exp 8 * T ^ 2
  have hpt : ∀ u : ℝ, ‖Fw N (3 * T / 2) T ((A : ℂ) + u * I)‖ ^ 2 ≤
      P * ‖fN N ((A : ℂ) + u * I)‖ ^ 2 := by
    intro u
    have hne : (A : ℂ) + u * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [Fw_eq hne, norm_mul, norm_mul]
    have hw := weight_le (u := u) (by linarith : (1 : ℝ) ≤ T) hA1.le (by rw [hAdef]; linarith)
    calc (‖(A : ℂ) + u * I - 1‖ * ‖fN N ((A : ℂ) + u * I)‖ *
          ‖gW (3 * T / 2) T ((A : ℂ) + u * I)‖) ^ 2
        = (‖(A : ℂ) + u * I - 1‖ ^ 2 * ‖gW (3 * T / 2) T ((A : ℂ) + u * I)‖ ^ 2) *
            ‖fN N ((A : ℂ) + u * I)‖ ^ 2 := by ring
      _ ≤ P * ‖fN N ((A : ℂ) + u * I)‖ ^ 2 := by gcongr
  have e : ∀ t : ℝ, (A : ℂ) + ((t : ℂ) + τ) * I = (A : ℂ) + ((t + τ : ℝ) : ℂ) * I :=
    fun t => by push_cast; ring
  simp_rw [e]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => ‖Fw N (3 * T / 2) T ((A : ℂ) + (u : ℂ) * I)‖ ^ 2) τ
    (a := T - 7) (b := 2 * T + 7)
  rw [hshift]
  have hab : T - 7 + τ ≤ 2 * T + 7 + τ := by linarith
  have hint_F : IntervalIntegrable (fun u : ℝ => ‖Fw N (3 * T / 2) T ((A : ℂ) + u * I)‖ ^ 2)
      volume (T - 7 + τ) (2 * T + 7 + τ) :=
    (((differentiable_Fw N _ _).continuous.comp (by fun_prop)).norm.pow 2).intervalIntegrable _ _
  have hint_f : IntervalIntegrable (fun u : ℝ => P * ‖fN N ((A : ℂ) + u * I)‖ ^ 2)
      volume (T - 7 + τ) (2 * T + 7 + τ) :=
    ((continuous_fN_right N hA1).const_mul P).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hint_F hint_f fun u _ => hpt u
  rw [intervalIntegral.integral_const_mul] at hmono
  have hI := integral_fN_right_le hN1 hδ (le_refl A) hab
  rw [show 2 * T + 7 + τ - (T - 7 + τ) = T + 14 by ring] at hI
  have hS := Sd_nonneg hδ
  have hratio : (T + 14) * (Sd δ / N) ≤ 2 * Sd δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hP : 0 ≤ P := by positivity
  calc _ ≤ P * ∫ u in (T - 7 + τ)..(2 * T + 7 + τ), ‖fN N ((A : ℂ) + u * I)‖ ^ 2 := hmono
    _ ≤ P * (2 * Sd δ + 52 * Sd δ) := by gcongr; linarith
    _ = (432 * Real.exp 8 * Sd δ) * T ^ 2 := by ring

/-! ### Interpolation -/

set_option maxHeartbeats 1000000 in
/-- **Under `ζ(1/2 + it) ≪ |t|^{μ+ε}`, the mollified mean square is `O(T^{2(1+2μ)(1−σ)+ε})` on
`[σ − ε/8, 11]`.** -/
theorem fN_window_le_ingham {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₁ ≤ T → ∀ σ' ∈ Icc (σ - 2 * (ε / 16)) 11,
      ∫ u in (T - 7)..(2 * T + 7), ‖fN ⌈T⌉₊ ((σ' : ℂ) + u * I)‖ ^ 2 ≤
        C * T ^ (2 * (1 + 2 * μ) * (1 - σ) + ε) := by
  set η := μ + ε / 16 with hηdef
  set σ₁ := 1 / 2 + ε / 16 with hσ₁def
  set δ := ε / 16 with hδdef
  set A := 1 + δ with hAdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  have hη : 0 < η := by rw [hηdef]; linarith
  obtain ⟨K, hK, hZ⟩ := norm_Z1_line_of_mu hμ0 hμ1 hMu (σ₁ := σ₁) (by rw [hσ₁def]; linarith)
    (by rw [hσ₁def]; linarith) (η := ε / 16) (by positivity)
  obtain ⟨Cm, hCm, hM⟩ := integral_norm_sq_moll_le (σ := σ₁) (by rw [hσ₁def]; linarith)
  set C₁ := 2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) * 3 ^ (2 + 2 * η) *
    (2 * Cm + 104) + 4 * Real.exp 2 * Real.exp (1 / 2) * 9 with hC₁def
  set C₂ := 432 * Real.exp 8 * Sd δ + 1 with hC₂def
  have hS := Sd_nonneg hδ
  have hC₁ : 0 < C₁ := by rw [hC₁def]; positivity
  have hC₂ : 0 < C₂ := by rw [hC₂def]; positivity
  set e := 2 * (1 + 2 * μ) * (1 - σ) + ε with hedef
  have he0 : 0 ≤ e := by
    rw [hedef]; have : 0 ≤ (1 + 2 * μ) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨4 * Real.exp 2 * (C₁ + C₂) + 54 * Sd δ, 14, by positivity, fun T hT σ' hσ' => ?_⟩
  have hT14 : 14 ≤ T := hT
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTe : 1 ≤ T ^ e := Real.one_le_rpow hT1 he0
  set N := ⌈T⌉₊
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr hTpos
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hab : T - 7 ≤ 2 * T + 7 := by linarith
  rcases le_or_gt σ' A with hσA | hσA
  · -- three lines on `[σ₁, A]`
    obtain ⟨B, hB⟩ := norm_Fw_strip_le N (T₀ := 3 * T / 2) (W := T) (A := A) (by linarith)
      (by linarith) (by rw [hAdef]; linarith)
    have hB' : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ A → ‖Fw N (3 * T / 2) T z‖ ≤ B :=
      fun z h1 h2 => hB z (by rw [hσ₁def] at h1; linarith) h2
    have hlu : σ₁ < A := by rw [hσ₁def, hAdef, hδdef]; linarith
    have hσ'l : σ₁ ≤ σ' := by have := hσ'.1; rw [hσ₁def]; linarith
    have hZ' : ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + η) := by
      intro u; rw [hηdef]; exact hZ u
    have hJ2 : ∀ τ : ℝ, ∫ t in (T - 7)..(2 * T + 7),
        ‖Fw N (3 * T / 2) T ((A : ℂ) + ((t : ℂ) + τ) * I)‖ ^ 2 ≤ C₂ * T ^ (2 : ℝ) := by
      intro τ
      have h := J2_le_ingham hδ hδ1 hT14 τ
      rw [Real.rpow_two]
      refine h.trans ?_
      rw [hC₂def]; nlinarith [sq_nonneg T]
    have hthree := integral_sq_le_interp (differentiable_Fw N (3 * T / 2) T) hlu hB' hab
      (J₁ := C₁ * T ^ (3 + 2 * η)) (J₂ := C₂ * T ^ (2 : ℝ)) (by positivity) (by positivity)
      (fun τ => J1_le hK hη.le hCm (by rw [hσ₁def]; linarith) (by rw [hσ₁def]; linarith) hZ' hM
        hT14 τ)
      hJ2 hσ'l hσA
    set lam := (σ' - σ₁) / (A - σ₁) with hlamdef
    have hD : A - σ₁ = 1 / 2 := by rw [hAdef, hσ₁def, hδdef]; ring
    have hlam : lam = 2 * (σ' - σ₁) := by rw [hlamdef, hD]; ring
    have hlam0 : 0 ≤ lam := by rw [hlam]; linarith
    have hlam1 : lam ≤ 1 := by
      rw [hlam]; rw [hAdef, hδdef] at hσA; rw [hσ₁def]; linarith
    have hint : ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2 ≤
        4 * Real.exp 2 / T ^ 2 *
          ∫ u in (T - 7)..(2 * T + 7), ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu =>
        norm_fN_sq_le_Fw hT14 hu.1 hu.2
      · exact (continuousOn_fN_line N σ' (by linarith : (0 : ℝ) < T - 7)).intervalIntegrable_of_Icc
          hab
      · exact ((((differentiable_Fw N _ _).continuous.comp (by fun_prop)).norm.pow 2).const_mul
          _).intervalIntegrable _ _
    set a := 3 + 2 * η with hadef
    have hJ : (C₁ * T ^ a) ^ (1 - lam) * (C₂ * T ^ (2 : ℝ)) ^ lam ≤
        (C₁ + C₂) * T ^ (a * (1 - lam) + 2 * lam) := by
      rw [Real.mul_rpow hC₁.le (by positivity), Real.mul_rpow hC₂.le (by positivity),
        ← Real.rpow_mul hTpos.le, ← Real.rpow_mul hTpos.le]
      have hc : C₁ ^ (1 - lam) * C₂ ^ lam ≤ C₁ + C₂ := by
        calc C₁ ^ (1 - lam) * C₂ ^ lam ≤ (C₁ + C₂) ^ (1 - lam) * (C₁ + C₂) ^ lam := by
              apply mul_le_mul
              · exact Real.rpow_le_rpow hC₁.le (by linarith) (by linarith)
              · exact Real.rpow_le_rpow hC₂.le (by linarith) hlam0
              · positivity
              · positivity
          _ = C₁ + C₂ := by
              rw [← Real.rpow_add (by positivity)]; simp
      calc C₁ ^ (1 - lam) * T ^ (a * (1 - lam)) * (C₂ ^ lam * T ^ (2 * lam)) =
            (C₁ ^ (1 - lam) * C₂ ^ lam) * (T ^ (a * (1 - lam)) * T ^ (2 * lam)) := by ring
        _ ≤ (C₁ + C₂) * (T ^ (a * (1 - lam)) * T ^ (2 * lam)) := by gcongr
        _ = _ := by rw [← Real.rpow_add hTpos]
    -- exponent: `a(1 − λ) + 2λ − 2 = (1 + 2η)(1 − λ) = (1 + 2μ + ε/8) · 2(1 + ε/16 − σ')`
    have hexp : a * (1 - lam) + 2 * lam - 2 ≤ e := by
      have hx0 : 0 ≤ 1 + ε / 16 - σ' := by rw [hAdef, hδdef] at hσA; linarith
      have hx1 : 1 + ε / 16 - σ' ≤ 1 - σ + 3 * ε / 16 := by have := hσ'.1; linarith
      have hval : a * (1 - lam) + 2 * lam - 2 = (1 + 2 * μ + ε / 8) * (2 * (1 + ε / 16 - σ')) := by
        rw [hadef, hlam, hηdef, hσ₁def]; ring
      rw [hval, hedef]
      have hc0 : 0 ≤ 1 + 2 * μ + ε / 8 := by linarith
      have h1 : (1 + 2 * μ + ε / 8) * (2 * (1 + ε / 16 - σ')) ≤
          (1 + 2 * μ + ε / 8) * (2 * (1 - σ + 3 * ε / 16)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc0
      have p1 : μ * ε ≤ ε / 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - μ) hε.le]
      have p2 : ε / 2 ≤ σ * ε := by nlinarith [mul_nonneg (by linarith : 0 ≤ σ - 1 / 2) hε.le]
      have p3 : ε * ε ≤ ε := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ε) hε.le]
      have hexpand : (1 + 2 * μ + ε / 8) * (2 * (1 - σ + 3 * ε / 16)) =
          2 * (1 + 2 * μ) * (1 - σ) + 3 / 8 * ε + 3 / 4 * (μ * ε) + 1 / 4 * ε - 1 / 4 * (σ * ε) +
            3 / 64 * (ε * ε) := by ring
      linarith
    have hT2 : T ^ (a * (1 - lam) + 2 * lam) / T ^ 2 = T ^ (a * (1 - lam) + 2 * lam - 2) := by
      rw [Real.rpow_sub hTpos, Real.rpow_two]
    have hmono : T ^ (a * (1 - lam) + 2 * lam - 2) ≤ T ^ e :=
      Real.rpow_le_rpow_of_exponent_le hT1 hexp
    calc ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2
        ≤ 4 * Real.exp 2 / T ^ 2 *
          ∫ u in (T - 7)..(2 * T + 7), ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := hint
      _ ≤ 4 * Real.exp 2 / T ^ 2 * ((C₁ + C₂) * T ^ (a * (1 - lam) + 2 * lam)) := by
          gcongr; exact hthree.trans hJ
      _ = 4 * Real.exp 2 * (C₁ + C₂) * (T ^ (a * (1 - lam) + 2 * lam) / T ^ 2) := by ring
      _ = 4 * Real.exp 2 * (C₁ + C₂) * T ^ (a * (1 - lam) + 2 * lam - 2) := by rw [hT2]
      _ ≤ 4 * Real.exp 2 * (C₁ + C₂) * T ^ e := by gcongr
      _ ≤ (4 * Real.exp 2 * (C₁ + C₂) + 54 * Sd δ) * T ^ e := by
          have : 0 ≤ 54 * Sd δ * T ^ e := by positivity
          nlinarith
  · -- right of the right line: the mean square is bounded
    have hI := integral_fN_right_le hN1 hδ hσA.le hab
    rw [show 2 * T + 7 - (T - 7) = T + 14 by ring] at hI
    have hratio : (T + 14) * (Sd δ / N) ≤ 2 * Sd δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : 0 ≤ 4 * Real.exp 2 * (C₁ + C₂) * T ^ e := by positivity
    calc _ ≤ 54 * Sd δ := by linarith
      _ ≤ 54 * Sd δ * T ^ e := le_mul_of_one_le_right (by positivity) hTe
      _ ≤ _ := by nlinarith

/-- **Under `ζ(1/2 + it) ≪ |t|^{μ+ε}`, `N(σ; T, 2T) = O(T^{2(1+2μ)(1−σ)+ε})` for
`1/2 + ε/4 ≤ σ ≤ 1`.** -/
theorem Nsigma_dyadic_le_ingham {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      (Nsigma σ T (2 * T) : ℝ) ≤ C * T ^ (2 * (1 + 2 * μ) * (1 - σ) + ε) := by
  obtain ⟨C, T₁, hC, h⟩ := fN_window_le_ingham hμ0 hμ1 hMu hε hε1 hσ hσ1
  set κ := ε / 16 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ' : κ ≤ 1 / 4 := by rw [hκdef]; linarith
  refine ⟨3 / κ ^ 2 * (C + 1), max T₁ 20, le_trans (by norm_num) (le_max_right _ _),
    fun T hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_right _ _) hT
  have hT₁ : T₁ ≤ T := le_trans (le_max_left _ _) hT
  set N := ⌈T⌉₊
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  set e := 2 * (1 + 2 * μ) * (1 - σ) + ε
  have hw := Nsigma_window_le hN2 (κ := κ) (σ := σ) (T := T) (Λ := C * T ^ e) hκ hκ'
    (by linarith) hσ1 hT20 (fun σ' hσ' => h T hT₁ σ' hσ')
  have hsmall : (T + 1) * (2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) ≤ 1 := by
    set y : ℝ := (N : ℝ)
    have hy : 20 ≤ y := by linarith
    rw [show (3 : ℝ) - 5 = -2 by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [show (T + 1) * (2 * (2 * (y ^ 2)⁻¹) ^ 2) = 8 * (T + 1) / y ^ 4 by field_simp; ring]
    rw [div_le_one (by positivity)]
    have h1 : 8 * (T + 1) ≤ 9 * y := by linarith
    have h3 : (9 : ℝ) ≤ y ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hy 3
      norm_num at this; linarith
    have h2 : 9 * y ≤ y ^ 4 := by
      rw [show y ^ 4 = y * y ^ 3 by ring]; nlinarith
    linarith
  have he0 : 0 ≤ e := by
    have : 0 ≤ (1 + 2 * μ) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
    simp only [e]; linarith
  have hTe : 1 ≤ T ^ e := Real.one_le_rpow (by linarith) he0
  have hNs : 0 ≤ (Nsigma σ T (2 * T) : ℝ) := Nat.cast_nonneg _
  have key : κ ^ 2 / 3 * (Nsigma σ T (2 * T) : ℝ) ≤ (C + 1) * T ^ e := by
    have : κ / 6 * (2 * κ) = κ ^ 2 / 3 := by ring
    rw [this] at hw
    have e2 : (C + 1) * T ^ e = C * T ^ e + T ^ e := by ring
    have h3 := add_le_add (le_refl (C * T ^ e)) hsmall
    have h4 : C * T ^ e + 1 ≤ (C + 1) * T ^ e := by rw [e2]; linarith
    exact (hw.trans h3).trans h4
  calc (Nsigma σ T (2 * T) : ℝ) = 3 / κ ^ 2 * (κ ^ 2 / 3 * (Nsigma σ T (2 * T) : ℝ)) := by
        field_simp
    _ ≤ 3 / κ ^ 2 * ((C + 1) * T ^ e) := by gcongr
    _ = 3 / κ ^ 2 * (C + 1) * T ^ e := by ring

/-- **Ingham's density theorem from a sup bound**: if `0 ≤ μ ≤ 1/2` and `ζ(1/2 + it) ≪_ε |t|^{μ+ε}`
for every `ε > 0`, then `N(σ; 0, T) = O(T^{2(1+2μ)(1−σ)+ε})` for every `σ` and every `ε > 0`. -/
theorem Nsigma_isBigO_ingham_of_mu {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop]
      fun T : ℝ => T ^ (2 * (1 + 2 * μ) * (1 - σ) + ε) := by
  rcases le_or_gt 1 σ with hσ1 | hσ1
  · have : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) = fun _ => 0 := by
      funext T; rw [Nsigma_eq_zero_of_one_le hσ1]; simp
    rw [this]
    exact isBigO_zero _ _
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₀1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  refine IsBigO.trans ?_ (rpow_isBigO_rpow (by linarith :
    2 * (1 + 2 * μ) * (1 - σ) + ε₀ ≤ 2 * (1 + 2 * μ) * (1 - σ) + ε))
  have hm : 2 * (1 - σ) ≤ 2 * (1 + 2 * μ) * (1 - σ) := by
    have : 0 ≤ μ * (1 - σ) := mul_nonneg hμ0 (by linarith)
    nlinarith
  rcases le_or_gt σ (1 / 2 + ε₀ / 4) with hsmall | hbig
  · have h1 : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => (Ncount 0 T : ℝ) :=
      isBigO_of_le _ fun T => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nsigma_le_Ncount σ 0 T
    refine (h1.trans (ncount_isBigO_rpow_aux (ε := ε₀ / 2) (by positivity))).trans ?_
    exact rpow_isBigO_rpow (by linarith)
  · obtain ⟨C, T₁, hT₁, h⟩ := Nsigma_dyadic_le_ingham hμ0 hμ1 hMu hε₀ hε₀1 hbig.le hσ1.le
    have he : 0 < 2 * (1 + 2 * μ) * (1 - σ) + ε₀ := by linarith
    obtain ⟨M, D, hM, hD, hb⟩ := Nsigma_le_of_dyadic he hT₁ h
    refine Asymptotics.IsBigO.of_bound (M + D) ?_
    filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := le_trans hT₁ hT
    have hTe : 1 ≤ T ^ (2 * (1 + 2 * μ) * (1 - σ) + ε₀) := Real.one_le_rpow hT1 he.le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have := hb T hT
    nlinarith

/-- **Ingham's unconditional zero-density theorem (μ = 1/4)**: `N(σ; 0, T) = O(T^{3(1−σ)+ε})` for every
`σ` and every `ε > 0`. -/
theorem Nsigma_isBigO_ingham (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (3 * (1 - σ) + ε) := by
  have h := Nsigma_isBigO_ingham_of_mu (μ := 1 / 4) (by norm_num) (by norm_num) half_convexity_mu σ hε
  have e : 2 * (1 + 2 * (1 / 4 : ℝ)) * (1 - σ) + ε = 3 * (1 - σ) + ε := by ring
  rwa [e] at h

end LeanClassics.DensityIngham
