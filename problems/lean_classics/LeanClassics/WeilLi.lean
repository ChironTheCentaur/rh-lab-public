import LeanClassics.WeilBombieri
import LeanClassics.LiCriterion

/-!
# Li's coefficients as values of Bombieri's form (Bombieri–Lagarias)

Bombieri and Lagarias (J. Number Theory 77 (1999) 274–287) observe that Li's coefficients are values of Weil's
quadratic form. With `P_n(t) = Σ_{j<n} C(n, j+1) tʲ/j!` and `g_n(x) = P_n(log x)` on `(0, 1)` (`liTest`):

* `mellin_liTest`: `ĝ_n(s) = ∫_0^1 g_n(x) x^{s−1} dx = 1 − (1 − 1/s)ⁿ` for `Re s > 0` (via `x = e^{−t}` and the
  moments `∫_0^∞ tᵏ e^{−st} dt = k!/s^{k+1}`, `integral_pow_mul_cexp`);
* `bombieriSum_liTest`: `Σ_ρ m_ρ ĝ_n(ρ) conj ĝ_n(1 − conj ρ) = 2 λ_n`, with `λ_n = Li.liCoeff n`. The key identity is
  `(1 − 1/ρ)(1 − 1/(1 − ρ)) = 1`, so `ĝ_n(ρ) ĝ_n(1 − ρ) = ĝ_n(ρ) + ĝ_n(1 − ρ)` (`li_mul_eq_add`); the sum converges
  absolutely (`summable_liSummand`), is real by the Hermitian symmetry of Weil's form (`W_swap`), and its real part is
  `λ_n` twice, once directly and once after reindexing by `ρ ↦ 1 − conj ρ`.
* `riemannHypothesis_iff_bombieriSum_liTest_nonneg`: Li's criterion in this form.

The `g_n` are discontinuous at `x = 1`, so they are outside the class of `riemannHypothesis_iff_bombieri`, and no
explicit formula is used here: `bombieriSum` is the zero side of the form.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate ComplexOrder ContDiff

namespace LeanClassics.Weil

open Zeta23 Zeta23.EF

/-! ### Moments `∫_0^∞ tᵏ e^{−st} dt = k!/s^{k+1}` -/

lemma integrableOn_pow_mul_cexp (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-s * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := s.re)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hs
  refine Integrable.mono' h
    (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k * cexp (-s * t)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [norm_mul, norm_cexp_neg_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
    Real.rpow_natCast, Real.rpow_one]

theorem integral_pow_mul_cexp (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-s * t) = (k.factorial : ℂ) / s ^ (k + 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl _ hs
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simpa [neg_div, div_neg] using this
  | succ k ih =>
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := fun x _ => by
      simpa using ((hasDerivAt_id (x : ℂ)).pow (k + 1)).comp_ofReal
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -cexp (-s * t) / s) (cexp (-s * x)) x :=
      fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => cexp (-s * t)) (cexp (-s * x) * (-s)) x := by
          simpa using ((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.comp_ofReal
        exact (h1.neg.div_const s).congr_deriv (by field_simp)
    have hIBP := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
      (by simpa [Pi.mul_def] using integrableOn_pow_mul_cexp (k + 1) hs)
      (by
        have := (integrableOn_pow_mul_cexp k hs).const_mul (-((k + 1 : ℕ) : ℂ) / s)
        refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
        simp only [Pi.mul_apply]; field_simp)
      (a' := 0) (b' := 0) ?_ ?_
    · rw [hIBP]
      have e : ∫ x in Ioi (0 : ℝ), ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * (-cexp (-s * x) / s)
          = (-((k + 1 : ℕ) : ℂ) / s) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ k * cexp (-s * x) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; field_simp
      rw [e, ih, Nat.factorial_succ]; push_cast; field_simp; ring
    · have hc : Continuous (fun t : ℝ => (t : ℂ) ^ (k + 1) * (-cexp (-s * t) / s)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Pi.mul_def] using this
    · have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) s.re hs
      refine squeeze_zero_norm' ?_ (hlim.div_const ‖s‖ |>.trans (by simp))
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_cexp_neg_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht.le, ← Real.rpow_natCast]
      rw [mul_div_assoc]

/-! ### The Bombieri–Lagarias test functions -/

/-- `P_n(t) = Σ_{j<n} C(n, j+1) tʲ/j!`. -/
def liPoly (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ((n.choose (j + 1) : ℕ) : ℂ) * (t : ℂ) ^ j / (j.factorial : ℂ)

/-- `g_n(x) = P_n(log x)` on `(0, 1)`, `0` elsewhere. -/
def liTest (n : ℕ) : ℝ → ℂ := (Ioo 0 1).indicator fun x => liPoly n (Real.log x)

lemma binom_sum_eq (n : ℕ) {s : ℂ} (hs0 : s ≠ 0) :
    ∑ j ∈ Finset.range n, ((n.choose (j + 1) : ℕ) : ℂ) * (-1) ^ j / s ^ (j + 1) = 1 - (1 - 1 / s) ^ n := by
  have h := add_pow (-1 / s) (1 : ℂ) n
  rw [Finset.sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [show (1 : ℂ) - 1 / s = -1 / s + 1 by ring, h]
  rw [show (1 : ℂ) - (∑ j ∈ Finset.range n, (-1 / s) ^ (j + 1) * ((n.choose (j + 1) : ℕ) : ℂ) + 1)
      = ∑ j ∈ Finset.range n, -((-1 / s) ^ (j + 1) * ((n.choose (j + 1) : ℕ) : ℂ)) by
    rw [Finset.sum_neg_distrib]; ring]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_pow, pow_succ]; field_simp; ring

lemma integral_liPoly_neg (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), liPoly n (-t) * cexp (-s * t) = 1 - (1 - 1 / s) ^ n := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl _ hs
  have e : (fun t : ℝ => liPoly n (-t) * cexp (-s * t)) = fun t : ℝ => ∑ j ∈ Finset.range n,
      ((n.choose (j + 1) : ℕ) : ℂ) * (-1) ^ j / (j.factorial : ℂ) * ((t : ℂ) ^ j * cexp (-s * t)) := by
    funext t; unfold liPoly; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [neg_pow]; ring
  rw [e, integral_finsetSum _ fun j _ => (integrableOn_pow_mul_cexp j hs).const_mul _, ← binom_sum_eq n hs0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_pow_mul_cexp j hs]
  have : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  field_simp

/-- **Mellin transform of `g_n`**: `ĝ_n(s) = 1 − (1 − 1/s)ⁿ` for `Re s > 0`. -/
theorem mellin_liTest (n : ℕ) {s : ℂ} (hs : 0 < s.re) : mellin (liTest n) s = 1 - (1 - 1 / s) ^ n := by
  rw [mellin_eq_paperFT, ← integral_liPoly_neg n hs]
  unfold paperFT
  have hpt : ∀ u : ℝ, toAdd (liTest n) u * cexp (I * gammaOf s * u)
      = (Iio 0).indicator (fun u : ℝ => liPoly n u * cexp (s * u)) u := by
    intro u
    unfold toAdd liTest
    rw [I_mul_gammaOf]
    by_cases hu : u < 0
    · have hm : Real.exp u ∈ Ioo 0 1 := ⟨Real.exp_pos u, Real.exp_lt_one_iff.2 hu⟩
      rw [indicator_of_mem hm, indicator_of_mem (show u ∈ Iio 0 from hu), Real.log_exp,
        ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · have hm : Real.exp u ∉ Ioo 0 1 := fun h => hu (Real.exp_lt_one_iff.1 h.2)
      rw [indicator_of_notMem hm, zero_mul, zero_mul]
      rw [indicator_of_notMem (show u ∉ Iio 0 from hu)]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio]
  have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun u : ℝ => liPoly n u * cexp (s * u))
  rw [neg_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [ofReal_neg, mul_neg, neg_mul]

/-! ### Bombieri's sum at `g_n` is `2 λ_n` -/

lemma norm_one_sub_one_sub_pow_le (u : ℂ) (n : ℕ) :
    ‖1 - (1 - u) ^ n‖ ≤ n * ‖u‖ * (1 + ‖u‖) ^ n := by
  have h := geom_sum_mul (1 - u) n
  rw [show (1 : ℂ) - (1 - u) ^ n = u * ∑ i ∈ Finset.range n, (1 - u) ^ i by linear_combination h,
    norm_mul, mul_comm (n : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i ∈ Finset.range n, ‖(1 - u) ^ i‖ ≤ (1 + ‖u‖) ^ n := fun i hi => by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [norm_one])) i).trans ?_
    exact pow_le_pow_right₀ (by linarith [norm_nonneg u]) (Finset.mem_range.1 hi).le
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma li_mul_eq_add (n : ℕ) {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    (1 - (1 - 1 / ρ) ^ n) * (1 - (1 - 1 / (1 - ρ)) ^ n) = (1 - (1 - 1 / ρ) ^ n) + (1 - (1 - 1 / (1 - ρ)) ^ n) := by
  have h1' : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hab : (1 - 1 / ρ) * (1 - 1 / (1 - ρ)) = 1 := by field_simp; ring
  have hp : (1 - 1 / ρ) ^ n * (1 - 1 / (1 - ρ)) ^ n = 1 := by rw [← mul_pow, hab, one_pow]
  linear_combination hp

lemma term_conj (n : ℕ) (z : ℂ) : Li.term n (conj z) = Li.term n z := by
  unfold Li.term
  rw [show (1 : ℂ) - (1 - 1 / conj z) ^ n = conj (1 - (1 - 1 / z) ^ n) by simp [map_sub, map_pow],
    Complex.conj_re]

lemma mem_strip (ρ : Z.carrier) : riemannZeta ρ = 0 ∧ 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 := ρ.2

/-- The summand of Bombieri's sum at `g_n`. -/
lemma liSummand_eq (n : ℕ) (ρ : Z.carrier) :
    (Z.mult ρ : ℂ) * mellin (liTest n) ρ * conj (mellin (liTest n) (1 - conj (ρ : ℂ)))
      = (Z.mult ρ : ℂ) * ((1 - (1 - 1 / (ρ : ℂ)) ^ n) * (1 - (1 - 1 / (1 - (ρ : ℂ))) ^ n)) := by
  obtain ⟨-, h0, h1⟩ := mem_strip ρ
  have h1' : 0 < (1 - conj (ρ : ℂ)).re := by simp; linarith
  rw [mellin_liTest n h0, mellin_liTest n h1', mul_assoc]
  congr 2
  simp [map_sub, map_pow]

theorem summable_liSummand (n : ℕ) : Summable fun ρ : Z.carrier =>
    (Z.mult ρ : ℂ) * mellin (liTest n) ρ * conj (mellin (liTest n) (1 - conj (ρ : ℂ))) := by
  have hS : Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) / Complex.normSq ρ) := Li.summable_mult_div_normSq
  refine (hS.mul_left (2 * ((n : ℝ) * 2 ^ n) ^ 2)).of_norm_bounded_eventually ?_
  have hfin : {ρ : Z.carrier | ‖(ρ : ℂ)‖ < 2}.Finite := Li.finite_norm_lt 2
  filter_upwards [hfin.compl_mem_cofinite] with ρ hρ
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hρ
  rw [liSummand_eq, norm_mul, norm_mul, Complex.norm_natCast]
  have hr : 0 < ‖(ρ : ℂ)‖ := by linarith
  have hu : ‖1 / (ρ : ℂ)‖ ≤ 1 / ‖(ρ : ℂ)‖ := by rw [norm_div, norm_one]
  have hr1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖1 - (ρ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ : ℂ) 1; rw [norm_one, norm_sub_rev] at this; linarith
  have hv : ‖1 / (1 - (ρ : ℂ))‖ ≤ 2 / ‖(ρ : ℂ)‖ := by
    rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) hr]; linarith
  have hu1 : ‖1 / (ρ : ℂ)‖ ≤ 1 := hu.trans (by rw [div_le_one hr]; linarith)
  have hv1 : ‖1 / (1 - (ρ : ℂ))‖ ≤ 1 := hv.trans (by rw [div_le_one hr]; linarith)
  have hA := norm_one_sub_one_sub_pow_le (1 / (ρ : ℂ)) n
  have hB := norm_one_sub_one_sub_pow_le (1 / (1 - (ρ : ℂ))) n
  have hp1 : (1 + ‖1 / (ρ : ℂ)‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have hp2 : (1 + ‖1 / (1 - (ρ : ℂ))‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have hA' : ‖1 - (1 - 1 / (ρ : ℂ)) ^ n‖ ≤ n * 2 ^ n * (1 / ‖(ρ : ℂ)‖) := by
    refine hA.trans ?_
    calc (n : ℝ) * ‖1 / (ρ : ℂ)‖ * (1 + ‖1 / (ρ : ℂ)‖) ^ n ≤ n * (1 / ‖(ρ : ℂ)‖) * 2 ^ n := by gcongr
      _ = _ := by ring
  have hB' : ‖1 - (1 - 1 / (1 - (ρ : ℂ))) ^ n‖ ≤ n * 2 ^ n * (2 / ‖(ρ : ℂ)‖) := by
    refine hB.trans ?_
    calc (n : ℝ) * ‖1 / (1 - (ρ : ℂ))‖ * (1 + ‖1 / (1 - (ρ : ℂ))‖) ^ n ≤ n * (2 / ‖(ρ : ℂ)‖) * 2 ^ n := by
          gcongr
      _ = _ := by ring
  have hm : (0 : ℝ) ≤ (Z.mult ρ : ℝ) := Nat.cast_nonneg _
  calc (Z.mult ρ : ℝ) * (‖1 - (1 - 1 / (ρ : ℂ)) ^ n‖ * ‖1 - (1 - 1 / (1 - (ρ : ℂ))) ^ n‖)
      ≤ (Z.mult ρ : ℝ) * ((n * 2 ^ n * (1 / ‖(ρ : ℂ)‖)) * (n * 2 ^ n * (2 / ‖(ρ : ℂ)‖))) := by
        gcongr
    _ = 2 * ((n : ℝ) * 2 ^ n) ^ 2 * ((Z.mult ρ : ℝ) / Complex.normSq ρ) := by
        rw [Complex.normSq_eq_norm_sq]; field_simp

/-- **Li's coefficients as Weil's form (Bombieri–Lagarias)**: with `g_n(x) = P_n(log x)` on `(0, 1)`,
`P_n(t) = Σ_{j<n} C(n, j+1) tʲ/j!`, Bombieri's sum `Σ_ρ m_ρ ĝ_n(ρ) conj ĝ_n(1 − conj ρ)` equals `2 λ_n`. -/
theorem bombieriSum_liTest (n : ℕ) : bombieriSum (liTest n) = 2 * (Li.liCoeff n : ℂ) := by
  have hreal : bombieriSum (liTest n) = conj (bombieriSum (liTest n)) := by
    rw [bombieriSum_eq_W]; exact W_swap _ _
  have him : (bombieriSum (liTest n)).im = 0 := Complex.conj_eq_iff_im.1 hreal.symm
  have hsum := summable_liSummand n
  have hre_pt : ∀ ρ : Z.carrier,
      ((Z.mult ρ : ℂ) * mellin (liTest n) ρ * conj (mellin (liTest n) (1 - conj (ρ : ℂ)))).re
        = (Z.mult ρ : ℝ) * Li.term n ρ + (Z.mult ρ : ℝ) * Li.term n (1 - conj (ρ : ℂ)) := by
    intro ρ
    obtain ⟨-, h0, h1⟩ := mem_strip ρ
    have hne0 : (ρ : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at h0; exact lt_irrefl _ h0
    have hne1 : (ρ : ℂ) ≠ 1 := fun h => by rw [h, one_re] at h1; exact lt_irrefl _ h1
    rw [liSummand_eq, li_mul_eq_add n hne0 hne1, mul_add, add_re, ← ofReal_natCast, re_ofReal_mul, re_ofReal_mul]
    rw [show (1 : ℂ) - conj (ρ : ℂ) = conj (1 - (ρ : ℂ)) by simp, term_conj]
    rfl
  have hL : Summable fun ρ : Z.carrier => (Z.mult ρ : ℝ) * Li.term n ρ := Li.summable_li n
  have hR : (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * Li.term n (1 - conj (ρ : ℂ)))
      = (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * Li.term n ρ) ∘ reflectPerm := by
    funext ρ
    have hc : ((reflectPerm ρ : Z.carrier) : ℂ) = reflect ρ := rfl
    rw [Function.comp_apply, hc, Z.mult_reflect ρ ρ.2]; rfl
  have hRe : (bombieriSum (liTest n)).re = 2 * Li.liCoeff n := by
    unfold bombieriSum
    rw [Complex.re_tsum hsum]
    simp_rw [hre_pt]
    rw [Summable.tsum_add hL (by rw [hR]; exact (reflectPerm.summable_iff).2 hL), hR]
    have he := reflectPerm.tsum_eq (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * Li.term n ρ)
    rw [Function.comp_def, he, two_mul]; rfl
  apply Complex.ext
  · rw [hRe]; simp
  · rw [him]; simp

/-- **Li's criterion as positivity of Bombieri's form on the test functions `g_n`**: RH holds iff
`Σ_ρ m_ρ ĝ_n(ρ) conj ĝ_n(1 − conj ρ) ≥ 0` for every `n ≥ 1`. (The `g_n` are not smooth, so this is not an
instance of `riemannHypothesis_iff_bombieri`; it is Li's criterion rewritten through `bombieriSum_liTest`.) -/
theorem riemannHypothesis_iff_bombieriSum_liTest_nonneg :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ bombieriSum (liTest n) := by
  rw [Li.riemannHypothesis_iff_liCoeff_nonneg]
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  rw [bombieriSum_liTest, show (2 : ℂ) * (Li.liCoeff n : ℂ) = ((2 * Li.liCoeff n : ℝ) : ℂ) by push_cast; ring,
    Complex.zero_le_real]
  constructor <;> intro h <;> linarith

end LeanClassics.Weil
