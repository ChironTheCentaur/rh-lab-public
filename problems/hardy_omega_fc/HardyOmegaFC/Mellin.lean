import HardyOmegaFC.Divisor
import LeanClassics.ZetaFourthMoment
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Rung D1, part 1: the Mellin transform of the divisor error on `Re s > 1`

`mellin_divisorError_of_one_lt`: for `Re s > 1`,
`∫_{x > 1} Δ(x) x^{−s−1} dx = ζ(s)²/s − 1/(s−1)² − (2γ−1)/(s−1)`, where `Δ = divisorError` (FC's definition).

Proof. Abel summation in Mathlib's form (`LSeries_eq_mul_integral_of_nonneg`) with `f = d = σ₀`, using
`ζ(s)² = Σ d(n) n^{−s}` (`LeanClassics.ZetaFourthMoment.sq_zeta_eq`) and the partial-sum bound
`Σ_{k ≤ n} d(k) ≤ ζ(r)² n^r` for every `r > 1` (`d(k) ≤ d(k) (n/k)^r`). The two elementary integrals are
`∫_{x>1} x · x^{−s−1} = 1/(s−1)` (`integral_Ioi_cpow_of_lt`) and `∫_{x>1} x log x · x^{−s−1} = 1/(s−1)²`
(fundamental theorem of calculus with `F(x) = −log x · x^{1−s}/(s−1) − x^{1−s}/(s−1)²`).
-/

open Filter Asymptotics Real Complex MeasureTheory Set Topology ArithmeticFunction LSeries
open scoped ArithmeticFunction.sigma

noncomputable section

namespace DirichletDivisorProblem.HardyD1

/-- The Mellin-type transform `G(s) = ∫_{x > 1} Δ(x) x^{−(s+1)} dx` of FC's divisor error. -/
def G (s : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (divisorError x : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- The polar part `1/(s−1)² + (2γ−1)/(s−1)` of `ζ(s)²/s` at `s = 1`. -/
def P (s : ℂ) : ℂ := 1 / (s - 1) ^ 2 + (2 * eulerMascheroniConstant - 1) / (s - 1)

lemma divisorSummatory_eq_sum (x : ℝ) :
    divisorSummatory x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((σ 0 k : ℕ) : ℝ) := by
  simp only [divisorSummatory, sigma_zero_apply]

lemma measurable_divisorSummatory : Measurable divisorSummatory := by
  have : divisorSummatory = (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (k.divisors.card : ℝ)) ∘ Nat.floor := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma measurable_divisorError : Measurable divisorError := by
  unfold divisorError
  exact (measurable_divisorSummatory.sub (measurable_id.mul Real.measurable_log)).sub
    (measurable_const.mul measurable_id)

/-- `Σ_{k ≤ n} d(k) ≤ C n^r` for `r > 1`. -/
lemma sum_sigma_zero_le {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((σ 0 k : ℕ) : ℝ) ≤ C * (n : ℝ) ^ r := by
  set f : ℕ → ℂ := fun n => ((σ 0 n : ℕ) : ℂ)
  have hS : Summable fun k => ‖term f (r : ℂ) k‖ :=
    (LeanClassics.ZetaFourthMoment.sq_zeta_eq (s := (r : ℂ)) (by simpa using hr)).2.norm
  refine ⟨∑' k, ‖term f (r : ℂ) k‖, tsum_nonneg fun _ => norm_nonneg _, fun n => ?_⟩
  have hk : ∀ k ∈ Finset.Icc 1 n,
      ((σ 0 k : ℕ) : ℝ) ≤ (n : ℝ) ^ r * ‖term f (r : ℂ) k‖ := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hk0 : k ≠ 0 := by omega
    have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    rw [norm_term_eq, ite_eq_right hk0, Complex.ofReal_re]
    simp only [f, Complex.norm_natCast]
    rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hkpos r), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hkpos.le (Nat.cast_le.mpr hkn) (by linarith)) (Nat.cast_nonneg _)
  calc ∑ k ∈ Finset.Icc 1 n, ((σ 0 k : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 n, (n : ℝ) ^ r * ‖term f (r : ℂ) k‖ := Finset.sum_le_sum hk
    _ = (n : ℝ) ^ r * ∑ k ∈ Finset.Icc 1 n, ‖term f (r : ℂ) k‖ := by rw [Finset.mul_sum]
    _ ≤ (n : ℝ) ^ r * ∑' k, ‖term f (r : ℂ) k‖ :=
        mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ fun k _ => norm_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

/-- Abel summation: `∫_{x>1} D(x) x^{−s−1} dx = ζ(s)²/s` for `Re s > 1`. -/
lemma integral_divisorSummatory {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Ioi (1 : ℝ), (divisorSummatory x : ℂ) * (x : ℂ) ^ (-(s + 1)) = riemannZeta s ^ 2 / s := by
  set r : ℝ := (1 + s.re) / 2
  have hr1 : 1 < r := by simp only [r]; linarith
  have hrs : r < s.re := by simp only [r]; linarith
  obtain ⟨C, hC0, hC⟩ := sum_sigma_zero_le hr1
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ((σ 0 k : ℕ) : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
    refine IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    exact hC n
  have h := LSeries_eq_mul_integral_of_nonneg (fun n => ((σ 0 n : ℕ) : ℝ)) (by linarith) hrs hO
    (fun n => Nat.cast_nonneg _)
  have hz := (LeanClassics.ZetaFourthMoment.sq_zeta_eq hs).1
  have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; simp at hs; linarith
  simp only [Complex.ofReal_natCast] at h
  rw [hz] at h
  rw [h, mul_div_cancel_left₀ _ hs0]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [divisorSummatory_eq_sum]
  push_cast
  rfl

lemma cpow_mul_self {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  conv_lhs => arg 1; rw [← Complex.cpow_one (x : ℂ)]
  rw [← Complex.cpow_add _ _ hx0]
  ring_nf

/-- `∫_{x>1} x · x^{−s−1} dx = 1/(s−1)` for `Re s > 1`. -/
lemma integral_id_cpow {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => cpow_mul_self (zero_lt_one.trans hx) s,
    integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
  have : -s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  simp only [Complex.ofReal_one, Complex.one_cpow]
  rw [div_eq_div_iff this hs1]
  ring

lemma integrableOn_id_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine (integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) zero_lt_one).congr_fun
    (fun x hx => (cpow_mul_self (zero_lt_one.trans hx) s).symm) measurableSet_Ioi

lemma norm_log_mul_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(Real.log x : ℂ) * (x : ℂ) ^ (-s)‖ = |Real.log x| * x ^ (-s.re) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma integrableOn_log_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ) ^ (-s)) (Ioi 1) := by
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hint : IntegrableOn (fun x : ℝ => δ⁻¹ * x ^ (δ - s.re)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by simp only [δ]; linarith) zero_lt_one).const_mul _
  refine hint.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := zero_lt_one.trans hx
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log hx0.ne'))).mul ?_
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by exact_mod_cast hx0.ne')))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_log_mul_cpow hx0, abs_of_nonneg (Real.log_nonneg (le_of_lt hx))]
    have hl := Real.log_le_rpow_div hx0.le hδ
    calc Real.log x * x ^ (-s.re) ≤ x ^ δ / δ * x ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
      _ = δ⁻¹ * x ^ (δ - s.re) := by
          rw [sub_eq_add_neg, Real.rpow_add hx0]; ring

/-- `∫_{x>1} log x · x^{−s} dx = 1/(s−1)²` for `Re s > 1`. -/
lemma integral_log_cpow {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Ioi (1 : ℝ), (Real.log x : ℂ) * (x : ℂ) ^ (-s) = 1 / (s - 1) ^ 2 := by
  set a : ℂ := s - 1
  have ha : a ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [a] at this; linarith
  have hare : 0 < a.re := by simp [a]; linarith
  set F : ℝ → ℂ := fun x => -((Real.log x : ℂ) * (x : ℂ) ^ (-a)) / a - (x : ℂ) ^ (-a) / a ^ 2
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt F ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-a)) (-a * (x : ℂ) ^ (-a - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx0.ne' (neg_ne_zero.mpr ha)
    have h2 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x : ℂ)⁻¹) x := by
      have := (Real.hasDerivAt_log hx0.ne').ofReal_comp
      simpa using this
    have h3 : HasDerivAt F _ x := ((h2.mul h1).neg.div_const a).sub (h1.div_const (a ^ 2))
    refine h3.congr_deriv ?_
    have e1 : (x : ℂ) ^ (-a - 1) = (x : ℂ) ^ (-s) := by congr 1; simp only [a]; ring
    have e2 : (x : ℂ) ^ (-a) = (x : ℂ) * (x : ℂ) ^ (-s) := by
      rw [← e1]
      conv_rhs => arg 1; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hxc]; ring_nf
    rw [e1, e2]
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => (x : ℂ) ^ (-a)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_rpow_neg_atTop hare).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    have hlog : Tendsto (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ) ^ (-a)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := (isLittleO_log_rpow_atTop hare).tendsto_div_nhds_zero
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [norm_log_mul_cpow hx0, abs_of_nonneg (Real.log_nonneg hx.le), Real.rpow_neg hx0.le,
        div_eq_mul_inv]
    have := ((hlog.neg.div_const a).sub (hpow.div_const (a ^ 2)))
    simp only [neg_zero, zero_div, sub_zero] at this
    exact this
  have hcont : ContinuousWithinAt F (Ici 1) 1 := by
    have : ∃ f', HasDerivAt F f' 1 := by
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-a)) (-a * ((1 : ℝ) : ℂ) ^ (-a - 1)) 1 :=
        hasDerivAt_ofReal_cpow_const one_ne_zero (neg_ne_zero.mpr ha)
      have h2 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) (((1 : ℝ) : ℂ)⁻¹) 1 := by
        have := (Real.hasDerivAt_log one_ne_zero).ofReal_comp
        simpa using this
      exact ⟨_, ((h2.mul h1).neg.div_const a).sub (h1.div_const (a ^ 2))⟩
    exact this.choose_spec.continuousAt.continuousWithinAt
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrableOn_log_cpow hs) hlim
  rw [this]
  simp only [F, Complex.ofReal_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_mul, zero_div,
    Complex.one_cpow, zero_sub, sub_neg_eq_add, zero_add, a]

lemma log_mul_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x * Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (Real.log x : ℂ) * (x : ℂ) ^ (-s) := by
  rw [mul_comm (x : ℂ), mul_assoc, cpow_mul_self hx]

/-- `∫_{x>1} D(x) x^{−s−1}` is absolutely convergent for `Re s > 1`. -/
lemma integrableOn_divisorSummatory {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (divisorSummatory x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  set r : ℝ := (1 + s.re) / 2
  have hr1 : 1 < r := by simp only [r]; linarith
  obtain ⟨C, hC0, hC⟩ := sum_sigma_zero_le hr1
  have hint : IntegrableOn (fun x : ℝ => C * x ^ (r - s.re - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by simp only [r]; linarith) zero_lt_one).const_mul _
  refine hint.mono' ?_ ?_
  · refine ((Complex.measurable_ofReal.comp measurable_divisorSummatory).mul ?_).aestronglyMeasurable
    exact (Complex.measurable_ofReal).pow_const _
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hD : ‖divisorSummatory x‖ ≤ C * x ^ r := by
      rw [divisorSummatory_eq_sum, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
      refine (hC _).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx0.le) (by linarith)) hC0
    calc ‖divisorSummatory x‖ * x ^ (-(s + 1)).re ≤ C * x ^ r * x ^ (-(s + 1)).re :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = C * x ^ (r - s.re - 1) := by
          rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; simp; ring

/-- **Item 1.** For `Re s > 1`, `G(s) = ζ(s)²/s − 1/(s−1)² − (2γ−1)/(s−1)`. -/
theorem mellin_divisorError_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    G s = riemannZeta s ^ 2 / s - P s := by
  have hD := integrableOn_divisorSummatory hs
  have hL : IntegrableOn (fun x : ℝ => (x * Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    (integrableOn_log_cpow hs).congr_fun
      (fun x hx => (log_mul_cpow (zero_lt_one.trans hx) s).symm) measurableSet_Ioi
  have hI := integrableOn_id_cpow hs
  have hsplit : ∀ x : ℝ, (divisorError x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      (divisorSummatory x : ℂ) * (x : ℂ) ^ (-(s + 1)) - (x * Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1))
        - (2 * eulerMascheroniConstant - 1 : ℂ) * ((x : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    intro x; simp only [divisorError]; push_cast; ring
  have hDL : IntegrableOn (fun x : ℝ => (divisorSummatory x : ℂ) * (x : ℂ) ^ (-(s + 1)) -
      (x * Real.log x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := hD.sub hL
  have hI' : IntegrableOn (fun x : ℝ => (2 * eulerMascheroniConstant - 1 : ℂ) *
      ((x : ℂ) * (x : ℂ) ^ (-(s + 1)))) (Ioi 1) := hI.const_mul _
  unfold G
  simp_rw [hsplit]
  rw [integral_sub hDL hI', integral_sub hD hL, integral_const_mul,
    integral_divisorSummatory hs, integral_id_cpow hs,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => log_mul_cpow (zero_lt_one.trans hx) s,
    integral_log_cpow hs]
  simp only [P]
  ring

end DirichletDivisorProblem.HardyD1
