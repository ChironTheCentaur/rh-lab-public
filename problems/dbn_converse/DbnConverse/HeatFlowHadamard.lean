/-
**Heat-flow rung D3a: `H_t` has order at most 3/2, so it has a genus-one Hadamard product.**

`H_t(z) = ∫_0^∞ e^{tu²}Φ(u)cos(zu) du`, and `|Φ(u)| ≤ 480 exp(−(π/2)e^{4u})` (`DeBruijnNewman.abs_Φ_le_of_nonneg`). The
doubly-exponential decay beats both `e^{tu²}` and `e^{|Im z| u}`:

* `growth_H`: `‖H_t(z)‖ ≤ A_t · exp((1 + ‖z‖)^{3/2})`, with `A_t = 480 e^{(|t|+1)²/16}`.
  The split is `|Im z|·u ≤ (1+‖z‖)^{3/2}` when `u ≤ √(1+‖z‖)`, and `|Im z|·u ≤ u³ ≤ (π/4)e^{4u}` otherwise.
* `entireOfOrderAtMost_H`: `H_t` is entire of order at most 3/2 in PNT+'s sense (`Complex.Hadamard.EntireOfOrderAtMost`).
  (The true order is 1; 3/2 is all the genus-one product needs, since `⌊3/2⌋ = 1`.)
* `hadamard_H`: PNT+'s `hadamard_factorization_of_order` (sorry-free) for `H_t`: there is a polynomial `P` of degree
  at most 1 with `H_t(z) = e^{P(z)} · ∏ E₁(z/z_k)` over the zeros `z_k` of `H_t` with multiplicity (`H_t(0) ≠ 0`, so
  there is no `z^m` factor).
* `logDeriv_H_eq`: away from the zeros, `H_t'/H_t(z) = P' + ∑_k (1/(z − z_k) + 1/z_k)` (PNT+
  `logDeriv_divisorCanonicalProduct_one_eq_tsum`).

This is the first rung of D3 (): D3b uses the evenness `H_t(−z) = H_t(z)` and the reflection
`H_t(z̄) = conj H_t(z)` to remove `P'` and the compensators, and evaluates `H''/H'` at a simple zero; D3c regroups into
HB's `−1/h − 2S'` and discharges the velocity clause of `TopZeroKernel`.
-/
import DbnConverse.HeatFlowZeroMotion
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber

open Real MeasureTheory Set Filter Topology DeBruijnNewman Complex.Hadamard

noncomputable section

namespace DbnConverse.HeatFlow.Hadamard

/-! ### Growth of `H_t` -/

/-- `u³ ≤ (π/4) e^{4u}` for `u ≥ 0`. -/
lemma cube_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 ≤ π / 4 * Real.exp (4 * u) := by
  have h := pow_div_factorial_le_exp (4 * u) (by positivity) 3
  have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h
  have := pi_gt_three
  have hu3 : 0 ≤ u ^ 3 := by positivity
  nlinarith

/-- `16 u⁴ ≤ (π/4) e^{4u}` fails for small `u`; we use `7 u⁴ ≤ (π/4) e^{4u}` instead. -/
lemma seven_pow_four_le_exp {u : ℝ} (hu : 0 ≤ u) : 7 * u ^ 4 ≤ π / 4 * Real.exp (4 * u) := by
  have h := pow_div_factorial_le_exp (4 * u) (by positivity) 4
  have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have := pi_gt_three
  have hu4 : 0 ≤ u ^ 4 := by positivity
  nlinarith

/-- `(t+1)u² − 7u⁴ ≤ (|t|+1)²/16`. -/
lemma quad_le (t u : ℝ) : (t + 1) * u ^ 2 - 7 * u ^ 4 ≤ (|t| + 1) ^ 2 / 16 := by
  have ht : t + 1 ≤ |t| + 1 := by linarith [le_abs_self t]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith [sq_nonneg (4 * u ^ 2 - (|t| + 1) / 2), mul_le_mul_of_nonneg_right ht hu2]

/-- `K u ≤ (1+K)√(1+K) + (π/4)e^{4u}` for `K, u ≥ 0`. -/
lemma lin_le {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) :
    K * u ≤ (1 + K) * Real.sqrt (1 + K) + π / 4 * Real.exp (4 * u) := by
  have he : 0 ≤ π / 4 * Real.exp (4 * u) := by positivity
  have hs : 0 ≤ Real.sqrt (1 + K) := Real.sqrt_nonneg _
  rcases le_or_gt u (Real.sqrt (1 + K)) with h | h
  · have : K * u ≤ (1 + K) * Real.sqrt (1 + K) :=
      mul_le_mul (by linarith) h hu (by linarith)
    linarith
  · have hsq : 1 + K < u ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 1 + K by linarith)
      nlinarith
    have : K * u ≤ u ^ 3 := by nlinarith
    have := cube_le_exp hu
    nlinarith [mul_nonneg (add_nonneg zero_le_one hK) hs]

/-- **Pointwise bound.** For `u ≥ 0`: `e^{tu²}|Φ(u)| e^{Ku} ≤ 480 e^{(|t|+1)²/16} e^{(1+K)√(1+K)} e^{−u²}`. -/
lemma integrand_le (t : ℝ) {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) :
    Real.exp (t * u ^ 2) * |Φ u| * Real.exp (K * u) ≤
      480 * Real.exp ((|t| + 1) ^ 2 / 16) * Real.exp ((1 + K) * Real.sqrt (1 + K)) * Real.exp (-u ^ 2) := by
  have h1 := abs_Φ_le_of_nonneg hu
  have h7 := seven_pow_four_le_exp hu
  have hq := quad_le t u
  have hl := lin_le hK hu
  calc Real.exp (t * u ^ 2) * |Φ u| * Real.exp (K * u)
      ≤ Real.exp (t * u ^ 2) * (480 * Real.exp (-(π * Real.exp (4 * u)) / 2)) * Real.exp (K * u) := by
        gcongr
    _ = 480 * Real.exp (t * u ^ 2 + K * u - π * Real.exp (4 * u) / 2) := by
        rw [Real.exp_sub, Real.exp_add, neg_div, Real.exp_neg]; field_simp
    _ ≤ 480 * Real.exp ((|t| + 1) ^ 2 / 16 + (1 + K) * Real.sqrt (1 + K) + -u ^ 2) := by
        gcongr
        nlinarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

lemma integral_exp_neg_sq_le : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) ≤ 1 := by
  have h := integral_gaussian_Ioi 1
  simp only [div_one] at h
  rw [show (fun u : ℝ => Real.exp (-u ^ 2)) = fun u => Real.exp (-(1 : ℝ) * u ^ 2) by
    funext u; ring_nf]
  rw [h]
  have := Real.sqrt_le_sqrt (show π ≤ 4 by linarith [pi_lt_four])
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at this
  linarith

/-- **Growth of `H_t`.** `‖H_t(z)‖ ≤ 480 e^{(|t|+1)²/16} · e^{(1+‖z‖)√(1+‖z‖)}`. -/
theorem growth_H (t : ℝ) (z : ℂ) :
    ‖H t z‖ ≤ 480 * Real.exp ((|t| + 1) ^ 2 / 16) * Real.exp ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖)) := by
  set K := ‖z‖
  set A := 480 * Real.exp ((|t| + 1) ^ 2 / 16) * Real.exp ((1 + K) * Real.sqrt (1 + K))
  have hK : 0 ≤ K := norm_nonneg z
  have hb : ∀ u ∈ Ioi (0 : ℝ), ‖((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
      A * Real.exp (-u ^ 2) := by
    intro u hu
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc := norm_cos_le (z * u)
    rw [abs_im_mul_ofReal, abs_of_nonneg hu0] at hc
    have hc' : ‖Complex.cos (z * u)‖ ≤ Real.exp (K * u) :=
      hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) hu0))
    calc Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z * u)‖
        ≤ Real.exp (t * u ^ 2) * |Φ u| * Real.exp (K * u) := by gcongr
      _ ≤ A * Real.exp (-u ^ 2) := integrand_le t hK hu0
  have hint : IntegrableOn (fun u : ℝ => A * Real.exp (-u ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq one_pos).const_mul A
    refine (this.congr (ae_of_all _ fun u => ?_)).integrableOn
    simp
  have hA : 0 ≤ A := by positivity
  calc ‖H t z‖ = ‖∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ := rfl
    _ ≤ ∫ u in Ioi (0 : ℝ), A * Real.exp (-u ^ 2) :=
        norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi hb)
    _ = A * ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) := integral_const_mul _ _
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left integral_exp_neg_sq_le hA
    _ = A := mul_one A

/-- `(1+x)√(1+x) = (1+x)^{3/2}`. -/
lemma mul_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) : (1 + x) * Real.sqrt (1 + x) = (1 + x) ^ ((3 : ℝ) / 2) := by
  have h0 : 0 < 1 + x := by linarith
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one]

/-- **`H_t` is entire of order at most 3/2** (PNT+'s `EntireOfOrderAtMost`). -/
theorem entireOfOrderAtMost_H (t : ℝ) : EntireOfOrderAtMost (3 / 2) (H t) := by
  refine ⟨differentiable_H t, fun ε hε => ?_⟩
  set A := 480 * Real.exp ((|t| + 1) ^ 2 / 16)
  have hA1 : 1 ≤ A := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ (|t| + 1) ^ 2 / 16 by positivity)
    unfold A; nlinarith
  refine ⟨1 + Real.log A, by have := Real.log_nonneg hA1; linarith, fun z => ?_⟩
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hx1 : 1 ≤ 1 + ‖z‖ := by linarith
  set x := (1 + ‖z‖) ^ ((3 : ℝ) / 2) with hx
  have hx1' : 1 ≤ x := Real.one_le_rpow hx1 (by norm_num)
  have hxe : x ≤ (1 + ‖z‖) ^ ((3 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hg := growth_H t z
  rw [mul_sqrt_eq_rpow hz] at hg
  have hlog := Real.log_nonneg hA1
  calc ‖H t z‖ ≤ A * Real.exp x := hg
    _ = Real.exp (Real.log A + x) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp ((1 + Real.log A) * x) := by
        apply Real.exp_le_exp.mpr; nlinarith
    _ ≤ Real.exp ((1 + Real.log A) * (1 + ‖z‖) ^ ((3 : ℝ) / 2 + ε)) := by
        apply Real.exp_le_exp.mpr; exact mul_le_mul_of_nonneg_left hxe (by linarith)

/-! ### The genus-one Hadamard product -/

lemma analyticOrderNatAt_H_zero (t : ℝ) : analyticOrderNatAt (H t) 0 = 0 := by
  have ha : AnalyticAt ℂ (H t) 0 := (differentiable_H t).analyticAt 0
  simp [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr (H_zero_ne_zero t)]

/-- **Hadamard product for `H_t`** (PNT+ `hadamard_factorization_of_order`): `H_t(z) = e^{P(z)} ∏_k E₁(z/z_k)`
over the zeros of `H_t` with multiplicity, `deg P ≤ 1`. -/
theorem hadamard_H (t : ℝ) :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧
      ∀ z : ℂ, H t z = Complex.exp (P.eval z) * divisorCanonicalProduct 1 (H t) (Set.univ : Set ℂ) z := by
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order (f := H t) (ρ := 3 / 2) (by norm_num)
    ⟨0, H_zero_ne_zero t⟩ (entireOfOrderAtMost_H t)
  have hfl : Nat.floor ((3 : ℝ) / 2) = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  refine ⟨P, by rw [hfl] at hdeg; exact_mod_cast hdeg, fun z => ?_⟩
  have := hfac z
  rw [analyticOrderNatAt_H_zero, pow_zero, mul_one, hfl] at this
  exact this

/-- The zeros of `H_t` (with multiplicity) have `∑ ‖z_k‖⁻² < ∞`. -/
lemma summable_inv_sq_zeros (t : ℝ) :
    Summable (fun p : divisorZeroIndex₀ (H t) (Set.univ : Set ℂ) => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) := by
  have h := (entireOfOrderAtMost_H t).summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num)
    ⟨0, H_zero_ne_zero t⟩
  have hfl : Nat.floor ((3 : ℝ) / 2) = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [hfl] at h
  exact h

/-- Every indexed zero is a zero: a point where `H_t ≠ 0` is not one of them. -/
lemma ne_val_of_ne_zero {t : ℝ} {z : ℂ} (hz : H t z ≠ 0) (p : divisorZeroIndex₀ (H t) (Set.univ : Set ℂ)) :
    z ≠ divisorZeroIndex₀_val p := by
  rintro rfl
  have hd := divisorZeroIndex₀_val_mem_divisor_support p
  rw [divisor_univ_eq_analyticOrderNatAt_int (differentiable_H t)] at hd
  have ha : AnalyticAt ℂ (H t) (divisorZeroIndex₀_val p) := (differentiable_H t).analyticAt _
  apply hd
  simp [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hz]

/-- **Logarithmic derivative of `H_t`.** With `P` from `hadamard_H`, at every `z` with `H_t(z) ≠ 0`,
`H_t'(z)/H_t(z) = P'(z) + ∑_k (1/(z − z_k) + 1/z_k)`, the sum over the zeros of `H_t` with multiplicity. -/
theorem logDeriv_H_eq (t : ℝ) :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧
      ∀ z : ℂ, H t z ≠ 0 →
        deriv (H t) z / H t z = P.derivative.eval z +
          ∑' p : divisorZeroIndex₀ (H t) (Set.univ : Set ℂ),
            (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  obtain ⟨P, hdeg, hfac⟩ := hadamard_H t
  refine ⟨P, hdeg, fun z hz => ?_⟩
  set Q := divisorCanonicalProduct 1 (H t) (Set.univ : Set ℂ)
  have hHQ : H t = fun w => Complex.exp (P.eval w) * Q w := funext hfac
  have hQz : Q z ≠ 0 := by
    intro h; apply hz; rw [hfac z, h, mul_zero]
  have hEz : Complex.exp (P.eval z) ≠ 0 := Complex.exp_ne_zero _
  have hQd : DifferentiableAt ℂ Q z := by
    have hd : DifferentiableAt ℂ (fun w => Complex.exp (-P.eval w) * H t w) z :=
      ((P.differentiable.neg.cexp) z).mul ((differentiable_H t) z)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    show Q v = Complex.exp (-P.eval v) * H t v
    rw [hfac v, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hEd : DifferentiableAt ℂ (fun w => Complex.exp (P.eval w)) z := (P.differentiable.cexp) z
  have hlog : logDeriv (H t) z = logDeriv (fun w => Complex.exp (P.eval w)) z + logDeriv Q z := by
    rw [hHQ]
    exact logDeriv_mul (f := fun w => Complex.exp (P.eval w)) (g := Q) z hEz hQz hEd hQd
  have hE : logDeriv (fun w => Complex.exp (P.eval w)) z = P.derivative.eval z := by
    rw [logDeriv_apply, (P.hasDerivAt z).cexp.deriv]
    field_simp
  have hQ := logDeriv_divisorCanonicalProduct_one_eq_tsum (summable_inv_sq_zeros t) (ne_val_of_ne_zero hz) hQz
  rw [logDeriv_apply] at hlog
  rw [hlog, hE, hQ]

end DbnConverse.HeatFlow.Hadamard
