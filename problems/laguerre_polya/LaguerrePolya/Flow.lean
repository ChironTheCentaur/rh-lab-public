import LaguerrePolya.Product
import DeBruijnNewman

/-!
# Pólya's theorem for the de Bruijn–Newman family: real zeros persist forward in `t`

**`mem_deBruijnNewmanSet_of_le`**: if every zero of `H_{t₀}` is real and `t₀ ≤ t`, then every zero of
`H_t` is real. (Pólya 1927; de Bruijn 1950, Theorem 13; Rodgers–Tao arXiv:1801.05914v3 §1.)

Proof.
1. `H_{t₀}` is even, entire, real and positive at `0`, of order `< 2`
   (`‖H_t z‖ ≤ exp(K (1+‖z‖²)^{3/4})`, `norm_H_le`), and has only real zeros, so it is in the
   Laguerre–Pólya class (`isLaguerrePolya_of_even`, via PNT+'s Hadamard factorization).
2. For a real polynomial `q` put `Hq t q z = ∫_0^∞ e^{tu²} Φ(u) q(u²) cos(zu) du`. Differentiating
   twice under the integral, `Hq t q − a ∂_z² Hq t q = Hq t ((1 + aX) q)` (`Hq_step`), and the class
   is closed under `f ↦ f − a f''` (`a ≥ 0`), so every `Hq t₀ ((1 + (s/n)X)ⁿ)` is in the class.
3. `(1 + su²/n)ⁿ ↑ e^{su²}`, so by dominated convergence `Hq t₀ ((1 + (s/n)X)ⁿ) z → H_{t₀+s}(z)` for
   every `z` (`tendsto_Hq`). Members of the class satisfy `‖f(x+iy)‖ ≤ ‖f(x+iy')‖` for `|y| ≤ |y'|`;
   this survives the pointwise limit, and with `H_t(0) ≠ 0` and the identity theorem it forces every
   zero of `H_{t₀+s}` to be real.

No Hurwitz theorem is used.
-/

open Real Complex MeasureTheory Set Filter Topology Polynomial
open DeBruijnNewman

noncomputable section

namespace LaguerrePolya

/-! ### `Φ > 0` on `[0, ∞)` and `H_t(0) > 0` -/

lemma phiTerm_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < phiTerm n u := by
  unfold phiTerm
  refine mul_pos ?_ (Real.exp_pos _)
  have h1 : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h9 : Real.exp (9 * u) = Real.exp (4 * u) * Real.exp (5 * u) := by
    rw [← Real.exp_add]; ring_nf
  have hpi := Real.pi_gt_three
  have hX : 1 ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) := by nlinarith
  have key : 0 < 2 * π * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) - 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hX Real.pi_pos.le]
  have e : 2 * π ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
      3 * π * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) =
      π * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) * (2 * π * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) - 3) := by
    rw [h9]; ring
  rw [e]
  exact mul_pos (mul_pos (mul_pos Real.pi_pos (by positivity)) (Real.exp_pos _)) key

lemma Φ_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Φ u :=
  (summable_phiTerm u).tsum_pos (fun n => (phiTerm_pos n hu).le) 0 (phiTerm_pos 0 hu)

/-- `H_t(0) = ∫_0^∞ e^{tu²} Φ(u) du`, a real number. -/
lemma H_zero_eq_ofReal (t : ℝ) :
    H t 0 = ((∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) := by
  unfold H
  simp only [zero_mul, Complex.cos_zero, mul_one]
  exact integral_ofReal

lemma integral_H_zero_pos (t : ℝ) : 0 < ∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * Φ u) (Ioi 0) := by
    have h := (integrable_H t 0).re
    simp only [zero_mul, Complex.cos_zero, mul_one] at h
    exact h.integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u : ℝ => Real.exp (t * u ^ 2) * Φ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (mul_pos (Real.exp_pos _) (Φ_pos (le_of_lt hu))).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ => Real.exp (t * u ^ 2) * Φ u) ∩ Ioi 0 :=
    fun u hu => ⟨(mul_pos (Real.exp_pos _) (Φ_pos (le_of_lt hu))).ne', hu⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma H_zero_ne (t : ℝ) : H t 0 ≠ 0 := by
  rw [H_zero_eq_ofReal]
  exact_mod_cast (integral_H_zero_pos t).ne'

lemma H_zero_im (t : ℝ) : (H t 0).im = 0 := by
  rw [H_zero_eq_ofReal, Complex.ofReal_im]

/-! ### Growth: `H_t` has order `< 2` -/

lemma mul_abs_le (M u : ℝ) (hM : 0 ≤ M) : M * |u| ≤ M * Real.sqrt M + |u| ^ 3 := by
  rcases le_or_gt |u| (Real.sqrt M) with h | h
  · nlinarith [abs_nonneg u, Real.sqrt_nonneg M, pow_nonneg (abs_nonneg u) 3]
  · have hM' : M < |u| ^ 2 := by
      have := Real.sq_sqrt hM
      nlinarith [Real.sqrt_nonneg M]
    have : M * |u| ≤ |u| ^ 2 * |u| := mul_le_mul_of_nonneg_right hM'.le (abs_nonneg u)
    nlinarith [Real.sqrt_nonneg M, mul_nonneg hM (Real.sqrt_nonneg M)]

lemma exponent_le (t v : ℝ) (hv : 0 ≤ v) :
    t * v ^ 2 + v ^ 3 - 16 * v ^ 4 ≤ (|t| + 2) ^ 2 - v ^ 2 := by
  have h1 : v ^ 3 ≤ v ^ 4 + v ^ 2 := by nlinarith [sq_nonneg (v ^ 2 - v), sq_nonneg v, sq_nonneg (v - 1)]
  have h2 : (|t| + 2) * v ^ 2 ≤ v ^ 4 + (|t| + 2) ^ 2 / 4 := by nlinarith [sq_nonneg (v ^ 2 - (|t| + 2) / 2)]
  have h3 : t * v ^ 2 ≤ |t| * v ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg v)
  nlinarith [sq_nonneg v, pow_nonneg hv 4, sq_nonneg (|t| + 2)]

/-- Pointwise bound on the integrand of `H_t`: `≤ 480 e^{(|t|+2)²} e^{M√M} e^{−u²}`, `M = |Im z|`. -/
lemma integrand_bound_growth (t : ℝ) (z : ℂ) (u : ℝ) :
    ‖((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
      480 * Real.exp ((|t| + 2) ^ 2) * Real.exp (|z.im| * Real.sqrt |z.im|) *
        Real.exp (-1 * u ^ 2) := by
  set M := |z.im|
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc := norm_cos_le (z * u)
  rw [abs_im_mul_ofReal] at hc
  have hΦ := abs_Φ_le u
  have h16 := sixteen_mul_pow_four_le (abs_nonneg u)
  have hMu := mul_abs_le M u (abs_nonneg _)
  have hex := exponent_le t |u| (abs_nonneg u)
  have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
  calc Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z * u)‖
      ≤ Real.exp (t * u ^ 2) * (480 * Real.exp (-(π * Real.exp (4 * |u|)) / 2)) *
          Real.exp (M * |u|) := by gcongr
    _ = 480 * Real.exp (t * u ^ 2 + -(π * Real.exp (4 * |u|)) / 2 + M * |u|) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 480 * Real.exp ((|t| + 2) ^ 2 + M * Real.sqrt M + -1 * u ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        rw [hu2] at hex
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

lemma sqrt_pi_le_two : Real.sqrt π ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [Real.pi_lt_four]

lemma mul_sqrt_le_rpow {M r : ℝ} (hM : 0 ≤ M) (hMr : M ≤ r) :
    M * Real.sqrt M ≤ (1 + r ^ 2) ^ (3 / 4 : ℝ) := by
  have hr : 0 ≤ r := hM.trans hMr
  have hA : 0 ≤ M * Real.sqrt M := mul_nonneg hM (Real.sqrt_nonneg M)
  have hB : 0 ≤ (1 + r ^ 2) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  refine (pow_le_pow_iff_left₀ hA hB (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  have e1 : (M * Real.sqrt M) ^ 4 = M ^ 6 := by
    rw [mul_pow, show Real.sqrt M ^ 4 = (Real.sqrt M ^ 2) ^ 2 by ring, Real.sq_sqrt hM]; ring
  have e2 : ((1 + r ^ 2) ^ (3 / 4 : ℝ)) ^ 4 = (1 + r ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [e1, e2, show M ^ 6 = (M ^ 2) ^ 3 by ring]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3

/-- **`H_t` has order `< 2`**: `‖H_t z‖ ≤ exp(K (1 + ‖z‖²)^{3/4})`. -/
theorem norm_H_le (t : ℝ) :
    ∃ K > 0, ∀ z : ℂ, ‖H t z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ (3 / 4 : ℝ)) := by
  set c := Real.log 960 + (|t| + 2) ^ 2
  have hc : 0 ≤ c := by
    have : 0 ≤ Real.log 960 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨c + 1, by linarith, fun z => ?_⟩
  set M := |z.im|
  set R := (1 + ‖z‖ ^ 2) ^ (3 / 4 : ℝ)
  have hR1 : 1 ≤ R := Real.one_le_rpow (by nlinarith [norm_nonneg z]) (by norm_num)
  have hMR : M * Real.sqrt M ≤ R := mul_sqrt_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm z)
  set B := 480 * Real.exp ((|t| + 2) ^ 2) * Real.exp (M * Real.sqrt M)
  have hint := (integrable_gauss B).integrableOn (s := Ioi (0 : ℝ))
  have h1 : ‖H t z‖ ≤ ∫ u in Ioi (0 : ℝ), B * Real.exp (-1 * u ^ 2) := by
    unfold H
    exact norm_integral_le_of_norm_le hint
      (Eventually.of_forall fun u => integrand_bound_growth t z u)
  have h2 : ∫ u in Ioi (0 : ℝ), B * Real.exp (-1 * u ^ 2) ≤ ∫ u, B * Real.exp (-1 * u ^ 2) :=
    setIntegral_le_integral (integrable_gauss B) (Eventually.of_forall fun u => by positivity)
  have h3 : ∫ u, B * Real.exp (-1 * u ^ 2) = B * Real.sqrt π := by
    rw [integral_const_mul, integral_gaussian]; norm_num
  have hB : B * Real.sqrt π ≤ Real.exp (c + M * Real.sqrt M) := by
    have h960 : (960 : ℝ) = Real.exp (Real.log 960) := (Real.exp_log (by norm_num)).symm
    calc B * Real.sqrt π ≤ B * 2 := by gcongr; exact sqrt_pi_le_two
      _ = 960 * Real.exp ((|t| + 2) ^ 2) * Real.exp (M * Real.sqrt M) := by ring
      _ = Real.exp (c + M * Real.sqrt M) := by
          rw [h960, ← Real.exp_add, ← Real.exp_add]
  calc ‖H t z‖ ≤ B * Real.sqrt π := by linarith
    _ ≤ Real.exp (c + M * Real.sqrt M) := hB
    _ ≤ Real.exp ((c + 1) * R) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-! ### The weighted family `Hq t q z = ∫_0^∞ e^{tu²} Φ(u) cos(zu) q(u²) du` -/

/-- `K t k z = ∫_0^∞ e^{tu²} Φ(u) cos(zu) u^k du`. -/
def K (t : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), wt t u * (Complex.cos (z * u) * (u : ℂ) ^ k)

/-- `Hq t q z = ∫_0^∞ e^{tu²} Φ(u) cos(zu) q(u²) du` for a real polynomial `q`. -/
def Hq (t : ℝ) (q : ℝ[X]) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), wt t u * (Complex.cos (z * u) * ((q.eval (u ^ 2) : ℝ) : ℂ))

lemma integrable_K (t : ℝ) (k : ℕ) (z : ℂ) :
    Integrable fun u : ℝ => wt t u * (Complex.cos (z * u) * (u : ℂ) ^ k) :=
  integrable_family t k Complex.continuous_cos norm_cos_le z

lemma integrand_eq_sum (t : ℝ) (q : ℝ[X]) (m : ℕ) (z : ℂ) (u : ℝ) :
    wt t u * (Complex.cos (z * u) * ((u : ℂ) ^ (2 * m) * ((q.eval (u ^ 2) : ℝ) : ℂ))) =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        (q.coeff j : ℂ) * (wt t u * (Complex.cos (z * u) * (u : ℂ) ^ (2 * j + 2 * m))) := by
  rw [eval_eq_sum_range]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma integrable_integrand (t : ℝ) (q : ℝ[X]) (m : ℕ) (z : ℂ) :
    Integrable fun u : ℝ =>
      wt t u * (Complex.cos (z * u) * ((u : ℂ) ^ (2 * m) * ((q.eval (u ^ 2) : ℝ) : ℂ))) := by
  simp_rw [integrand_eq_sum]
  exact integrable_finsetSum _ fun j _ => (integrable_K t _ z).const_mul _

lemma integral_integrand (t : ℝ) (q : ℝ[X]) (m : ℕ) (z : ℂ) :
    ∫ u in Ioi (0 : ℝ),
        wt t u * (Complex.cos (z * u) * ((u : ℂ) ^ (2 * m) * ((q.eval (u ^ 2) : ℝ) : ℂ))) =
      ∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j : ℂ) * K t (2 * j + 2 * m) z := by
  simp_rw [integrand_eq_sum]
  rw [integral_finsetSum _ fun j _ => ((integrable_K t _ z).const_mul _).integrableOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

lemma Hq_eq_integrand (t : ℝ) (q : ℝ[X]) (z : ℂ) :
    Hq t q z = ∫ u in Ioi (0 : ℝ),
      wt t u * (Complex.cos (z * u) * ((u : ℂ) ^ (2 * 0) * ((q.eval (u ^ 2) : ℝ) : ℂ))) := by
  simp [Hq]

lemma Hq_X_mul (t : ℝ) (q : ℝ[X]) (z : ℂ) :
    Hq t (X * q) z = ∫ u in Ioi (0 : ℝ),
      wt t u * (Complex.cos (z * u) * ((u : ℂ) ^ (2 * 1) * ((q.eval (u ^ 2) : ℝ) : ℂ))) := by
  simp [Hq]

lemma Hq_eq_sum (t : ℝ) (q : ℝ[X]) :
    Hq t q = fun z => ∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j : ℂ) * K t (2 * j) z := by
  funext z
  rw [Hq_eq_integrand, integral_integrand]
  simp

lemma hasDerivAt_K (t : ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (K t k)
      (∫ u in Ioi (0 : ℝ), wt t u * (-Complex.sin (z * u) * (u : ℂ) ^ (k + 1))) z :=
  hasDerivAt_family t k Complex.hasDerivAt_cos Complex.continuous_cos Complex.continuous_sin.neg
    norm_cos_le norm_neg_sin_le z

lemma hasDerivAt_K' (t : ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun z => ∫ u in Ioi (0 : ℝ), wt t u * (-Complex.sin (z * u) * (u : ℂ) ^ (k + 1)))
      (∫ u in Ioi (0 : ℝ), wt t u * (-Complex.cos (z * u) * (u : ℂ) ^ (k + 1 + 1))) z :=
  hasDerivAt_family t (k + 1) (fun w => (Complex.hasDerivAt_sin w).neg)
    Complex.continuous_sin.neg Complex.continuous_cos.neg norm_neg_sin_le norm_neg_cos_le z

lemma deriv_K (t : ℝ) (k : ℕ) :
    deriv (K t k) = fun z => ∫ u in Ioi (0 : ℝ), wt t u * (-Complex.sin (z * u) * (u : ℂ) ^ (k + 1)) :=
  funext fun z => (hasDerivAt_K t k z).deriv

lemma deriv_deriv_K (t : ℝ) (k : ℕ) (z : ℂ) : deriv (deriv (K t k)) z = -K t (k + 2) z := by
  rw [deriv_K, (hasDerivAt_K' t k z).deriv, K, ← integral_neg]
  congr 1 with u
  ring

lemma differentiable_K (t : ℝ) (k : ℕ) : Differentiable ℂ (K t k) :=
  fun z => (hasDerivAt_K t k z).differentiableAt

lemma differentiable_deriv_K (t : ℝ) (k : ℕ) : Differentiable ℂ (deriv (K t k)) := by
  rw [deriv_K]
  exact fun z => (hasDerivAt_K' t k z).differentiableAt

/-- `∂_z² Hq t q = −Hq t (X q)`. -/
lemma deriv_deriv_Hq (t : ℝ) (q : ℝ[X]) (z : ℂ) :
    deriv (deriv (Hq t q)) z = -Hq t (X * q) z := by
  set s := Finset.range (q.natDegree + 1)
  have h1 : deriv (Hq t q) = fun z => ∑ j ∈ s, (q.coeff j : ℂ) * deriv (K t (2 * j)) z := by
    funext z
    rw [Hq_eq_sum]
    exact (HasDerivAt.fun_sum fun j _ =>
      ((differentiable_K t (2 * j) z).hasDerivAt.const_mul (q.coeff j : ℂ))).deriv
  have h2 : deriv (deriv (Hq t q)) z = ∑ j ∈ s, (q.coeff j : ℂ) * deriv (deriv (K t (2 * j))) z := by
    rw [h1]
    exact (HasDerivAt.fun_sum fun j _ =>
      ((differentiable_deriv_K t (2 * j) z).hasDerivAt.const_mul (q.coeff j : ℂ))).deriv
  rw [h2, Hq_X_mul, integral_integrand, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_deriv_K]
  ring

lemma integrable_Hq (t : ℝ) (q : ℝ[X]) (z : ℂ) :
    Integrable fun u : ℝ => wt t u * (Complex.cos (z * u) * ((q.eval (u ^ 2) : ℝ) : ℂ)) := by
  have h := integrable_integrand t q 0 z
  simpa using h

lemma Hq_one_add_mul (t : ℝ) (q : ℝ[X]) (a : ℝ) (z : ℂ) :
    Hq t ((1 + C a * X) * q) z = Hq t q z + a * Hq t (X * q) z := by
  unfold Hq
  rw [← integral_const_mul, ← integral_add (integrable_Hq t q z).integrableOn
    ((integrable_Hq t (X * q) z).const_mul _).integrableOn]
  congr 1 with u
  simp only [eval_mul, eval_add, eval_one, eval_C, eval_X]
  push_cast
  ring

/-- **The `1 − aD²` step on the Fourier side**: `Hq t q − a ∂_z² Hq t q = Hq t ((1 + aX) q)`. -/
lemma Hq_step (t : ℝ) (q : ℝ[X]) (a : ℝ) (z : ℂ) :
    Hq t q z - a * deriv (deriv (Hq t q)) z = Hq t ((1 + C a * X) * q) z := by
  rw [deriv_deriv_Hq, Hq_one_add_mul]
  ring

lemma Hq_one (t : ℝ) : Hq t 1 = H t := by
  funext z
  unfold Hq H wt
  simp

lemma isLaguerrePolya_Hq_pow {t a : ℝ} (hH : IsLaguerrePolya (H t)) (ha : 0 ≤ a) (n : ℕ) :
    IsLaguerrePolya (Hq t ((1 + C a * X) ^ n)) := by
  induction n with
  | zero => simpa [Hq_one] using hH
  | succ n ih =>
    have h := ih.sub_smul_deriv_deriv ha
    have e : (fun z => Hq t ((1 + C a * X) ^ n) z - a * deriv (deriv (Hq t ((1 + C a * X) ^ n))) z) =
        Hq t ((1 + C a * X) ^ (n + 1)) := by
      funext z
      rw [Hq_step, pow_succ']
    rwa [e] at h

/-! ### `(1 + su²/n)ⁿ → e^{su²}` under the integral -/

lemma one_add_div_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x / n) ^ n ≤ Real.exp x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Real.one_le_exp hx
  calc (1 + x / n) ^ n ≤ (Real.exp (x / n)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / n)]) n
    _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

lemma eval_one_add_pow (s : ℝ) (n : ℕ) (u : ℝ) :
    ((1 + C (s / n) * X) ^ n).eval (u ^ 2) = (1 + s * u ^ 2 / n) ^ n := by
  simp only [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  ring

/-- **The flow as a limit**: `Hq t ((1 + (s/n)X)ⁿ) z → H_{t+s}(z)` for `s ≥ 0`. -/
theorem tendsto_Hq (t s : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    Tendsto (fun n : ℕ => Hq t ((1 + C (s / n) * X) ^ n) z) atTop (𝓝 (H (t + s) z)) := by
  unfold Hq H
  refine tendsto_integral_of_dominated_convergence
    (fun u => ‖((Real.exp ((t + s) * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖)
    (fun n => (integrable_Hq t _ z).aestronglyMeasurable.restrict)
    (integrable_H (t + s) z).norm.integrableOn ?_ ?_
  · intro n
    refine Eventually.of_forall fun u => ?_
    rw [eval_one_add_pow]
    have hx : 0 ≤ s * u ^ 2 := mul_nonneg hs (sq_nonneg u)
    have hp := one_add_div_pow_le_exp hx n
    have hp0 : 0 ≤ (1 + s * u ^ 2 / n) ^ n := by positivity
    have e : Real.exp ((t + s) * u ^ 2) = Real.exp (t * u ^ 2) * Real.exp (s * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have e1 : ‖wt t u * (Complex.cos (z * u) * (((1 + s * u ^ 2 / n) ^ n : ℝ) : ℂ))‖ =
        Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z * u)‖ * (1 + s * u ^ 2 / n) ^ n := by
      unfold wt
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hp0]
      ring
    have e2 : ‖((Real.exp ((t + s) * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ =
        Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z * u)‖ * Real.exp (s * u ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), e]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · refine Eventually.of_forall fun u => ?_
    simp_rw [eval_one_add_pow]
    have h := Real.tendsto_one_add_div_pow_exp (s * u ^ 2)
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h).const_mul
      (wt t u * Complex.cos (z * u))
    convert h2 using 1
    · funext n; simp [Function.comp_def]; ring
    · unfold wt
      rw [show (t + s) * u ^ 2 = t * u ^ 2 + s * u ^ 2 by ring, Real.exp_add]
      push_cast
      ring

/-! ### The theorem -/

/-- If every zero of `H_t` is real, then `H_t` is in the Laguerre–Pólya class. -/
theorem isLaguerrePolya_H {t : ℝ} (ht : t ∈ deBruijnNewmanSet) : IsLaguerrePolya (H t) := by
  obtain ⟨K, hK, hb⟩ := norm_H_le t
  exact isLaguerrePolya_of_even (differentiable_H t) (H_neg t) hK (by norm_num) (by norm_num) hb
    (H_zero_ne t) (H_zero_im t) ht

/-- **Pólya / de Bruijn: real zeros persist forward in time.** If every zero of `H_{t₀}` is real and
`t₀ ≤ t`, then every zero of `H_t` is real: `deBruijnNewmanSet` is an up-set. -/
theorem mem_deBruijnNewmanSet_of_le {t₀ t : ℝ} (h₀ : t₀ ∈ deBruijnNewmanSet) (h : t₀ ≤ t) :
    t ∈ deBruijnNewmanSet := by
  have hLP := isLaguerrePolya_H h₀
  have hs : 0 ≤ t - t₀ := by linarith
  have hmono : NormMonoIm (H t) := by
    have := NormMonoIm.of_tendsto (l := atTop)
      (F := fun n : ℕ => Hq t₀ ((1 + C ((t - t₀) / n) * X) ^ n))
      (Eventually.of_forall fun n =>
        (isLaguerrePolya_Hq_pow hLP (div_nonneg hs (Nat.cast_nonneg n)) n).normMonoIm)
      (fun z => tendsto_Hq t₀ (t - t₀) hs z)
    simpa using this
  intro z hz
  exact hmono.im_eq_zero (differentiable_H t) ⟨0, H_zero_ne t⟩ hz

theorem isUpperSet_deBruijnNewmanSet : IsUpperSet deBruijnNewmanSet :=
  fun _ _ h h₀ => mem_deBruijnNewmanSet_of_le h₀ h

/-- Every `t` above the de Bruijn–Newman constant `Λ` (an `EReal` infimum) is in the set. -/
theorem mem_deBruijnNewmanSet_of_constant_lt {t : ℝ} (h : deBruijnNewmanConstant < t) :
    t ∈ deBruijnNewmanSet := by
  obtain ⟨x, ⟨t₀, ht₀, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact mem_deBruijnNewmanSet_of_le ht₀ (le_of_lt (EReal.coe_lt_coe_iff.mp hlt))

end LaguerrePolya
