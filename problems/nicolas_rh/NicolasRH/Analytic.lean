import Robin1984.NicolasLandau.NicolasOscillation
import Robin1984.NicolasLandau.WeightedPrimePowerTail
import Robin1984.NicolasLandau.MertensWeightedBound
import Robin1984.NicolasLandau.ZeroConstantBound
import Robin1984.Equivalence.WeightedKernelBounds
import Robin1984.Equivalence.ExplicitLogBounds
import PrimeNumberTheoremAnd.EulerMascheroniBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Under RH, Nicolas's function is below 1 for every `x ≥ e⁷`

Nicolas (1983): with `f(x) = e^γ log θ(x) ∏_{p ≤ x}(1 − 1/p)`, the Riemann hypothesis gives
`log f(x) ≤ −(2 − β + o(1))/(√x log x)` where `β = γ + 2 − log 4π ≈ 0.046`. This file proves the
explicit form needed for the criterion: **RH ⇒ `log f(x) < 0` for every `x ≥ e⁷`.**

Everything analytic is taken from kimihiro64/Robin1984 (acab1a3), which formalizes Robin 1984:
* `nicolasLogMertensOscillation_le_K_add_four_div`: `log f(x) ≤ K(x) + 4/x` for `x ≥ 3`, where
  `K(x) = ∫_x^∞ (θ(t) − t)(1/log t + 1/log² t) t⁻² dt` (Robin1984's `nicolasK`);
* `robin_theta_tail_eq_psi_sub_prime_power`: `K(x) = J(x) − T(x)` with the same weight applied to
  `ψ(t) − t` (`J`) and to `ψ(t) − θ(t)` (`T`);
* `robinPsiWeightedErrorIntegral_bounds_all` (Robin 1984, Lemma 2, under RH):
  `J(x) ≤ β x^{−1/2}/log x · (1 + 1/log x + 4/log² x)`;
* `three_root_integrals_le_robinPrimePowerWeightedTail`, `integral_psi_root_mul_robinRealWeight_bounds`
  (under RH): `T(x) ≥ ∫_x^∞ ψ(√t) w(t) dt ≥ 2x^{−1/2}/log x − (small terms)`.

New here: the lower bound on the `√t` kernel, the assembly, and the explicit cut-off `e⁷`, where
`8 log x/√x ≤ 56/e^{3.5} < 0.9` leaves the sum of the error terms below the main term `2`.
-/

open Real MeasureTheory Set

noncomputable section

namespace NicolasRH

open Robin1984

/-- `β = γ + 2 − log 4π`, the constant `∑_ρ 1/(ρ(1 − ρ))` of Robin 1984's Lemma 2. -/
local notation "β" => (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))

/-- The `√t` kernel: `Re ∫_x^∞ t^{−3/2}(log t + 1)/log² t dt ≥ 2x^{−1/2}/log x − 2x^{−1/2}/log² x`. -/
theorem robinZeroKernel_half_one_lower {x : ℝ} (hx : 1 < x) :
    2 * x ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ - 2 * x ^ (-(1 / 2 : ℝ)) * ((Real.log x) ^ 2)⁻¹ ≤
      (robinZeroKernel 1 ((((2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) x).re := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (((2 : ℕ) : ℝ)⁻¹ : ℝ)) (by norm_num) hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(1 / 2 : ℝ)) (by norm_num) 2 hx
  norm_num at hF hBound ⊢
  linarith

/-- The closing numerical inequality, with `u = 1/√x`, `v = 1/log x`, `a = (√x)^{−3/2}`,
`b = β`, `c = log 2π`. -/
lemma key_ineq {u v a b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hv7 : v ≤ 1 / 7) (hu32 : u ≤ 1 / 32)
    (huv : u ≤ 7 / 32 * v) (ha0 : 0 ≤ a) (hau : a ≤ u) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 20)
    (hc0 : 0 ≤ c) (hc : c ≤ 46 / 25) :
    4 * u ^ 2 + b * u * v * (1 + v + 4 * v ^ 2) - (2 * u * v - 2 * u * v ^ 2) +
      (b * a * v * (2 + 2 * v + 16 / 3 * v ^ 2) + c * u ^ 2 * v) < 0 := by
  have huv0 : 0 < u * v := mul_pos hu hv
  have t1 : 4 * u ^ 2 ≤ 7 / 8 * (u * v) := by nlinarith
  have t2 : b * u * v * (1 + v + 4 * v ^ 2) ≤ 1 / 20 * (1 + 1 / 7 + 4 / 49) * (u * v) := by
    have h1 : 1 + v + 4 * v ^ 2 ≤ 1 + 1 / 7 + 4 / 49 := by nlinarith
    have h2 : b * (1 + v + 4 * v ^ 2) ≤ 1 / 20 * (1 + 1 / 7 + 4 / 49) := by
      calc b * (1 + v + 4 * v ^ 2) ≤ b * (1 + 1 / 7 + 4 / 49) :=
            mul_le_mul_of_nonneg_left h1 hb0
        _ ≤ 1 / 20 * (1 + 1 / 7 + 4 / 49) := by nlinarith
    nlinarith
  have t3 : 2 * u * v ^ 2 ≤ 2 / 7 * (u * v) := by nlinarith
  have t4 : b * a * v * (2 + 2 * v + 16 / 3 * v ^ 2) ≤
      1 / 20 * (2 + 2 / 7 + 16 / 147) * (u * v) := by
    have h1 : 2 + 2 * v + 16 / 3 * v ^ 2 ≤ 2 + 2 / 7 + 16 / 147 := by nlinarith
    have h2 : b * a ≤ 1 / 20 * u := by nlinarith
    have h3 : 0 ≤ 2 + 2 * v + 16 / 3 * v ^ 2 := by positivity
    calc b * a * v * (2 + 2 * v + 16 / 3 * v ^ 2)
        ≤ 1 / 20 * u * v * (2 + 2 * v + 16 / 3 * v ^ 2) := by
          have := mul_le_mul_of_nonneg_right h2 hv.le
          exact mul_le_mul_of_nonneg_right this h3
      _ ≤ 1 / 20 * u * v * (2 + 2 / 7 + 16 / 147) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have t5 : c * u ^ 2 * v ≤ 46 / 25 * (1 / 32) * (u * v) := by
    have h1 : c * u ≤ 46 / 25 * (1 / 32) := by nlinarith
    have : c * u ^ 2 * v = (c * u) * (u * v) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h1 huv0.le
  nlinarith

/-- `0 ≤ β`, from PNT+'s `γ ≥ 0.577215` and `log 2π ≤ 1.84`. -/
lemma beta_nonneg : 0 ≤ β := by
  have h1 := hγ_lo
  have h2 := robin_log_two_pi_upper
  have h3 := Real.log_two_lt_d9
  have e : Real.log (4 * Real.pi) = Real.log 2 + Real.log (2 * Real.pi) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
  rw [e]; norm_num at h1 h3 ⊢; linarith

lemma exp_seven_ge : (1024 : ℝ) ≤ exp 7 := by
  have h := Real.exp_one_gt_d9
  have : (2.7182818283 : ℝ) ^ 7 ≤ (exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h.le 7
  rw [← Real.exp_nat_mul] at this
  norm_num at this ⊢; linarith

/-- For `x ≥ e⁷`: `log x ≤ (7/32) √x`. -/
lemma log_le_sqrt {x : ℝ} (hx : exp 7 ≤ x) : Real.log x ≤ 7 / 32 * Real.sqrt x := by
  have hanti := Real.log_div_self_rpow_antitoneOn (a := (1 / 2 : ℝ)) (by norm_num)
  have he2 : exp ((1 / 2 : ℝ)⁻¹) ≤ exp 7 := exp_le_exp.mpr (by norm_num)
  have h := hanti (Set.mem_Ici.mpr he2) (Set.mem_Ici.mpr (he2.trans hx)) hx
  simp only [Real.log_exp] at h
  have he7 := exp_seven_ge
  have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx
  have hs : (exp 7) ^ (1 / 2 : ℝ) ≥ 32 := by
    rw [← Real.sqrt_eq_rpow]
    have : Real.sqrt 1024 = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt he7
  have hsx : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [← Real.sqrt_eq_rpow] at hsx hs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_le_iff₀ hsx] at h
  have : 7 / Real.sqrt (exp 7) ≤ 7 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  calc Real.log x ≤ 7 / Real.sqrt (exp 7) * Real.sqrt x := h
    _ ≤ 7 / 32 * Real.sqrt x := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg x)

/-- **Under RH, `log f(x) < 0` for every `x ≥ e⁷`.** -/
theorem nicolasLogMertensOscillation_neg (hRH : RiemannHypothesis) {x : ℝ} (hx : exp 7 ≤ x) :
    nicolasLogMertensOscillation x < 0 := by
  have he7 := exp_seven_ge
  have hx1024 : 1024 ≤ x := he7.trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  -- the Robin1984 inputs
  have hO := nicolasLogMertensOscillation_le_K_add_four_div (x := x) (by linarith)
  have hK := robin_theta_tail_eq_psi_sub_prime_power (x := x) (by linarith)
  have hJ := (robinPsiWeightedErrorIntegral_bounds_all hRH (n := 1) le_rfl (x := x) (by linarith)).2
  have hT3 := three_root_integrals_le_robinPrimePowerWeightedTail (n := 1) le_rfl hx1
  have hRoot : 2 ≤ x ^ (((2 : ℕ) : ℝ)⁻¹) :=
    two_le_root_of_pow_le (by norm_num : 0 < (2 : ℕ)) (by norm_num; linarith)
  have hT2 := (integral_psi_root_mul_robinRealWeight_bounds hRH (n := 1) (k := 2) le_rfl le_rfl
    hx1 hRoot).1
  have hI3 : 0 ≤ ∫ t in Ioi x, Chebyshev.psi (t ^ (1 / 3 : ℝ)) * robinRealWeight 1 t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Chebyshev.psi_nonneg _) (robinRealWeight_nonneg (lt_trans hx1 ht))
  have hI7 : 0 ≤ ∫ t in Ioi x, Chebyshev.psi (t ^ (1 / 7 : ℝ)) * robinRealWeight 1 t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Chebyshev.psi_nonneg _) (robinRealWeight_nonneg (lt_trans hx1 ht))
  have hZ := robinZeroKernel_half_one_lower hx1
  norm_num at hT3 hT2
  unfold robinRootPsiTailLower robinPsiWeightedErrorScalar at hT2
  unfold robinPsiWeightedErrorScalar at hJ
  norm_num at hT2 hJ hZ
  -- name the scales: `s = √x`, `L = log x`, `a = s^{−3/2}`
  have hL7 : 7 ≤ Real.log x := by
    have := Real.log_le_log (exp_pos 7) hx; rwa [Real.log_exp] at this
  have hLs := log_le_sqrt hx
  rw [Real.sqrt_eq_rpow] at hLs
  have hlogs : Real.log (x ^ (1 / 2 : ℝ)) = Real.log x / 2 := by
    rw [Real.log_rpow hx0]; ring
  have hs2 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hxneg : x ^ (-(1 / 2 : ℝ)) = (x ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx0.le _
  rw [hlogs] at hT2
  rw [hxneg] at hJ hZ
  set s := x ^ (1 / 2 : ℝ) with hs
  set L := Real.log x with hL
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx0 _
  have hs32 : 32 ≤ s := by nlinarith only [hs2, hx1024, hs0]
  have ha0 : 0 ≤ s ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hs0.le _
  have has : s ^ (-(3 / 2 : ℝ)) ≤ s⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set a := s ^ (-(3 / 2 : ℝ)) with ha
  have e1 : (L / 2)⁻¹ = 2 * L⁻¹ := by field_simp
  have e2 : ((L / 2) ^ 2)⁻¹ = 4 * L⁻¹ ^ 2 := by field_simp; ring
  have e3 : (s ^ 2)⁻¹ = s⁻¹ ^ 2 := (inv_pow s 2).symm
  have e4 : (L ^ 2)⁻¹ = L⁻¹ ^ 2 := (inv_pow L 2).symm
  have e5 : 4 / x = 4 * s⁻¹ ^ 2 := by rw [← hs2, inv_pow, div_eq_mul_inv]
  rw [e1, e2, e3] at hT2
  rw [e4] at hJ hZ
  rw [e5] at hO
  have hL0 : 0 < L := by linarith
  have huv : s⁻¹ ≤ 7 / 32 * L⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hs0]
    have : 7 / 32 * L⁻¹ * s = (7 / 32 * s) / L := by field_simp
    rw [this, one_le_div hL0]; exact hLs
  have hk := key_ineq (u := s⁻¹) (v := L⁻¹) (a := a) (b := β) (c := Real.log (2 * Real.pi))
    (inv_pos.mpr hs0) (inv_pos.mpr (by linarith)) (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
    (by rw [inv_le_comm₀ hs0 (by norm_num)]; linarith)
    huv
    ha0 has beta_nonneg robin_zero_constant_le_one_twentieth
    (Real.log_nonneg (by linarith only [Real.pi_gt_three])) robin_log_two_pi_upper
  linarith [hO, hK, hJ, hT3, hT2, hZ, hI3, hI7, hk]

end NicolasRH
