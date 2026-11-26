import LeanClassics.Cramer
import LeanClassics.SBoundRH

/-!
# Selberg's mean square under RH: real-variable lemmas and the local zero sum

* `integral_weight_le`: for `0 < δ ≤ 1`,
  `∫ δ² log²(|t| + 3)/(1 + δ²t²) dt ≤ CJ δ (log(1/δ) + 1)²` (and the integrand is integrable).
  Proof: `log(|t| + 3) ≤ log(1/δ) + log(δ|t| + 3)`, `∫ δ²/(1 + δ²t²) = πδ`, and
  `∫ δ² log²(δ|t| + 3)/(1 + δ²t²) dt = δ ∫ log²(|r| + 3)/(1 + r²) dr` (substitute `r = δt`); the last
  integral is finite because `log²(|r| + 3) ≤ 32 (1 + |r|)^{1/2}`.
* `zero_kernel_bound`: under RH there is `CK` with
  `∑_ρ m_ρ/(1 + (t − γ_ρ)²) ≤ CK log(|t| + 3)` for every real `t` (the sum over the nontrivial zeros
  `ρ = 1/2 + iγ_ρ`, absolutely convergent). Proof: at `s = 2 + it`, Hadamard's partial fractions under RH
  give `(3/2) ∑_ρ m_ρ/(9/4 + (t − γ)²) = Re(ζ'/ζ(s) + 1/s + 1/(s − 1) + Γℝ'/Γℝ(s))`
  (`SBound.hasSum_P`), and each term on the right is `O(log(|t| + 3))` for `|t| ≥ 2`; for `|t| < 2`
  compare with `t = 2`.
* `tsum_weight_le`: under RH, `∑_ρ m_ρ δ² log(|γ| + 3)/(1 + δ²γ²) ≤ 6 CK ∫ δ² log²(|t| + 3)/(1 + δ²t²) dt`,
  because the weight at `γ` is at most six times its average against `1/(1 + (t − γ)²)`.
-/

open Complex Real Set MeasureTheory Filter Topology

noncomputable section

namespace LeanClassics.Selberg

/-! ### The integral `J(δ)` -/

/-- `log²(|r| + 3) ≤ 32 (1 + |r|)^{1/2}`. -/
lemma log_sq_le_rpow (r : ℝ) : Real.log (|r| + 3) ^ 2 ≤ 32 * (1 + |r|) ^ (1 / 2 : ℝ) := by
  have hy : 0 < |r| + 3 := by positivity
  have h1 := Real.log_le_rpow_div hy.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hl0 : 0 ≤ Real.log (|r| + 3) := Real.log_nonneg (by linarith [abs_nonneg r])
  have h2 : Real.log (|r| + 3) ^ 2 ≤ ((|r| + 3) ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 :=
    pow_le_pow_left₀ hl0 h1 2
  have h3 : ((|r| + 3) ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 = 16 * (|r| + 3) ^ (1 / 2 : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num; ring
  have h4 : (|r| + 3) ^ (1 / 2 : ℝ) ≤ (4 * (1 + |r|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hy.le (by linarith [abs_nonneg r]) (by norm_num)
  have h5 : (4 * (1 + |r|)) ^ (1 / 2 : ℝ) = 2 * (1 + |r|) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h3] at h2
  linarith

/-- `h(r) = log²(|r| + 3)/(1 + r²) ≤ 64 (1 + |r|)^{−3/2}`. -/
lemma hfun_le (r : ℝ) :
    Real.log (|r| + 3) ^ 2 / (1 + r ^ 2) ≤ 64 * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := by
  rw [div_one]
  have hp : 0 < 1 + |r| := by positivity
  have h1 := log_sq_le_rpow r
  have h2 : (1 + |r|) ^ 2 ≤ 2 * (1 + r ^ 2) := by
    have := sq_abs r; nlinarith [abs_nonneg r, sq_nonneg (|r| - 1)]
  have e : (1 + |r|) ^ (1 / 2 : ℝ) = (1 + |r|) ^ 2 * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]; norm_num
  rw [div_le_iff₀ (by positivity)]
  calc Real.log (|r| + 3) ^ 2 ≤ 32 * (1 + |r|) ^ (1 / 2 : ℝ) := h1
    _ = 32 * (1 + |r|) ^ 2 * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by rw [e]; ring
    _ ≤ 32 * (2 * (1 + r ^ 2)) * (1 + |r|) ^ (-(3 / 2 : ℝ)) := by
        gcongr
    _ = 64 * (1 + |r|) ^ (-(3 / 2 : ℝ)) * (1 + r ^ 2) := by ring

lemma continuous_hfun : Continuous fun r : ℝ => Real.log (|r| + 3) ^ 2 / (1 + r ^ 2) := by
  refine Continuous.div ?_ (by fun_prop) (fun r => by positivity)
  refine (Real.continuousOn_log.comp_continuous (by fun_prop) (fun r => ?_)).pow 2
  have : 0 < |r| + 3 := by positivity
  exact this.ne'

lemma integrable_hfun : Integrable fun r : ℝ => Real.log (|r| + 3) ^ 2 / (1 + r ^ 2) := by
  refine ((Cramer.integrable_rpow_abs one_pos).const_mul 64).mono'
    continuous_hfun.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hfun_le r

/-- The constant `∫ log²(|r| + 3)/(1 + r²) dr`. -/
def Jc : ℝ := ∫ r : ℝ, Real.log (|r| + 3) ^ 2 / (1 + r ^ 2)

lemma Jc_nonneg : 0 ≤ Jc := integral_nonneg fun r => by positivity

/-- The weight `δ² log²(|t| + 3)/(1 + δ²t²)`. -/
def wJ (δ t : ℝ) : ℝ := δ ^ 2 * Real.log (|t| + 3) ^ 2 / (1 + δ ^ 2 * t ^ 2)

lemma wJ_nonneg (δ t : ℝ) : 0 ≤ wJ δ t := by unfold wJ; positivity

lemma continuous_wJ (δ : ℝ) : Continuous (wJ δ) := by
  unfold wJ
  refine Continuous.div ?_ (by fun_prop) (fun t => by positivity)
  refine continuous_const.mul ((Real.continuousOn_log.comp_continuous (by fun_prop) (fun r => ?_)).pow 2)
  have : 0 < |r| + 3 := by positivity
  exact this.ne'

lemma log_split {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (|t| + 3) ≤ Real.log (1 / δ) + Real.log (|δ * t| + 3) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [abs_mul, abs_of_pos hδ, one_div, inv_mul_eq_div, le_div_iff₀ hδ]
  nlinarith [abs_nonneg t]

/-- `wJ δ t ≤ 2 log²(1/δ) δ²/(1 + (δt)²) + 2 δ² h(δt)`. -/
lemma wJ_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    wJ δ t ≤ 2 * Real.log (1 / δ) ^ 2 * δ ^ 2 * (1 + (δ * t) ^ 2)⁻¹
      + 2 * δ ^ 2 * (Real.log (|δ * t| + 3) ^ 2 / (1 + (δ * t) ^ 2)) := by
  have hL0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩)
  have hl0 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hm0 : 0 ≤ Real.log (|δ * t| + 3) := Real.log_nonneg (by linarith [abs_nonneg (δ * t)])
  have h := log_split (t := t) hδ hδ1
  have hsq : Real.log (|t| + 3) ^ 2 ≤ 2 * Real.log (1 / δ) ^ 2 + 2 * Real.log (|δ * t| + 3) ^ 2 := by
    have := pow_le_pow_left₀ hl0 h 2
    nlinarith [sq_nonneg (Real.log (1 / δ) - Real.log (|δ * t| + 3))]
  have hd : 0 < 1 + (δ * t) ^ 2 := by positivity
  unfold wJ
  rw [show δ ^ 2 * t ^ 2 = (δ * t) ^ 2 by ring, div_le_iff₀ hd]
  have e : (2 * Real.log (1 / δ) ^ 2 * δ ^ 2 * (1 + (δ * t) ^ 2)⁻¹
      + 2 * δ ^ 2 * (Real.log (|δ * t| + 3) ^ 2 / (1 + (δ * t) ^ 2))) * (1 + (δ * t) ^ 2)
      = δ ^ 2 * (2 * Real.log (1 / δ) ^ 2 + 2 * Real.log (|δ * t| + 3) ^ 2) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **The integral `J(δ)`.** -/
theorem integral_wJ_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (wJ δ) ∧
      ∫ t, wJ δ t ≤ (2 * Real.pi + 2 * Jc) * δ * (Real.log (1 / δ) + 1) ^ 2 := by
  have hL0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩)
  have i1 : Integrable fun t : ℝ => (1 + (δ * t) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hδ.ne'
  have i2 : Integrable fun t : ℝ => Real.log (|δ * t| + 3) ^ 2 / (1 + (δ * t) ^ 2) :=
    integrable_hfun.comp_mul_left' hδ.ne'
  have v1 : ∫ t : ℝ, (1 + (δ * t) ^ 2)⁻¹ = δ⁻¹ * Real.pi := by
    have := MeasureTheory.Measure.integral_comp_mul_left (fun r : ℝ => (1 + r ^ 2)⁻¹) δ
    rw [this, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul]
  have v2 : ∫ t : ℝ, Real.log (|δ * t| + 3) ^ 2 / (1 + (δ * t) ^ 2) = δ⁻¹ * Jc := by
    have := MeasureTheory.Measure.integral_comp_mul_left
      (fun r : ℝ => Real.log (|r| + 3) ^ 2 / (1 + r ^ 2)) δ
    rw [this, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul, Jc]
  have ib : Integrable fun t : ℝ => 2 * Real.log (1 / δ) ^ 2 * δ ^ 2 * (1 + (δ * t) ^ 2)⁻¹
      + 2 * δ ^ 2 * (Real.log (|δ * t| + 3) ^ 2 / (1 + (δ * t) ^ 2)) :=
    (i1.const_mul _).add (i2.const_mul _)
  have hint : Integrable (wJ δ) :=
    ib.mono' (continuous_wJ δ).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (wJ_nonneg δ t)]; exact wJ_le hδ hδ1 t)
  refine ⟨hint, ?_⟩
  have hle := integral_mono hint ib (fun t => wJ_le hδ hδ1 t)
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    v1, v2] at hle
  have e : 2 * Real.log (1 / δ) ^ 2 * δ ^ 2 * (δ⁻¹ * Real.pi) + 2 * δ ^ 2 * (δ⁻¹ * Jc)
      = δ * (2 * Real.pi * Real.log (1 / δ) ^ 2 + 2 * Jc) := by field_simp
  rw [e] at hle
  refine hle.trans ?_
  have hJ := Jc_nonneg
  have hpi := Real.pi_pos
  have h1 : Real.log (1 / δ) ^ 2 ≤ (Real.log (1 / δ) + 1) ^ 2 := by nlinarith
  have h2 : 1 ≤ (Real.log (1 / δ) + 1) ^ 2 := by nlinarith
  have : 2 * Real.pi * Real.log (1 / δ) ^ 2 + 2 * Jc
      ≤ (2 * Real.pi + 2 * Jc) * (Real.log (1 / δ) + 1) ^ 2 := by nlinarith
  calc δ * (2 * Real.pi * Real.log (1 / δ) ^ 2 + 2 * Jc)
      ≤ δ * ((2 * Real.pi + 2 * Jc) * (Real.log (1 / δ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left this hδ.le
    _ = _ := by ring

/-! ### The local zero sum `K(t) = ∑ m_ρ/(1 + (t − γ)²)` -/

section zeros

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LeanClassics.ZeroSum LeanClassics.SBound

local notation "C" => zetaZeroConfig.carrier

/-- `m_ρ/(1 + (t − γ_ρ)²)`. -/
def kz (t : ℝ) (ρ : C) : ℝ := (zeroMult (ρ : ℂ) : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)

lemma kz_nonneg (t : ℝ) (ρ : C) : 0 ≤ kz t ρ := by unfold kz; positivity

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

lemma one_le_log_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) :=
  one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))

/-- `K(t) ≤ (3/2) P(2 + it)` with `P` the zero sum of `SBound.hasSum_P`. -/
lemma kz_summable_le (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (kz t) ∧ ∑' ρ, kz t ρ ≤ (3 / 2) *
      (logDeriv riemannZeta ((2 : ℂ) + t * I) + 1 / ((2 : ℂ) + t * I)
        + 1 / ((2 : ℂ) + t * I - 1) + logDeriv Gammaℝ ((2 : ℂ) + t * I)).re := by
  set s : ℂ := (2 : ℂ) + t * I with hs
  have hsre : s.re = 2 := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs] at this
  have h := hasSum_P hRH (s := s) (by rw [hsre]; norm_num) hs1
  have h' : HasSum (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * ((3 / 2) / (9 / 4 + (t - (ρ : ℂ).im) ^ 2)))
      (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re := by
    have h2 : HasSum (fun ρ : StripZero => (zeroMult ρ.1 : ℝ) * ((3 / 2) / (9 / 4 + (t - ρ.1.im) ^ 2)))
        (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re := by
      convert h using 2 with ρ
      rw [norm_mult, sq_norm_sub_zero hRH s ρ, hsre, hsim]
      norm_num
      left; rfl
    exact h2
  have hle : ∀ ρ : C, kz t ρ ≤ (3 / 2) *
      ((zeroMult (ρ : ℂ) : ℝ) * ((3 / 2) / (9 / 4 + (t - (ρ : ℂ).im) ^ 2))) := fun ρ => by
    unfold kz
    have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
    set v := t - (ρ : ℂ).im
    rw [div_le_iff₀ (by positivity)]
    have e : 3 / 2 * ((zeroMult (ρ : ℂ) : ℝ) * (3 / 2 / (9 / 4 + v ^ 2))) * (1 + v ^ 2)
        = (zeroMult (ρ : ℂ) : ℝ) * (9 / 4 * (1 + v ^ 2) / (9 / 4 + v ^ 2)) := by
      field_simp; ring
    rw [e]
    refine le_mul_of_one_le_right hm ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg v]
  have hsum := (h'.summable.mul_left (3 / 2))
  have hsm : Summable (kz t) := Summable.of_nonneg_of_le (kz_nonneg t) hle hsum
  refine ⟨hsm, ?_⟩
  rw [← h'.tsum_eq, ← tsum_mul_left]
  exact hsm.tsum_le_tsum hle hsum

/-- `1/(1 + (t − γ)²) ≤ 33/(1 + (2 − γ)²)` for `|t| < 2`. -/
lemma kz_shift_le {t : ℝ} (ht : |t| < 2) (ρ : C) : kz t ρ ≤ 33 * kz 2 ρ := by
  unfold kz
  have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
  set γ := (ρ : ℂ).im
  rw [abs_lt] at ht
  rw [div_le_iff₀ (by positivity)]
  have e : 33 * ((zeroMult (ρ : ℂ) : ℝ) / (1 + (2 - γ) ^ 2)) * (1 + (t - γ) ^ 2)
      = (zeroMult (ρ : ℂ) : ℝ) * (33 * (1 + (t - γ) ^ 2) / (1 + (2 - γ) ^ 2)) := by
    field_simp
  rw [e]
  refine le_mul_of_one_le_right hm ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t - γ + (2 - t)), sq_nonneg (t - γ - (2 - t))]

/-- **The local zero sum under RH**: `∑_ρ m_ρ/(1 + (t − γ)²) ≤ CK log(|t| + 3)`. -/
theorem zero_kernel_bound (hRH : RiemannHypothesis) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ t : ℝ, Summable (kz t) ∧ ∑' ρ, kz t ρ ≤ CK * Real.log (|t| + 3) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  set CK₀ : ℝ := 3 / 2 * (M + 8) with hCK₀
  have big : ∀ t : ℝ, 2 ≤ |t| → ∑' ρ, kz t ρ ≤ CK₀ * Real.log (|t| + 3) := by
    intro t ht
    obtain ⟨_, hle⟩ := kz_summable_le hRH t
    set s : ℂ := (2 : ℂ) + t * I with hs
    have hsre : s.re = 2 := by simp [hs]
    have hsim : s.im = t := by simp [hs]
    have hP := P_le s
    have h1 : ‖logDeriv riemannZeta s‖ ≤ M := hM s (by rw [hsre])
    have h2 : ‖1 / s‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      have : 2 ≤ ‖s‖ := by rw [← hsre]; exact Complex.re_le_norm s
      exact one_div_le_one_div_of_le (by norm_num) this
    have h3 : ‖1 / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have : 1 ≤ ‖s - 1‖ := by
        have := Complex.re_le_norm (s - 1); simp [hs] at this ⊢; linarith
      exact (div_le_one (by linarith)).mpr this
    have h4 : ‖logDeriv Gammaℝ s‖ ≤ Real.log (|t| + 3) + 5 := by
      have := norm_logDeriv_Gammaℝ_le (s := s) (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
        (by rw [hsim]; exact ht)
      rwa [hsim] at this
    have hL := one_le_log_add_three t
    have : (3 / 2 : ℝ) * (M + 1 / 2 + 1 + (Real.log (|t| + 3) + 5)) ≤ CK₀ * Real.log (|t| + 3) := by
      rw [hCK₀]; nlinarith
    calc ∑' ρ, kz t ρ ≤ 3 / 2 * (logDeriv riemannZeta s + 1 / s + 1 / (s - 1)
          + logDeriv Gammaℝ s).re := hle
      _ ≤ 3 / 2 * (M + 1 / 2 + 1 + (Real.log (|t| + 3) + 5)) := by
          gcongr; linarith
      _ ≤ _ := this
  refine ⟨33 * CK₀ * Real.log 5, by positivity, fun t => ⟨(kz_summable_le hRH t).1, ?_⟩⟩
  have hL := one_le_log_add_three t
  have hl5 : 1 ≤ Real.log 5 := one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hCK0 : 0 ≤ CK₀ := by positivity
  rcases le_or_gt 2 |t| with ht | ht
  · refine (big t ht).trans ?_
    have : CK₀ ≤ 33 * CK₀ * Real.log 5 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  · have h2 := big 2 (by norm_num)
    rw [show |(2 : ℝ)| + 3 = 5 by norm_num] at h2
    have hs2 := (kz_summable_le hRH 2).1
    have hst := (kz_summable_le hRH t).1
    calc ∑' ρ, kz t ρ ≤ ∑' ρ, 33 * kz 2 ρ := hst.tsum_le_tsum (kz_shift_le ht) (hs2.mul_left 33)
      _ = 33 * ∑' ρ, kz 2 ρ := tsum_mul_left
      _ ≤ 33 * (CK₀ * Real.log 5) := by gcongr
      _ = 33 * CK₀ * Real.log 5 * 1 := by ring
      _ ≤ 33 * CK₀ * Real.log 5 * Real.log (|t| + 3) := by gcongr

/-! ### Sums of a slowly varying weight over the zeros -/

/-- The weight `δ² log(|t| + 3)/(1 + δ²t²)`. -/
def wd (δ t : ℝ) : ℝ := δ ^ 2 * Real.log (|t| + 3) / (1 + δ ^ 2 * t ^ 2)

lemma wd_nonneg (δ t : ℝ) : 0 ≤ wd δ t := by
  unfold wd; have := one_le_log_add_three t; positivity

lemma wd_mul_log (δ t : ℝ) : wd δ t * Real.log (|t| + 3) = wJ δ t := by
  unfold wd wJ; ring

lemma wd_le_wJ (δ t : ℝ) : wd δ t ≤ wJ δ t := by
  rw [← wd_mul_log]
  exact le_mul_of_one_le_right (wd_nonneg δ t) (one_le_log_add_three t)

lemma continuous_wd (δ : ℝ) : Continuous (wd δ) := by
  unfold wd
  refine Continuous.div ?_ (by fun_prop) (fun t => by positivity)
  refine continuous_const.mul (Real.continuousOn_log.comp_continuous (by fun_prop) (fun r => ?_))
  have : 0 < |r| + 3 := by positivity
  exact this.ne'

/-- `wd δ t ≥ wd δ γ / 6` for `|t − γ| ≤ 1`. -/
lemma wd_near {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t γ : ℝ} (h : |t - γ| ≤ 1) : wd δ γ / 6 ≤ wd δ t := by
  have hl1 : Real.log (|γ| + 3) ≤ 2 * Real.log (|t| + 3) := by
    have ht : |γ| + 2 ≤ |t| + 3 := by
      have := abs_sub_abs_le_abs_sub γ t; rw [abs_sub_comm] at this; linarith
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    calc |γ| + 3 ≤ (|γ| + 2) ^ 2 := by nlinarith [abs_nonneg γ]
      _ ≤ (|t| + 3) ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
      _ = (|t| + 3) ^ (2 : ℝ) := by norm_cast
  have hd : 1 + δ ^ 2 * t ^ 2 ≤ 3 * (1 + δ ^ 2 * γ ^ 2) := by
    have h1 : t ^ 2 ≤ 2 * γ ^ 2 + 2 := by
      rw [abs_le] at h
      have hd : (t - γ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (γ - (t - γ))]
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg δ, sq_nonneg γ]
  unfold wd
  have hL := one_le_log_add_three γ
  have hLt := one_le_log_add_three t
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hδ0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  calc δ ^ 2 * Real.log (|γ| + 3) * (1 + δ ^ 2 * t ^ 2)
      ≤ δ ^ 2 * (2 * Real.log (|t| + 3)) * (3 * (1 + δ ^ 2 * γ ^ 2)) := by
        gcongr
    _ = δ ^ 2 * Real.log (|t| + 3) * ((1 + δ ^ 2 * γ ^ 2) * 6) := by ring

lemma integrable_wd_div {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) :
    Integrable fun t => wd δ t / (1 + (t - γ) ^ 2) := by
  refine (integral_wJ_le hδ hδ1).1.mono' ((continuous_wd δ).div (by fun_prop)
    (fun t => by positivity)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := wd_nonneg δ t; positivity)]
  calc wd δ t / (1 + (t - γ) ^ 2) ≤ wd δ t / 1 :=
        div_le_div_of_nonneg_left (wd_nonneg δ t) one_pos (by nlinarith [sq_nonneg (t - γ)])
    _ = wd δ t := div_one _
    _ ≤ wJ δ t := wd_le_wJ δ t

/-- The weight at `γ` is at most six times its `1/(1 + (t − γ)²)` average. -/
lemma wd_le_integral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) :
    wd δ γ ≤ 6 * ∫ t, wd δ t / (1 + (t - γ) ^ 2) := by
  have hint := integrable_wd_div hδ hδ1 γ
  have h1 : ∫ t in Icc (γ - 1) (γ + 1), wd δ t / (1 + (t - γ) ^ 2)
      ≤ ∫ t, wd δ t / (1 + (t - γ) ^ 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun t => by
      have := wd_nonneg δ t; positivity)
  have h2 : volume.real (Icc (γ - 1) (γ + 1)) • (wd δ γ / 12)
      ≤ ∫ t in Icc (γ - 1) (γ + 1), wd δ t / (1 + (t - γ) ^ 2) := by
    refine setIntegral_ge_of_const_le measurableSet_Icc (by simp) (fun t ht => ?_)
      hint.integrableOn
    have hn : |t - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hw := wd_near hδ.le hδ1 hn
    have hw0 := wd_nonneg δ γ
    have hsq : (t - γ) ^ 2 ≤ 1 := by
      have := sq_abs (t - γ); nlinarith [abs_nonneg (t - γ)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [wd_nonneg δ t]
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h2
  have : wd δ γ = 6 * ((γ + 1 - (γ - 1)) * (wd δ γ / 12)) := by ring
  rw [this]
  linarith

/-- **Weighted zero sums under RH**:
`∑_ρ m_ρ δ² log(|γ| + 3)/(1 + δ²γ²) ≤ 6 CK ∫ δ² log²(|t| + 3)/(1 + δ²t²) dt`. -/
theorem tsum_wd_le (hRH : RiemannHypothesis) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ t : ℝ, Summable (kz t) ∧ ∑' ρ, kz t ρ ≤ CK * Real.log (|t| + 3))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im) ∧
      ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im ≤ 6 * CK * ∫ t, wJ δ t := by
  have hJ := (integral_wJ_le hδ hδ1).1
  have hfin : ∀ F : Finset C, ∑ ρ ∈ F, (zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im
      ≤ 6 * CK * ∫ t, wJ δ t := by
    intro F
    have hi : ∀ ρ ∈ F, Integrable fun t => (zeroMult (ρ : ℂ) : ℝ) *
        (wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
      fun ρ _ => (integrable_wd_div hδ hδ1 _).const_mul _
    calc ∑ ρ ∈ F, (zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im
        ≤ ∑ ρ ∈ F, (zeroMult (ρ : ℂ) : ℝ) * (6 * ∫ t, wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2)) :=
          Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left (wd_le_integral hδ hδ1 _) (Nat.cast_nonneg _)
      _ = 6 * ∫ t, ∑ ρ ∈ F, (zeroMult (ρ : ℂ) : ℝ) * (wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2)) := by
          rw [integral_finsetSum F hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [integral_const_mul]; ring
      _ ≤ 6 * ∫ t, CK * wJ δ t := by
          gcongr
          · exact integrable_finsetSum F hi
          · exact hJ.const_mul _
          · intro t
            have e : ∑ ρ ∈ F, (zeroMult (ρ : ℂ) : ℝ) * (wd δ t / (1 + (t - (ρ : ℂ).im) ^ 2))
                = wd δ t * ∑ ρ ∈ F, kz t ρ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
              unfold kz; ring
            dsimp only
            rw [e, ← wd_mul_log]
            have hs : ∑ ρ ∈ F, kz t ρ ≤ CK * Real.log (|t| + 3) :=
              ((hCK t).1.sum_le_tsum F (fun ρ _ => kz_nonneg t ρ)).trans (hCK t).2
            calc wd δ t * ∑ ρ ∈ F, kz t ρ ≤ wd δ t * (CK * Real.log (|t| + 3)) :=
                  mul_le_mul_of_nonneg_left hs (wd_nonneg δ t)
              _ = CK * (wd δ t * Real.log (|t| + 3)) := by ring
      _ = 6 * CK * ∫ t, wJ δ t := by rw [integral_const_mul]; ring
  have hnn : ∀ ρ : C, 0 ≤ (zeroMult (ρ : ℂ) : ℝ) * wd δ (ρ : ℂ).im :=
    fun ρ => mul_nonneg (Nat.cast_nonneg _) (wd_nonneg δ _)
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

end zeros

end LeanClassics.Selberg
