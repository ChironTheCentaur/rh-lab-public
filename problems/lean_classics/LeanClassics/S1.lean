import LeanClassics.S1Dirichlet
import LeanClassics.S1Lower

/-!
# Littlewood (1924): `S₁(T) = ∫₀ᵀ S(t) dt = O(log T)`

`S(T) = π⁻¹ arg ζ(1/2 + iT)`, the argument obtained by continuous variation along the segments
`2 → 2 + iT → 1/2 + iT` starting from `arg ζ(2) = 0` (Titchmarsh, *Theory of the Riemann
zeta-function*, §9.3), i.e.

  `π S(T) = Im ( i ∫₀ᵀ ζ'/ζ(2 + it) dt − ∫_{1/2}^{2} ζ'/ζ(σ + iT) dσ )`

(`argVar`). This is the classical definition at every `T` that is not the ordinate of a zero; at
the countably many ordinates the value is irrelevant to `∫₀ᵀ S`.

**Theorem** (Littlewood; Titchmarsh Thm 9.9): `S` is integrable on every `[0, T]` and
`∫₀ᵀ S(t) dt = O(log T)`. Unconditional.

Proof: `∫₀ᵀ π S = ∫₀ᵀ A − ∫₀ᵀ H` with `A(t) = arg ζ(2 + it)` and `H` the horizontal changes.
`∫₀ᵀ A` is bounded (`S1Dirichlet`); `∫₀ᵀ H = ∫_{1/2}^{2} log‖ζ(σ)‖ dσ − ∫_{1/2}^{2} log‖ζ(σ + iT)‖ dσ`
(`S1Fubini`); and the last integral is `O(log T)` (`S1Lower`).
-/

open Complex Real Set MeasureTheory Filter Asymptotics

noncomputable section

namespace LeanClassics.S1

/-- `π S(T)`: the continuous variation of `arg ζ` along `2 → 2 + iT → 1/2 + iT`. -/
def argVar (T : ℝ) : ℝ :=
  (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I))
    - ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I)).im

/-- `S(T) = π⁻¹ arg ζ(1/2 + iT)`. -/
def S (T : ℝ) : ℝ := argVar T / Real.pi

/-- The side `σ = 2`: `A(t) = arg ζ(2 + it)`. -/
def A (t : ℝ) : ℝ := (I * ∫ u in (0 : ℝ)..t, logDeriv riemannZeta (2 + u * I)).im

/-- The horizontal side at height `t`, as a real integral. -/
def H (t : ℝ) : ℝ := ∫ σ in (1 / 2 : ℝ)..2, F σ t

lemma continuous_A : Continuous A := by
  have : A = fun t : ℝ => (P (2 + (t : ℂ) * I)).im := funext A_eq
  rw [this]
  exact Complex.continuous_im.comp continuous_P_two

lemma argVar_ae_eq (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), argVar t = A t - H t := by
  filter_upwards [ae_intervalIntegrable_horizontal T] with t ht
  have h := Complex.imCLM.intervalIntegral_comp_comm ht
  simp only [Complex.imCLM_apply] at h
  rw [argVar, sub_im, A, H, ← h]
  rfl

lemma intervalIntegrable_argVar {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable argVar volume 0 T := by
  have h1 : IntervalIntegrable (fun t => A t - H t) volume 0 T :=
    (continuous_A.intervalIntegrable 0 T).sub (intervalIntegrable_H hT)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at h1 ⊢
  exact h1.congr_fun_ae (by
    filter_upwards [argVar_ae_eq T] with t ht using ht.symm)

/-- **`S` is integrable on `[0, T]`.** -/
theorem intervalIntegrable_S {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable S volume 0 T :=
  (intervalIntegrable_argVar hT).div_const _

lemma integral_argVar_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, argVar t = (∫ t in (0 : ℝ)..T, A t) - ∫ t in (0 : ℝ)..T, H t := by
  have hHi : IntervalIntegrable H volume 0 T := intervalIntegrable_H hT
  rw [← intervalIntegral.integral_sub (continuous_A.intervalIntegrable 0 T) hHi]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact integral_congr_ae (argVar_ae_eq T)

/-- The difference `log‖ζ(σ)‖ − log‖ζ(σ + iT)‖` is integrable on `[1/2, 2]` (Fubini). -/
lemma intervalIntegrable_log_diff {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun σ : ℝ => Real.log ‖riemannZeta σ‖ - Real.log ‖riemannZeta (σ + T * I)‖)
      volume (1 / 2) 2 := by
  have h := (integrable_F T).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine Integrable.congr h ?_
  have hnull : volume (badSigma T) = 0 := (badSigma_finite T).measure_zero _
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with σ hσ hbad
  rw [← integral_F_eq_of_not_mem hT (Ioc_subset_Icc_self hσ) hbad,
    intervalIntegral.integral_of_le hT]
  rfl

/-- `log ‖ζ(σ)‖` is integrable on `[1/2, 2]` (through the pole at `σ = 1`). -/
lemma intervalIntegrable_log_norm_zeta_real :
    IntervalIntegrable (fun σ : ℝ => Real.log ‖riemannZeta σ‖) volume (1 / 2) 2 := by
  obtain ⟨C, hC⟩ := integral_log_norm_zeta_bound
  have h1 := intervalIntegrable_log_diff (T := 26) (by norm_num)
  have h2 := (hC 26 le_rfl).1
  simpa using h1.add h2

/-- **Littlewood's theorem, explicit form.** -/
theorem S1_bound : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |∫ t in (0 : ℝ)..T, S t| ≤ C * Real.log T := by
  obtain ⟨CA, hCA⟩ := integral_A_bounded
  obtain ⟨CJ, hCJ⟩ := integral_log_norm_zeta_bound
  set K₀ : ℝ := ∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta σ‖ with hK₀
  refine ⟨(|CA| + |K₀| + |CJ|) / Real.pi, 26, fun T hT => ?_⟩
  have hT0 : 0 ≤ T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  obtain ⟨hJint, hJ⟩ := hCJ T hT
  have hH : ∫ t in (0 : ℝ)..T, H t =
      K₀ - ∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta (σ + T * I)‖ := by
    simp only [H]
    rw [integral_H_eq hT0, intervalIntegral.integral_sub intervalIntegrable_log_norm_zeta_real
      hJint]
  have hA : |∫ t in (0 : ℝ)..T, A t| ≤ CA := hCA T
  have hS : ∫ t in (0 : ℝ)..T, S t = (∫ t in (0 : ℝ)..T, argVar t) / Real.pi := by
    simp only [S, intervalIntegral.integral_div]
  rw [hS, integral_argVar_eq hT0, hH, abs_div, abs_of_pos Real.pi_pos,
    div_le_iff₀ Real.pi_pos]
  set J := ∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta (σ + T * I)‖
  have h1 : |(∫ t in (0 : ℝ)..T, A t) - (K₀ - J)| ≤ CA + |K₀| + CJ * Real.log T := by
    have := abs_sub (∫ t in (0 : ℝ)..T, A t) (K₀ - J)
    have := abs_sub K₀ J
    linarith
  have h2 : CA + |K₀| + CJ * Real.log T ≤ (|CA| + |K₀| + |CJ|) * Real.log T := by
    have := le_abs_self CA
    have := le_abs_self CJ
    have h3 : CJ * Real.log T ≤ |CJ| * Real.log T :=
      mul_le_mul_of_nonneg_right (le_abs_self CJ) (by linarith)
    nlinarith [abs_nonneg CA, abs_nonneg K₀]
  have e : (|CA| + |K₀| + |CJ|) / Real.pi * Real.log T * Real.pi =
      (|CA| + |K₀| + |CJ|) * Real.log T := by
    field_simp
  rw [e]
  linarith

/-- **Littlewood's theorem.** `S₁(T) = ∫₀ᵀ S(t) dt = O(log T)` as `T → ∞`. -/
theorem S1_isBigO : (fun T : ℝ => ∫ t in (0 : ℝ)..T, S t) =O[atTop] Real.log := by
  obtain ⟨C, T₀, h⟩ := S1_bound
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_of_max_le_right hT))]
  exact h T (le_of_max_le_left hT)

/-- The integrand `S(t)`, written with Mathlib's `riemannZeta` and `deriv` only. -/
lemma S_eq (t : ℝ) : S t = (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi := rfl

/-- **Littlewood's theorem, Mathlib-only statement.** With
`π S(t) = Im (i ∫₀ᵗ ζ'/ζ(2 + iu) du − ∫_{1/2}^{2} ζ'/ζ(σ + it) dσ)`, `S` is integrable on every
`[0, T]` and `∫₀ᵀ S(t) dt = O(log T)`. -/
theorem littlewood_S1 :
    (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => (I * (∫ u in (0 : ℝ)..t,
        deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
      - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
        / Real.pi) volume 0 T) ∧
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, (I * (∫ u in (0 : ℝ)..t,
        deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
      - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
        / Real.pi) =O[atTop] Real.log :=
  ⟨fun _ hT => intervalIntegrable_S hT, S1_isBigO⟩

end LeanClassics.S1
