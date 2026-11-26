import LeanClassics.ZetaMeanSquare

/-!
# For `σ > 1`, `(1/T) ∫_0^T |ζ'/ζ(σ + it)|² dt → ∑ Λ(n)² n^{−2σ}`

`tendsto_mean_sq_logDeriv_zeta`: for `σ > 1`,
`(1/T) ∫_0^T |ζ'(σ + it)/ζ(σ + it)|² dt → ∑_{n ≥ 1} Λ(n)² n^{−2σ}` as `T → ∞`.

Proof. `−ζ'/ζ(s) = ∑ Λ(n) n^{−s}` for `Re s > 1` (Mathlib's
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`), then `ZetaMeanSquare.tendsto_mean_sq` with
`a_n = Λ(n + 1)(n + 1)^{−σ}`, `λ_n = −log(n + 1)`.
-/

open Complex Real Set Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation

noncomputable section

namespace LeanClassics.ZetaLogDerivMeanSquare

open LeanClassics.ZetaMeanSquare (term_eq tendsto_mean_sq)

/-- `−ζ'/ζ(s) = ∑_{n ≥ 0} Λ(n + 1)/(n + 1)^s` for `Re s > 1`. -/
lemma neg_logDeriv_eq {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      ∑' n : ℕ, (vonMangoldt (n + 1) : ℂ) * (1 / ((n : ℂ) + 1) ^ s) := by
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries,
    (LSeriesSummable_vonMangoldt hs).tsum_eq_zero_add, term_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast
  ring

/-- **For `σ > 1`, `(1/T) ∫_0^T |ζ'/ζ(σ + it)|² dt → ∑_{n ≥ 1} Λ(n)² n^{−2σ}`.** -/
theorem tendsto_mean_sq_logDeriv_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T,
        ‖deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, (vonMangoldt (n + 1)) ^ 2 * (((n : ℝ) + 1) ^ (-σ)) ^ 2)) := by
  set a : ℕ → ℂ := fun n => (((vonMangoldt (n + 1)) * ((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set lam : ℕ → ℝ := fun n => -Real.log ((n : ℝ) + 1)
  have hinj : Function.Injective lam := by
    intro m n h
    have h' : Real.log ((m : ℝ) + 1) = Real.log ((n : ℝ) + 1) := by
      simpa [lam] using h
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) h'
    exact_mod_cast add_right_cancel this
  have hna : ∀ n, ‖a n‖ = vonMangoldt (n + 1) * ((n : ℝ) + 1) ^ (-σ) := fun n => by
    simp only [a, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity))
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  have ha : Summable fun n => ‖a n‖ := by
    have h := (summable_nat_add_iff 1).mpr (LSeriesSummable_vonMangoldt hσc).norm
    refine h.congr fun n => ?_
    rw [hna, term_of_ne_zero (Nat.succ_ne_zero n), norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
      Real.rpow_neg (by positivity), div_eq_mul_inv]
    push_cast; ring
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 1 := fun t h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hFc : Continuous fun t : ℝ =>
      -deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    have h1 : ContinuousAt (deriv riemannZeta) ((σ : ℂ) + t * I) :=
      (hdiff.analyticAt (hopen.mem_nhds (hne t))).deriv.continuousAt
    have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
      (differentiableAt_riemannZeta (hne t)).continuousAt
    exact ((h1.comp (f := fun t : ℝ => (σ : ℂ) + t * I) hc).neg).div
      (h2.comp (f := fun t : ℝ => (σ : ℂ) + t * I) hc)
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))
  have hF : ∀ t : ℝ, -deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I) =
      ∑' n, a n * cexp ((lam n : ℂ) * t * I) := fun t => by
    rw [neg_logDeriv_eq (by simpa using hσ)]
    refine tsum_congr fun n => ?_
    rw [term_eq n σ t]
    simp only [a, lam]
    push_cast
    ring
  have h := tendsto_mean_sq hinj ha hFc hF
  simp only [neg_div, norm_neg] at h
  convert h using 2
  refine tsum_congr fun n => ?_
  rw [hna, mul_pow]

end LeanClassics.ZetaLogDerivMeanSquare
