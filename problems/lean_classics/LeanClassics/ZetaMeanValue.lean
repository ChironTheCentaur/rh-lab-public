import LeanClassics.ZetaInvMeanSquare
import LeanClassics.ZetaLogDerivMeanSquare

/-!
# For `σ > 1`, the mean values of `ζ`, `1/ζ` and `ζ'/ζ` on `Re s = σ` are `1`, `1` and `0`

`tendsto_mean_zeta`, `tendsto_mean_inv_zeta`, `tendsto_mean_logDeriv_zeta`: for `σ > 1`, as
`T → ∞`, `(1/T) ∫_0^T ζ(σ + it) dt → 1`, `(1/T) ∫_0^T 1/ζ(σ + it) dt → 1` and
`(1/T) ∫_0^T ζ'/ζ(σ + it) dt → 0`.

`tendsto_mean`: if `∑ |a_n| < ∞`, `λ_0 = 0`, `λ_n ≠ 0` for `n ≥ 1` and
`F(t) = ∑ a_n e^{i λ_n t}` is continuous, then `(1/T) ∫_0^T F(t) dt → a_0`.

Proof. Each `∫_0^T e^{iλt} dt` with `λ ≠ 0` is at most `2/|λ|`
(`ZetaMeanSquare.norm_integral_exp_le`); the tail beyond `N` is uniformly at most
`∑_{n ≥ N} |a_n|`.
-/

open Complex Real Set Filter Topology ArithmeticFunction

noncomputable section

namespace LeanClassics.ZetaMeanValue

open LeanClassics.ZetaMeanSquare (norm_integral_exp_le norm_cexp_mul continuous_term term_eq)

/-- **Mean value of an absolutely convergent exponential sum**: `(1/T) ∫_0^T F → a_0`. -/
theorem tendsto_mean {a : ℕ → ℂ} {lam : ℕ → ℝ} (h0 : lam 0 = 0) (hne : ∀ n, n ≠ 0 → lam n ≠ 0)
    (ha : Summable fun n => ‖a n‖) {F : ℝ → ℂ} (hFc : Continuous F)
    (hF : ∀ t, F t = ∑' n, a n * cexp ((lam n : ℂ) * t * I)) :
    Tendsto (fun T : ℝ => (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 (a 0)) := by
  have hnf : ∀ (t : ℝ) n, ‖a n * cexp ((lam n : ℂ) * t * I)‖ = ‖a n‖ := fun t n => by
    rw [norm_mul, norm_cexp_mul, mul_one]
  have hsf : ∀ t : ℝ, Summable fun n => a n * cexp ((lam n : ℂ) * t * I) := fun t =>
    Summable.of_norm (by simpa only [hnf t] using ha)
  set P : ℕ → ℝ → ℂ := fun N t => ∑ n ∈ Finset.range N, a n * cexp ((lam n : ℂ) * t * I)
  have hPc : ∀ N, Continuous (P N) := fun N =>
    continuous_finsetSum _ fun n _ => continuous_term _ _
  have htail : ∀ N t, ‖F t - P N t‖ ≤ ∑' k, ‖a (k + N)‖ := fun N t => by
    have e := (hsf t).sum_add_tsum_nat_add N
    rw [hF t, ← e, add_sub_cancel_left]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · simpa only [hnf t] using (summable_nat_add_iff N).mpr ha
    · simp only [hnf t]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_sum_nat_add fun n => ‖a n‖)).2 (ε / 2)
    (by positivity)).exists
  -- finite part: `∫ P_{N+1} = a_0 T + O(K)`
  set K : ℝ := ∑ n ∈ Finset.range (N + 1), if n = 0 then 0 else ‖a n‖ * (2 / |lam n|)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun n _ => by split_ifs <;> positivity
  refine ⟨max 1 (2 * K / ε + 1), fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTK : 2 * K / ε < T := by linarith [le_max_right 1 (2 * K / ε + 1)]
  have hint : ∀ G : ℝ → ℂ, Continuous G →
      IntervalIntegrable G MeasureTheory.volume 0 T := fun G hG => hG.intervalIntegrable _ _
  have hfin : ‖(∫ t in (0 : ℝ)..T, P (N + 1) t) - a 0 * T‖ ≤ K := by
    simp only [P]
    rw [intervalIntegral.integral_finsetSum fun n _ => (continuous_term _ _).intervalIntegrable _ _,
      Finset.sum_range_succ', h0]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hK : K = ∑ k ∈ Finset.range N, ‖a (k + 1)‖ * (2 / |lam (k + 1)|) := by
      simp only [K]; rw [Finset.sum_range_succ']; simp
    rw [add_sub_assoc, mul_comm (T : ℂ) (a 0), sub_self, add_zero, hK]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [intervalIntegral.integral_const_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_exp_le (hne _ (Nat.succ_ne_zero n)) T)
      (norm_nonneg _)
  have htl : ‖∫ t in (0 : ℝ)..T, (F t - P (N + 1) t)‖ ≤ ε / 2 * T := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => F t - P (N + 1) t) (C := ε / 2) fun t _ =>
        (htail (N + 1) t).trans (le_trans ?_ hN.le)
    · rwa [sub_zero, abs_of_pos hT0] at this
    · have e := ((summable_nat_add_iff N).mpr ha).sum_add_tsum_nat_add 1
      simp only [Finset.range_one, Finset.sum_singleton] at e
      rw [← e]
      have : ∑' k, ‖a (k + 1 + N)‖ = ∑' k, ‖a (k + (N + 1))‖ := tsum_congr fun k => by
        rw [add_assoc, add_comm 1 N]
      rw [this]
      linarith [norm_nonneg (a (0 + N))]
  rw [dist_eq_norm]
  have e : (1 / T : ℂ) * (∫ t in (0 : ℝ)..T, F t) - a 0 =
      (1 / T : ℂ) * ((∫ t in (0 : ℝ)..T, (F t - P (N + 1) t)) +
        ((∫ t in (0 : ℝ)..T, P (N + 1) t) - a 0 * T)) := by
    rw [intervalIntegral.integral_sub (hint F hFc) (hint _ (hPc _))]
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    field_simp
    ring
  rw [e, norm_mul]
  have hTn : ‖(1 / T : ℂ)‖ = 1 / T := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  rw [hTn]
  calc 1 / T * ‖(∫ t in (0 : ℝ)..T, (F t - P (N + 1) t)) +
        ((∫ t in (0 : ℝ)..T, P (N + 1) t) - a 0 * T)‖
      ≤ 1 / T * (ε / 2 * T + K) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add htl hfin))
          (by positivity)
    _ = ε / 2 + K / T := by field_simp
    _ < ε := by
        have : K / T < ε / 2 := by
          rw [div_lt_iff₀ hT0]; rw [div_lt_iff₀ hε] at hTK; linarith
        linarith

lemma lam_ne {n : ℕ} (hn : n ≠ 0) : -Real.log ((n : ℝ) + 1) ≠ 0 := by
  have : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith)
  linarith

lemma ne_one_of {σ : ℝ} (hσ : 1 < σ) (t : ℝ) : (σ : ℂ) + t * I ≠ 1 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith

lemma continuous_zeta {σ : ℝ} (hσ : 1 < σ) :
    Continuous fun t : ℝ => riemannZeta ((σ : ℂ) + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (differentiableAt_riemannZeta (ne_one_of hσ t)).continuousAt.comp
    (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)

lemma summable_rpow {σ : ℝ} (hσ : 1 < σ) : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
  simpa using this

/-- **For `σ > 1`, `(1/T) ∫_0^T ζ(σ + it) dt → 1`.** -/
theorem tendsto_mean_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, riemannZeta ((σ : ℂ) + t * I))
      atTop (𝓝 1) := by
  have h := tendsto_mean (a := fun n => ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ))
    (lam := fun n => -Real.log ((n : ℝ) + 1)) (by simp) (fun n hn => lam_ne hn)
    (by
      refine (summable_rpow hσ).congr fun n => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)])
    (continuous_zeta hσ) (fun t => by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ)]
      exact tsum_congr fun n => term_eq n σ t)
  simpa using h

/-- **For `σ > 1`, `(1/T) ∫_0^T 1/ζ(σ + it) dt → 1`.** -/
theorem tendsto_mean_inv_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, (riemannZeta ((σ : ℂ) + t * I))⁻¹)
      atTop (𝓝 1) := by
  have hμ : ∀ n : ℕ, |(moebius n : ℝ)| ≤ 1 := fun n => by
    have := abs_moebius_le_one (n := n)
    exact_mod_cast this
  have h := tendsto_mean
    (a := fun n => ((((moebius (n + 1) : ℝ)) * ((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ))
    (lam := fun n => -Real.log ((n : ℝ) + 1)) (by simp) (fun n hn => lam_ne hn)
    (by
      refine (summable_rpow hσ).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (hμ _))
    (F := fun t : ℝ => (riemannZeta ((σ : ℂ) + t * I))⁻¹)
    (by
      rw [continuous_iff_continuousAt]
      intro t
      exact ((continuous_zeta hσ).continuousAt).inv₀
        (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ)))
    (fun t => by
      rw [ZetaInvMeanSquare.inv_zeta_eq (by simpa using hσ)]
      refine tsum_congr fun n => ?_
      rw [term_eq n σ t]
      push_cast
      ring)
  simpa using h

/-- **For `σ > 1`, `(1/T) ∫_0^T ζ'/ζ(σ + it) dt → 0`.** -/
theorem tendsto_mean_logDeriv_zeta {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => (1 / T : ℂ) * ∫ t in (0 : ℝ)..T,
      deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)) atTop (𝓝 0) := by
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have h := tendsto_mean
    (a := fun n => (((vonMangoldt (n + 1)) * ((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ))
    (lam := fun n => -Real.log ((n : ℝ) + 1)) (by simp) (fun n hn => lam_ne hn)
    (by
      have h := (summable_nat_add_iff 1).mpr (LSeriesSummable_vonMangoldt hσc).norm
      refine h.congr fun n => ?_
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
        Real.rpow_neg (by positivity), div_eq_mul_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity))]
      push_cast; ring)
    (F := fun t : ℝ => -deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I))
    (by
      rw [continuous_iff_continuousAt]
      intro t
      have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
      have h1 : ContinuousAt (deriv riemannZeta) ((σ : ℂ) + t * I) :=
        (hdiff.analyticAt (hopen.mem_nhds (ne_one_of hσ t))).deriv.continuousAt
      exact ((h1.comp (f := fun t : ℝ => (σ : ℂ) + t * I) hc).neg).div
        ((continuous_zeta hσ).continuousAt)
        (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ)))
    (fun t => by
      rw [ZetaLogDerivMeanSquare.neg_logDeriv_eq (by simpa using hσ)]
      refine tsum_congr fun n => ?_
      rw [term_eq n σ t]
      push_cast
      ring)
  have h' := h.neg
  simp only [neg_div, intervalIntegral.integral_neg, mul_neg, neg_neg] at h'
  simpa using h'

end LeanClassics.ZetaMeanValue
