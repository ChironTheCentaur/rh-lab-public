import LeanClassics.UnifyMaster

/-!
# Littlewood's rate, the `isBigO` half: the RH-false case and the conditional glue

The open question (`PiLiPsiRate`, plant line 3) is whether `ψ(x) − x = O(√x log log log x)` fails. This file
settles the case where RH is false and gives the glue that a conditional large-values result lands into.

* `rate_isBigO_rpow`: `√x · log log log x = O(x^{1/2+ε})` for every `ε > 0`.
* `riemannHypothesis_of_psi_isBigO_rate` (and `theta`, `primeCounting`): if `ψ(x) − x = O(√x log log log x)` then
  RH, by the master TFAE row (von Koch). So `not_psi_isBigO_rate_of_not_RH`: if RH fails, so does the bound; the
  open part of the question is exactly the RH case.
* `not_psi_isBigO_rate_of_frequently`: if `ψ(x) − x > c √x (log log log x)^{1+δ}` for arbitrarily large `x`
  (some `c, δ > 0`; Montgomery's conjecture, or Lamzouri's theorem under ELI, give `δ = 1`), then
  `ψ(x) − x ≠ O(√x log log log x)`.
-/

open Filter Asymptotics Real

noncomputable section

namespace LeanClassics.LittlewoodBigO

open LeanClassics.UnifyMaster

/-- `log log log x`. -/
def lll (x : ℝ) : ℝ := Real.log (Real.log (Real.log x))

lemma tendsto_lll : Tendsto lll atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

lemma abs_lll_le_log : ∀ᶠ x : ℝ in atTop, |lll x| ≤ Real.log x := by
  filter_upwards [tendsto_lll.eventually_ge_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with x h0 h1 h2
  rw [abs_of_nonneg h0]
  simp only [Function.comp] at h2
  have a := Real.log_le_sub_one_of_pos h1
  have b := Real.log_le_sub_one_of_pos h2
  unfold lll
  linarith

lemma lll_isBigO_rpow {ε : ℝ} (hε : 0 < ε) : lll =O[atTop] fun x : ℝ => x ^ ε := by
  have h1 : lll =O[atTop] Real.log := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [abs_lll_le_log, Real.tendsto_log_atTop.eventually_ge_atTop 0] with x h h0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, one_mul]
    exact h
  exact h1.trans (isLittleO_log_rpow_atTop hε).isBigO

/-- **`√x · log log log x = O(x^{1/2+ε})`.** -/
theorem rate_isBigO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => √x * lll x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := by
  have hs : (fun x : ℝ => √x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2) :=
    IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [Real.sqrt_eq_rpow, one_mul])
  refine (hs.mul (lll_isBigO_rpow hε)).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_add hx]

/-- A rate that is `O(x^{1/2+ε})` for every `ε > 0`, bounding `ψ(x) − x`, forces RH. -/
theorem riemannHypothesis_of_psi_isBigO {f : ℝ → ℝ}
    (hf : ∀ ε > 0, f =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε))
    (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] f) : RiemannHypothesis :=
  riemannHypothesis_iff_psi_bound_of_master.2 fun ε hε => h.trans (hf ε hε)

/-- **`ψ(x) − x = O(√x log log log x)` implies RH.** -/
theorem riemannHypothesis_of_psi_isBigO_rate
    (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x) : RiemannHypothesis :=
  riemannHypothesis_of_psi_isBigO (fun _ hε => rate_isBigO_rpow hε) h

/-- **`θ(x) − x = O(√x log log log x)` implies RH.** -/
theorem riemannHypothesis_of_theta_isBigO_rate
    (h : (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => √x * lll x) : RiemannHypothesis :=
  riemannHypothesis_iff_theta_bound_of_master.2 fun _ hε => h.trans (rate_isBigO_rpow hε)

/-- **`π(x) − Li(x) = O(√x log log log x)` implies RH** (Littlewood's rate for π − Li carries a further
`1/log x`; this hypothesis is weaker). -/
theorem riemannHypothesis_of_primeCounting_isBigO_rate
    (h : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t) =O[atTop]
      fun x : ℝ => √x * lll x) : RiemannHypothesis :=
  riemannHypothesis_iff_primeCounting_bound_of_master.2 fun _ hε => h.trans (rate_isBigO_rpow hε)

/-- **If RH fails, `ψ(x) − x ≠ O(√x log log log x)`.** -/
theorem not_psi_isBigO_rate_of_not_RH (hRH : ¬RiemannHypothesis) :
    ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x :=
  fun h => hRH (riemannHypothesis_of_psi_isBigO_rate h)

/-- **If RH fails, `θ(x) − x ≠ O(√x log log log x)`.** -/
theorem not_theta_isBigO_rate_of_not_RH (hRH : ¬RiemannHypothesis) :
    ¬(fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => √x * lll x :=
  fun h => hRH (riemannHypothesis_of_theta_isBigO_rate h)

/-- **Glue for conditional large values.** If `|E(x)| > c √x (log log log x)^{1+δ}` for arbitrarily large
`x`, then `E ≠ O(√x log log log x)`. -/
theorem not_isBigO_rate_of_frequently {E : ℝ → ℝ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hfr : ∃ᶠ x : ℝ in atTop, c * √x * lll x ^ (1 + δ) < |E x|) :
    ¬E =O[atTop] fun x : ℝ => √x * lll x := by
  intro h
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  have hpow : Tendsto (fun x => lll x ^ δ) atTop atTop := (tendsto_rpow_atTop hδ).comp tendsto_lll
  obtain ⟨x, h1, h2, h3, h4⟩ := (hfr.and_eventually ((hC.bound).and
    ((tendsto_lll.eventually_gt_atTop 0).and (hpow.eventually_gt_atTop (C / c))))).exists
  have hl : 0 < lll x := h3
  have hx : 0 < √x := by
    by_contra hx
    have : √x = 0 := le_antisymm (not_lt.mp hx) (Real.sqrt_nonneg x)
    rw [this] at h1
    simp only [mul_zero, zero_mul] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, this, zero_mul, abs_zero, mul_zero] at h2
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hx hl)] at h2
  have e : lll x ^ (1 + δ) = lll x * lll x ^ δ := by
    rw [Real.rpow_add hl, Real.rpow_one]
  rw [e] at h1
  have hk : C < c * lll x ^ δ := by rwa [div_lt_iff₀' hc] at h4
  have : C * (√x * lll x) < c * √x * (lll x * lll x ^ δ) := by
    have := mul_lt_mul_of_pos_right hk (mul_pos hx hl)
    linarith [this]
  linarith

/-- **Conditional glue for ψ**: large values at rate `(log log log x)^{1+δ}` (Montgomery's conjecture or
Lamzouri's ELI theorem, `δ = 1`) give `ψ(x) − x ≠ O(√x log log log x)`. -/
theorem not_psi_isBigO_rate_of_frequently {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hfr : ∃ᶠ x : ℝ in atTop, c * √x * lll x ^ (1 + δ) < Chebyshev.psi x - x) :
    ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x :=
  not_isBigO_rate_of_frequently hc hδ (hfr.mono fun _ h => h.trans_le (le_abs_self _))

end LeanClassics.LittlewoodBigO
