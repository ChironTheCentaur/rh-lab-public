/-
**Horizontal sides** (piece 3 of `problems/speiser/LM_PLAN.md`).

`horizontal_bound_two_line_from` is zeta23's `Generic.horizontal_bound_two_line` (Landau's partial fraction about
`2 + iT`) with the segment `[1/2, 2]` replaced by `[a, 2]`, `1/2 ≤ a ≤ 2`, and the hypothesis weakened to `f ≠ 0`
on the segment itself; the proof is zeta23's, re-run with `a`.
Instances: `f = Ψ` (inputs as for zeta23's `hardyW`, with `L₂` doubled) and `f = 3ζ`.
-/
import SpeiserLM.RealPart

open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped ComplexConjugate

noncomputable section

namespace SpeiserLM

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount Zeta23.XiPrime.ZeroCount.Generic

/-- **Horizontal sides from `a`**: zeta23's generic horizontal bound on `[a, 2]`. -/
theorem horizontal_bound_two_line_from {f : ℂ → ℂ} {Cf t₀ : ℝ} {k : ℕ}
    (hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (closedBall (2 + t * I) (91 / 50)))
    (hCf : 0 < Cf)
    (hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| → ‖f s‖ ≤ Cf * |s.im| ^ k)
    (hlow' : ∀ t : ℝ, t₀ ≤ |t| → 1 ≤ ‖f (2 + t * I)‖) :
    ∃ C t₁ : ℝ, 0 < C ∧ 4 ≤ t₁ ∧ t₀ ≤ t₁ ∧ ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → ∀ T : ℝ, t₁ ≤ |T| →
    (∀ σ : ℝ, a ≤ σ → σ ≤ 2 → f (σ + T * I) ≠ 0) →
    |(∫ σ in a..2, logDeriv f (σ + T * I)).im| ≤ C * Real.log (|T| + 3) := by
  classical
  obtain ⟨C, t₁, hC, ht₁, ht₀, hpf⟩ := logDeriv_partial_fraction_two_line hfa hCf hgrow hlow'
  refine ⟨5 * C, t₁, by positivity, ht₁, ht₀, fun a ha1 ha2 T hT hgood => ?_⟩
  obtain ⟨-, Z, hZset, hZcount, hZpf⟩ := hpf T hT
  have hfaT := hfa T (le_trans ht₀ hT)
  set s₀ : ℂ := 2 + T * I with hs₀
  have hL := Real.log_nonneg (by linarith [abs_nonneg T] : (1:ℝ) ≤ |T| + 3)
  -- facts at segment points
  have hseg : ∀ σ ∈ Icc a 2,
      ((σ : ℂ) + T * I) ∈ closedBall s₀ (3 / 2) ∧ 0 < ((σ : ℂ) + T * I).re ∧ f ((σ : ℂ) + T * I) ≠ 0 := by
    intro σ hσ
    have hre : ((σ : ℂ) + T * I).re = σ := by simp
    refine ⟨?_, by rw [hre]; linarith [hσ.1], ?_⟩
    · rw [mem_closedBall, Complex.dist_eq]
      have : (σ : ℂ) + T * I - s₀ = ((σ - 2 : ℝ) : ℂ) := by
        simp [hs₀]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    · intro h0
      exact hgood σ hσ.1 hσ.2 h0
  -- zeros in Z are zeros of ξ′, hence off the line Im = T
  have hZoff : ∀ ρ ∈ Z, ∀ σ ∈ Icc a 2, (σ : ℂ) + T * I ≠ ρ := by
    intro ρ hρ σ hσ hEq
    have hρ' : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZset] at hρ'
    obtain ⟨-, hρ0⟩ := hρ'
    exact (hseg σ hσ).2.2 (by rw [hEq]; exact hρ0)
  have hZoff' : ∀ ρ ∈ Z, ∀ σ ∈ uIcc a 2, (σ : ℂ) + T * I ≠ ρ := by
    rw [uIcc_of_le ha2]; exact hZoff
  -- the partial-fraction sum along the segment and the remainder
  set PF : ℝ → ℂ := fun σ => ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / ((σ : ℂ) + T * I - ρ) with hPF
  set E : ℝ → ℂ := fun σ => logDeriv f ((σ : ℂ) + T * I) - PF σ with hE
  have hEbound : ∀ σ ∈ Set.uIoc a 2, ‖E σ‖ ≤ C * Real.log (|T| + 3) := by
    intro σ hσ
    have hσ' : σ ∈ Icc a 2 := by
      rw [uIoc_of_le ha2] at hσ
      exact ⟨hσ.1.le, hσ.2⟩
    obtain ⟨hball, _, hY⟩ := hseg σ hσ'
    exact hZpf _ hball hY
  -- continuity / integrability
  have hcontLD : ContinuousOn (fun σ : ℝ => logDeriv f ((σ : ℂ) + T * I)) (uIcc a 2) := by
    intro σ hσ
    rw [uIcc_of_le ha2] at hσ
    obtain ⟨hball, hre, hY⟩ := hseg σ hσ
    have ha : AnalyticAt ℂ f ((σ : ℂ) + T * I) :=
      hfaT _ (closedBall_subset_closedBall (by norm_num) hball)
    have hc : ContinuousAt (logDeriv f) ((σ : ℂ) + T * I) := by
      have := (ha.deriv.continuousAt).div ha.continuousAt hY
      simpa only [logDeriv] using this
    exact (hc.comp (f := fun σ : ℝ => (σ : ℂ) + T * I) (by fun_prop)).continuousWithinAt
  have hintLD : IntervalIntegrable (fun σ : ℝ => logDeriv f ((σ : ℂ) + T * I)) volume a 2 :=
    hcontLD.intervalIntegrable
  have hintTerm : ∀ ρ ∈ Z, IntervalIntegrable
      (fun σ : ℝ => (analyticOrderNatAt f ρ : ℂ) / ((σ : ℂ) + T * I - ρ)) volume a 2 := by
    intro ρ hρ
    have := (intervalIntegrable_inv_sub (hZoff' ρ hρ)).const_mul (analyticOrderNatAt f ρ : ℂ)
    exact this.congr fun σ _ => by simp [div_eq_mul_inv]
  have hintPF : IntervalIntegrable PF volume a 2 := by
    have := IntervalIntegrable.sum Z hintTerm
    exact this.congr fun σ _ => by simp [hPF, Finset.sum_apply]
  have hintE : IntervalIntegrable E volume a 2 := hintLD.sub hintPF
  -- split the integral
  have hsplit : (∫ σ in a..2, logDeriv f ((σ : ℂ) + T * I))
      = (∫ σ in a..2, PF σ) + ∫ σ in a..2, E σ := by
    rw [← integral_add hintPF hintE]
    apply integral_congr
    intro σ _
    simp [hE]
  -- the partial-fraction part: Im = Σ m_ρ · Im ∫ (s−ρ)⁻¹, each |·| ≤ π
  have hPFint : (∫ σ in a..2, PF σ)
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * ∫ σ in a..2, ((σ : ℂ) + T * I - ρ)⁻¹ := by
    simp only [hPF]
    rw [integral_finsetSum hintTerm]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp only [div_eq_mul_inv]
    exact intervalIntegral.integral_const_mul _ _
  have hPFim : |(∫ σ in a..2, PF σ).im| ≤ Real.pi * (C * Real.log (|T| + 3)) := by
    rw [hPFint, Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ ρ ∈ Z, |((analyticOrderNatAt f ρ : ℂ)
        * ∫ σ in a..2, ((σ : ℂ) + T * I - ρ)⁻¹).im|
        ≤ (analyticOrderNatAt f ρ : ℝ) * Real.pi := by
      intro ρ hρ
      have him : ((analyticOrderNatAt f ρ : ℂ) * ∫ σ in a..2, ((σ : ℂ) + T * I - ρ)⁻¹).im
          = (analyticOrderNatAt f ρ : ℝ) * (∫ σ in a..2, ((σ : ℂ) + T * I - ρ)⁻¹).im := by
        rw [Complex.mul_im]; simp
      rw [him, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (abs_im_integral_inv_sub_le_pi ha2 T ρ (hZoff ρ hρ)) (Nat.cast_nonneg _)
    calc ∑ ρ ∈ Z, |((analyticOrderNatAt f ρ : ℂ)
            * ∫ σ in a..2, ((σ : ℂ) + T * I - ρ)⁻¹).im|
        ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.pi := Finset.sum_le_sum hterm
      _ = Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) := by rw [Finset.mul_sum]; simp [mul_comm]
      _ ≤ Real.pi * (C * Real.log (|T| + 3)) := mul_le_mul_of_nonneg_left hZcount Real.pi_pos.le
  -- the remainder part
  have hEim : |(∫ σ in a..2, E σ).im| ≤ 3 / 2 * (C * Real.log (|T| + 3)) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const hEbound
    calc ‖∫ σ in a..2, E σ‖ ≤ C * Real.log (|T| + 3) * |2 - a| := this
      _ ≤ 3 / 2 * (C * Real.log (|T| + 3)) := by
          rw [abs_of_nonneg (show (0:ℝ) ≤ 2 - a by linarith)]
          have : 0 ≤ C * Real.log (|T| + 3) := by positivity
          nlinarith
  rw [hsplit, Complex.add_im]
  calc |(∫ σ in a..2, PF σ).im + (∫ σ in a..2, E σ).im|
      ≤ |(∫ σ in a..2, PF σ).im| + |(∫ σ in a..2, E σ).im| := abs_add_le _ _
    _ ≤ Real.pi * (C * Real.log (|T| + 3)) + 3 / 2 * (C * Real.log (|T| + 3)) := add_le_add hPFim hEim
    _ ≤ 5 * C * Real.log (|T| + 3) := by
        have h0 : 0 ≤ C * Real.log (|T| + 3) := by positivity
        have hπ : Real.pi ≤ 3.5 := by linarith [Real.pi_lt_d2]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3.5 - Real.pi) h0]

/-! ### The instance `f = Ψ` -/

theorem Psi_analyticOnNhd_disc (t : ℝ) (ht : 2 ≤ |t|) :
    AnalyticOnNhd ℂ Psi (closedBall ((2 : ℂ) + t * I) (91 / 50)) := fun _ hz =>
  Psi_analyticAt (im_ne_zero_of_mem_closedBall (by norm_num) ht hz)

/-- **growth of Ψ**: `‖Ψ(s)‖ ≤ C |Im s|²` on `1/8 ≤ Re s ≤ 4`, `|Im s| ≥ 2`. -/
theorem Psi_growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
    ‖Psi s‖ ≤ C * |s.im| ^ 2 := by
  obtain ⟨Cζ, hCζ, hζb⟩ := Zeta23.RvM.zeta_growth (δ := 1 / 16) (by norm_num)
  refine ⟨64 * Cζ, by positivity, fun s hre hre' him => ?_⟩
  set t : ℝ := |s.im| with ht
  have ht2 : 2 ≤ t := him
  have hζ : ‖riemannZeta s‖ ≤ Cζ * t := hζb s (by linarith) (by linarith)
  have hζ' : ‖deriv riemannZeta s‖ ≤ 24 * Cζ * t := norm_deriv_zeta_le hCζ hζb hre him
  have hL : ‖L2 s‖ ≤ 2 * t + 12 := norm_L2_le hre hre' him
  calc ‖Psi s‖ = ‖deriv riemannZeta s + 2 * L2 s * riemannZeta s‖ := rfl
    _ ≤ ‖deriv riemannZeta s‖ + 2 * ‖L2 s‖ * ‖riemannZeta s‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]; norm_num
    _ ≤ 24 * Cζ * t + 2 * (2 * t + 12) * (Cζ * t) := by gcongr
    _ ≤ 64 * Cζ * t ^ 2 := by
        have hCt : 0 ≤ Cζ * t := by positivity
        have h12 : 12 ≤ 6 * t := by linarith
        nlinarith [hCt, h12]

/-- **`‖Ψ(2+it)‖ ≥ 1`** for `|t| ≥ t₁`. -/
theorem Psi_two_line_lower : ∃ t₁ : ℝ, 2 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ |t| → 1 ≤ ‖Psi (2 + t * I)‖ := by
  set K : ℝ := ‖deriv riemannZeta 2 / riemannZeta 2‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨2 * Real.exp (9 + K), ?_, fun t ht => ?_⟩
  · have : 1 ≤ Real.exp (9 + K) := Real.one_le_exp (by positivity)
    linarith
  have hexp1 : 1 ≤ Real.exp (9 + K) := Real.one_le_exp (by positivity)
  have ht2 : 2 ≤ |t| := by linarith
  have hlog : 9 + K ≤ Real.log (|t| / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hL := re_L2_two_ge ht2
  have hζζ : -K ≤ (logDeriv riemannZeta (2 + t * I)).re := by
    have h1 := Complex.abs_re_le_norm (logDeriv riemannZeta (2 + t * I))
    rw [abs_le] at h1
    linarith [h1.1, norm_logDeriv_zeta_two_le t]
  have hG : 3 ≤ (F (2 + t * I)).re := by
    rw [F, Complex.add_re, Complex.mul_re]; simp; linarith
  rw [Psi_eq_zeta_mul_F (zeta_two_line_ne_zero t), norm_mul]
  have hz : (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := Zeta23.RvM.zeta_lower_bound_two t
  have hGn : 3 ≤ ‖F (2 + t * I)‖ := le_trans hG (Complex.re_le_norm _)
  calc (1 : ℝ) = (1 / 3) * 3 := by norm_num
    _ ≤ ‖riemannZeta (2 + t * I)‖ * ‖F (2 + t * I)‖ := by gcongr

/-- **Horizontal sides for Ψ**. -/
theorem horizontal_Psi : ∃ C t₁ : ℝ, 0 < C ∧ 4 ≤ t₁ ∧ ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
    ∀ T : ℝ, t₁ ≤ |T| → (∀ σ : ℝ, a ≤ σ → σ ≤ 2 → Psi (σ + T * I) ≠ 0) →
    |(∫ σ in a..2, logDeriv Psi (σ + T * I)).im| ≤ C * Real.log (|T| + 3) := by
  obtain ⟨Cf, hCf, hgrow⟩ := Psi_growth
  obtain ⟨t₁, ht₁, hlow⟩ := Psi_two_line_lower
  obtain ⟨C, t₂, hC, ht₂, -, h⟩ := horizontal_bound_two_line_from
    (fun t ht => Psi_analyticOnNhd_disc t (le_trans ht₁ ht)) hCf hgrow hlow
  exact ⟨C, t₂, hC, ht₂, h⟩

/-! ### The instance `f = 3ζ` -/

/-- **Horizontal sides for ζ**. -/
theorem horizontal_zeta : ∃ C t₁ : ℝ, 0 < C ∧ 4 ≤ t₁ ∧ ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
    ∀ T : ℝ, t₁ ≤ |T| → (∀ σ : ℝ, a ≤ σ → σ ≤ 2 → riemannZeta (σ + T * I) ≠ 0) →
    |(∫ σ in a..2, logDeriv riemannZeta (σ + T * I)).im| ≤ C * Real.log (|T| + 3) := by
  obtain ⟨Cζ, hCζ, hζb⟩ := Zeta23.RvM.zeta_growth (δ := 1 / 8) (by norm_num)
  have hfa : ∀ t : ℝ, 2 ≤ |t| → AnalyticOnNhd ℂ (fun z => 3 * riemannZeta z)
      (closedBall ((2 : ℂ) + t * I) (91 / 50)) := fun t ht z hz =>
    analyticAt_const.mul (Hardy.analyticAt_riemannZeta
      (ne_one_of_im_ne_zero (im_ne_zero_of_mem_closedBall (by norm_num) ht hz)))
  have hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
      ‖(fun z => 3 * riemannZeta z) s‖ ≤ 3 * Cζ * |s.im| ^ 1 := by
    intro s h1 _ h3
    simp only [norm_mul, pow_one]
    have := hζb s h1 (by linarith)
    norm_num; linarith
  have hlow : ∀ t : ℝ, 2 ≤ |t| → 1 ≤ ‖(fun z => 3 * riemannZeta z) (2 + t * I)‖ := by
    intro t _
    simp only [norm_mul]
    have := Zeta23.RvM.zeta_lower_bound_two t
    norm_num; linarith
  obtain ⟨C, t₂, hC, ht₂, -, h⟩ := horizontal_bound_two_line_from hfa (by positivity) hgrow hlow
  refine ⟨C, t₂, hC, ht₂, fun a ha1 ha2 T hT hne => ?_⟩
  have := h a ha1 ha2 T hT (fun σ h1 h2 => mul_ne_zero (by norm_num) (hne σ h1 h2))
  simpa only [logDeriv_const_mul _ (3 : ℂ) (by norm_num)] using this

end SpeiserLM
