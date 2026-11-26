/-
**idoneal route C, Part B, step 2: Λ_sym′/Λ_sym is O(log |w|) to the right of Re w = 3/2.**

The χ-analogue of `Zeta23.XiPrime.ZeroFree.norm_logDeriv_xi_le_far`, the right side of the border bound in the
contour argument of ZeroFree.lean, for Λ_sym = `Zeta23.ThmE.completedLSym χ` with χ odd, χ ≠ 1, q > 1:

* `norm_logDeriv_LFunction_le_far`: ‖L′/L(w)‖ ≤ M := Σ Λ(n) n^{−3/2} on Re w ≥ 3/2 (|χ(n)| ≤ 1);
* `norm_logDeriv_completedLSym_le_far`: ‖Λ_sym′/Λ_sym(w)‖ ≤ C log(2 + |w|) on Re w ≥ 3/2, from
  Λ_sym′/Λ_sym = L′/L + ½ log q − ½ log π + ½ ψ((w+1)/2) (`logDeriv_completedLSym_split`, `logDeriv_archChi`) and
  Zeta23's `norm_digamma_le`.
-/
import LeanClassics.IdonealL1PartB
import Zeta23.XiPrime.ExplicitFormula.ZeroFree

open Complex

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

open Zeta23.ThmE

/-- ‖L′/L(w, χ)‖ ≤ Σ Λ(n) n^{−3/2} for Re w ≥ 3/2. -/
theorem norm_logDeriv_LFunction_le_far {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 2 ≤ w.re → ‖logDeriv (DirichletCharacter.LFunction χ) w‖ ≤ M := by
  set a : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with ha
  set b : ℕ → ℂ := fun n => (χ n : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with hb
  have hsum : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; norm_num)
    exact summable_norm_iff.mpr h
  refine ⟨∑' n : ℕ, ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖, tsum_nonneg fun _ => norm_nonneg _,
    fun w hw => ?_⟩
  have hre1 : 1 < w.re := by linarith
  have h1 : logDeriv (DirichletCharacter.LFunction χ) w = -LSeries b w := by
    have h2 := neg_logDeriv_LFunction_eq χ hre1
    rw [neg_eq_iff_eq_neg.mp h2]
    rfl
  have hle : ∀ n : ℕ, ‖LSeries.term b w n‖ ≤ ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · simp [h0, LSeries.term_zero]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [hn.ne', ↓reduceIte, Complex.ofReal_re]
    have hab : ‖b n‖ ≤ ‖a n‖ := by
      simp only [hb, ha, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ n)
    calc ‖b n‖ / (n : ℝ) ^ w.re ≤ ‖a n‖ / (n : ℝ) ^ w.re :=
          div_le_div_of_nonneg_right hab (by positivity)
      _ ≤ ‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ) := by
          apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw
  have hsum' : Summable (fun n : ℕ => ‖LSeries.term b w n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  rw [h1, norm_neg, LSeries]
  calc ‖∑' n, LSeries.term b w n‖ ≤ ∑' n, ‖LSeries.term b w n‖ := norm_tsum_le_tsum_norm hsum'
    _ ≤ ∑' n, ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖ := hsum'.tsum_le_tsum hle hsum

/-- **‖Λ_sym′/Λ_sym(w)‖ ≤ C log(2 + |w|) for Re w ≥ 3/2**, χ odd, χ ≠ 1, q > 1. -/
theorem norm_logDeriv_completedLSym_le_far {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ1 : χ ≠ 1) (hodd : χ.Odd) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
      ‖logDeriv (completedLSym χ) w‖ ≤ C * Real.log (2 + ‖w‖) := by
  obtain ⟨Cψ, hCψ, hψ⟩ := Zeta23.XiPrime.ZeroFree.norm_digamma_le
  obtain ⟨M, hM0, hL⟩ := norm_logDeriv_LFunction_le_far χ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (NeZero.pos q))
  set K : ℝ := Real.log q / 2 + Real.log Real.pi / 2 + M with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Cψ / 2 + K / Real.log 2 + 1, by positivity, fun w hw => ?_⟩
  have hw0 : 0 < w.re := by linarith
  have hnw : 3 / 2 ≤ ‖w‖ := hw.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hLog : Real.log 2 ≤ Real.log (2 + ‖w‖) := Real.log_le_log two_pos (by linarith)
  have hLne : DirichletCharacter.LFunction χ w ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by linarith)
  rw [logDeriv_completedLSym_split hq hχ1 hw0 hLne]
  have harch : (fun z : ℂ => (q : ℂ) ^ (z / 2) * DirichletCharacter.gammaFactor χ z) = archChi q 1 := by
    funext z
    rw [hodd.gammaFactor_def, archChi, Nat.cast_one]
  rw [harch, logDeriv_archChi q 1 hw0]
  -- the digamma term
  have hz : 1 / 2 ≤ ((w + ((1 : ℕ) : ℂ)) / 2).re := by
    simp only [Complex.div_re, Complex.add_re, Nat.cast_one, Complex.one_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.add_im, Complex.one_im, Complex.im_ofNat, mul_zero, add_zero]
    ring_nf
    nlinarith
  have hnz : ‖(w + ((1 : ℕ) : ℂ)) / 2‖ ≤ ‖w‖ := by
    rw [norm_div, Complex.norm_ofNat, Nat.cast_one, div_le_iff₀ (by norm_num)]
    linarith [norm_add_le w 1, norm_one (α := ℂ)]
  have hψw : ‖Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)‖ ≤ Cψ * Real.log (2 + ‖w‖) :=
    (hψ _ hz).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith)) hCψ.le)
  have e1 : ‖(Real.log q : ℂ) / 2‖ = Real.log q / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogq, Complex.norm_ofNat]
  have e2 : ‖-(Real.log Real.pi : ℂ) / 2‖ = Real.log Real.pi / 2 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogπ, Complex.norm_ofNat]
  have e3 : ‖(1 / 2 : ℂ) * Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)‖
      = 1 / 2 * ‖Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)‖ := by
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  have hsum := norm_add_le (logDeriv (DirichletCharacter.LFunction χ) w)
    ((Real.log q : ℂ) / 2 + (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) *
      Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)))
  have hsum2 := norm_add_le ((Real.log q : ℂ) / 2) (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) *
      Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2))
  have hsum3 := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) *
      Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2))
  have hLw := hL w hw
  have hKlog : K ≤ K / Real.log 2 * Real.log (2 + ‖w‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hLog hK0
  have hpos : 0 ≤ Real.log (2 + ‖w‖) := hlog2.le.trans hLog
  rw [e3] at hsum3
  rw [e1] at hsum2
  rw [e2] at hsum3
  nlinarith

end LeanClassics.IdonealL1
