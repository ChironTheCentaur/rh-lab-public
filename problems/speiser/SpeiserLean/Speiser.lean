/-
SPL1 steps 2 and 5: `Re ξ'/ξ(s) ≤ 0` from the Hadamard log-derivative, and the target `speiser_upto`.

Step 2 avoids identifying the Hadamard constant. PNT+ gives, for one fixed Hadamard polynomial `P`
(degree ≤ 1) and every non-zero `z` of `ξ`,
  L(z) = P'(z) + Σ_ρ (1/(z - ρ) + 1/ρ)        (zeros with multiplicity, absolutely summable).
`P'` is constant, so at `s` and at its reflection `s' = 1 - conj s` the constant and the `1/ρ` terms cancel:
  L(s) - L(s') = Σ_ρ (1/(s - ρ) - 1/(s' - ρ)).
By the functional equation and conjugation symmetry `L(s') = - conj L(s)`, so the real part of the left
side is `2 Re L(s)`. Each real summand is `< 0` by the pair lemma (`Pair.lean`), whence `Re L(s) ≤ 0`.
This is the same algebra as Levinson-Montgomery (2.2): the summand at `ρ` is the joint contribution of
`ρ` and `1 - conj ρ` at `s`.
-/
import Mathlib
import SpeiserLean.Pair
import SpeiserLean.GammaFactor
import SpeiserLean.Xi

open Complex ComplexConjugate

namespace SpeiserLean

open Complex.Hadamard in
/-- Every index of PNT+'s zero enumeration of `ξ` is a zero of `ξ`. -/
theorem riemannXi_divisorZeroIndex₀_val (p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)) :
    riemannXi (divisorZeroIndex₀_val p) = 0 := by
  by_contra h
  apply divisorZeroIndex₀_val_mem_divisor_support p
  have hmero : MeromorphicOn riemannXi (Set.univ : Set ℂ) :=
    fun w _ => (differentiable_riemannXi.analyticAt w).meromorphicAt
  rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ _)]
  have h0 : meromorphicOrderAt riemannXi (divisorZeroIndex₀_val p) = 0 :=
    ((differentiable_riemannXi.analyticAt _).meromorphicNFAt).meromorphicOrderAt_eq_zero_iff.mpr h
  rw [h0]
  rfl

theorem polynomial_derivative_eval_eq {P : Polynomial ℂ} (hP : P.degree ≤ 1) (a b : ℂ) :
    P.derivative.eval a = P.derivative.eval b := by
  rw [Polynomial.eq_X_add_C_of_degree_le_one hP]
  simp

open Complex.Hadamard in
/-- **Step 2.** If `ξ(s) ≠ 0`, `Re s < 1/2`, and every zero `ρ` of `ξ` satisfies the pair condition
`(Re ρ - 1/2)^2 < (Re s - 1/2)^2 + (Im s - Im ρ)^2`, then `Re (ξ'/ξ)(s) ≤ 0`. -/
theorem re_logDeriv_riemannXi_nonpos (s : ℂ) (hxi : riemannXi s ≠ 0) (hs : s.re < 1 / 2)
    (hzeros : ∀ ρ : ℂ, riemannXi ρ = 0 →
      (ρ.re - 1 / 2) ^ 2 < (s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2) :
    (logDeriv riemannXi s).re ≤ 0 := by
  obtain ⟨P, hdeg, hfac⟩ := riemannXi_hadamard_factorization_no_monomial
  set s' : ℂ := 1 - conj s with hs'
  have hxi' : riemannXi s' ≠ 0 := by
    rw [hs', riemannXi_one_sub, riemannXi_conj]
    exact (map_ne_zero _).mpr hxi
  have hz : ∀ p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ), s ≠ divisorZeroIndex₀_val p := by
    intro p h; exact hxi (h ▸ riemannXi_divisorZeroIndex₀_val p)
  have hz' : ∀ p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ), s' ≠ divisorZeroIndex₀_val p := by
    intro p h; exact hxi' (h ▸ riemannXi_divisorZeroIndex₀_val p)
  have e1 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hz
  have e2 := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hz'
  have hsum1 := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hz
  have hsum2 := summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hz'
  have hdiff : logDeriv riemannXi s - logDeriv riemannXi s' =
      ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
        (1 / (s - divisorZeroIndex₀_val p) - 1 / (s' - divisorZeroIndex₀_val p)) := by
    rw [e1, e2, polynomial_derivative_eval_eq hdeg s' s, add_sub_add_left_eq_sub,
      ← hsum1.tsum_sub hsum2]
    exact tsum_congr (fun p => by ring)
  have hsumd : Summable (fun p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ) =>
      1 / (s - divisorZeroIndex₀_val p) - 1 / (s' - divisorZeroIndex₀_val p)) := by
    refine (hsum1.sub hsum2).congr (fun p => ?_)
    ring
  have hrefl : (logDeriv riemannXi s').re = -(logDeriv riemannXi s).re := by
    rw [hs', logDeriv_riemannXi_one_sub_conj]; simp
  have hre : 2 * (logDeriv riemannXi s).re = ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      ((1 / (s - divisorZeroIndex₀_val p)).re - (1 / (s' - divisorZeroIndex₀_val p)).re) := by
    have := congrArg Complex.re hdiff
    rw [Complex.sub_re, hrefl, Complex.re_tsum hsumd] at this
    simp only [Complex.sub_re] at this
    linarith
  have hnonpos : ∑' p : divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ),
      ((1 / (s - divisorZeroIndex₀_val p)).re - (1 / (s' - divisorZeroIndex₀_val p)).re) ≤ 0 :=
    tsum_nonpos (fun p => (pair_complex_neg s _ hs
      (hzeros _ (riemannXi_divisorZeroIndex₀_val p))).le)
  linarith

/-- `ζ(s) ≠ 0` at the points of the target region, from the height-`T` hypothesis. -/
theorem riemannZeta_ne_zero_of_upto (T : ℝ)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → ρ.im ≤ T → ρ.re = 1 / 2)
    (s : ℂ) (h1 : s.re < 1 / 2) (h3 : 0 < |s.im|) (h4 : |s.im| ≤ T) : riemannZeta s ≠ 0 := by
  intro hζ
  rcases lt_or_gt_of_ne (abs_pos.mp h3) with hneg | hpos
  · have hc : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, hζ, map_zero]
    have := hRH (conj s) hc (by simp; linarith) (by simp; rw [abs_of_neg hneg] at h4; linarith)
    simp at this; linarith
  · have := hRH s hζ hpos (by rw [abs_of_pos hpos] at h4; exact h4)
    linarith

/-- The pair condition holds for every zero of `ξ`, at every point of the target region. -/
theorem pair_condition_of_upto (T : ℝ)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → ρ.im ≤ T → ρ.re = 1 / 2)
    (s : ℂ) (h1 : s.re < 1 / 2) (h3 : 8 ≤ |s.im|) (h4 : |s.im| ≤ T - 1 / 2)
    (ρ : ℂ) (hρ : riemannXi ρ = 0) :
    (ρ.re - 1 / 2) ^ 2 < (s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2 := by
  have hb0 := riemannXi_zero_re_pos hρ
  have hb1 := riemannXi_zero_re_lt_one hρ
  have hx : 0 < (s.re - 1 / 2) ^ 2 := by nlinarith
  by_cases hd : 1 / 2 < |s.im - ρ.im|
  · -- far from `ρ` in height: `d^2 > 1/4 ≥ h^2`
    have hd2 : (1 / 2) ^ 2 < (s.im - ρ.im) ^ 2 := by
      rw [← sq_abs (s.im - ρ.im)]; nlinarith
    nlinarith
  · -- close in height: then `0 < |Im ρ| ≤ T`, so `ρ` is on the line
    push Not at hd
    have habs := abs_sub_abs_le_abs_sub s.im ρ.im
    have habs2 := abs_sub_abs_le_abs_sub ρ.im s.im
    rw [abs_sub_comm ρ.im] at habs2
    have hζρ : riemannZeta ρ = 0 := riemannZeta_eq_zero_of_riemannXi hρ hb0
    have him0 : 0 < |ρ.im| := by linarith
    have himT : |ρ.im| ≤ T := by linarith
    have hline : ρ.re = 1 / 2 := by
      rcases lt_trichotomy ρ.re (1 / 2) with h | h | h
      · exact absurd hζρ (riemannZeta_ne_zero_of_upto T hRH ρ h him0 himT)
      · exact h
      · have h' : riemannXi (1 - conj ρ) = 0 := by
          rw [riemannXi_one_sub, riemannXi_conj, hρ, map_zero]
        have hζ' := riemannZeta_eq_zero_of_riemannXi h' (by simp; linarith)
        exact absurd hζ' (riemannZeta_ne_zero_of_upto T hRH (1 - conj ρ) (by simp; linarith)
          (by simpa using him0) (by simpa using himT))
    rw [hline]
    nlinarith [sq_nonneg (s.im - ρ.im)]

/-- **The target (SPL1).** Finite-height Speiser statement `S'(T)`: if every zeta zero with
`0 < Im ρ ≤ T` is on the critical line, then `ζ'` has no zero in `0 < σ < 1/2`, `8 ≤ |t| ≤ T - 1/2`. -/
theorem speiser_upto (T : ℝ) (hT : 8 < T)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → ρ.im ≤ T → ρ.re = 1 / 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → 8 ≤ |s.im| → |s.im| ≤ T - 1 / 2 →
      deriv riemannZeta s ≠ 0 := by
  intro s h0 h1 h3 h4 hd
  have _ := hT
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at h1
  have hζ : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_upto T hRH s h1 (by linarith) (by linarith)
  have hxi : riemannXi s ≠ 0 := riemannXi_ne_zero_of_riemannZeta h0 hs1 hζ
  have hL := re_logDeriv_riemannXi_nonpos s hxi h1
    (pair_condition_of_upto T hRH s h1 h3 h4)
  have hG := re_gammaFactor_pos s h0 h1 h3
  have heq := logDeriv_riemannZeta_eq h0 hs1 hζ
  rw [hd, zero_div] at heq
  have := congrArg Complex.re heq
  rw [Complex.sub_re, Complex.zero_re] at this
  linarith

end SpeiserLean
