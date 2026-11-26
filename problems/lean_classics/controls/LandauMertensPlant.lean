import LeanClassics.LandauMertensRH
-- Control for LandauMertens / LandauMertensRH: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_landau_mertens.sh); the positive controls after it MUST NOT.
open Complex Filter LeanClassics.LandauMertens
open scoped ArithmeticFunction.Moebius

-- 1. the conditional theorem without the low-zero hypothesis
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauMertens.mertens_landau_of_riemannHypothesis hRH
-- 2. unconditional (no RH)
example : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauMertensRH.mertens_landau_of_riemannHypothesis
-- 3. log log squared in the denominator (a stronger claim than what is proved)
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n) ^ 2)) :=
  LeanClassics.LandauMertensRH.mertens_landau_of_riemannHypothesis hRH
-- 4. n^{1/4} in place of √n
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauMertensRH.mertens_landau_of_riemannHypothesis hRH
-- 5. the line bound for G pushed onto the critical line itself (σ ≥ 1/2)
example (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) :
    ∃ K C : ℝ, 124 ≤ K ∧ 0 ≤ C ∧ ∀ X : ℝ, Real.exp (Real.exp 16) ≤ X → ∀ σ t : ℝ,
      1 / 2 ≤ σ → σ ≤ 2 →
      ‖LeanClassics.MertensRH.G (σ + t * I)‖ ≤ (C + 1) *
        Real.exp (2 + K + 8 * K * (Real.log X / Real.log (Real.log X))) *
        (|t| + 3) ^ (2 * K / Real.log (Real.log X)) := G_bound_scale hRH hLow
-- 6. a low-zero hypothesis at height 20 discharged by the |t| ≤ 2 proof
example : ∀ t : ℝ, |t| ≤ 20 → riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 :=
  LeanClassics.LandauMertensRH.lowLineZeroFree

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) : ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauMertensRH.mertens_landau_of_riemannHypothesis hRH
example (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) :
    ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) :=
  LeanClassics.LandauMertens.mertens_landau_of_riemannHypothesis hRH hLow
example : ∀ t : ℝ, |t| ≤ 2 → riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 :=
  LeanClassics.LandauMertensRH.lowLineZeroFree
