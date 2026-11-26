import LeanClassics.Schoenfeld
-- Control for Schoenfeld: every line marked FAIL must fail (pinned in controls/plant_schoenfeld.sh); the positive
-- controls after them must not. Each is a near miss.
open LeanClassics.Schoenfeld

-- 1. √x in place of √x log x (not the hypothesis of the theorem)
example (c : ℝ) (h : ∀ x : ℝ, 2657 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)| ≤ Real.sqrt x / (8 * Real.pi)) : RiemannHypothesis := riemannHypothesis_of_schoenfeld c h -- FAIL
-- 2. the converse claimed: RH gives Schoenfeld's explicit constant (not proved here)
example (hRH : RiemannHypothesis) : ∀ x : ℝ, 2657 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := riemannHypothesis_of_schoenfeld 0 hRH -- FAIL
-- 3. the iff with √x in place of √x log x
example : RiemannHypothesis ↔ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ K * Real.sqrt x := riemannHypothesis_iff_exists_primeCounting_bound -- FAIL
-- 4. the iff with every K in place of some K
example : RiemannHypothesis ↔ ∀ K : ℝ, ∀ x : ℝ, 2 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ K * (Real.sqrt x * Real.log x) := riemannHypothesis_iff_exists_primeCounting_bound -- FAIL
-- 5. the helper bound claimed from x ≥ 1 (√1 log 1 = 0)
example {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x * Real.log x := one_le_sqrt_mul_log hx -- FAIL
-- 6. the bound with the offset subtracted on the wrong side
example (c K x₀ : ℝ) (h : ∀ x : ℝ, x₀ ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)| ≤ K * (Real.sqrt x * Real.log x)) : ∀ x : ℝ, x₀ ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ K * (Real.sqrt x * Real.log x) := riemannHypothesis_of_primeCounting_bound c K x₀ h -- FAIL

-- Positive controls: the true statements, retyped
example (c : ℝ) (h : ∀ x : ℝ, 2657 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)| < Real.sqrt x * Real.log x / (8 * Real.pi)) : RiemannHypothesis := riemannHypothesis_of_schoenfeld_lt c h
example : RiemannHypothesis ↔ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t| ≤ K * (Real.sqrt x * Real.log x) := riemannHypothesis_iff_exists_primeCounting_bound
example (c K x₀ : ℝ) (h : ∀ x : ℝ, x₀ ≤ x → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)| ≤ K * (Real.sqrt x * Real.log x)) : RiemannHypothesis := riemannHypothesis_of_primeCounting_bound c K x₀ h
