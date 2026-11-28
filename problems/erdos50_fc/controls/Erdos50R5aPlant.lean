import Erdos50FC
open scoped Nat
open Erdos50 Erdos50.Approx Filter Topology MeasureTheory
-- Each `example` before the "true restatements" marker is a near miss of a proved R5a statement and must be
-- REJECTED (one error each). The examples after the marker are true restatements and must be ACCEPTED.
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {x C : ℝ} (happrox : ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / m) : ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := no_deriv_of_approx f hf happrox
example (f : ℝ → ℝ) {x C : ℝ} (happrox : ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) : ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := no_deriv_of_approx f happrox
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {x C : ℝ} (happrox : ∃ m : ℕ, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) : ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := no_deriv_of_approx f hf happrox
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᵐ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ C : ℝ, ∀ m : ℕ, C / (m * Real.log m) < |x - (φ m : ℝ) / m| := ae_not_approx f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᵐ x : ℝ, ∀ C : ℝ, ∀ᶠ m : ℕ in atTop, C / (m * Real.log m) < |x - (φ m : ℝ) / m| := ae_not_approx f hf
example : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f), ¬∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := erdos_50_approx
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m → (m : ℝ) + 2 ≤ ε⁻¹ ^ 2 → 1 / (CM * Real.log ε⁻¹) / m ≤ f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := spike_uniform f hf

-- true restatements (accepted)

example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {x C : ℝ}
    (happrox : ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := no_deriv_of_approx f hf happrox
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {x : ℝ}
    (happrox : ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ 1000 / (m * Real.log m)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := no_deriv_of_approx f hf happrox
example : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, (∃ C : ℝ, ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) ∧
      ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := erdos_50_approx
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ C : ℝ, ∀ᶠ m : ℕ in atTop,
      C / (m * Real.log m) < |x - (φ m : ℝ) / m| := ae_not_approx f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m → (m : ℝ) + 2 ≤ ε⁻¹ ^ 2 →
      1 / (4 * CM * Real.log ε⁻¹) / m ≤ f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := spike_uniform f hf
