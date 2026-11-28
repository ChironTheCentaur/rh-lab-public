import Erdos50FC
open scoped Nat
open Erdos50 Erdos50.Residual Filter Topology
-- Each `example` from line 6 to line 23 is a near miss of a proved R3 statement and must be REJECTED.
-- Lines 27 onward are true restatements and must be ACCEPTED. Line 22-23 is FC's OPEN erdos_50 (must not be claimed).
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᶠ x in residual ℝ, ∀ M : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    x < t ∧ t < x + 1 / ((M : ℝ) + 1) ∧ (M : ℝ) < (f t - f x) / (t - x) := residual_dini f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := residual_no_deriv f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᶠ x in residual ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ M : ℕ,
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t < x ∧ x < t + 1 / ((M : ℝ) + 1) ∧ (M : ℝ) < (f t - f x) / (t - x) := residual_dini f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) (M : ℕ) :
    ∃ r > 0, Set.Ioo ((φ m : ℝ) / m) ((φ m : ℝ) / m + r) ⊆ good f M := exists_left_interval f hf hm M
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) (K : ℝ) :
    ∀ᶠ ε in 𝓝[<] (0 : ℝ), K * ε < f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := eventually_left_gt f hf hm K
example {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ a < (φ m : ℝ) / m ∧ (φ m : ℝ) / m < b ∧ Squarefree (φ m) := totient_ratio_dense ha hab hb
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    ∃ x ∈ Set.Ioo a b, ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := exists_no_deriv_in f hf ha hab hb
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) (M : ℕ) : Dense (good f M) := dense_U f hf M
example (f : ℝ → ℝ) (M : ℕ) : IsOpen (good f M) := isOpen_U f M
example : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ∀ x, ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x) := erdos_50_residual

-- true restatements (accepted)

example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ x in residual ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x :=
  residual_no_deriv f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x :=
  exists_no_deriv_in f hf le_rfl one_pos le_rfl
example : ∃ m : ℕ, 0 < m ∧ (1 / 3 : ℝ) < (φ m : ℝ) / m ∧ (φ m : ℝ) / m < 1 / 3 + 1 / 1000 :=
  totient_ratio_dense (by norm_num) (by norm_num) (by norm_num)
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᶠ x in residual ℝ,
    ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x) := erdos_50_residual f hf
