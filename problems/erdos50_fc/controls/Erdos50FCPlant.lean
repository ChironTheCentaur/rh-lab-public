import Erdos50FC
open scoped Nat
open Erdos50 Erdos50.AtE
-- Each `example` from line 6 to line 24 is a near miss of a proved statement and must be REJECTED.
-- Lines 29 onward are true restatements and must be ACCEPTED.
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ 0 : ℝ) / 0) := no_deriv_at_totient_ratio f hf (by norm_num)
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / m + 1 / 2) := no_deriv_at_totient_ratio f hf hm
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Y : ℕ} (hmY : m ≤ Y) (hY : 1 ≤ Y) (ha : 2 / (ε * Y) ≤ rho Y) :
    (rho Y - 2 / (ε * Y)) / m ≤ f ((φ m : ℝ) / m * (1 + ε)) - f ((φ m : ℝ) / m) := spike f hf hm hε0 hε1 hmY hY ha
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Y : ℕ} (hmY : m ≤ Y) (hY : 1 ≤ Y) (ha : 2 / (ε * Y) ≤ rho Y) :
    rho Y - 2 / (ε * Y) ≤ f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := spike f hf hm hε0 hε1 hmY hY ha
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Y : ℕ} (hY : 1 ≤ Y) (ha : 2 / (ε * Y) ≤ rho Y) :
    (rho Y - 2 / (ε * Y)) / m ≤ f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := spike f hf hm hε0 hε1 (by omega) hY ha
example : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ¬∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := erdos_50_on_E
example (Y M : ℕ) (hY : 1 ≤ Y) :
    ∑ k ∈ (Finset.Ioc 0 M).filter ((bigP Y).Coprime ·), ∑ p ∈ k.primeFactors, 1 / (p : ℝ) ≤ M / Y :=
  sum_sum_inv_le Y M hY
example (P q : ℕ) : ((Finset.Ico 1 (1 + q * P)).filter (P.Coprime ·)).card = q * P := card_coprime_Ico P q

-- true restatements (accepted)
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / m) := no_deriv_at_totient_ratio f hf hm
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) 1 := by
  simpa using no_deriv_at_totient_ratio f hf (m := 1) one_pos
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) (1 / 2) := by
  have := no_deriv_at_totient_ratio f hf (m := 2) two_pos
  norm_num at this
  rintro ⟨y, hy⟩
  exact this y hy
