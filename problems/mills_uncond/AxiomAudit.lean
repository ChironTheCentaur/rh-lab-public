import MillsUncond

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(`Plants.badAxiom`). Every other name must depend on [propext, Classical.choice, Quot.sound] only. -/

theorem Plants.plant_sorry : ∃ A > 1, Mills.IsMills A := by sorry
axiom Plants.badAxiom : ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p + 1 < (n + 1) ^ 3
theorem Plants.plant_axiom : 0 < 1 ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p + 1 < (n + 1) ^ 3 := ⟨Nat.one_pos, Plants.badAxiom⟩

-- statement fidelity: formal-conjectures `Mills.exists'` and `Mills.exists_least` (Wikipedia/Mills.lean)
example : ∃ A > 1, Mills.IsMills A := MillsUncond.mills_exists'
example : ∃ A, Mills.IsMinMills A := MillsUncond.mills_exists_least

#print axioms MillsUncond.stepK_pos
#print axioms MillsUncond.scaleK_eq
#print axioms MillsUncond.windowK
#print axioms MillsUncond.highK_eq
#print axioms MillsUncond.trivialK_eq
#print axioms MillsUncond.mul_stepK_eq
#print axioms MillsUncond.eventually_prime_interval_scaled_of_zeroWeight_tendsto
#print axioms MillsUncond.eventually_prime_interval_two_thirds
#print axioms MillsUncond.eventually_prime_between_cubes
#print axioms MillsUncond.exists_isCubeChain
#print axioms MillsUncond.mills_exists'
#print axioms MillsUncond.mills_exists_least
#print axioms Mills.exists_mills_of_cubeChain
#print axioms Mills.exists_isMinMills_of_exists
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
