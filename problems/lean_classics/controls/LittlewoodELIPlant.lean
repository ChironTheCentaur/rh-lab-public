import LeanClassics.LittlewoodELI
-- Control for LittlewoodELI / TrigWeight: every line marked FAIL must fail (pinned in controls/plant_littlewood_eli.sh);
-- the positive controls after them must not.
open Filter Asymptotics LeanClassics.LittlewoodELI LeanClassics.LittlewoodBigO LeanClassics.TrigWeight

-- 1. ELI2 dropped: the open RH case claimed under RH alone
example (hRH : RiemannHypothesis) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_ELI2 (by assumption) -- FAIL
-- 2. lll replaced by ll (√x log log x: open even under ELI)
example (hE : ELI2) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * Real.log (Real.log x) := not_psi_isBigO_rate_of_ELI2 hE -- FAIL
-- 3. weight lemma with the profile's coefficient 2 replaced by 1
example {ι : Type} [Fintype ι] [DecidableEq ι] {g φ r : ι → ℝ} {μ L a X : ℝ} (hμ : 0 < μ) (hs : ∀ ℓ : ι → ℤ, ℓ ≠ 0 → (∀ i, |ℓ i| ≤ 1) → μ ≤ |lam g ℓ|) (hr : ∀ i, 0 ≤ r i) (hL : 0 ≤ L) (hX : 16 * 2 ^ Fintype.card ι / μ ≤ X) (hpt : ∀ v ∈ Set.Icc a (a + X), -L ≤ ∑ i, r i * Real.cos (g i * v + φ i)) : ∑ i, r i ≤ 3 * L := sum_le_of_forall_ge hμ hs hr hL hX hpt -- FAIL
-- 4. ELI2 with e^{−T^A} replaced by e^{−e^T}
example (hE : ∃ C : ℝ, 0 < C ∧ ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) → ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) → C * Real.exp (-Real.exp T) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_ELI2 hE -- FAIL
-- 5. conclusion flipped to ¬RH
example (hE : ELI2) : ¬RiemannHypothesis := not_psi_isBigO_rate_of_ELI2 hE -- FAIL
-- 6. the π − Li statement without RH
example (hE : ELI2) : ¬(fun n : ℕ => (Nat.primeCounting n : ℝ) - LeanClassics.PiLiOmegaPM.Li n) =O[atTop] fun n : ℕ => √(n : ℝ) * lll n / Real.log n := not_primeCounting_isBigO_rate_of_ELI2 hE -- FAIL
-- 7. ELI2 ⇒ ELI (the hypothesis claimed as strong as Lamzouri's)
example (hE : ELI2) : ELI := eli2_of_eli hE -- FAIL

-- Positive controls: the true statements, retyped
example (hE : ELI2) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_ELI2 hE
example (hE : ELI2) : ¬(fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => √x * lll x := not_theta_isBigO_rate_of_ELI2 hE
example (hRH : RiemannHypothesis) (hE : ELI2) : ¬(fun n : ℕ => (Nat.primeCounting n : ℝ) - LeanClassics.PiLiOmegaPM.Li n) =O[atTop] fun n : ℕ => √(n : ℝ) * lll n / Real.log n := not_primeCounting_isBigO_rate_of_ELI2 hRH hE
example (hE : ELI) : ELI2 := eli2_of_eli hE
example (hE : ELI) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_ELI hE
example {ι : Type} [Fintype ι] [DecidableEq ι] {g φ r : ι → ℝ} {μ L a X : ℝ} (hμ : 0 < μ) (hs : Sep g μ) (hr : ∀ i, 0 ≤ r i) (hL : 0 ≤ L) (hX : 16 * 2 ^ Fintype.card ι / μ ≤ X) (hpt : ∀ v ∈ Set.Icc a (a + X), -L ≤ ∑ i, r i * Real.cos (g i * v + φ i)) : ∑ i, r i ≤ 3 * L := sum_le_of_forall_ge hμ hs hr hL hX hpt
