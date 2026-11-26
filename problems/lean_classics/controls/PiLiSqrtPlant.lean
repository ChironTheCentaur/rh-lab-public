import LeanClassics.PiLiPsiSqrt
-- Control for PiLiSqrt / PiLiPsiSqrt (rung 3a/3c): every line marked FAIL must fail (pinned in
-- controls/plant_pi_li_sqrt.sh); the positive controls after them must not. Each is a near miss.
open Filter Complex LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiSqrt LeanClassics.PiLiPsiSqrt LeanClassics.PiLiOmegaPM

-- 1. the RH-true upper half without RH
example (K : ℝ) : ∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n := frequently_Li_add_sqrt_lt_primeCounting_of_RH K -- FAIL
-- 2. upgraded to "eventually" (false: the lower side also happens infinitely often)
example (K : ℝ) : ∀ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n := (primeCounting_sub_Li_sqrt_omega_pm K).1 -- FAIL
-- 3. the mirrored kernel sign bound at the shift −1/(2T) (the lower bound needs +1/(2T))
example {δ T γ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (hγ : |γ| ≤ T) : γ ^ 2 / (Real.pi * T) - Real.exp (1 / 2) / 2 ≤ (Khat δ γ * cexp (I * γ * ((-(1 / (2 * T)) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re := re_Khat_mul_ge hT hδ hδ1 hδT hγ -- FAIL
-- 4. the lower prime side from the UPPER one-sided hypothesis
example {K : ℝ} (hK : 0 ≤ K) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + K * √(n : ℝ) / Real.log n) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) := prime_side_ge_sqrt hK hπ -- FAIL
-- 5. the upper prime side without K ≥ 0
example {K : ℝ} (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + K * √(n : ℝ) / Real.log n) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) ≤ C₀ := prime_side_le_sqrt hπ -- FAIL
-- 6. the ψ statement at the stronger scale √n log n
example (K : ℝ) : ∃ᶠ n : ℕ in atTop, (n : ℝ) + K * √(n : ℝ) * Real.log n < Chebyshev.psi n := (psi_sub_sqrt_omega_pm K).1 -- FAIL
-- 7. the integral bound from t₀ ≥ 2 (needs log t₀ ≥ 5/2)
example {φ : ℝ → ℝ} {K t₀ x : ℝ} (hK : 0 ≤ K) (ht₀ : 2 ≤ t₀) (hx : t₀ ≤ x) (hint : MeasureTheory.IntegrableOn φ (Set.Icc t₀ x)) (hb : ∀ t ∈ Set.Ioo t₀ x, φ t ≤ K / (√t * Real.log t ^ 2)) : ∫ t in t₀..x, φ t ≤ 4 * K * F x := integral_le_of_le hK ht₀ hx hint hb -- FAIL
-- 8. the upper bound for Re Z(v) without RH
example (hPr : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u)) : ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, (Zf δ v).re ≤ B := eventually_re_Zf_le_of_prime hPr -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : RiemannHypothesis) (K : ℝ) : ∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n := frequently_Li_add_sqrt_lt_primeCounting_of_RH hRH K
example (K : ℝ) : (∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n) ∧ (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - K * √(n : ℝ) / Real.log n) := primeCounting_sub_Li_sqrt_omega_pm K
example {δ T γ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (hγ : |γ| ≤ T) : γ ^ 2 / (Real.pi * T) - Real.exp (1 / 2) / 2 ≤ (Khat δ γ * cexp (I * γ * ((1 / (2 * T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re := re_Khat_mul_ge hT hδ hδ1 hδT hγ
example {K : ℝ} (hK : 0 ≤ K) (hπ : ∀ᶠ n : ℕ in atTop, Li n - K * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) := prime_side_ge_sqrt hK hπ
example {K : ℝ} (hK : 0 ≤ K) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + K * √(n : ℝ) / Real.log n) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) ≤ C₀ := prime_side_le_sqrt hK hπ
example (K : ℝ) : (∃ᶠ n : ℕ in atTop, (n : ℝ) + K * √(n : ℝ) < Chebyshev.psi n) ∧ (∃ᶠ n : ℕ in atTop, Chebyshev.psi n < n - K * √(n : ℝ)) := psi_sub_sqrt_omega_pm K
example {φ : ℝ → ℝ} {K t₀ x : ℝ} (hK : 0 ≤ K) (ht₀ : 21 ≤ t₀) (hx : t₀ ≤ x) (hint : MeasureTheory.IntegrableOn φ (Set.Icc t₀ x)) (hb : ∀ t ∈ Set.Ioo t₀ x, φ t ≤ K / (√t * Real.log t ^ 2)) : ∫ t in t₀..x, φ t ≤ 4 * K * F x := integral_le_of_le hK ht₀ hx hint hb
example (hRH : RiemannHypothesis) (hPr : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u)) : ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, (Zf δ v).re ≤ B := eventually_re_Zf_le_of_prime hRH hPr
example : ¬ (fun n : ℕ => (Nat.primeCounting n : ℝ) - Li n) =O[atTop] fun n : ℕ => √(n : ℝ) / Real.log n := primeCounting_sub_Li_not_isBigO
example : ¬ (fun n : ℕ => Chebyshev.psi n - n) =O[atTop] fun n : ℕ => √(n : ℝ) := psi_sub_not_isBigO_sqrt
