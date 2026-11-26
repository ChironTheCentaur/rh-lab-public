import LeanClassics.PiLiIngham
-- Control for PiLiFejer / PiLiTest / PiLiPrime / PiLiEF / PiLiIngham: every line marked FAIL must fail (pinned in
-- controls/plant_pi_li_ingham.sh); the positive controls after them must not. Each is a near miss.
open Filter Complex LeanClassics.PiLiFejer LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiIngham LeanClassics.PiLiOmega LeanClassics.PiLiOmegaPM

-- 1. the RH-true half without RH
example (a : ℝ) : ∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n := frequently_Li_add_lt_primeCounting_of_RH a -- FAIL
-- 2. sign changes upgraded to "eventually" (false: π < Li also happens infinitely often)
example (hRH : RiemannHypothesis) : ∀ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n := frequently_Li_lt_primeCounting_of_RH hRH -- FAIL
-- 3. the kernel sign bound with δ ≤ 1/T (the shift needs δ ≤ 1/(2T))
example {δ T γ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / T) (hγ : |γ| ≤ T) : (Khat δ γ * cexp (I * γ * ((-(1 / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re ≤ Real.exp (1 / 2) / 2 - γ ^ 2 / (Real.pi * T) := re_Khat_mul_le hT hδ hδ1 hδT hγ -- FAIL
-- 4. the kernel sign bound beyond the Fejér window, |γ| ≤ 2T
example {δ T γ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (hγ : |γ| ≤ 2 * T) : (Khat δ γ * cexp (I * γ * ((-(1 / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re ≤ Real.exp (1 / 2) / 2 - γ ^ 2 / (Real.pi * T) := re_Khat_mul_le hT hδ hδ1 hδT hγ -- FAIL
-- 5. the prime side from the OPPOSITE one-sided hypothesis π ≥ Li
example (hπ : ∀ᶠ n : ℕ in atTop, Li n ≤ (Nat.primeCounting n : ℝ)) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) ≤ C₀ := prime_side_le hπ -- FAIL
-- 6. Π − π ≤ C √n / log² n (only one log is true)
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Pi n - Nat.primeCounting n ≤ C * √(n : ℝ) / Real.log n ^ 2 := LeanClassics.PiLiPrime.Pi_sub_primeCounting_le -- FAIL
-- 7. the Fejér transform with the wrong width
example {T γ : ℝ} (hT : 0 < T) : ∫ y : ℝ, ((W T y : ℝ) : ℂ) * cexp (I * γ * y) = (tri (2 * T) γ : ℂ) := integral_W_mul_cexp hT γ -- FAIL
-- 8. the lower bound for Re Z(v) without RH
example {a : ℝ} (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + a) : ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B ≤ (Zf δ v).re := eventually_re_Zf_ge hπ -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : RiemannHypothesis) (a : ℝ) : ∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n := frequently_Li_add_lt_primeCounting_of_RH hRH a
example (a : ℝ) : (∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n) ∧ (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n + a) := primeCounting_sub_Li_add_sign_changes a
example : (∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n) ∧ (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n) := primeCounting_sub_Li_sign_changes
example {δ T γ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (hγ : |γ| ≤ T) : (Khat δ γ * cexp (I * γ * ((-(1 / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re ≤ Real.exp (1 / 2) / 2 - γ ^ 2 / (Real.pi * T) := re_Khat_mul_le hT hδ hδ1 hδT hγ
example (a : ℝ) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + a) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) ≤ C₀ := prime_side_le hπ
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Pi n - Nat.primeCounting n ≤ C * √(n : ℝ) / Real.log n := LeanClassics.PiLiPrime.Pi_sub_primeCounting_le
example {T γ : ℝ} (hT : 0 < T) : ∫ y : ℝ, ((W T y : ℝ) : ℂ) * cexp (I * γ * y) = (tri T γ : ℂ) := integral_W_mul_cexp hT γ
example (hRH : RiemannHypothesis) {a : ℝ} (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + a) : ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B ≤ (Zf δ v).re := eventually_re_Zf_ge hRH hπ
