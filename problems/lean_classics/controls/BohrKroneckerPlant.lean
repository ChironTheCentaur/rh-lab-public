import LeanClassics.BohrApprox
import LeanClassics.BohrRecurrence
-- Control for KroneckerPrimes / BohrRecurrence / BohrMeanSquare / BohrApprox: every example before "Positive
-- controls" MUST fail (lines pinned in controls/plant_bohr_kronecker.sh); the positive controls after it MUST NOT.
open Filter Set MeasureTheory Complex LeanClassics.KroneckerPrimes LeanClassics.BohrRecurrence LeanClassics.BohrMean

-- 1. Kronecker for {2, 4} with targets 1 and -1 (false: 4^{-iτ} = (2^{-iτ})², so both cannot hold; 4 is not prime)
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ p ∈ ({2, 4} : Finset ℕ), ‖(p : ℂ) ^ (-(τ : ℂ) * I) - (if p = 2 then 1 else -1)‖ < 1 / 2} :=
  kronecker_primes {2, 4} (by decide) (fun p => if p = 2 then 1 else -1) (by intro p hp; fin_cases hp <;> simp) (by norm_num)
-- 2. Kronecker with a target off the unit circle (false: |p^{-iτ} − 2| ≥ 1)
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ p ∈ ({2} : Finset ℕ), ‖(p : ℂ) ^ (-(τ : ℂ) * I) - 2‖ < 1 / 2} :=
  kronecker_primes {2} (by decide) (fun _ => 2) (by intro p hp; simp) (by norm_num)
-- 3. Bohr recurrence on the strip from the half-plane result (this would be Bagchi's criterion, i.e. RH)
example : StronglyRecurrentOn {s : ℂ | 1 / 2 < s.re ∧ s.re < 1} := stronglyRecurrentOn_one_lt.mono (fun s hs => hs.2)
-- 4. the line mean square at σ₁ = 1/2 (outside the hypothesis 1/2 < σ₁)
example : ∀ᶠ X : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1, ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I) - D 5 ((σ : ℂ) + t * I)‖ ^ 2 ≤ X * (4 * tl (1 / 2) 5 + 1) := integral_norm_sq_sub_D_le le_rfl (by norm_num) 5 one_pos
-- 5. the line mean square without the tail term (false for fixed N: the mean square tends to ∑_{n ≥ N} (n+1)^{−2σ} > 0)
example : ∀ᶠ X : ℝ in atTop, ∀ σ ∈ Icc (3 / 4 : ℝ) 1, ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I) - D 5 ((σ : ℂ) + t * I)‖ ^ 2 ≤ X * (1 / 1000) := integral_norm_sq_sub_D_le (σ₁ := 3 / 4) (σ₂ := 1) (by norm_num) (by norm_num) 5 (by norm_num : (0 : ℝ) < 1 / 1000)
-- 6. the approximation on a compact set touching Re s = 1/2 (outside the strip)
example : ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop, volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ ({1 / 2} : Set ℂ), 1 ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} ≤ ENNReal.ofReal (1 * T) := approx_in_measure isCompact_singleton (by intro s hs; simp at hs; subst hs; norm_num) one_pos one_pos
-- 7. the approximation with η = 0 (false: then every τ ∈ [0, T] is bad)
example : ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop, volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ ({3 / 4} : Set ℂ), 0 ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} ≤ ENNReal.ofReal ((1 / 2) * T) := approx_in_measure isCompact_singleton (by intro s hs; simp at hs; subst hs; norm_num) le_rfl (by norm_num)

-- Positive controls: the true statements, retyped
example (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (θ : ℕ → ℂ) (hθ : ∀ p ∈ P, ‖θ p‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ p ∈ P, ‖(p : ℂ) ^ (-(τ : ℂ) * I) - θ p‖ < ε} :=
  kronecker_primes P hP θ hθ hε
example : StronglyRecurrentOn {s : ℂ | 1 < s.re} := stronglyRecurrentOn_one_lt
example {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 < σ₁) (h₁' : σ₁ ≤ 1) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ σ ∈ Icc σ₁ σ₂,
      ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I) - D N ((σ : ℂ) + t * I)‖ ^ 2 ≤
        X * (4 * tl σ₁ N + η) :=
  integral_norm_sq_sub_D_le h₁ h₁' N hη
example {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K,
        η ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} ≤ ENNReal.ofReal (ε * T) :=
  approx_in_measure hK hKs hη hε
example {σ : ℝ} (hσ : 1 / 2 < σ) : Tendsto (tl σ) atTop (nhds 0) := tendsto_tl hσ
