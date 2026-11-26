import LeanClassics.LittlewoodSharp
-- Control for LittlewoodSharp: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_littlewood_sharp.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Real LeanClassics.LittlewoodSharp
open scoped ArithmeticFunction.vonMangoldt

-- 1. the ζ bound with e^γ instead of 2e^γ
example (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ (Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log t) := by
  obtain ⟨T, h⟩ := zeta_one_line_sharp hRH hε; exact ⟨T, fun t ht => (h t ht).1⟩
-- 2. the 1/ζ bound with 6e^γ/π² instead of 12e^γ/π²
example (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖⁻¹ ≤
      (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + ε) * Real.log (Real.log t) := by
  obtain ⟨T, h⟩ := zeta_one_line_sharp hRH hε; exact ⟨T, fun t ht => (h t ht).2⟩
-- 3. without RH
example {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ (2 * Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log t) := by
  obtain ⟨T, h⟩ := zeta_one_line_sharp hε; exact ⟨T, fun t ht => (h t ht).1⟩
-- 4. ε = 0
example (hRH : RiemannHypothesis) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ (2 * Real.exp Real.eulerMascheroniConstant) * Real.log (Real.log t) := by
  obtain ⟨T, h⟩ := zeta_one_line_sharp hRH (ε := 0) (by norm_num); exact ⟨T, fun t ht => (h t ht).1⟩
-- 5. for fixed a > 2, the 1/ζ constant without the factor 6/π²
example (hRH : RiemannHypothesis) {a δ : ℝ} (ha : 2 < a) (hδ : 0 < δ) : ∀ᶠ t : ℝ in Filter.atTop,
    ‖riemannZeta (1 + t * I)‖⁻¹ ≤ (a * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + δ) *
      Real.log (Real.log t) :=
  (zeta_one_line_of_gt_two hRH ha hδ).mono fun t h => h.2
-- 6. the Euler-factor bound without the tail term 2(1 + log Y)/√Y
example (t : ℝ) {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ n ∈ Finset.range (Y + 1), ((Λ n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + t * I))).re ≤
      ∑ p ∈ Nat.primesBelow (Y + 1), -Real.log (1 - 1 / p) :=
  (R_bounds t hY).1
-- 7. the Perron error with the exponent a(1 − σ₀) instead of a(1 − σ₀) − 1
example (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi (0 : ℝ), ν x / x = 1) {a σ₀ : ℝ} (ha : 1 ≤ a) (hσ₀ : 1 / 2 < σ₀)
    (hσ₀' : σ₀ ≤ 3 / 4) (hκ : 1 < a * (1 - σ₀)) :
    ∃ K T : ℝ, 0 ≤ K ∧ 8 ≤ T ∧ ∀ u t : ℝ, 1 ≤ u → u ≤ 2 → T ≤ t →
      ‖LeanClassics.LittlewoodOne.F (u + t * I) - ∑ n ∈ Finset.range ⌈2 * Real.log t ^ a⌉₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-((u : ℂ) + t * I)) *
            (Smooth1 ν (1 / 2) (n / Real.log t ^ a) : ℂ)‖ ≤
        K * Real.log t ^ (-(a * (1 - σ₀))) :=
  perron_error hRH diffν νpos suppν mass_one ha hσ₀ hσ₀' hκ
-- 8. the |t| version with log log t (not |t|) on the right
example (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| →
    ‖riemannZeta (1 + t * I)‖ ≤ (2 * Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log t) := by
  obtain ⟨T, h⟩ := zeta_one_line_sharp_abs hRH hε; exact ⟨T, fun t ht => (h t ht).1⟩

-- Positive controls: the true statements, retyped
example (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ (2 * Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log t) ∧
      ‖riemannZeta (1 + t * I)‖⁻¹ ≤
        (12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + ε) * Real.log (Real.log t) :=
  zeta_one_line_sharp hRH hε
example (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| →
    ‖riemannZeta (1 + t * I)‖ ≤ (2 * Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log |t|) ∧
      ‖riemannZeta (1 + t * I)‖⁻¹ ≤
        (12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + ε) * Real.log (Real.log |t|) :=
  zeta_one_line_sharp_abs hRH hε
example (hRH : RiemannHypothesis) {a δ : ℝ} (ha : 2 < a) (hδ : 0 < δ) : ∀ᶠ t : ℝ in Filter.atTop,
    ‖riemannZeta (1 + t * I)‖⁻¹ ≤ (6 * a * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + δ) *
      Real.log (Real.log t) :=
  (zeta_one_line_of_gt_two hRH ha hδ).mono fun t h => h.2
example (t : ℝ) {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ n ∈ Finset.range (Y + 1), ((Λ n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + t * I))).re ≤
      ∑ p ∈ Nat.primesBelow (Y + 1), -Real.log (1 - 1 / p) + 2 * (1 + Real.log Y) / Real.sqrt Y :=
  (R_bounds t hY).1
example (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi (0 : ℝ), ν x / x = 1) {a σ₀ : ℝ} (ha : 1 ≤ a) (hσ₀ : 1 / 2 < σ₀)
    (hσ₀' : σ₀ ≤ 3 / 4) (hκ : 1 < a * (1 - σ₀)) :
    ∃ K T : ℝ, 0 ≤ K ∧ 8 ≤ T ∧ ∀ u t : ℝ, 1 ≤ u → u ≤ 2 → T ≤ t →
      ‖LeanClassics.LittlewoodOne.F (u + t * I) - ∑ n ∈ Finset.range ⌈2 * Real.log t ^ a⌉₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-((u : ℂ) + t * I)) *
            (Smooth1 ν (1 / 2) (n / Real.log t ^ a) : ℂ)‖ ≤
        K * Real.log t ^ (-(a * (1 - σ₀) - 1)) :=
  perron_error hRH diffν νpos suppν mass_one ha hσ₀ hσ₀' hκ
