import LeanClassics.IdonealDirichlet
-- Control for IdonealDirichlet: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_dirichlet.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open Filter Topology Finset LeanClassics.IdonealDirichlet LeanClassics.IdonealKronecker LeanClassics.IdonealList

-- 1. (C) with the constant 3 in place of 2
example (n : ℕ) [NeZero n] (f : ℕ → ℝ) (hf0 : ∀ m, 0 ≤ f m)
    (hfb : ∀ m, 0 < m → Nat.Coprime m (4 * n) → 2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ f m) {l : ℝ}
    (hl : Tendsto (fun N : ℕ ↦ (∑ k ∈ Icc 1 N, f k) / (N : ℝ)) atTop (𝓝 l)) :
    3 * eulerP n * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ l :=
  analytic_lower n f hf0 hfb hl -- miss
-- 2. (C) without f ≥ 0
example (n : ℕ) [NeZero n] (f : ℕ → ℝ)
    (hfb : ∀ m, 0 < m → Nat.Coprime m (4 * n) → 2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ f m) {l : ℝ}
    (hl : Tendsto (fun N : ℕ ↦ (∑ k ∈ Icc 1 N, f k) / (N : ℝ)) atTop (𝓝 l)) :
    2 * eulerP n * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ l :=
  analytic_lower n f hfb hl -- miss
-- 3. the lower bound at n without (A)
example (n : ℕ) [NeZero n] (hB : GeometricCount n) :
    2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ (formClassNumber n : ℝ) :=
  dirichletLower_at n hB -- miss
-- 4. the lower bound as a strict inequality
example (n : ℕ) [NeZero n] (hA : RepLower n) (hB : GeometricCount n) :
    2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re < (formClassNumber n : ℝ) :=
  dirichletLower_at n hA hB -- miss

-- Positive controls
example (n : ℕ) [NeZero n] (f : ℕ → ℝ) (hf0 : ∀ m, 0 ≤ f m)
    (hfb : ∀ m, 0 < m → Nat.Coprime m (4 * n) → 2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ f m) {l : ℝ}
    (hl : Tendsto (fun N : ℕ ↦ (∑ k ∈ Icc 1 N, f k) / (N : ℝ)) atTop (𝓝 l)) :
    2 * eulerP n * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ l :=
  analytic_lower n f hf0 hfb hl
example (n : ℕ) [NeZero n] (hA : RepLower n) (hB : GeometricCount n) :
    2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ (formClassNumber n : ℝ) :=
  dirichletLower_at n hA hB
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hA : ∀ (n : ℕ) [NeZero n], 2 ≤ n → RepLower n) (hB : ∀ (n : ℕ) [NeZero n], 2 ≤ n → GeometricCount n)
    (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) :
    n ∈ LeanClassics.IdonealConsts.idonealList65 := idoneal_mem_list65_of_split H hA hB hN hS hn
