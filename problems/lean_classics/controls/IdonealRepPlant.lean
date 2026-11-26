import LeanClassics.IdonealRep
-- Control for IdonealRep: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_rep.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open LeanClassics.IdonealRep LeanClassics.IdonealDirichlet LeanClassics.IdonealKronecker LeanClassics.IdonealList

-- 1. (A) with 3 in place of 2 (false at m = 1: only (1, 0, n) represents 1, twice)
example (n : ℕ) [NeZero n] : ∀ m : ℕ, 0 < m → Nat.Coprime m (4 * n) →
    3 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ (repCount n m : ℝ) :=
  repLower n -- miss
-- 2. the full formula in place of the lower bound
example : DirichletFormulaForms :=
  dirichletLowerForms -- miss
-- 3. the character-sum bound without coprimality to 4n
example (n : ℕ) [NeZero n] : ∀ m : ℕ, 0 ≤ Gsum n m ∧ Gsum n m ≤ Fsum n m :=
  Gsum_le_Fsum n -- miss
-- 4. the list theorem without the search certificate
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hN : IdonealNumericCover) {n : ℕ}
    (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_proved H hN hn -- miss

-- Positive controls
example (n : ℕ) [NeZero n] : RepLower n := repLower n
example : DirichletLowerForms := dirichletLowerForms
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hN : IdonealNumericCover)
    (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_proved H hN hS hn
