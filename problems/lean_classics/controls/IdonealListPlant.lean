import LeanClassics.IdonealList
-- Control for IdonealList: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_list.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open LeanClassics.IdonealList LeanClassics.IdonealConsts

variable (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hCNF : ClassNumberFormulaForms)
  (hG : GenusBound) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n)

-- 1. membership in the list without the search certificate
example : n ∈ idonealList65 := idoneal_lt_d0 H hCNF hG hN hn
-- 2. n ≤ 1848 from the analytic chain alone
example : (n : ℝ) ≤ 1848 := idoneal_lt_d0 H hCNF hG hN hn
-- 3. the bound without the genus input
example (hG' : ∀ n : ℕ, IsIdoneal n → formClassNumber n ≤ 2 ^ (oddPrimeCount n + 2)) : (n : ℝ) < d0 :=
  idoneal_lt_d0 H hCNF hG' hN hn
-- 4. the list theorem with the numeric cover dropped
example : n ∈ idonealList65 := idoneal_mem_list65 H hCNF hG hS hn

-- Positive controls
example : (n : ℝ) < d0 := idoneal_lt_d0 H hCNF hG hN hn
example : n ∈ idonealList65 := idoneal_mem_list65 H hCNF hG hN hS hn
