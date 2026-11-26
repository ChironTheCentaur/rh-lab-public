import LeanClassics.IdonealGenus
-- Control for IdonealGenus: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_genus.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term. Near miss 1 (2^r) is FALSE: scripts/check_genus_bound.py shows h(-4n) = 2^(r+1) at 20 idoneal
-- n <= 5000 (8, 16, 24, ...).
open LeanClassics.IdonealGenus LeanClassics.IdonealList

-- 1. the exponent r instead of r + 1
example : ∀ n : ℕ, IsIdoneal n → formClassNumber n ≤ 2 ^ oddPrimeCount n := genusBound_holds
-- 2. the bound for every n > 0, not only idoneal n
example : ∀ n : ℕ, 0 < n → formClassNumber n ≤ 2 ^ (oddPrimeCount n + 1) := genusBound_holds
-- 3. the unitary count without the factor 2
example {M : ℕ} (hM : M ≠ 0) : 4 * (lowUnitary M).card ≤ 2 ^ M.primeFactors.card := two_mul_card_lowUnitary_le hM
-- 4. the list theorem with the numeric cover dropped
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hCNF : ClassNumberFormulaForms)
    (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_cnf H hCNF hS hn

-- Positive controls
example : GenusBound := genusBound_holds
example {M : ℕ} (hM : M ≠ 0) : 2 * (lowUnitary M).card ≤ 2 ^ M.primeFactors.card := two_mul_card_lowUnitary_le hM
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hCNF : ClassNumberFormulaForms)
    (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) :
    n ∈ LeanClassics.IdonealConsts.idonealList65 := idoneal_mem_list65_of_cnf H hCNF hN hS hn
