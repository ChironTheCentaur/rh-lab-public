import LeanClassics.IdonealConductor
-- Control for IdonealConductor: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_conductor.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open LeanClassics.IdonealConductor LeanClassics.IdonealKronecker LeanClassics.IdonealList

-- 1. p³ instead of p² (false: n = 9, −36 = −4·3², q = 4, p = 3 ∤ q and 3² ∥ 36; also n = 63, q = 7, 3² ∥ 252)
example (n : ℕ) [NeZero n] {p : ℕ} (hp : p.Prime) (hpd : p ∣ 4 * n) (hpq : ¬ p ∣ (kroneckerChar n).conductor) :
    p ^ 3 ∣ 4 * n := sq_dvd_of_not_dvd_conductor n hp hpd hpq
-- 2. the square conclusion without the hypothesis p ∤ q
example (n : ℕ) [NeZero n] {p : ℕ} (hp : p.Prime) (hpd : p ∣ 4 * n) : p ^ 2 ∣ 4 * n :=
  sq_dvd_of_not_dvd_conductor n hp hpd
-- 3. the bound without the numeric cover
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hD : DirichletFormulaForms) {n : ℕ}
    (hn : IsIdoneal n) : (n : ℝ) < LeanClassics.IdonealConsts.d0 := idoneal_lt_d0_of_dirichlet' H hD hn
-- 4. the list theorem without the search certificate
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hD : DirichletFormulaForms)
    (hN : IdonealNumericCover) {n : ℕ} (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_dirichlet' H hD hN hn

-- Positive controls
example (n : ℕ) [NeZero n] {p : ℕ} (hp : p.Prime) (hpd : p ∣ 4 * n) (hpq : ¬ p ∣ (kroneckerChar n).conductor) :
    p ^ 2 ∣ 4 * n := sq_dvd_of_not_dvd_conductor n hp hpd hpq
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hD : DirichletFormulaForms)
    (hN : IdonealNumericCover) {n : ℕ} (hn : IsIdoneal n) : (n : ℝ) < LeanClassics.IdonealConsts.d0 :=
  idoneal_lt_d0_of_dirichlet' H hD hN hn
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hD : DirichletFormulaForms)
    (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) :
    n ∈ LeanClassics.IdonealConsts.idonealList65 := idoneal_mem_list65_of_dirichlet' H hD hN hS hn
