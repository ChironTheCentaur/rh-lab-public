import LeanClassics.IdonealKronecker
-- Control for IdonealKronecker: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_kronecker.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open LeanClassics.IdonealKronecker LeanClassics.IdonealList

-- 1. χ_{−4n} even instead of odd
example (n : ℕ) [NeZero n] : (kroneckerChar n).Even := kroneckerChar_odd n
-- 2. the class number formula through χ₀ without the conductor structure
example (hD : DirichletFormulaForms) : ClassNumberFormulaForms := classNumberFormulaForms_of hD
-- 3. the Euler-factor bound with f in place of φ(f)/f
example (n : ℕ) [NeZero n] {f : ℕ} (hf : (kroneckerChar n).conductor * f ^ 2 = 4 * n) :
    (DirichletCharacter.LFunction (chi0 n) 1).re * f ≤ (DirichletCharacter.LFunction (kroneckerChar n) 1).re :=
  re_LFunction_kronecker_ge n hf
-- 4. the list theorem with the numeric cover dropped
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hD : DirichletFormulaForms)
    (hK : KroneckerConductor) (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) :
    n ∈ LeanClassics.IdonealConsts.idonealList65 := idoneal_mem_list65_of_dirichlet H hD hK hS hn

-- Positive controls
example (n : ℕ) [NeZero n] : (kroneckerChar n).Odd := kroneckerChar_odd n
example (hD : DirichletFormulaForms) (hK : KroneckerConductor) : ClassNumberFormulaForms :=
  classNumberFormulaForms_of hD hK
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) (hD : DirichletFormulaForms)
    (hK : KroneckerConductor) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ}
    (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_dirichlet H hD hK hN hS hn
