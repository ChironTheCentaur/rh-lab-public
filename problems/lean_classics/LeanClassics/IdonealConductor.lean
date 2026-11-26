/-
**The conductor input for χ_{−4n}, proved in the form the idoneal chain consumes** (idoneal full chain, session F6).

`IdonealKronecker.KroneckerConductor` asked for q·f² = 4n with q the conductor of χ_{−4n}. The chain only uses that some
f has f² ∣ 4n and that every prime p ∣ 4n with p ∤ q divides f (for the Euler factor and the numeric cover). Both follow
from the local statement

* `sq_dvd_of_not_dvd_conductor`: for a prime p ∣ 4n with p ∤ q, p² ∣ 4n.

Proof: p = 2 is trivial. Otherwise write n = p·m with p ∤ m. By CRT choose a ≡ 1 (mod 4m), a ≡ r (mod p) with r a
quadratic non-residue mod p. Then J(−n | a) = J(−1 | a) J(p | a) J(m | a) = 1 · (−1) · 1: J(m | a) = J(m | a mod 4m) = 1
(`jacobiSym.mod_right'`), and J(p | a) = J(a | p) = (r/p) = −1 by reciprocity (a ≡ 1 mod 4). So χ_{−4n}(a) = −1. But
p ∤ q forces q ∣ 4m, so a ≡ 1 (mod q) and χ_{−4n}(a) = χ₀(a) = χ₀(1) = 1.

With f := ∏_{p ∣ 4n, p ∤ q} p (`condCofactor`), f² ∣ 4n and the primes of 4n not dividing q all divide f. That gives:
* `re_LFunction_kronecker_ge_cofactor`: Re L(1, χ_{−4n}) ≥ Re L(1, χ₀) · φ(f)/f;
* **`idoneal_lt_d0_of_dirichlet'`** and **`idoneal_mem_list65_of_dirichlet'`**: the headline theorems with
  `KroneckerConductor` removed. The remaining hypotheses are the 7/8 half-plane, `DirichletFormulaForms`,
  `IdonealNumericCover` and (for the list) `IdonealSearchCertificate`.

Not proved: the exact statement q·f² = 4n (`KroneckerConductor` stays defined, unused by the new headlines).
-/
import LeanClassics.IdonealKronecker

open Complex

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IdonealConductor

open LeanClassics.IdonealList LeanClassics.IdonealKronecker

/-- The witness: for an odd prime p ∤ m, some a ≡ 1 (mod 4m), coprime to 4pm, has J(−pm | a) = −1. -/
theorem exists_jacobi_witness {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : m ≠ 0) :
    ∃ a : ℕ, a % (4 * m) = 1 ∧ Nat.Coprime a (4 * (p * m)) ∧ jacobiSym (-((p * m : ℕ) : ℤ)) a = -1 := by
  have := Fact.mk hp
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare hchar
  have hr0 : r ≠ 0 := fun h => hr (h ▸ IsSquare.zero)
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hcop4 : Nat.Coprime p 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have hcopm : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
  have hco : Nat.Coprime (4 * m) p := (Nat.Coprime.mul_right hcop4 hcopm).symm
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco 1 r.val
  have h4m : 1 < 4 * m := by omega
  have ham : a % (4 * m) = 1 := by
    have := ha1
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt h4m]
  have ha4 : a % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd a (dvd_mul_right 4 m), ham]
  have haodd : Odd a := Nat.odd_iff.mpr (by omega)
  have hap : a % p = r.val := by
    have := ha2
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt (ZMod.val_lt r)]
  have hpa : ¬ p ∣ a := by
    intro h
    have : r.val = 0 := by rw [← hap]; exact Nat.mod_eq_zero_of_dvd h
    exact hr0 ((ZMod.val_eq_zero r).mp this)
  refine ⟨a, ham, ?_, ?_⟩
  · -- coprime to 4m (a ≡ 1) and to p
    have h1 : Nat.Coprime a (4 * m) := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ham, Nat.gcd_one_left]
    have h2 : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
    rw [show 4 * (p * m) = p * (4 * m) by ring]
    exact Nat.Coprime.mul_right h2 h1
  · -- J(−pm | a) = J(−1 | a) · J(p | a) · J(m | a)
    have hsplit : (-((p * m : ℕ) : ℤ)) = (-1) * ((p : ℤ) * (m : ℤ)) := by push_cast; ring
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left]
    have hJ1 : jacobiSym (-1) a = 1 := by
      rw [jacobiSym.at_neg_one haodd, ZMod.χ₄_nat_one_mod_four ha4]
    have hJm : jacobiSym (m : ℤ) a = 1 := by
      rw [jacobiSym.mod_right' m haodd, ham, jacobiSym.one_right]
    have hJp : jacobiSym (p : ℤ) a = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpodd ha4, jacobiSym.mod_left]
      have hcast : ((a : ℤ) % (p : ℤ)) = ((r.val : ℕ) : ℤ) := by
        rw [← Int.natCast_mod, hap]
      rw [hcast, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']
      rwa [ZMod.natCast_zmod_val]
    rw [hJ1, hJp, hJm]
    norm_num

/-- **The local conductor statement**: a prime p ∣ 4n not dividing the conductor q of χ_{−4n} has p² ∣ 4n. -/
theorem sq_dvd_of_not_dvd_conductor (n : ℕ) [NeZero n] {p : ℕ} (hp : p.Prime) (hpd : p ∣ 4 * n)
    (hpq : ¬ p ∣ (kroneckerChar n).conductor) : p ^ 2 ∣ 4 * n := by
  by_contra hsq
  have hn0 := NeZero.ne n
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hsq ⟨n, by ring⟩
  -- p ∣ n, n = p m, p ∤ m
  have hpn : p ∣ n := by
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
    · exfalso
      have h4 : p ∣ 2 ^ 2 := by simpa using h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
    · exact h
  obtain ⟨m, rfl⟩ := hpn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, rfl⟩
    exact hsq ⟨k * 4, by ring⟩
  obtain ⟨a, ham, hcop, hJ⟩ := exists_jacobi_witness hp hp2 hpm hm0
  -- q ∣ 4m
  have hqdvd : (kroneckerChar (p * m)).conductor ∣ 4 * m := by
    have h1 : (kroneckerChar (p * m)).conductor ∣ p * (4 * m) := by
      rw [show p * (4 * m) = 4 * (p * m) by ring]
      exact (kroneckerChar (p * m)).conductor_dvd_level
    have hc : Nat.Coprime (kroneckerChar (p * m)).conductor p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq).symm
    exact hc.dvd_of_dvd_mul_left h1
  -- χ(a) via the unit: J(−pm | a) = −1
  have hunit : kroneckerChar (p * m) ((a : ℤ) : ZMod (4 * (p * m))) = -1 := by
    have hu := kroneckerChar_apply_unit (p * m) (ZMod.unitOfCoprime a hcop)
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, jac_mod (p * m) a (Nat.odd_iff.mpr (by
      have : a % 4 = 1 := by rw [← Nat.mod_mod_of_dvd a (dvd_mul_right 4 m), ham]
      omega)), hJ] at hu
    rw [Int.cast_natCast, hu]
    norm_num
  -- χ(a) via the primitive character: χ₀(a) = χ₀(1) = 1
  have hprim : kroneckerChar (p * m) ((a : ℤ) : ZMod (4 * (p * m))) = 1 := by
    have hiso : IsCoprime (a : ℤ) ((4 * (p * m) : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rw [← DirichletCharacter.changeLevel_primitiveCharacter (kroneckerChar (p * m)),
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hiso]
    have h1 : a % (kroneckerChar (p * m)).conductor = 1 := by
      rw [← Nat.mod_mod_of_dvd a hqdvd, ham, Nat.mod_eq_of_lt (one_lt_cond (p * m))]
    have hone : ((a : ℤ) : ZMod (kroneckerChar (p * m)).conductor) = 1 := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod, h1, Nat.cast_one]
    rw [hone, map_one]
  rw [hprim] at hunit
  norm_num at hunit

/-- f := ∏_{p ∣ 4n, p ∤ q} p. -/
def condCofactor (n : ℕ) [NeZero n] : ℕ :=
  ∏ p ∈ (4 * n).primeFactors.filter (fun p => ¬ p ∣ (kroneckerChar n).conductor), p

theorem condCofactor_ne_zero (n : ℕ) [NeZero n] : condCofactor n ≠ 0 := by
  unfold condCofactor
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem sq_condCofactor_dvd (n : ℕ) [NeZero n] : condCofactor n ^ 2 ∣ 4 * n := by
  unfold condCofactor
  rw [← Finset.prod_pow]
  apply Int.natCast_dvd_natCast.mp
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
  · intro p hp p' hp' hne
    have h1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have h2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1
    exact IsCoprime.pow (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes h1 h2).mpr hne))
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    have h := sq_dvd_of_not_dvd_conductor n (Nat.prime_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h1) h2
    exact_mod_cast h

theorem condCofactor_dvd (n : ℕ) [NeZero n] : condCofactor n ∣ 4 * n :=
  (dvd_pow_self _ two_ne_zero).trans (sq_condCofactor_dvd n)

theorem dvd_condCofactor (n : ℕ) [NeZero n] {p : ℕ} (hp : p ∈ (4 * n).primeFactors)
    (hpq : ¬ p ∣ (kroneckerChar n).conductor) : p ∣ condCofactor n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpq⟩)

/-- **Re L(1, χ_{−4n}) ≥ Re L(1, χ₀) · φ(f)/f** with f = `condCofactor n`. -/
theorem re_LFunction_kronecker_ge_cofactor (n : ℕ) [NeZero n] :
    (DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient (condCofactor n) : ℝ) / condCofactor n)
      ≤ (DirichletCharacter.LFunction (kroneckerChar n) 1).re := by
  set f := condCofactor n with hfdef
  have h4n : 4 * n ≠ 0 := (neZero_four_mul n).out
  have hf0 : f ≠ 0 := condCofactor_ne_zero n
  have hfd : f ∣ 4 * n := condCofactor_dvd n
  have hbound : (Nat.totient f : ℝ) / f ≤ ∏ p ∈ (4 * n).primeFactors, (1 - (chi0 n p).re / p) := by
    have htot : (Nat.totient f : ℝ) / f = ∏ p ∈ f.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have h := Nat.totient_eq_mul_prod_factors f
      have h' : (Nat.totient f : ℝ) = f * ∏ p ∈ f.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have h2 := congrArg (Rat.cast : ℚ → ℝ) h
        push_cast at h2
        exact h2
      rw [h']
      field_simp
    rw [htot]
    have hsub : f.primeFactors ⊆ (4 * n).primeFactors := Nat.primeFactors_mono hfd h4n
    rw [← Finset.inter_eq_right.mpr hsub, ← Finset.prod_ite_mem]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      split_ifs
      · have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
        linarith
      · exact zero_le_one
    · have hpp := Nat.prime_of_mem_primeFactors hp
      split_ifs with hpf
      · rw [div_eq_mul_inv]
        have hle : (chi0 n p).re ≤ 1 := by rcases chi0_values n p with h | h | h <;> simp [h]
        have hpinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
        nlinarith
      · have hpq : p ∣ (kroneckerChar n).conductor := by
          by_contra hpq
          exact hpf (Nat.mem_primeFactors.mpr ⟨hpp, dvd_condCofactor n hp hpq, hf0⟩)
        have hnu : ¬ IsUnit (p : ZMod (kroneckerChar n).conductor) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hpq)
        rw [MulChar.map_nonunit _ hnu]
        simp
  rw [LFunction_kronecker_eq, euler_factor_ofReal, Complex.re_mul_ofReal]
  have hL0 := LeanClassics.IdonealL1.LFunction_one_re_pos (chi0_ne_one n) (chi0_sq n)
  exact mul_le_mul_of_nonneg_left hbound hL0.le

/-- **Every idoneal n is below d0**, under the 7/8 half-plane, Dirichlet's formula for forms and the numeric cover
(genus bound and conductor input proved). -/
theorem idoneal_lt_d0_of_dirichlet' (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hD : DirichletFormulaForms) (hN : IdonealNumericCover) {n : ℕ} (hn : IsIdoneal n) :
    (n : ℝ) < LeanClassics.IdonealConsts.d0 := by
  by_contra hlt
  push Not at hlt
  have hn2 : 2 ≤ n := by exact_mod_cast two_le_d0.trans hlt
  have : NeZero n := ⟨by omega⟩
  set q := (kroneckerChar n).conductor with hq
  set f := condCofactor n with hfdef
  obtain ⟨δ, hδ, hcov⟩ := hN n hlt
  have hqle : q ≤ 4 * n := Nat.le_of_dvd (by omega) (kroneckerChar n).conductor_dvd_level
  have hf0 : 0 < f := Nat.pos_of_ne_zero (condCofactor_ne_zero n)
  have hfle : f ^ 2 ≤ 4 * n := Nat.le_of_dvd (by omega) (sq_condCofactor_dvd n)
  have hcv := hcov q f (one_lt_cond n) hqle hf0 hfle
  have hL : Real.exp (oaiRHS δ q) ≤ (DirichletCharacter.LFunction (chi0 n) 1).re :=
    LeanClassics.IdonealL1.exp_le_L_one_re_of_oai_primitive_odd H (one_lt_cond n)
      (DirichletCharacter.primitiveCharacter_isPrimitive _) (chi0_odd n) (chi0_sq n) hδ
  have hc : 0 ≤ 2 * Real.sqrt n / Real.pi := by positivity
  have hφ : 0 ≤ (Nat.totient f : ℝ) / f := by positivity
  have hE := re_LFunction_kronecker_ge_cofactor n
  have hmono : 2 * Real.sqrt n / Real.pi * Real.exp (oaiRHS δ q) * ((Nat.totient f : ℝ) / f)
      ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re := by
    calc 2 * Real.sqrt n / Real.pi * Real.exp (oaiRHS δ q) * ((Nat.totient f : ℝ) / f)
        ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hc) hφ
      _ = 2 * Real.sqrt n / Real.pi
            * ((DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f)) := by ring
      _ ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re :=
          mul_le_mul_of_nonneg_left hE hc
  have hgen : (formClassNumber n : ℝ) ≤ (2 : ℝ) ^ (oddPrimeCount n + 1) := by
    exact_mod_cast LeanClassics.IdonealGenus.genusBound_holds n hn
  have hh := hD n hn2
  linarith

/-- **Every idoneal n is one of Euler's 65**, adding the finite search certificate. -/
theorem idoneal_mem_list65_of_dirichlet' (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hD : DirichletFormulaForms) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ}
    (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  hS n (idoneal_lt_d0_of_dirichlet' H hD hN hn) hn

end LeanClassics.IdonealConductor
