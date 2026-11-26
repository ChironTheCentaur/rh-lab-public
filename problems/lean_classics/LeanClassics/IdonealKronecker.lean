/-
**The Kronecker character χ_{−4n} and its primitive part** (idoneal full chain, session F3: CNF part (i)).

* `kroneckerChar n : DirichletCharacter ℂ (4n)`: m ↦ J(−n | m) (Jacobi symbol) on units of ℤ/4n, 0 elsewhere. For odd m
  coprime to n this is the Kronecker symbol (−4n/m) = (−n/m), and it is 0 at even m: the character of discriminant
  −4n. Built with `MulChar.ofUnitHom`; periodicity mod 4n is `jacobiSym.mod_right`.
* `kroneckerChar_sq` (χ² = 1), `kroneckerChar_odd` (χ(−1) = −1, via J(n | 4n−1) = J(4n | 4n−1) = J(1 | 4n−1) = 1 and
  `jacobiSym.neg`), `kroneckerChar_ne_one`.
* Primitive part χ₀ = `primitiveCharacter`: primitive, odd, χ₀² = 1, conductor q > 1.
* `re_LFunction_kronecker_ge`: if q f² = 4n then Re L(1, χ_{−4n}) ≥ Re L(1, χ₀) · φ(f)/f (Euler factor from
  `DirichletCharacter.LFunction_changeLevel` at s = 1; χ₀(p) = 0 for p | q, and p | 4n, p ∤ q ⇒ p | f).
* `KroneckerConductor` (named Prop): the conductor q of χ_{−4n} satisfies q f² = 4n for some f (q = |D₀|, D₀ the
  fundamental discriminant with −4n = D₀ f²).
* `DirichletFormulaForms` (named Prop, the only remaining class-number input): h(−4n) = (2√n/π) L(1, χ_{−4n}).
* `classNumberFormulaForms_of`: `DirichletFormulaForms` ∧ `KroneckerConductor` ⇒ `IdonealList.ClassNumberFormulaForms`,
  and the headline theorems restated with the smaller Props.
-/
import LeanClassics.IdonealGenus

open Complex

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IdonealKronecker

open LeanClassics.IdonealList

section kronecker

variable (n : ℕ) [NeZero n]

instance neZero_four_mul : NeZero (4 * n) := ⟨by have := NeZero.ne n; omega⟩

instance fact_one_lt_four_mul : Fact (1 < 4 * n) := ⟨by have := NeZero.ne n; omega⟩

theorem unit_val_coprime (u : (ZMod (4 * n))ˣ) : Nat.Coprime (u : ZMod (4 * n)).val (4 * n) :=
  ZMod.val_coe_unit_coprime u

theorem unit_val_odd (u : (ZMod (4 * n))ˣ) : Odd (u : ZMod (4 * n)).val := by
  have h := unit_val_coprime n u
  rcases Nat.even_or_odd (u : ZMod (4 * n)).val with ⟨k, hk⟩ | ho
  · exfalso
    have h2 : 2 ∣ Nat.gcd (u : ZMod (4 * n)).val (4 * n) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨2 * n, by ring⟩
    rw [Nat.Coprime.gcd_eq_one h] at h2
    omega
  · exact ho

theorem unit_gcd (u : (ZMod (4 * n))ˣ) : Int.gcd (-(n : ℤ)) ((u : ZMod (4 * n)).val : ℤ) = 1 := by
  have h := unit_val_coprime n u
  have h2 : Nat.Coprime (u : ZMod (4 * n)).val n := Nat.Coprime.coprime_dvd_right (dvd_mul_left n 4) h
  rw [Int.neg_gcd, Int.gcd_natCast_natCast]
  exact h2.symm

theorem jac_unit (u : (ZMod (4 * n))ˣ) :
    jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val = 1 ∨ jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val = -1 :=
  jacobiSym.eq_one_or_neg_one (unit_gcd n u)

/-- J(−n | ·) is periodic mod 4n on odd arguments. -/
theorem jac_mod (m : ℕ) (hm : Odd m) : jacobiSym (-(n : ℤ)) (m % (4 * n)) = jacobiSym (-(n : ℤ)) m := by
  rw [jacobiSym.mod_right _ hm]
  simp

/-- The unit-group hom u ↦ J(−n | u). -/
def kroneckerUnitHom : (ZMod (4 * n))ˣ →* ℂˣ where
  toFun u := if jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val = 1 then 1 else -1
  map_one' := by
    simp [ZMod.val_one, jacobiSym.one_right]
  map_mul' u v := by
    have hu := unit_val_odd n u
    have hv := unit_val_odd n v
    have hmul : ((u * v : (ZMod (4 * n))ˣ) : ZMod (4 * n)).val
        = (u : ZMod (4 * n)).val * (v : ZMod (4 * n)).val % (4 * n) := by
      rw [Units.val_mul, ZMod.val_mul]
    have hJ : jacobiSym (-(n : ℤ)) ((u * v : (ZMod (4 * n))ˣ) : ZMod (4 * n)).val
        = jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val * jacobiSym (-(n : ℤ)) (v : ZMod (4 * n)).val := by
      rw [hmul, jac_mod n _ (hu.mul hv)]
      exact jacobiSym.mul_right' _ hu.pos.ne' hv.pos.ne'
    rw [hJ]
    rcases jac_unit n u with h1 | h1 <;> rcases jac_unit n v with h2 | h2 <;>
      simp [h1, h2]

/-- **The Kronecker character χ_{−4n}** as a Dirichlet character mod 4n. -/
def kroneckerChar : DirichletCharacter ℂ (4 * n) := MulChar.ofUnitHom (kroneckerUnitHom n)

theorem kroneckerChar_apply_unit (u : (ZMod (4 * n))ˣ) :
    kroneckerChar n u = (jacobiSym (-(n : ℤ)) (u : ZMod (4 * n)).val : ℂ) := by
  rw [kroneckerChar, MulChar.ofUnitHom_coe]
  simp only [kroneckerUnitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rcases jac_unit n u with h | h <;> simp [h]

theorem kroneckerChar_sq : kroneckerChar n ^ 2 = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, kroneckerChar_apply_unit]
  rcases jac_unit n u with h | h <;> simp [h]

/-- J(n | 4n − 1) = 1. -/
theorem jac_n_four_mul_sub_one : jacobiSym (n : ℤ) (4 * n - 1) = 1 := by
  have hn := NeZero.ne n
  have hb : Odd (4 * n - 1) := ⟨2 * n - 1, by omega⟩
  have h4n : jacobiSym ((4 : ℤ) * n) (4 * n - 1) = 1 := by
    rw [jacobiSym.mod_left]
    have : ((4 : ℤ) * n) % ((4 * n - 1 : ℕ) : ℤ) = 1 := by
      obtain ⟨m, hm⟩ : ∃ m : ℤ, ((4 * n - 1 : ℕ) : ℤ) = m := ⟨_, rfl⟩
      have h4 : (4 : ℤ) * n = m + 1 := by omega
      rw [hm, h4, show m + 1 = 1 + m * 1 by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by omega)
    rw [this, jacobiSym.one_left]
  have h4 : jacobiSym (4 : ℤ) (4 * n - 1) = 1 := by
    have hg : Int.gcd 2 ((4 * n - 1 : ℕ) : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact (Nat.coprime_two_left.mpr hb)
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg
  rw [jacobiSym.mul_left, h4, one_mul] at h4n
  exact h4n

/-- **χ_{−4n} is odd**: χ(−1) = −1. -/
theorem kroneckerChar_odd : (kroneckerChar n).Odd := by
  have hn := NeZero.ne n
  show kroneckerChar n (-1) = -1
  have hval : ((-1 : (ZMod (4 * n))ˣ) : ZMod (4 * n)).val = 4 * n - 1 := by
    rw [Units.val_neg, Units.val_one, ZMod.val_neg_of_ne_zero, ZMod.val_one]
  have := kroneckerChar_apply_unit n (-1)
  rw [Units.val_neg, Units.val_one] at this
  rw [this]
  have hval' : (-1 : ZMod (4 * n)).val = 4 * n - 1 := by
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  rw [hval']
  have hb : Odd (4 * n - 1) := ⟨2 * n - 1, by omega⟩
  rw [jacobiSym.neg _ hb, jac_n_four_mul_sub_one n, mul_one,
    ZMod.χ₄_nat_three_mod_four (by omega)]
  simp

theorem kroneckerChar_ne_one : kroneckerChar n ≠ 1 := by
  intro h
  have h1 := kroneckerChar_odd n
  rw [h] at h1
  have : (1 : DirichletCharacter ℂ (4 * n)) (-1) = 1 := MulChar.one_apply (isUnit_one.neg)
  rw [DirichletCharacter.Odd, this] at h1
  norm_num at h1

end kronecker

section primitive

variable (n : ℕ) [NeZero n]

/-- χ₀: the primitive character inducing χ_{−4n}; its modulus is the conductor q. -/
abbrev chi0 : DirichletCharacter ℂ (kroneckerChar n).conductor := (kroneckerChar n).primitiveCharacter

theorem cond_ne_zero : (kroneckerChar n).conductor ≠ 0 := by
  intro h
  have := (kroneckerChar n).conductor_dvd_level
  rw [h] at this
  exact (neZero_four_mul n).out (Nat.eq_zero_of_zero_dvd this)

instance neZero_cond : NeZero (kroneckerChar n).conductor := ⟨cond_ne_zero n⟩

theorem chi0_odd : (chi0 n).Odd := by
  have h := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (kroneckerChar n) (a := -1)
    (isCoprime_one_left.neg_left)
  push_cast at h
  show chi0 n (-1) = -1
  rw [h]
  exact kroneckerChar_odd n

theorem chi0_sq : chi0 n ^ 2 = 1 := by
  apply DirichletCharacter.changeLevel_injective (kroneckerChar n).conductor_dvd_level
  rw [map_pow, DirichletCharacter.changeLevel_primitiveCharacter, kroneckerChar_sq, map_one]

theorem chi0_ne_one : chi0 n ≠ 1 := by
  intro h
  have h1 := chi0_odd n
  rw [h, DirichletCharacter.Odd, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

theorem one_lt_cond : 1 < (kroneckerChar n).conductor := by
  have h0 := cond_ne_zero n
  by_contra hle
  have h1 : (kroneckerChar n).conductor = 1 := by omega
  have : Subsingleton (ZMod (kroneckerChar n).conductor) := by rw [h1]; infer_instance
  have h2 := chi0_odd n
  rw [DirichletCharacter.Odd, Subsingleton.elim (-1 : ZMod (kroneckerChar n).conductor) 1, map_one] at h2
  norm_num at h2

/-- Euler factor: L(1, χ_{−4n}) = L(1, χ₀) ∏_{p ∣ 4n} (1 − χ₀(p)/p). -/
theorem LFunction_kronecker_eq :
    DirichletCharacter.LFunction (kroneckerChar n) 1
      = DirichletCharacter.LFunction (chi0 n) 1
        * ∏ p ∈ (4 * n).primeFactors, (1 - chi0 n p * (p : ℂ) ^ (-(1 : ℂ))) := by
  have h := DirichletCharacter.LFunction_changeLevel (kroneckerChar n).conductor_dvd_level (chi0 n) (s := 1)
    (Or.inl (chi0_ne_one n))
  rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h

theorem chi0_values (p : ℕ) : chi0 n p = 0 ∨ chi0 n p = 1 ∨ chi0 n p = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr (chi0_sq n) p

/-- The Euler factor as a real product. -/
theorem euler_factor_ofReal :
    ∏ p ∈ (4 * n).primeFactors, (1 - chi0 n p * (p : ℂ) ^ (-(1 : ℂ)))
      = ((∏ p ∈ (4 * n).primeFactors, (1 - (chi0 n p).re / p) : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Complex.cpow_neg_one]
  rcases chi0_values n p with h | h | h <;> simp [h, div_eq_mul_inv]

/-- **φ(f)/f ≤ ∏_{p ∣ 4n} (1 − χ₀(p)/p)** when q f² = 4n. -/
theorem totient_div_le_euler {f : ℕ} (hf : (kroneckerChar n).conductor * f ^ 2 = 4 * n) :
    (Nat.totient f : ℝ) / f ≤ ∏ p ∈ (4 * n).primeFactors, (1 - (chi0 n p).re / p) := by
  have h4n : 4 * n ≠ 0 := (neZero_four_mul n).out
  have hf0 : f ≠ 0 := by
    have hn0 := NeZero.ne n
    rintro rfl
    simp at hf
    omega
  have hfd : f ∣ 4 * n := by
    have h1 : f ∣ (kroneckerChar n).conductor * f ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self f two_ne_zero) _
    exact hf ▸ h1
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
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    split_ifs with hpf
    · rw [div_eq_mul_inv]
      have hle : (chi0 n p).re ≤ 1 := by rcases chi0_values n p with h | h | h <;> simp [h]
      have hpinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
      nlinarith
    · have hpq : p ∣ (kroneckerChar n).conductor := by
        have h1 := Nat.dvd_of_mem_primeFactors hp
        rw [← hf] at h1
        rcases (Nat.Prime.dvd_mul hpp).mp h1 with h | h
        · exact h
        · exact absurd (Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow h, hf0⟩) hpf
      have hnu : ¬ IsUnit (p : ZMod (kroneckerChar n).conductor) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hpq)
      rw [MulChar.map_nonunit _ hnu]
      simp

/-- **Re L(1, χ_{−4n}) ≥ Re L(1, χ₀) · φ(f)/f** when q f² = 4n. -/
theorem re_LFunction_kronecker_ge {f : ℕ} (hf : (kroneckerChar n).conductor * f ^ 2 = 4 * n) :
    (DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f)
      ≤ (DirichletCharacter.LFunction (kroneckerChar n) 1).re := by
  rw [LFunction_kronecker_eq, euler_factor_ofReal, Complex.re_mul_ofReal]
  have hL0 := LeanClassics.IdonealL1.LFunction_one_re_pos (chi0_ne_one n) (chi0_sq n)
  exact mul_le_mul_of_nonneg_left (totient_div_le_euler n hf) hL0.le

end primitive

/-- **The conductor structure of χ_{−4n}** (named input): its conductor q satisfies q f² = 4n for some f. Classically
q = |D₀| for the fundamental discriminant D₀ with −4n = D₀ f² (Cox, §7.D; Davenport ch. 5). -/
def KroneckerConductor : Prop :=
  ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∃ f : ℕ, (kroneckerChar n).conductor * f ^ 2 = 4 * n

/-- **Dirichlet's class number formula for forms of discriminant −4n** (named input; the only remaining
class-number input): h(−4n) = (2√n/π) L(1, χ_{−4n}) for n ≥ 2 (w = 2, D = −4n < −4). Sources: Dirichlet;
Davenport, *Multiplicative Number Theory*, ch. 6; checked numerically for n ≤ 5000 in (classgroup_checks.py
T6). -/
def DirichletFormulaForms : Prop :=
  ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    (formClassNumber n : ℝ) = 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re

/-- **CNF part (i), proved**: the class number formula through the primitive character follows from Dirichlet's
formula for forms and the conductor structure. -/
theorem classNumberFormulaForms_of (hD : DirichletFormulaForms) (hK : KroneckerConductor) :
    ClassNumberFormulaForms := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hf⟩ := hK n hn
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with rfl | h
    · simp at hf
      omega
    · exact h
  refine ⟨(kroneckerChar n).conductor, inferInstance, chi0 n, f, one_lt_cond n, hf0, hf,
    DirichletCharacter.primitiveCharacter_isPrimitive _, chi0_odd n, chi0_sq n, ?_⟩
  rw [hD n hn]
  have h := re_LFunction_kronecker_ge n hf
  have hc : 0 ≤ 2 * Real.sqrt n / Real.pi := by positivity
  calc 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f)
      = 2 * Real.sqrt n / Real.pi
          * ((DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f)) := by ring
    _ ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re :=
        mul_le_mul_of_nonneg_left h hc

/-- **Every idoneal n is below d0**, under the 7/8 half-plane, Dirichlet's formula for forms, the conductor structure
and the numeric cover (genus bound proved). -/
theorem idoneal_lt_d0_of_dirichlet (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hD : DirichletFormulaForms) (hK : KroneckerConductor) (hN : IdonealNumericCover) {n : ℕ}
    (hn : IsIdoneal n) : (n : ℝ) < LeanClassics.IdonealConsts.d0 :=
  LeanClassics.IdonealGenus.idoneal_lt_d0_of_cnf H (classNumberFormulaForms_of hD hK) hN hn

/-- **Every idoneal n is one of Euler's 65**, adding the finite search certificate. -/
theorem idoneal_mem_list65_of_dirichlet (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hD : DirichletFormulaForms) (hK : KroneckerConductor) (hN : IdonealNumericCover)
    (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) :
    n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  LeanClassics.IdonealGenus.idoneal_mem_list65_of_cnf H (classNumberFormulaForms_of hD hK) hN hS hn

end LeanClassics.IdonealKronecker
