/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import HeckeOnERH.Continuation
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Local Euler-Factor Engine and Unconditional Order `d ∣ 6` ERH Discharges

This module completes Target 2 (`HECKE-ORDER6-ERH`):
1. **Rational-prime Euler-factor engine (`hasDedekindFactorization_of_local_euler`)**: groups
   prime ideals of any number field `L` and of `K = ℚ(ζ₃)` over rational primes `p : Nat.Primes`
   via `HasSum.sigma` + `HasSum.cexp` + `HasProd.unique`, reducing `HasDedekindFactorization χ L`
   to finite polynomial identities at each prime `p` (with zero logarithm branch-cut issues).
2. **Cyclotomic local Euler factor (`cyclotomic_local_euler_factor`)**: computes the exact
   `p`-local Euler factor of `NumberField.dedekindZeta (CyclotomicField n ℚ) s` at every rational
   prime `p` (both ramified and unramified) via Mathlib's `IsCyclotomicExtension.Rat`.
3. **Norm-lift Hecke characters (`normChar m ψ`)**: constructs a `HeckeFamily.Character` of
   modulus `(m)` on `O = ℤ[ω]` from any `DirichletCharacter ℂ m`, proving
   `idealChar (normChar m ψ) I = ψ (Ideal.absNorm I)` for every nonzero ideal `I`.
4. **Explicit order-`2`, order-`3`, and order-`6` Hecke characters (`chi2`, `chi3`, `chi3Sq`,
   `chi6`, `chi6Pow5`)** with certified exact orders (`-1`, `ζ₃²`, `-ζ₃`), proving their exact
   Dedekind zeta factorizations over `ℚ(ζ₁₂)` (`d = 2`), `ℚ(ζ₉)` (`d = 3`), and `ℚ(ζ₃₆)` (`d = 6`)
   and discharging unconditional `ERH → LFunction χ s ≠ 0` on ALL of `{s | 1/2 < s.re ∧ s ≠ 1}`
   for all divisors `d ∈ {1, 2, 3, 6}` (including every imprimitive character induced by them!).
-/

namespace HeckeOnERH

open Algebra Complex Filter Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open OAI.SevenEighths.HeckeFamily
open scoped BigOperators Topology

noncomputable section

/-! ### Helpers: `orderOf` and `Nat.cast` in `ZMod m` -/

private lemma orderOf_zmod_eq {m : ℕ} [NeZero m] (a : ZMod m) (d : ℕ) (hd : 0 < d)
    (hpow : a ^ d = 1) (hmin : ∀ k : ℕ, 0 < k → k < d → a ^ k ≠ 1) :
    orderOf a = d :=
  orderOf_eq_of_pow_and_pow_div_prime hd hpow fun q hq hqd =>
    hmin (d / q) (Nat.div_pos (Nat.le_of_dvd hd hqd) hq.pos) (Nat.div_lt_self hd hq.one_lt)

private lemma natCast_zmod_eq_mod (n m : ℕ) : (n : ZMod m) = ((n % m : ℕ) : ZMod m) := by
  conv_lhs => rw [← Nat.mod_add_div n m]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

/-! ### Part 1: Rational-prime fibers & general local-Euler-factor master theorem -/

section RationalPrimeFibers

variable (F : Type*) [Field F] [NumberField F]

/-- The unique rational prime `p` lying under a nonzero prime ideal `v` of `𝓞 F`, defined as the
characteristic of the finite residue field `𝓞 F ⧸ v.asIdeal`. -/
def primeUnder (v : HeightOneSpectrum (𝓞 F)) : Nat.Primes :=
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  ⟨ringChar (𝓞 F ⧸ v.asIdeal), by
    have hne : ringChar (𝓞 F ⧸ v.asIdeal) ≠ 0 := by
      intro h0
      have : CharP (𝓞 F ⧸ v.asIdeal) 0 := h0 ▸ ringChar.charP _
      have : CharZero (𝓞 F ⧸ v.asIdeal) := CharP.charP_to_charZero _
      exact not_finite (𝓞 F ⧸ v.asIdeal)
    exact (CharP.char_is_prime_or_zero (𝓞 F ⧸ v.asIdeal)
      (ringChar (𝓞 F ⧸ v.asIdeal))).resolve_right hne⟩

lemma primeUnder_liesOver (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal.LiesOver (Ideal.span {((primeUnder F v : ℕ) : ℤ)}) := by
  let : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  constructor
  ext z
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  have h1 : (algebraMap ℤ (𝓞 F) z ∈ v.asIdeal) ↔
      (Ideal.Quotient.mk v.asIdeal (algebraMap ℤ (𝓞 F) z) = 0) :=
    Ideal.Quotient.eq_zero_iff_mem.symm
  rw [h1]
  have hcast : Ideal.Quotient.mk v.asIdeal (algebraMap ℤ (𝓞 F) z) =
      (z : 𝓞 F ⧸ v.asIdeal) := by
    simp [eq_intCast]
  rw [hcast, CharP.intCast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) z]
  rfl

lemma primeUnder_eq_iff_liesOver (v : HeightOneSpectrum (𝓞 F)) (p : Nat.Primes) :
    primeUnder F v = p ↔ v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := by
  constructor
  · rintro rfl; exact primeUnder_liesOver F v
  · intro hlo
    apply Subtype.ext
    have hmem : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal := by
      have h1 : ((p : ℕ) : ℤ) ∈ Ideal.span {((p : ℕ) : ℤ)} := Ideal.subset_span rfl
      rw [hlo.over, Ideal.mem_comap] at h1
      simpa using h1
    have h0 : ((p : ℕ) : 𝓞 F ⧸ v.asIdeal) = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa using this
    have hdvd : (primeUnder F v : ℕ) ∣ (p : ℕ) := ringChar.dvd h0
    exact ((p.2.dvd_iff_eq (primeUnder F v).2.ne_one).mp hdvd).symm

lemma finite_fiber_primeUnder (p : Nat.Primes) :
    Finite {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} := by
  have hfin : (Ideal.primesOver (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 F)).Finite :=
    QuasiFinite.finite_primesOver (Ideal.span {((p : ℕ) : ℤ)})
  let : Finite (Ideal.primesOver (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 F)) := hfin.to_subtype
  refine Finite.of_injective
    (fun v : {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} =>
      (⟨v.1.asIdeal, ⟨v.1.isPrime, (primeUnder_eq_iff_liesOver F v.1 p).mp v.2⟩⟩ :
        Ideal.primesOver (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 F))) ?_
  intro a b hab
  apply Subtype.ext
  exact HeightOneSpectrum.ext (congrArg Subtype.val hab)

/-- The finite set of nonzero prime ideals of `𝓞 F` lying over the rational prime `p`. -/
def primesOverNat (p : Nat.Primes) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open scoped Classical in
  letI : Finite {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} :=
    finite_fiber_primeUnder F p
  letI : Fintype {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} :=
    Fintype.ofFinite _
  Finset.image
    (Subtype.val : {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} → HeightOneSpectrum (𝓞 F))
    Finset.univ

lemma mem_primesOverNat_iff (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ primesOverNat F p ↔ primeUnder F v = p := by
  classical
  simp [primesOverNat]

lemma card_primesOverNat_eq_ncard (p : Nat.Primes) :
    (primesOverNat F p).card =
      (Ideal.primesOver (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 F)).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have himg : ((primesOverNat F p : Set (HeightOneSpectrum (𝓞 F))).image
      HeightOneSpectrum.asIdeal) = Ideal.primesOver (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 F) := by
    ext P
    simp only [Set.mem_image, Finset.mem_coe, mem_primesOverNat_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.isPrime, (primeUnder_eq_iff_liesOver F v p).mp hv⟩
    · rintro ⟨hP, hlo⟩
      have hne : P ≠ ⊥ := by
        intro hbot
        have hmem : ((p : ℕ) : ℤ) ∈ Ideal.span {((p : ℕ) : ℤ)} := Ideal.subset_span rfl
        rw [hlo.over, hbot, Ideal.mem_comap, Ideal.mem_bot] at hmem
        have hp0 : ((p : ℕ) : 𝓞 F) = 0 := by simpa using hmem
        exact p.2.ne_zero (Nat.cast_eq_zero.mp hp0)
      exact ⟨⟨P, hP, hne⟩, (primeUnder_eq_iff_liesOver F ⟨P, hP, hne⟩ p).mpr hlo, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (fun _ _ h => HeightOneSpectrum.ext h)]

/-- Grouping the Euler product of `NumberField.dedekindZeta F` by rational primes. -/
theorem hasProd_dedekindZeta_by_rationalPrime {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      ∏ v ∈ primesOverNat F p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta F s) := by
  classical
  let Lf : HeightOneSpectrum (𝓞 F) → ℂ := fun v =>
    -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 F) => absNormCpow F s v.asIdeal) :=
    (summable_norm_absNormCpow F hs).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hsumL : Summable Lf := by
    refine hsum_v.clog_one_sub.neg.congr fun v => ?_
    simp [Lf, absNormCpow, v.ne_bot]
  let eSig : Sigma (fun p : Nat.Primes =>
      {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p}) ≃ HeightOneSpectrum (𝓞 F) :=
    Equiv.sigmaFiberEquiv (primeUnder F)
  have hsig : HasSum (fun q : Sigma (fun p : Nat.Primes =>
      {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p}) => Lf q.2.1)
      (∑' v : HeightOneSpectrum (𝓞 F), Lf v) :=
    eSig.hasSum_iff.mpr hsumL.hasSum
  have hfib : ∀ p : Nat.Primes,
      HasSum (fun v : {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} => Lf v.1)
        (∑ v ∈ primesOverNat F p, Lf v) := by
    intro p
    have : Finite {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} :=
      finite_fiber_primeUnder F p
    let : Fintype {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p} := Fintype.ofFinite _
    have hsum_eq : (∑ v : {v : HeightOneSpectrum (𝓞 F) // primeUnder F v = p}, Lf v.1) =
        ∑ v ∈ primesOverNat F p, Lf v :=
      Finset.sum_nbij (fun v => v.1)
        (fun v _ => (mem_primesOverNat_iff F p v.1).mpr v.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (mem_primesOverNat_iff F p v).mp hv⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [← hsum_eq]
    exact hasSum_fintype _
  have hsumP : HasSum (fun p : Nat.Primes => ∑ v ∈ primesOverNat F p, Lf v)
      (∑' v : HeightOneSpectrum (𝓞 F), Lf v) :=
    hsig.sigma hfib
  have hexp := hsumP.cexp
  rw [exp_tsum_dedekindZeta F hs] at hexp
  refine hexp.congr_fun fun p => ?_
  dsimp only [Function.comp_apply]
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hn1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_of_heightOne F v
  have hlt1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re,
      Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hn1) (by linarith))
  have hne : 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h1 : (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  simp only [Lf, Complex.exp_neg, Complex.exp_log hne]

end RationalPrimeFibers

/-- Grouping the Euler product of `LFunction χ` by rational primes `p : Nat.Primes`. -/
theorem hasProd_LFunction_by_rationalPrime (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      ∏ v ∈ primesOverNat K p,
        (1 - idealChar χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (LFunction χ s) := by
  classical
  let Lf : HeightOneSpectrum O → ℂ := fun v =>
    -Complex.log (1 - idealChar χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hsum_v : Summable (fun v : HeightOneSpectrum O => heckeIdealTerm χ s v.asIdeal) :=
    (summable_norm_heckeIdealTerm χ hs).of_norm.comp_injective fun _ _ h =>
      HeightOneSpectrum.ext h
  have hsumL : Summable Lf := by
    refine hsum_v.clog_one_sub.neg.congr fun v => ?_
    simp [Lf, heckeIdealTerm, v.ne_bot]
  let eSig : Sigma (fun p : Nat.Primes =>
      {v : HeightOneSpectrum O // primeUnder K v = p}) ≃ HeightOneSpectrum O :=
    Equiv.sigmaFiberEquiv (primeUnder K)
  have hsig : HasSum (fun q : Sigma (fun p : Nat.Primes =>
      {v : HeightOneSpectrum O // primeUnder K v = p}) => Lf q.2.1)
      (∑' v : HeightOneSpectrum O, Lf v) :=
    eSig.hasSum_iff.mpr hsumL.hasSum
  have hfib : ∀ p : Nat.Primes,
      HasSum (fun v : {v : HeightOneSpectrum O // primeUnder K v = p} => Lf v.1)
        (∑ v ∈ primesOverNat K p, Lf v) := by
    intro p
    have : Finite {v : HeightOneSpectrum O // primeUnder K v = p} :=
      finite_fiber_primeUnder K p
    let : Fintype {v : HeightOneSpectrum O // primeUnder K v = p} := Fintype.ofFinite _
    have hsum_eq : (∑ v : {v : HeightOneSpectrum O // primeUnder K v = p}, Lf v.1) =
        ∑ v ∈ primesOverNat K p, Lf v :=
      Finset.sum_nbij (fun v => v.1)
        (fun v _ => (mem_primesOverNat_iff K p v.1).mpr v.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (mem_primesOverNat_iff K p v).mp hv⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [← hsum_eq]
    exact hasSum_fintype _
  have hsumP : HasSum (fun p : Nat.Primes => ∑ v ∈ primesOverNat K p, Lf v)
      (∑' v : HeightOneSpectrum O, Lf v) :=
    hsig.sigma hfib
  have hexp := hsumP.cexp
  rw [exp_tsum_LFunction χ hs] at hexp
  refine hexp.congr_fun fun p => ?_
  dsimp only [Function.comp_apply]
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hne := eulerFactor_ne_zero_of_re_pos χ v (by linarith)
  simp only [Lf, Complex.exp_neg, Complex.exp_log hne]

private lemma hasProd_finset_prod {ι β : Type*} (S : Finset ι) (f : ι → β → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ S, HasProd (f i) (a i)) :
    HasProd (fun b => ∏ i ∈ S, f i b) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact hasProd_one
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Local-to-global Euler-factor master theorem**: if a finite family
`chars : Fin deg → Character` (inducing `χ`) matches the `p`-local Euler factor of
`NumberField.dedekindZeta L` at every rational prime `p` and `1 < s.re`, then
`HasDedekindFactorization χ L` holds. -/
def hasDedekindFactorization_of_local_euler {χ : Character}
    (L : Type*) [Field L] [NumberField L]
    (deg : ℕ) (chars : Fin deg → Character)
    (hmem : ∃ i : Fin deg, IsInducedBy χ (chars i))
    (hloc : ∀ (p : Nat.Primes) (s : ℂ), 1 < s.re →
      (∏ v ∈ primesOverNat L p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
        ∏ i : Fin deg, ∏ u ∈ primesOverNat K p,
          (1 - idealChar (chars i) u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))) :
    HasDedekindFactorization χ L where
  deg := deg
  chars := chars
  mem_chars := hmem
  euler_eq := fun s hs => by
    have hL := hasProd_dedekindZeta_by_rationalPrime L hs
    have hR := hasProd_finset_prod Finset.univ
      (fun (i : Fin deg) (p : Nat.Primes) =>
        ∏ u ∈ primesOverNat K p,
          (1 - idealChar (chars i) u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))⁻¹)
      (fun i => LFunction (chars i) s)
      (fun i _ => hasProd_LFunction_by_rationalPrime (chars i) hs)
    have hcongr : (fun p : Nat.Primes =>
        ∏ v ∈ primesOverNat L p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) =
        fun p : Nat.Primes =>
          ∏ i : Fin deg, ∏ u ∈ primesOverNat K p,
            (1 - idealChar (chars i) u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))⁻¹ := by
      ext p
      rw [Finset.prod_inv_distrib, hloc p s hs]
      simp only [Finset.prod_inv_distrib]
    rw [hcongr] at hL
    exact hL.unique hR

/-! ### Part 2: Cyclotomic local Euler factors at every rational prime `p` -/

lemma natCast_pow_cpow (p f : ℕ) (s : ℂ) :
    (((p ^ f : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

/-- Exact `p`-local Euler factor of `NumberField.dedekindZeta (CyclotomicField n ℚ)` when
`n = p ^ a * m` with `¬ p ∣ m`. -/
theorem cyclotomic_local_euler_factor (n : ℕ) [NeZero n] (p : Nat.Primes)
    (a m : ℕ) [NeZero m] (hn : n = p ^ a * m) (hm : ¬ (p : ℕ) ∣ m) (s : ℂ) :
    (∏ v ∈ primesOverNat (CyclotomicField n ℚ) p,
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      (1 - ((p : ℂ) ^ (-s)) ^ orderOf ((p : ℕ) : ZMod m)) ^
        (m.totient / orderOf ((p : ℕ) : ZMod m)) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : IsGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isGalois {n} ℚ (CyclotomicField n ℚ)
  set pI : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have : pI.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp p.2).irreducible
  have : pI.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hfin_deg : Module.finrank ℚ (CyclotomicField n ℚ) = n.totient :=
    IsCyclotomicExtension.Rat.finrank n (CyclotomicField n ℚ)
  have h_ef : pI.inertiaDegIn (𝓞 (CyclotomicField n ℚ)) = orderOf ((p : ℕ) : ZMod m) ∧
      pI.ramificationIdxIn (𝓞 (CyclotomicField n ℚ)) = (p ^ a : ℕ).totient := by
    cases a with
    | zero =>
      have hnm : n = m := by simpa using hn
      subst hnm
      refine ⟨IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p (CyclotomicField n ℚ) hm, ?_⟩
      simpa using IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p
        (CyclotomicField n ℚ) hm
    | succ k =>
      refine ⟨IsCyclotomicExtension.Rat.inertiaDegIn_eq n (CyclotomicField n ℚ) hn hm, ?_⟩
      rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq n (CyclotomicField n ℚ) hn hm,
        Nat.totient_prime_pow_succ p.2]
  have h_absNorm : ∀ v ∈ primesOverNat (CyclotomicField n ℚ) p,
      Ideal.absNorm v.asIdeal = (p : ℕ) ^ orderOf ((p : ℕ) : ZMod m) := by
    intro v hv
    have : v.asIdeal.IsPrime := v.isPrime
    have : v.asIdeal.LiesOver pI :=
      (primeUnder_eq_iff_liesOver (CyclotomicField n ℚ) v p).mp
        ((mem_primesOverNat_iff _ p v).mp hv)
    have hnorm := Ideal.natAbs_pow_inertiaDeg ((p : ℕ) : ℤ) v.asIdeal
    have hf : v.asIdeal.inertiaDeg ℤ = orderOf ((p : ℕ) : ZMod m) := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg pI v.asIdeal
        (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ)]
      exact h_ef.1
    rw [← hnorm, hf, Int.natAbs_natCast]
  have h_card : (primesOverNat (CyclotomicField n ℚ) p).card =
      m.totient / orderOf ((p : ℕ) : ZMod m) := by
    rw [card_primesOverNat_eq_ncard]
    have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pI
      (𝓞 (CyclotomicField n ℚ)) (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ)
    have hcop : Nat.Coprime (p ^ a : ℕ) m :=
      (p.2.coprime_iff_not_dvd.mpr hm).pow_left a
    have htot_eq : n.totient = (p ^ a : ℕ).totient * m.totient := by
      rw [hn, Nat.totient_mul hcop]
    rw [IsGaloisGroup.card_eq_finrank (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) ℚ
      (CyclotomicField n ℚ), hfin_deg, h_ef.1, h_ef.2, htot_eq] at hmain
    have hepos : 0 < (p ^ a : ℕ).totient := Nat.totient_pos.mpr (pow_pos p.2.pos a)
    have hfpos : 0 < orderOf ((p : ℕ) : ZMod m) := by
      refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ?_)
      have hcopm : Nat.Coprime (p : ℕ) m := p.2.coprime_iff_not_dvd.mpr hm
      have hpow := ZMod.pow_totient (ZMod.unitOfCoprime p hcopm)
      refine ⟨m.totient, Nat.totient_pos.mpr (NeZero.pos m), ?_⟩
      have hval := congrArg Units.val hpow
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
      exact hval
    have hmul : (Ideal.primesOver pI (𝓞 (CyclotomicField n ℚ))).ncard *
        orderOf ((p : ℕ) : ZMod m) = m.totient := by
      have h1 : (Ideal.primesOver pI (𝓞 (CyclotomicField n ℚ))).ncard *
          orderOf ((p : ℕ) : ZMod m) * (p ^ a : ℕ).totient = m.totient * (p ^ a : ℕ).totient := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hepos h1
    rw [← hmul, Nat.mul_div_cancel _ hfpos]
  calc (∏ v ∈ primesOverNat (CyclotomicField n ℚ) p,
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      = ∏ _v ∈ primesOverNat (CyclotomicField n ℚ) p,
        (1 - ((p : ℂ) ^ (-s)) ^ orderOf ((p : ℕ) : ZMod m)) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          rw [h_absNorm v hv, natCast_pow_cpow]
    _ = (1 - ((p : ℂ) ^ (-s)) ^ orderOf ((p : ℕ) : ZMod m)) ^
        (m.totient / orderOf ((p : ℕ) : ZMod m)) := by
          rw [Finset.prod_const, h_card]

/-! ### Part 3: Norm-lift Hecke characters `normChar m ψ` on `O = ℤ[ω]` -/

/-- Eisenstein conjugation `a + bω ↦ (a - b) - bω` on `O = ℤ[ω]`. -/
def eisensteinConj (z : O) : O :=
  let xy := coordEquiv.symm z
  coordinateElement (xy.1 - xy.2) (-xy.2)

lemma mul_eisensteinConj (z : O) : z * eisensteinConj z = (eisensteinNorm z : O) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply, eisensteinNorm_coordinateElement]
  have hsymm : coordEquiv.symm (coordinateElement x y) = (x, y) :=
    coordEquiv.symm_apply_apply (x, y)
  unfold eisensteinConj
  dsimp only
  rw [hsymm]
  simp only [coordinateElement]
  have hnn : 0 ≤ HeckeBridge.normForm (x, y) := HeckeBridge.normForm_nonneg (x, y)
  have hcast : ((HeckeBridge.normForm (x, y)).natAbs : O) = (HeckeBridge.normForm (x, y) : O) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
  rw [hcast, HeckeBridge.normForm]
  push_cast
  linear_combination -(y : O) ^ 2 * omega_sq

lemma eisensteinNorm_mod_eq_of_sub_mem (m : ℕ) {z w : O}
    (h : z - w ∈ Ideal.span ({(m : O)} : Set O)) :
    ((eisensteinNorm z : ℕ) : ZMod m) = ((eisensteinNorm w : ℕ) : ZMod m) := by
  rw [Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  obtain ⟨⟨a, b⟩, hz⟩ := coordEquiv.surjective w
  obtain ⟨⟨c, d⟩, hq'⟩ := coordEquiv.surjective q
  have hz' : z = coordinateElement (a + (m : ℤ) * c) (b + (m : ℤ) * d) := by
    have h1 : z = w + (m : O) * q := by linear_combination hq
    rw [h1, ← hz, ← hq', coordEquiv_apply, coordEquiv_apply]
    simp only [coordinateElement]
    push_cast
    ring
  rw [hz', ← hz, coordEquiv_apply, eisensteinNorm_coordinateElement,
    eisensteinNorm_coordinateElement]
  have hnn1 : 0 ≤ HeckeBridge.normForm (a + (m : ℤ) * c, b + (m : ℤ) * d) :=
    HeckeBridge.normForm_nonneg _
  have hnn2 : 0 ≤ HeckeBridge.normForm (a, b) := HeckeBridge.normForm_nonneg _
  have hcast1 : ((HeckeBridge.normForm (a + (m : ℤ) * c, b + (m : ℤ) * d)).natAbs : ZMod m) =
      (HeckeBridge.normForm (a + (m : ℤ) * c, b + (m : ℤ) * d) : ZMod m) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn1]
  have hcast2 : ((HeckeBridge.normForm (a, b)).natAbs : ZMod m) =
      (HeckeBridge.normForm (a, b) : ZMod m) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn2]
  rw [hcast1, hcast2]
  simp only [HeckeBridge.normForm, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- Well-defined multiplicative norm map `(O ⧸ (m)) →* ZMod m`. -/
def normModHom (m : ℕ) : (O ⧸ Ideal.span ({(m : O)} : Set O)) →* ZMod m where
  toFun x := ((eisensteinNorm (Quotient.out x) : ℕ) : ZMod m)
  map_one' := by
    have hsub : Quotient.out (1 : O ⧸ Ideal.span ({(m : O)} : Set O)) - 1 ∈
        Ideal.span ({(m : O)} : Set O) :=
      Ideal.Quotient.eq.mp (Quotient.out_eq (Ideal.Quotient.mk _ 1))
    rw [eisensteinNorm_mod_eq_of_sub_mem m hsub, eisensteinNorm_one]
    simp
  map_mul' x y := by
    have hx : Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) (Quotient.out x) = x :=
      Quotient.out_eq x
    have hy : Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) (Quotient.out y) = y :=
      Quotient.out_eq y
    have hxy_out : Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) (Quotient.out (x * y)) =
        x * y := Quotient.out_eq (x * y)
    have hxy : Quotient.out (x * y) - Quotient.out x * Quotient.out y ∈
        Ideal.span ({(m : O)} : Set O) := by
      rw [← Ideal.Quotient.eq, hxy_out, map_mul, hx, hy]
    rw [eisensteinNorm_mod_eq_of_sub_mem m hxy, eisensteinNorm_mul, Nat.cast_mul]

lemma normModHom_mk (m : ℕ) (z : O) :
    normModHom m (Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) z) =
      ((eisensteinNorm z : ℕ) : ZMod m) := by
  have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) z) - z ∈
      Ideal.span ({(m : O)} : Set O) :=
    Ideal.Quotient.eq.mp (Quotient.out_eq _)
  exact eisensteinNorm_mod_eq_of_sub_mem m hsub

lemma isUnit_quot_iff_isUnit_normMod (m : ℕ) (z : O) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) z) ↔
      IsUnit ((eisensteinNorm z : ℕ) : ZMod m) := by
  constructor
  · intro hu
    have h := hu.map (normModHom m)
    rwa [normModHom_mk] at h
  · rintro ⟨u, hu⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (u⁻¹ : (ZMod m)ˣ).val
    refine isUnit_iff_exists_inv.mpr
      ⟨Ideal.Quotient.mk _ ((k : O) * eisensteinConj z), ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    have hmul : z * ((k : O) * eisensteinConj z) = (k : O) * (eisensteinNorm z : O) := by
      rw [mul_left_comm, mul_eisensteinConj]
    rw [hmul, Ideal.mem_span_singleton]
    have hmod : ((k * (eisensteinNorm z : ℤ) - 1 : ℤ) : ZMod m) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, hk, ← hu,
        Units.inv_mul, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    rcases hmod with ⟨t, ht⟩
    refine ⟨(t : O), ?_⟩
    have hcast : ((k * (eisensteinNorm z : ℤ) - 1 : ℤ) : O) = (m : O) * (t : O) := by
      exact_mod_cast ht
    simpa using hcast

/-- Lift ANY rational Dirichlet character `ψ : DirichletCharacter ℂ m` to a Hecke character
`normChar m ψ : OAI.SevenEighths.HeckeFamily.Character` on `K = ℚ(ζ₃)` via `z ↦ ψ (N(z))`. -/
def normChar (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m) : Character where
  modulus := Ideal.span ({(m : O)} : Set O)
  modulus_ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  residue :=
    { toFun := fun x => ψ (normModHom m x)
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_nonunit' := fun x hx => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [normModHom_mk]
        have hnu : ¬ IsUnit ((eisensteinNorm z : ℕ) : ZMod m) :=
          mt (isUnit_quot_iff_isUnit_normMod m z).mpr hx
        exact ψ.map_nonunit hnu }
  unit_trivial := fun u => by
    change ψ (normModHom m (Ideal.Quotient.mk _ (u : O))) = 1
    rw [normModHom_mk, (isUnit_iff_eisensteinNorm_eq_one (u : O)).mp u.isUnit]
    simp
  period := m
  period_pos := NeZero.pos m
  period_mem := Ideal.subset_span rfl

/-- Fundamental identity: `idealChar (normChar m ψ) I = ψ (Ideal.absNorm I)` for every `I ≠ ⊥`. -/
theorem idealChar_normChar (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m)
    {I : Ideal O} (hI : I ≠ ⊥) :
    idealChar (normChar m ψ) I = ψ (Ideal.absNorm I : ZMod m) := by
  set g := Submodule.IsPrincipal.generator I
  have hg : Ideal.span ({g} : Set O) = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg0 : g ≠ 0 := fun h => hI (by rw [← hg, h, Ideal.span_singleton_zero])
  rw [← hg, idealChar_span_singleton (normChar m ψ) hg0, absNorm_span_singleton_O]
  change ψ (normModHom m (Ideal.Quotient.mk _ g)) = _
  rw [normModHom_mk]

/-- Exact `p`-local Euler factor of `LFunction (normChar m ψ)` on `K = ℚ(ζ₃)`. -/
theorem normChar_local_euler_factor (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m)
    (p : Nat.Primes) (s : ℂ) :
    (∏ u ∈ primesOverNat K p,
      (1 - idealChar (normChar m ψ) u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))) =
      if (p : ℕ) = 3 then
        (1 - ψ ((3 : ℕ) : ZMod m) * (3 : ℂ) ^ (-s))
      else if (p : ℕ) % 3 = 1 then
        (1 - ψ ((p : ℕ) : ZMod m) * (p : ℂ) ^ (-s)) ^ 2
      else
        (1 - ψ (((p : ℕ) ^ 2 : ℕ) : ZMod m) * ((p : ℂ) ^ (-s)) ^ 2) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  set pI : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have : pI.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp p.2).irreducible
  have : pI.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pI O (K ≃ₐ[ℚ] K)
  have hfin_deg : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 K]; decide
  rw [IsGaloisGroup.card_eq_finrank (K ≃ₐ[ℚ] K) ℚ K, hfin_deg] at hmain
  have h_abs : ∀ u ∈ primesOverNat K p,
      Ideal.absNorm u.asIdeal = (p : ℕ) ^ pI.inertiaDegIn O := by
    intro u hu
    have : u.asIdeal.IsPrime := u.isPrime
    have : u.asIdeal.LiesOver pI :=
      (primeUnder_eq_iff_liesOver K u p).mp ((mem_primesOverNat_iff K p u).mp hu)
    rw [← Ideal.natAbs_pow_inertiaDeg ((p : ℕ) : ℤ) u.asIdeal,
      Ideal.inertiaDegIn_eq_inertiaDeg pI u.asIdeal (K ≃ₐ[ℚ] K), Int.natAbs_natCast]
  have hprod_gen : (∏ u ∈ primesOverNat K p,
      (1 - idealChar (normChar m ψ) u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))) =
      (1 - ψ (((p : ℕ) ^ pI.inertiaDegIn O : ℕ) : ZMod m) *
        ((p : ℂ) ^ (-s)) ^ pI.inertiaDegIn O) ^ (Ideal.primesOver pI O).ncard := by
    rw [← card_primesOverNat_eq_ncard K p, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [idealChar_normChar m ψ u.ne_bot, h_abs u hu, natCast_pow_cpow]
  rw [hprod_gen]
  by_cases hp3 : (p : ℕ) = 3
  · simp only [hp3, ↓reduceIte]
    have h3 : (3 : ℕ) = (p : ℕ) ^ (0 + 1) * 1 := by rw [hp3]; decide
    have hndvd : ¬ (p : ℕ) ∣ 1 := by rw [hp3]; decide
    have hf : pI.inertiaDegIn O = 1 := by
      rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq 3 K h3 hndvd]
      have h1 : ((p : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h1, orderOf_one]
    have he : pI.ramificationIdxIn O = 2 := by
      rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq 3 K h3 hndvd, hp3]; decide
    rw [hf, he] at hmain
    have hg : (Ideal.primesOver pI O).ncard = 1 := by omega
    rw [hf, hg, pow_one, pow_one]
    simp
  · simp only [hp3, ↓reduceIte]
    have hndvd : ¬ (p : ℕ) ∣ 3 := fun hd =>
      hp3 ((Nat.prime_three.dvd_iff_eq p.2.ne_one).mp hd).symm
    have h3nd : ¬ 3 ∣ (p : ℕ) := fun hd =>
      hp3 ((p.2.dvd_iff_eq (by decide)).mp hd)
    have hf_eq : pI.inertiaDegIn O = orderOf ((p : ℕ) : ZMod 3) :=
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hndvd
    have he : pI.ramificationIdxIn O = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hndvd
    have hmod_ne : (p : ℕ) % 3 ≠ 0 := fun h0 => h3nd (Nat.dvd_of_mod_eq_zero h0)
    by_cases hm1 : (p : ℕ) % 3 = 1
    · simp only [hm1, ↓reduceIte]
      have hz1 : ((p : ℕ) : ZMod 3) = 1 := by
        rw [natCast_zmod_eq_mod, hm1]; rfl
      have hf : pI.inertiaDegIn O = 1 := by rw [hf_eq, hz1, orderOf_one]
      rw [hf, he] at hmain
      have hg : (Ideal.primesOver pI O).ncard = 2 := by omega
      rw [hf, hg, pow_one, pow_one]
    · simp only [hm1, ↓reduceIte]
      have hm2 : (p : ℕ) % 3 = 2 := by omega
      have hz2 : ((p : ℕ) : ZMod 3) = 2 := by
        rw [natCast_zmod_eq_mod, hm2]; rfl
      have hf : pI.inertiaDegIn O = 2 := by
        rw [hf_eq, hz2]
        exact orderOf_zmod_eq (2 : ZMod 3) 2 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k; decide)
      rw [hf, he] at hmain
      have hg : (Ideal.primesOver pI O).ncard = 1 := by omega
      rw [hf, hg, pow_one]

/-! ### Part 4: Concrete primitive characters of exact orders `2`, `3`, `6` -/

/-- Primitive cube root of unity `ζ₃ = (-1 + i√3) / 2` in `ℂ`. -/
def zeta3 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

lemma zeta3_sq_add_zeta3_add_one : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  unfold zeta3
  ring_nf
  rw [Complex.I_sq]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hsq]
  ring

lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  linear_combination (zeta3 - 1) * zeta3_sq_add_zeta3_add_one

lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [zeta3, Complex.div_ofNat_im, Complex.add_im, Complex.neg_im, Complex.one_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    one_mul, mul_zero, zero_add, neg_zero] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma zeta3_sq_ne_one : zeta3 ^ 2 ≠ 1 := by
  intro h
  have h1 : zeta3 = 1 := by
    have := zeta3_cube
    rw [pow_succ, h, one_mul] at this
    exact this
  exact zeta3_ne_one h1

private def dirChar4Int : ZMod 4 → ℤ :=
  fun x => if x = 1 then 1 else if x = 3 then -1 else 0

private lemma dirChar4Int_mul (x y : ZMod 4) :
    dirChar4Int (x * y) = dirChar4Int x * dirChar4Int y := by
  fin_cases x <;> fin_cases y <;> decide

/-- Explicit primitive quadratic Dirichlet character mod `4`: `1 ↦ 1, 3 ↦ -1, 0,2 ↦ 0`. -/
def dirChar4 : DirichletCharacter ℂ 4 where
  toFun x := (dirChar4Int x : ℂ)
  map_one' := by
    have : dirChar4Int 1 = 1 := by decide
    simp [this]
  map_mul' x y := by
    rw [dirChar4Int_mul, Int.cast_mul]
  map_nonunit' x hx := by
    fin_cases x
    · change (dirChar4Int 0 : ℂ) = 0
      rw [show dirChar4Int 0 = 0 by decide]; simp
    · exact (hx isUnit_one).elim
    · change (dirChar4Int 2 : ℂ) = 0
      rw [show dirChar4Int 2 = 0 by decide]; simp
    · exact (hx (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩)).elim

/-- Exponent table for `(ZMod 9)ˣ → ZMod 3` sending `1,8 ↦ 0`, `2,7 ↦ 1`, `4,5 ↦ 2`. -/
private def exp9 (n : ℕ) : ℕ :=
  match n % 9 with
  | 2 => 1
  | 4 => 2
  | 5 => 2
  | 7 => 1
  | _ => 0

private lemma exp9_mul (x y : ZMod 9) (hx : Nat.Coprime x.val 9) (hy : Nat.Coprime y.val 9) :
    exp9 (x * y).val % 3 = (exp9 x.val + exp9 y.val) % 3 := by
  fin_cases x <;> fin_cases y <;> revert hx hy <;> decide

/-- Explicit primitive order-`3` Dirichlet character mod `9`:
`1,8 ↦ 1`, `2,7 ↦ ζ₃`, `4,5 ↦ ζ₃²`, `0,3,6 ↦ 0`. -/
def dirChar9 : DirichletCharacter ℂ 9 where
  toFun x := open scoped Classical in
    if IsUnit x then zeta3 ^ exp9 x.val else 0
  map_one' := by
    classical
    have h1 : exp9 (1 : ZMod 9).val = 0 := by decide
    simp [h1]
  map_mul' x y := by
    classical
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have hxy : IsUnit (x * y) := hx.mul hy
        have hxc : Nat.Coprime x.val 9 := (ZMod.isUnit_iff_coprime x.val 9).mp (by simpa using hx)
        have hyc : Nat.Coprime y.val 9 := (ZMod.isUnit_iff_coprime y.val 9).mp (by simpa using hy)
        simp only [hx, hy, hxy, ↓reduceIte, ← pow_add]
        have hmod := exp9_mul x y hxc hyc
        set a := exp9 (x * y).val
        set b := exp9 x.val + exp9 y.val
        have hpa : zeta3 ^ a = zeta3 ^ (a % 3) := by
          conv_lhs => rw [← Nat.div_add_mod a 3, pow_add, pow_mul, zeta3_cube, one_pow, one_mul]
        have hpb : zeta3 ^ b = zeta3 ^ (b % 3) := by
          conv_lhs => rw [← Nat.div_add_mod b 3, pow_add, pow_mul, zeta3_cube, one_pow, one_mul]
        rw [hpa, hpb, hmod]
      · have hxy : ¬ IsUnit (x * y) := fun h => hy (isUnit_of_mul_isUnit_right h)
        simp [hx, hy, hxy]
    · have hxy : ¬ IsUnit (x * y) := fun h => hx (isUnit_of_mul_isUnit_left h)
      simp [hx, hxy]
  map_nonunit' x hx := by
    classical simp [hx]

/-- Explicit primitive order-`6` Dirichlet character mod `36`: `x ↦ dirChar4 x * dirChar9 x`. -/
def dirChar36 : DirichletCharacter ℂ 36 where
  toFun x := dirChar4 (ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4) x) *
    dirChar9 (ZMod.castHom (by decide : 9 ∣ 36) (ZMod 9) x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]; ring
  map_nonunit' x hx := by
    by_cases h4 : IsUnit (ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4) x)
    · by_cases h9 : IsUnit (ZMod.castHom (by decide : 9 ∣ 36) (ZMod 9) x)
      · exfalso
        have h4c : Nat.Coprime x.val 4 := (ZMod.isUnit_iff_coprime x.val 4).mp (by simpa using h4)
        have h9c : Nat.Coprime x.val 9 := (ZMod.isUnit_iff_coprime x.val 9).mp (by simpa using h9)
        have h36c : Nat.Coprime x.val 36 := by
          simpa [show (36 : ℕ) = 4 * 9 by decide] using h4c.mul_right h9c
        exact hx (by simpa using (ZMod.isUnit_iff_coprime x.val 36).mpr h36c)
      · change dirChar4 _ * dirChar9 _ = 0
        rw [dirChar9.map_nonunit h9, mul_zero]
    · change dirChar4 _ * dirChar9 _ = 0
      rw [dirChar4.map_nonunit h4, zero_mul]

/-- Concrete primitive Hecke character of `K = ℚ(ζ₃)` of exact order `2` (modulus `(4)`). -/
def chi2 : Character := normChar 4 dirChar4

/-- Concrete primitive Hecke character of `K = ℚ(ζ₃)` of exact order `3` (modulus `(9)`). -/
def chi3 : Character := normChar 9 dirChar9

/-- Conjugate primitive order-`3` Hecke character `chi3²` (modulus `(9)`). -/
def chi3Sq : Character := normChar 9 (dirChar9 ^ 2)

/-- Concrete primitive Hecke character of `K = ℚ(ζ₃)` of exact order `6` (modulus `(36)`). -/
def chi6 : Character := normChar 36 dirChar36

/-- Conjugate primitive order-`6` Hecke character `chi6⁵` (modulus `(36)`). -/
def chi6Pow5 : Character := normChar 36 (dirChar36 ^ 5)

/-! ### Exact order witnesses for `chi2` (order 2), `chi3` (order 3), `chi6` (order 6) -/

private lemma dirChar4_eval_mod (n : ℕ) :
    dirChar4 (n : ZMod 4) =
      if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  rw [natCast_zmod_eq_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases h : n % 4
  · have : dirChar4Int 0 = 0 := by decide
    simp [dirChar4, this]
  · have : dirChar4Int 1 = 1 := by decide
    simp [dirChar4, this]
  · have : dirChar4Int 2 = 0 := by decide
    simp [dirChar4, this]
  · have : dirChar4Int 3 = -1 := by decide
    simp [dirChar4, this]

private lemma dirChar9_eval_mod (n : ℕ) :
    dirChar9 (n : ZMod 9) =
      if n % 9 = 1 ∨ n % 9 = 8 then 1
      else if n % 9 = 2 ∨ n % 9 = 7 then zeta3
      else if n % 9 = 4 ∨ n % 9 = 5 then zeta3 ^ 2
      else 0 := by
  rw [natCast_zmod_eq_mod]
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  classical
  interval_cases h : n % 9
  · have hnu : ¬ IsUnit (0 : ZMod 9) := fun hu =>
      by have := (ZMod.isUnit_iff_coprime 0 9).mp (by simpa using hu); revert this; decide
    simp [dirChar9, hnu]
  · have hu : IsUnit (1 : ZMod 9) := isUnit_one
    have he : exp9 (1 : ZMod 9).val = 0 := by decide
    simp [dirChar9, hu, he]
  · have hu : IsUnit (2 : ZMod 9) := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
    have he : exp9 (2 : ZMod 9).val = 1 := by decide
    simp [dirChar9, hu, he]
  · have hnu : ¬ IsUnit (3 : ZMod 9) := fun hu =>
      by have := (ZMod.isUnit_iff_coprime 3 9).mp (by simpa using hu); revert this; decide
    simp [dirChar9, hnu]
  · have hu : IsUnit (4 : ZMod 9) := isUnit_iff_exists_inv.mpr ⟨7, by decide⟩
    have he : exp9 (4 : ZMod 9).val = 2 := by decide
    simp [dirChar9, hu, he]
  · have hu : IsUnit (5 : ZMod 9) := isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
    have he : exp9 (5 : ZMod 9).val = 2 := by decide
    simp [dirChar9, hu, he]
  · have hnu : ¬ IsUnit (6 : ZMod 9) := fun hu =>
      by have := (ZMod.isUnit_iff_coprime 6 9).mp (by simpa using hu); revert this; decide
    simp [dirChar9, hnu]
  · have hu : IsUnit (7 : ZMod 9) := isUnit_iff_exists_inv.mpr ⟨4, by decide⟩
    have he : exp9 (7 : ZMod 9).val = 1 := by decide
    simp [dirChar9, hu, he]
  · have hu : IsUnit (8 : ZMod 9) := isUnit_iff_exists_inv.mpr ⟨8, by decide⟩
    have he : exp9 (8 : ZMod 9).val = 0 := by decide
    simp [dirChar9, hu, he]

private lemma dirChar9_sq_eval_mod (n : ℕ) :
    (dirChar9 ^ 2) (n : ZMod 9) =
      if n % 9 = 1 ∨ n % 9 = 8 then 1
      else if n % 9 = 2 ∨ n % 9 = 7 then zeta3 ^ 2
      else if n % 9 = 4 ∨ n % 9 = 5 then zeta3
      else 0 := by
  have hpow : (dirChar9 ^ 2) (n : ZMod 9) = (dirChar9 (n : ZMod 9)) ^ 2 := by
    simp [pow_two]
  rw [hpow, dirChar9_eval_mod]
  split_ifs
  · ring
  · ring
  · calc (zeta3 ^ 2) ^ 2 = zeta3 ^ 3 * zeta3 := by ring
      _ = zeta3 := by rw [zeta3_cube, one_mul]
  · ring

private lemma dirChar36_eval (n : ℕ) :
    dirChar36 (n : ZMod 36) = dirChar4 (n : ZMod 4) * dirChar9 (n : ZMod 9) := by
  change dirChar4 (ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4) (n : ZMod 36)) *
    dirChar9 (ZMod.castHom (by decide : 9 ∣ 36) (ZMod 9) (n : ZMod 36)) = _
  rw [map_natCast (ZMod.castHom (by decide : 4 ∣ 36) (ZMod 4)),
    map_natCast (ZMod.castHom (by decide : 9 ∣ 36) (ZMod 9))]

private lemma dirChar36_pow5_eval (n : ℕ) :
    (dirChar36 ^ 5) (n : ZMod 36) = dirChar4 (n : ZMod 4) * (dirChar9 ^ 2) (n : ZMod 9) := by
  have h1 : (dirChar36 ^ 5) (n : ZMod 36) = (dirChar36 (n : ZMod 36)) ^ 5 := by
    simp [pow_succ]
  rw [h1, dirChar36_eval, mul_pow]
  have h4 : (dirChar4 (n : ZMod 4)) ^ 5 = dirChar4 (n : ZMod 4) := by
    rw [dirChar4_eval_mod]; split_ifs <;> norm_num
  have h9 : (dirChar9 (n : ZMod 9)) ^ 5 = (dirChar9 ^ 2) (n : ZMod 9) := by
    rw [dirChar9_eval_mod, dirChar9_sq_eval_mod]
    split_ifs
    · norm_num
    · calc zeta3 ^ 5 = zeta3 ^ 3 * zeta3 ^ 2 := by ring
        _ = zeta3 ^ 2 := by rw [zeta3_cube, one_mul]
    · calc (zeta3 ^ 2) ^ 5 = (zeta3 ^ 3) ^ 3 * zeta3 := by ring
        _ = zeta3 := by rw [zeta3_cube, one_pow, one_mul]
    · norm_num
  rw [h4, h9]

theorem chi2_eval_ramified_three :
    idealChar chi2 (Ideal.span ({coordinateElement 1 (-1)} : Set O)) = -1 := by
  have hne : Ideal.span ({coordinateElement 1 (-1)} : Set O) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    intro h
    have := (HeckeBridge.coordinateElement_eq_zero_iff (1, -1)).mp h
    simp at this
  rw [chi2, idealChar_normChar 4 dirChar4 hne, absNorm_span_singleton_O,
    eisensteinNorm_coordinateElement]
  have hnf : (HeckeBridge.normForm (1, -1)).natAbs = 3 := by decide
  rw [hnf, dirChar4_eval_mod]
  norm_num

theorem chi3_eval_two :
    idealChar chi3 (Ideal.span ({(2 : O)} : Set O)) = zeta3 ^ 2 := by
  have hne : Ideal.span ({(2 : O)} : Set O) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
  rw [chi3, idealChar_normChar 9 dirChar9 hne, absNorm_span_singleton_O]
  have h2 : (2 : O) = coordinateElement 2 0 := by simp [coordinateElement]
  rw [h2, eisensteinNorm_coordinateElement]
  have hnf : (HeckeBridge.normForm (2, 0)).natAbs = 4 := by decide
  rw [hnf, dirChar9_eval_mod]
  norm_num

theorem chi6_eval_seven :
    idealChar chi6 (Ideal.span ({coordinateElement 3 1} : Set O)) = -zeta3 := by
  have hne : Ideal.span ({coordinateElement 3 1} : Set O) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    intro h
    have := (HeckeBridge.coordinateElement_eq_zero_iff (3, 1)).mp h
    simp at this
  rw [chi6, idealChar_normChar 36 dirChar36 hne, absNorm_span_singleton_O,
    eisensteinNorm_coordinateElement]
  have hnf : (HeckeBridge.normForm (3, 1)).natAbs = 7 := by decide
  rw [hnf, dirChar36_eval, dirChar4_eval_mod, dirChar9_eval_mod]
  norm_num

/-- `-zeta3` is a primitive `6`-th root of unity, certifying `chi6` has exact order `6`. -/
theorem neg_zeta3_order_six :
    (-zeta3) ^ 6 = 1 ∧ (-zeta3) ≠ 1 ∧ (-zeta3) ^ 2 ≠ 1 ∧ (-zeta3) ^ 3 ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (-zeta3) ^ 6 = (zeta3 ^ 3) ^ 2 := by ring
      _ = 1 := by rw [zeta3_cube]; norm_num
  · intro h
    have h1 : zeta3 = -1 := by linear_combination -h
    have him := congrArg Complex.im h1
    simp [zeta3] at him
  · rw [neg_sq]; exact zeta3_sq_ne_one
  · rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, zeta3_cube]
    norm_num

/-! ### Part 5: Unconditional Dedekind Factorizations & ERH Discharges for `d = 2, 3, 6` -/

private lemma euler_cube_poly (a T : ℂ) (ha : a ^ 2 + a + 1 = 0) :
    (1 - T) * (1 - a * T) * (1 - a ^ 2 * T) = 1 - T ^ 3 := by
  linear_combination (-T + a * T ^ 2 + (1 - a) * T ^ 3) * ha

private lemma euler_six_poly (a T : ℂ) (ha : a ^ 2 + a + 1 = 0) :
    (1 - T) * (1 + T) * (1 - a * T) * (1 - a ^ 2 * T) *
      (1 + a * T) * (1 + a ^ 2 * T) = 1 - T ^ 6 := by
  have h1 := euler_cube_poly a T ha
  have h2 := euler_cube_poly a (-T) ha
  linear_combination (1 + T ^ 3) * h1 + (1 - T) * (1 - a * T) * (1 - a ^ 2 * T) * h2

private lemma trivChar_local_euler (p : Nat.Primes) (s : ℂ) :
    (∏ u ∈ primesOverNat K p,
      (1 - idealChar trivCharacter u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))) =
      if (p : ℕ) = 3 then
        (1 - (3 : ℂ) ^ (-s))
      else if (p : ℕ) % 3 = 1 then
        (1 - (p : ℂ) ^ (-s)) ^ 2
      else
        (1 - ((p : ℂ) ^ (-s)) ^ 2) := by
  have heq : (∏ u ∈ primesOverNat K p,
      (1 - idealChar trivCharacter u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))) =
      ∏ u ∈ primesOverNat K p,
        (1 - idealChar (normChar 1 1) u.asIdeal * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s)) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [idealChar_trivCharacter, idealChar_normChar 1 1 u.ne_bot]
    simp only [u.ne_bot, ↓reduceIte]
    have hu : IsUnit ((Ideal.absNorm u.asIdeal : ℕ) : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu]
  rw [heq, normChar_local_euler_factor 1 1 p s]
  have h1 : ∀ a : ZMod 1, (1 : DirichletCharacter ℂ 1) a = 1 := fun a =>
    MulChar.one_apply (isUnit_of_subsingleton a)
  simp [h1]

/-- **Order `d = 2` Dedekind factorization**: `ζ_{ℚ(ζ₁₂)}(s) = ζ_K(s) · L(chi2, s)`. -/
def hasDedekindFactorization_chi2 :
    HasDedekindFactorization chi2 (CyclotomicField 12 ℚ) :=
  hasDedekindFactorization_of_local_euler (CyclotomicField 12 ℚ) 2
    ![trivCharacter, chi2]
    ⟨1, IsInducedBy.refl chi2⟩ fun p s _ => by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    trivChar_local_euler, chi2, normChar_local_euler_factor 4 dirChar4]
  set T : ℂ := (p : ℂ) ^ (-s)
  by_cases hp2 : (p : ℕ) = 2
  · have hL := cyclotomic_local_euler_factor 12 p 2 3 (by rw [hp2]; decide) (by rw [hp2]; decide) s
    have hord : orderOf ((p : ℕ) : ZMod 3) = 2 := by
      rw [hp2]
      exact orderOf_zmod_eq (2 : ZMod 3) 2 (by decide) (by decide)
        (fun k hk1 hk2 => by interval_cases k; decide)
    have htot : (3 : ℕ).totient / 2 = 1 := by decide
    rw [hL, hord, htot, pow_one]
    have h4 : dirChar4 (((p : ℕ) ^ 2 : ℕ) : ZMod 4) = 0 := by
      rw [hp2, dirChar4_eval_mod]; norm_num
    have hp3' : (p : ℕ) ≠ 3 := by omega
    have hm3' : (p : ℕ) % 3 ≠ 1 := by omega
    simp only [hp3', hm3', ↓reduceIte, h4, zero_mul, sub_zero, mul_one]
    rfl
  · by_cases hp3 : (p : ℕ) = 3
    · have hL :=
        cyclotomic_local_euler_factor 12 p 1 4 (by rw [hp3]; decide) (by rw [hp3]; decide) s
      have hord : orderOf ((p : ℕ) : ZMod 4) = 2 := by
        rw [hp3]
        exact orderOf_zmod_eq (3 : ZMod 4) 2 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k; decide)
      have htot : (4 : ℕ).totient / 2 = 1 := by decide
      rw [hL, hord, htot, pow_one, hp3]
      have h3 : dirChar4 ((3 : ℕ) : ZMod 4) = -1 := by rw [dirChar4_eval_mod]; norm_num
      simp only [↓reduceIte, h3]
      norm_num
      ring
    · have h2nd : ¬ 2 ∣ (p : ℕ) := fun h => hp2 ((p.2.dvd_iff_eq (by decide)).mp h)
      have h3nd : ¬ 3 ∣ (p : ℕ) := fun h => hp3 ((p.2.dvd_iff_eq (by decide)).mp h)
      have hndvd : ¬ (p : ℕ) ∣ 12 := by
        intro hd
        have h12 : (p : ℕ) ∣ 2 ^ 2 * 3 := hd
        rcases p.2.dvd_mul.mp h12 with h2 | h3
        · exact hp2 ((Nat.prime_two.dvd_iff_eq p.2.ne_one).mp (p.2.dvd_of_dvd_pow h2)).symm
        · exact hp3 ((Nat.prime_three.dvd_iff_eq p.2.ne_one).mp h3).symm
      have hL := cyclotomic_local_euler_factor 12 p 0 12 (by simp) hndvd s
      rw [hL, natCast_zmod_eq_mod]
      have hmod12 : (p : ℕ) % 12 = 1 ∨ (p : ℕ) % 12 = 5 ∨ (p : ℕ) % 12 = 7 ∨
          (p : ℕ) % 12 = 11 := by omega
      rcases hmod12 with h1 | h5 | h7 | h11
      · have hord : orderOf ((1 : ℕ) : ZMod 12) = 1 := by simp
        have htot : (12 : ℕ).totient / 1 = 4 := by decide
        have h3 : (p : ℕ) % 3 = 1 := by omega
        have h4 : (p : ℕ) % 4 = 1 := by omega
        rw [h1, hord, htot]
        simp only [hp3, h3, ↓reduceIte, dirChar4_eval_mod, h4]
        ring
      · have hord : orderOf ((5 : ℕ) : ZMod 12) = 2 :=
          orderOf_zmod_eq (5 : ZMod 12) 2 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k; decide)
        have htot : (12 : ℕ).totient / 2 = 2 := by decide
        have h3 : (p : ℕ) % 3 ≠ 1 := by omega
        have h4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 1 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h5, hord, htot]
        simp only [hp3, h3, ↓reduceIte, dirChar4_eval_mod, h4]
        ring
      · have hord : orderOf ((7 : ℕ) : ZMod 12) = 2 :=
          orderOf_zmod_eq (7 : ZMod 12) 2 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k; decide)
        have htot : (12 : ℕ).totient / 2 = 2 := by decide
        have h3 : (p : ℕ) % 3 = 1 := by omega
        have h4 : (p : ℕ) % 4 = 3 := by omega
        rw [h7, hord, htot]
        simp only [hp3, h3, ↓reduceIte, dirChar4_eval_mod, h4]
        norm_num
        ring
      · have hord : orderOf ((11 : ℕ) : ZMod 12) = 2 :=
          orderOf_zmod_eq (11 : ZMod 12) 2 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k; decide)
        have htot : (12 : ℕ).totient / 2 = 2 := by decide
        have h3 : (p : ℕ) % 3 ≠ 1 := by omega
        have h4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 3 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h11, hord, htot]
        simp only [hp3, h3, ↓reduceIte, dirChar4_eval_mod, h4]
        ring

private def chars3 : Fin 3 → Character
  | 0 => trivCharacter
  | 1 => chi3
  | 2 => chi3Sq

/-- **Order `d = 3` Dedekind factorization**:
`ζ_{ℚ(ζ₉)}(s) = ζ_K(s) · L(chi3, s) · L(chi3Sq, s)`. -/
def hasDedekindFactorization_chi3 :
    HasDedekindFactorization chi3 (CyclotomicField 9 ℚ) :=
  hasDedekindFactorization_of_local_euler (CyclotomicField 9 ℚ) 3
    chars3
    ⟨1, IsInducedBy.refl chi3⟩ fun p s _ => by
  simp only [Fin.prod_univ_three, chars3, trivChar_local_euler, chi3, chi3Sq,
    normChar_local_euler_factor 9 dirChar9, normChar_local_euler_factor 9 (dirChar9 ^ 2)]
  set T : ℂ := (p : ℂ) ^ (-s)
  by_cases hp3 : (p : ℕ) = 3
  · have hL := cyclotomic_local_euler_factor 9 p 2 1 (by rw [hp3]; decide) (by rw [hp3]; decide) s
    have hord : orderOf ((p : ℕ) : ZMod 1) = 1 := by
      have h1 : ((p : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h1, orderOf_one]
    have htot : (1 : ℕ).totient / 1 = 1 := by decide
    rw [hL, hord, htot, pow_one, pow_one, hp3]
    have h9a : dirChar9 ((3 : ℕ) : ZMod 9) = 0 := by rw [dirChar9_eval_mod]; norm_num
    have h9b : (dirChar9 ^ 2) ((3 : ℕ) : ZMod 9) = 0 := by rw [dirChar9_sq_eval_mod]; norm_num
    simp only [↓reduceIte, h9a, h9b]
    norm_num
  · have hndvd3 : ¬ 3 ∣ (p : ℕ) := fun h => hp3 ((p.2.dvd_iff_eq (by decide)).mp h)
    have hndvd : ¬ (p : ℕ) ∣ 9 := by
      intro hd
      have h3 : (p : ℕ) ∣ 3 := p.2.dvd_of_dvd_pow (show (p : ℕ) ∣ 3 ^ 2 from hd)
      exact hp3 ((Nat.prime_three.dvd_iff_eq p.2.ne_one).mp h3).symm
    have hL := cyclotomic_local_euler_factor 9 p 0 9 (by simp) hndvd s
    rw [hL, natCast_zmod_eq_mod]
    have hmod9 : (p : ℕ) % 9 = 1 ∨ (p : ℕ) % 9 = 2 ∨ (p : ℕ) % 9 = 4 ∨
        (p : ℕ) % 9 = 5 ∨ (p : ℕ) % 9 = 7 ∨ (p : ℕ) % 9 = 8 := by omega
    rcases hmod9 with h1 | h2 | h4 | h5 | h7 | h8
    · have hord : orderOf ((1 : ℕ) : ZMod 9) = 1 := by simp
      have htot : (9 : ℕ).totient / 1 = 6 := by decide
      have h3 : (p : ℕ) % 3 = 1 := by omega
      rw [h1, hord, htot]
      simp only [hp3, h3, ↓reduceIte, dirChar9_eval_mod, dirChar9_sq_eval_mod]
      norm_num
      ring
    · have hord : orderOf ((2 : ℕ) : ZMod 9) = 6 :=
        orderOf_zmod_eq (2 : ZMod 9) 6 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k <;> decide)
      have htot : (9 : ℕ).totient / 6 = 1 := by decide
      have h3 : (p : ℕ) % 3 ≠ 1 := by omega
      have hsq : (p : ℕ) ^ 2 % 9 = 4 := by rw [pow_two, Nat.mul_mod, h2]
      rw [h2, hord, htot, pow_one]
      simp only [hp3, h3, ↓reduceIte, dirChar9_eval_mod, dirChar9_sq_eval_mod, hsq]
      norm_num
      have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
      linear_combination -hc
    · have hord : orderOf ((4 : ℕ) : ZMod 9) = 3 :=
        orderOf_zmod_eq (4 : ZMod 9) 3 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k <;> decide)
      have htot : (9 : ℕ).totient / 3 = 2 := by decide
      have h3 : (p : ℕ) % 3 = 1 := by omega
      rw [h4, hord, htot]
      simp only [hp3, h3, ↓reduceIte, dirChar9_eval_mod, dirChar9_sq_eval_mod]
      norm_num
      have hc := euler_cube_poly zeta3 T zeta3_sq_add_zeta3_add_one
      have hc2 : ((1 - T) * (1 - zeta3 * T) * (1 - zeta3 ^ 2 * T)) ^ 2 = (1 - T ^ 3) ^ 2 :=
        congrArg (· ^ 2) hc
      linear_combination -hc2
    · have hord : orderOf ((5 : ℕ) : ZMod 9) = 6 :=
        orderOf_zmod_eq (5 : ZMod 9) 6 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k <;> decide)
      have htot : (9 : ℕ).totient / 6 = 1 := by decide
      have h3 : (p : ℕ) % 3 ≠ 1 := by omega
      have hsq : (p : ℕ) ^ 2 % 9 = 7 := by rw [pow_two, Nat.mul_mod, h5]
      rw [h5, hord, htot, pow_one]
      simp only [hp3, h3, ↓reduceIte, dirChar9_eval_mod, dirChar9_sq_eval_mod, hsq]
      norm_num
      have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
      linear_combination -hc
    · have hord : orderOf ((7 : ℕ) : ZMod 9) = 3 :=
        orderOf_zmod_eq (7 : ZMod 9) 3 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k <;> decide)
      have htot : (9 : ℕ).totient / 3 = 2 := by decide
      have h3 : (p : ℕ) % 3 = 1 := by omega
      rw [h7, hord, htot]
      simp only [hp3, h3, ↓reduceIte, dirChar9_eval_mod, dirChar9_sq_eval_mod]
      norm_num
      have hc := euler_cube_poly zeta3 T zeta3_sq_add_zeta3_add_one
      have hc2 : ((1 - T) * (1 - zeta3 * T) * (1 - zeta3 ^ 2 * T)) ^ 2 = (1 - T ^ 3) ^ 2 :=
        congrArg (· ^ 2) hc
      linear_combination -hc2
    · have hord : orderOf ((8 : ℕ) : ZMod 9) = 2 :=
        orderOf_zmod_eq (8 : ZMod 9) 2 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k; decide)
      have htot : (9 : ℕ).totient / 2 = 3 := by decide
      have h3 : (p : ℕ) % 3 ≠ 1 := by omega
      have hsq : (p : ℕ) ^ 2 % 9 = 1 := by rw [pow_two, Nat.mul_mod, h8]
      rw [h8, hord, htot]
      simp only [hp3, h3, ↓reduceIte, dirChar9_eval_mod, dirChar9_sq_eval_mod, hsq]
      norm_num
      ring

private def chars6 : Fin 6 → Character
  | 0 => trivCharacter
  | 1 => chi2
  | 2 => chi3
  | 3 => chi3Sq
  | 4 => chi6
  | 5 => chi6Pow5

/-- **Order `d = 6` Dedekind factorization**:
`ζ_{ℚ(ζ₃₆)}(s) = ζ_K(s) · L(chi2, s) · L(chi3, s) · L(chi3Sq, s) · L(chi6, s) · L(chi6Pow5, s)`. -/
def hasDedekindFactorization_chi6 :
    HasDedekindFactorization chi6 (CyclotomicField 36 ℚ) :=
  hasDedekindFactorization_of_local_euler (CyclotomicField 36 ℚ) 6
    chars6
    ⟨4, IsInducedBy.refl chi6⟩ fun p s _ => by
  simp only [Fin.prod_univ_six, chars6, trivChar_local_euler, chi2, chi3, chi3Sq, chi6, chi6Pow5,
    normChar_local_euler_factor 4 dirChar4, normChar_local_euler_factor 9 dirChar9,
    normChar_local_euler_factor 9 (dirChar9 ^ 2), normChar_local_euler_factor 36 dirChar36,
    normChar_local_euler_factor 36 (dirChar36 ^ 5)]
  set T : ℂ := (p : ℂ) ^ (-s)
  by_cases hp2 : (p : ℕ) = 2
  · have hL := cyclotomic_local_euler_factor 36 p 2 9 (by rw [hp2]; decide) (by rw [hp2]; decide) s
    have hord : orderOf ((p : ℕ) : ZMod 9) = 6 := by
      rw [hp2]
      exact orderOf_zmod_eq (2 : ZMod 9) 6 (by decide) (by decide)
        (fun k hk1 hk2 => by interval_cases k <;> decide)
    have htot : (9 : ℕ).totient / 6 = 1 := by decide
    rw [hL, hord, htot, pow_one]
    have h4 : dirChar4 (((p : ℕ) ^ 2 : ℕ) : ZMod 4) = 0 := by
      rw [hp2, dirChar4_eval_mod]; norm_num
    have h9a : dirChar9 (((p : ℕ) ^ 2 : ℕ) : ZMod 9) = zeta3 ^ 2 := by
      rw [hp2, dirChar9_eval_mod]; norm_num
    have h9b : (dirChar9 ^ 2) (((p : ℕ) ^ 2 : ℕ) : ZMod 9) = zeta3 := by
      rw [hp2, dirChar9_sq_eval_mod]; norm_num
    have h36a : dirChar36 (((p : ℕ) ^ 2 : ℕ) : ZMod 36) = 0 := by
      rw [dirChar36_eval, h4, zero_mul]
    have h36b : (dirChar36 ^ 5) (((p : ℕ) ^ 2 : ℕ) : ZMod 36) = 0 := by
      rw [dirChar36_pow5_eval, h4, zero_mul]
    have hp3' : (p : ℕ) ≠ 3 := by omega
    have hm3' : (p : ℕ) % 3 ≠ 1 := by omega
    simp only [hp3', hm3', ↓reduceIte, h4, h9a, h9b, h36a, h36b, zero_mul, sub_zero, mul_one]
    have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
    linear_combination -hc
  · by_cases hp3 : (p : ℕ) = 3
    · have hL :=
        cyclotomic_local_euler_factor 36 p 2 4 (by rw [hp3]; decide) (by rw [hp3]; decide) s
      have hord : orderOf ((p : ℕ) : ZMod 4) = 2 := by
        rw [hp3]
        exact orderOf_zmod_eq (3 : ZMod 4) 2 (by decide) (by decide)
          (fun k hk1 hk2 => by interval_cases k; decide)
      have htot : (4 : ℕ).totient / 2 = 1 := by decide
      rw [hL, hord, htot, pow_one, hp3]
      have h4 : dirChar4 ((3 : ℕ) : ZMod 4) = -1 := by rw [dirChar4_eval_mod]; norm_num
      have h9a : dirChar9 ((3 : ℕ) : ZMod 9) = 0 := by rw [dirChar9_eval_mod]; norm_num
      have h9b : (dirChar9 ^ 2) ((3 : ℕ) : ZMod 9) = 0 := by rw [dirChar9_sq_eval_mod]; norm_num
      have h36a : dirChar36 ((3 : ℕ) : ZMod 36) = 0 := by rw [dirChar36_eval, h9a, mul_zero]
      have h36b : (dirChar36 ^ 5) ((3 : ℕ) : ZMod 36) = 0 := by
        rw [dirChar36_pow5_eval, h9b, mul_zero]
      simp only [↓reduceIte, h4, h9a, h9b, h36a, h36b]
      norm_num
      ring
    · have h2 : ¬ 2 ∣ (p : ℕ) := fun h => hp2 ((p.2.dvd_iff_eq (by decide)).mp h)
      have h3 : ¬ 3 ∣ (p : ℕ) := fun h => hp3 ((p.2.dvd_iff_eq (by decide)).mp h)
      have hndvd : ¬ (p : ℕ) ∣ 36 := by
        intro hd
        have h36 : (p : ℕ) ∣ 2 ^ 2 * 3 ^ 2 := hd
        rcases p.2.dvd_mul.mp h36 with h2' | h3'
        · exact hp2 ((Nat.prime_two.dvd_iff_eq p.2.ne_one).mp (p.2.dvd_of_dvd_pow h2')).symm
        · exact hp3 ((Nat.prime_three.dvd_iff_eq p.2.ne_one).mp (p.2.dvd_of_dvd_pow h3')).symm
      have hL := cyclotomic_local_euler_factor 36 p 0 36 (by simp) hndvd s
      rw [hL, natCast_zmod_eq_mod]
      have hcop : (p : ℕ) % 36 = 1 ∨ (p : ℕ) % 36 = 5 ∨ (p : ℕ) % 36 = 7 ∨
          (p : ℕ) % 36 = 11 ∨ (p : ℕ) % 36 = 13 ∨ (p : ℕ) % 36 = 17 ∨
          (p : ℕ) % 36 = 19 ∨ (p : ℕ) % 36 = 23 ∨ (p : ℕ) % 36 = 25 ∨
          (p : ℕ) % 36 = 29 ∨ (p : ℕ) % 36 = 31 ∨ (p : ℕ) % 36 = 35 := by omega
      rcases hcop with h1 | h5 | h7 | h11 | h13 | h17 | h19 | h23 | h25 | h29 | h31 | h35
      · have hord : orderOf ((1 : ℕ) : ZMod 36) = 1 := by simp
        have htot : (36 : ℕ).totient / 1 = 12 := by decide
        have hm3 : (p : ℕ) % 3 = 1 := by omega
        have hm4 : (p : ℕ) % 4 = 1 := by omega
        have hm9 : (p : ℕ) % 9 = 1 := by omega
        rw [h1, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        ring
      · have hord : orderOf ((5 : ℕ) : ZMod 36) = 6 :=
          orderOf_zmod_eq (5 : ZMod 36) 6 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 6 = 2 := by decide
        have hm3 : (p : ℕ) % 3 ≠ 1 := by omega
        have hm4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 1 := by omega
          rw [pow_two, Nat.mul_mod, this]
        have hm9 : (p : ℕ) ^ 2 % 9 = 7 := by
          have : (p : ℕ) % 9 = 5 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h5, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
        have hc2 := congrArg (· ^ 2) hc
        linear_combination -hc2
      · have hord : orderOf ((7 : ℕ) : ZMod 36) = 6 :=
          orderOf_zmod_eq (7 : ZMod 36) 6 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 6 = 2 := by decide
        have hm3 : (p : ℕ) % 3 = 1 := by omega
        have hm4 : (p : ℕ) % 4 = 3 := by omega
        have hm9 : (p : ℕ) % 9 = 7 := by omega
        rw [h7, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have h6 := euler_six_poly zeta3 T zeta3_sq_add_zeta3_add_one
        have h62 := congrArg (· ^ 2) h6
        linear_combination -h62
      · have hord : orderOf ((11 : ℕ) : ZMod 36) = 6 :=
          orderOf_zmod_eq (11 : ZMod 36) 6 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 6 = 2 := by decide
        have hm3 : (p : ℕ) % 3 ≠ 1 := by omega
        have hm4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 3 := by omega
          rw [pow_two, Nat.mul_mod, this]
        have hm9 : (p : ℕ) ^ 2 % 9 = 4 := by
          have : (p : ℕ) % 9 = 2 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h11, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
        have hc2 := congrArg (· ^ 2) hc
        linear_combination -hc2
      · have hord : orderOf ((13 : ℕ) : ZMod 36) = 3 :=
          orderOf_zmod_eq (13 : ZMod 36) 3 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 3 = 4 := by decide
        have hm3 : (p : ℕ) % 3 = 1 := by omega
        have hm4 : (p : ℕ) % 4 = 1 := by omega
        have hm9 : (p : ℕ) % 9 = 4 := by omega
        rw [h13, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have hc := euler_cube_poly zeta3 T zeta3_sq_add_zeta3_add_one
        have hc4 := congrArg (· ^ 4) hc
        linear_combination -hc4
      · have hord : orderOf ((17 : ℕ) : ZMod 36) = 2 :=
          orderOf_zmod_eq (17 : ZMod 36) 2 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k; decide)
        have htot : (36 : ℕ).totient / 2 = 6 := by decide
        have hm3 : (p : ℕ) % 3 ≠ 1 := by omega
        have hm4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 1 := by omega
          rw [pow_two, Nat.mul_mod, this]
        have hm9 : (p : ℕ) ^ 2 % 9 = 1 := by
          have : (p : ℕ) % 9 = 8 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h17, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        ring
      · have hord : orderOf ((19 : ℕ) : ZMod 36) = 2 :=
          orderOf_zmod_eq (19 : ZMod 36) 2 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k; decide)
        have htot : (36 : ℕ).totient / 2 = 6 := by decide
        have hm3 : (p : ℕ) % 3 = 1 := by omega
        have hm4 : (p : ℕ) % 4 = 3 := by omega
        have hm9 : (p : ℕ) % 9 = 1 := by omega
        rw [h19, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        ring
      · have hord : orderOf ((23 : ℕ) : ZMod 36) = 6 :=
          orderOf_zmod_eq (23 : ZMod 36) 6 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 6 = 2 := by decide
        have hm3 : (p : ℕ) % 3 ≠ 1 := by omega
        have hm4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 3 := by omega
          rw [pow_two, Nat.mul_mod, this]
        have hm9 : (p : ℕ) ^ 2 % 9 = 7 := by
          have : (p : ℕ) % 9 = 5 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h23, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
        have hc2 := congrArg (· ^ 2) hc
        linear_combination -hc2
      · have hord : orderOf ((25 : ℕ) : ZMod 36) = 3 :=
          orderOf_zmod_eq (25 : ZMod 36) 3 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 3 = 4 := by decide
        have hm3 : (p : ℕ) % 3 = 1 := by omega
        have hm4 : (p : ℕ) % 4 = 1 := by omega
        have hm9 : (p : ℕ) % 9 = 7 := by omega
        rw [h25, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have hc := euler_cube_poly zeta3 T zeta3_sq_add_zeta3_add_one
        have hc4 := congrArg (· ^ 4) hc
        linear_combination -hc4
      · have hord : orderOf ((29 : ℕ) : ZMod 36) = 6 :=
          orderOf_zmod_eq (29 : ZMod 36) 6 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 6 = 2 := by decide
        have hm3 : (p : ℕ) % 3 ≠ 1 := by omega
        have hm4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 1 := by omega
          rw [pow_two, Nat.mul_mod, this]
        have hm9 : (p : ℕ) ^ 2 % 9 = 4 := by
          have : (p : ℕ) % 9 = 2 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h29, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have hc := euler_cube_poly zeta3 (T ^ 2) zeta3_sq_add_zeta3_add_one
        have hc2 := congrArg (· ^ 2) hc
        linear_combination -hc2
      · have hord : orderOf ((31 : ℕ) : ZMod 36) = 6 :=
          orderOf_zmod_eq (31 : ZMod 36) 6 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k <;> decide)
        have htot : (36 : ℕ).totient / 6 = 2 := by decide
        have hm3 : (p : ℕ) % 3 = 1 := by omega
        have hm4 : (p : ℕ) % 4 = 3 := by omega
        have hm9 : (p : ℕ) % 9 = 4 := by omega
        rw [h31, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        have h6 := euler_six_poly zeta3 T zeta3_sq_add_zeta3_add_one
        have h62 := congrArg (· ^ 2) h6
        linear_combination -h62
      · have hord : orderOf ((35 : ℕ) : ZMod 36) = 2 :=
          orderOf_zmod_eq (35 : ZMod 36) 2 (by decide) (by decide)
            (fun k hk1 hk2 => by interval_cases k; decide)
        have htot : (36 : ℕ).totient / 2 = 6 := by decide
        have hm3 : (p : ℕ) % 3 ≠ 1 := by omega
        have hm4 : (p : ℕ) ^ 2 % 4 = 1 := by
          have : (p : ℕ) % 4 = 3 := by omega
          rw [pow_two, Nat.mul_mod, this]
        have hm9 : (p : ℕ) ^ 2 % 9 = 1 := by
          have : (p : ℕ) % 9 = 8 := by omega
          rw [pow_two, Nat.mul_mod, this]
        rw [h35, hord, htot]
        simp only [hp3, hm3, ↓reduceIte, dirChar36_eval, dirChar36_pow5_eval,
          dirChar4_eval_mod, dirChar9_eval_mod, dirChar9_sq_eval_mod, hm4, hm9]
        norm_num
        ring

/-! ### Final Unconditional ERH Theorems for `d = 2, 3, 6` (plus induced imprimitive characters) -/

/-- **Order `d = 2` ERH discharge**: assuming
`ERH.ExtendedRiemannHypothesis (CyclotomicField 12 ℚ)`, `LFunction chi2 s ≠ 0` (and likewise for
EVERY imprimitive character induced by `chi2`) for all `s : ℂ` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem LFunction_ne_zero_of_ERH_order2
    (hERH : ERH.ExtendedRiemannHypothesis (CyclotomicField 12 ℚ))
    {χ : Character} (hind : IsInducedBy χ chi2)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  let hfac : HasDedekindFactorization χ (CyclotomicField 12 ℚ) :=
    { deg := 2
      chars := ![trivCharacter, chi2]
      mem_chars := ⟨1, hind⟩
      euler_eq := hasDedekindFactorization_chi2.euler_eq }
  exact LFunction_ne_zero_of_ERH_of_factorization hfac hERH hs hs1

/-- **Order `d = 3` ERH discharge**: assuming
`ERH.ExtendedRiemannHypothesis (CyclotomicField 9 ℚ)`, `LFunction chi3 s ≠ 0` and
`LFunction chi3Sq s ≠ 0` (and likewise for EVERY imprimitive character induced by `chi3` or
`chi3Sq`) for all `s : ℂ` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem LFunction_ne_zero_of_ERH_order3
    (hERH : ERH.ExtendedRiemannHypothesis (CyclotomicField 9 ℚ))
    {χ : Character} (hind : IsInducedBy χ chi3 ∨ IsInducedBy χ chi3Sq)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  have hmem : ∃ i : Fin 3, IsInducedBy χ (chars3 i) := by
    rcases hind with h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let hfac : HasDedekindFactorization χ (CyclotomicField 9 ℚ) :=
    { deg := 3
      chars := chars3
      mem_chars := hmem
      euler_eq := hasDedekindFactorization_chi3.euler_eq }
  exact LFunction_ne_zero_of_ERH_of_factorization hfac hERH hs hs1

/-- **Order `d = 6` ERH discharge**: assuming
`ERH.ExtendedRiemannHypothesis (CyclotomicField 36 ℚ)`, `LFunction chi6 s ≠ 0` and
`LFunction chi6Pow5 s ≠ 0` (and likewise for EVERY imprimitive character induced by `chi6` or
`chi6Pow5`) for all `s : ℂ` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem LFunction_ne_zero_of_ERH_order6
    (hERH : ERH.ExtendedRiemannHypothesis (CyclotomicField 36 ℚ))
    {χ : Character} (hind : IsInducedBy χ chi6 ∨ IsInducedBy χ chi6Pow5)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  have hmem : ∃ i : Fin 6, IsInducedBy χ (chars6 i) := by
    rcases hind with h | h
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  let hfac : HasDedekindFactorization χ (CyclotomicField 36 ℚ) :=
    { deg := 6
      chars := chars6
      mem_chars := hmem
      euler_eq := hasDedekindFactorization_chi6.euler_eq }
  exact LFunction_ne_zero_of_ERH_of_factorization hfac hERH hs hs1

/-- Unified corollary for all four divisors `d ∈ {1, 2, 3, 6}`: assuming verbatim
`ERH.ExtendedRiemannHypothesis (CyclotomicField 36 ℚ)`, ALL FOUR primitive representatives
`trivCharacter` (`d = 1`), `chi2` (`d = 2`), `chi3` (`d = 3`), and `chi6` (`d = 6`) are
zero-free on `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem LFunction_ne_zero_of_ERH_all_divisors_of_six
    (hERH : ERH.ExtendedRiemannHypothesis (CyclotomicField 36 ℚ))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction trivCharacter s ≠ 0 ∧ LFunction chi2 s ≠ 0 ∧
      LFunction chi3 s ≠ 0 ∧ LFunction chi6 s ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact LFunction_ne_zero_of_ERH_of_factorization
      { deg := 6
        chars := chars6
        mem_chars := ⟨0, IsInducedBy.refl trivCharacter⟩
        euler_eq := hasDedekindFactorization_chi6.euler_eq } hERH hs hs1
  · exact LFunction_ne_zero_of_ERH_of_factorization
      { deg := 6
        chars := chars6
        mem_chars := ⟨1, IsInducedBy.refl chi2⟩
        euler_eq := hasDedekindFactorization_chi6.euler_eq } hERH hs hs1
  · exact LFunction_ne_zero_of_ERH_of_factorization
      { deg := 6
        chars := chars6
        mem_chars := ⟨2, IsInducedBy.refl chi3⟩
        euler_eq := hasDedekindFactorization_chi6.euler_eq } hERH hs hs1
  · exact LFunction_ne_zero_of_ERH_order6 hERH (Or.inl (IsInducedBy.refl chi6)) hs hs1

end

end HeckeOnERH

