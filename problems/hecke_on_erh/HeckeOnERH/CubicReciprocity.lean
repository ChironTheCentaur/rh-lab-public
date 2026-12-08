/-
Copyright 2026 Skyler Niedzielski.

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
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.JacobiSum.Basic

/-!
# The cubic residue symbol over the Eisenstein integers

This file sets up the cubic residue symbol over `O = 𝓞 ℚ(ζ₃)`, pure Mathlib.

## Main definitions

* `ω`: the primitive cube root of unity in `O`.
* `N α`: the absolute norm `#(O ⧸ (α)) = |N_{ℚ(ζ₃)/ℚ}(α)|`.
* `IsPrimary π`: `π ≡ 1 (mod 3)`, i.e. `(3 : O) ∣ π - 1`.
* `IsPrimaryPrime π`: `Prime π ∧ IsPrimary π ∧ ¬ Associated π (1 - ω)`.
* `cubicRes α π ∈ {0, 1, ζ₃, ζ₃ ^ 2} ⊆ ℂ`, where `ζ₃ = exp (2πi/3)`.

## Main results

* `cubicRes_spec`: for a prime `π` not associated to `1 - ω` and `π ∤ α`, there is `k` with
  `α ^ ((N π - 1) / 3) ≡ ω ^ k (mod π)` and `cubicRes α π = ζ₃ ^ k`;
  `cubicRes_eq_pow_iff` shows this `ζ₃ ^ k` is unique.
* `cubicRes_mul`, `cubicRes_eq_zero_iff`, `cubicRes_congr`, `cubicRes_pow_three`.
* `three_dvd_N_sub_one`: `N π ≡ 1 (mod 3)`.
* Supplements: `cubicRes_neg_one` (`-1` is a cubic residue) and `cubicRes_ω`
  (`cubicRes ω π = ζ₃ ^ ((N π - 1) / 3)`), with `cubicRes_ω_eq_of_N_modEq`
  (it depends only on `N π mod 9`).
* Inert primes: `cubicRes_intCast_inert` (`(n / -l)₃ = 1` for `l ∤ n`) and
  `cubicRes_reciprocity_inert` (reciprocity for two inert primes), both with
  `Prime (l : O)` as a hypothesis.
* `cubicChar π : MulChar (O ⧸ (π)) ℂ` for `[Fact (IsPrimaryPrime π)]`, with
  `orderOf_cubicChar` (`= 3`), `gaussSum_cubicChar_pow_three`
  (`g(χ_π, ψ) ^ 3 = N(π) · J(χ_π, χ_π)`) and `jacobiSum_mul_jacobiSum_inv_cubicChar`
  (`J(χ_π, χ_π) · J(χ_π⁻¹, χ_π⁻¹) = N(π)`).
* `ιO : O →+* ℂ` with `ιO ω = ζ₃`, `N_eq_normSq` (`N α = |ιO α| ^ 2`).
* `jacobiO_eq_neg`: the `O`-valued Jacobi sum is `-π`; hence `jacobiSum_cubicChar`
  (`J(χ_π, χ_π) = ιO (-π)`) and `gaussSum_cubicChar_pow_three_eq`
  (`g(χ_π, ψ) ^ 3 = N(π) · ιO (-π)`).

## Scope

Not in this file: the reciprocity law when a split prime is involved, the `1 - ω`
supplement, the inertness of `l ≡ 2 (mod 3)`, and the modulus `9 c` theorem.
-/

set_option autoImplicit false

open NumberField

namespace HeckeOnERH.CubicReciprocity

/-- The Eisenstein integers `O = 𝓞 ℚ(ζ₃)`. -/
abbrev O : Type := 𝓞 (CyclotomicField 3 ℚ)

/-- Instance search does not find this by itself (algebra-instance unification), so we
register the Mathlib term. -/
instance instIsCyclotomicExtensionThree : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- The chosen primitive cube root of unity of `ℚ(ζ₃)` is primitive. -/
theorem zeta_spec :
    IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ _

/-- The primitive cube root of unity `ω ∈ O`. -/
noncomputable def ω : O := zeta_spec.toInteger

theorem ω_cube : ω ^ 3 = 1 := zeta_spec.toInteger_cube_eq_one

theorem ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 :=
  IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one zeta_spec

/-- `1 - ω` is prime. -/
theorem prime_one_sub_ω : Prime (1 - ω) := by
  rw [← neg_sub]
  exact zeta_spec.zeta_sub_one_prime'.neg

/-- `3 = (1 - ω) (2 + ω)`. -/
theorem one_sub_ω_dvd_three : (1 - ω) ∣ (3 : O) :=
  ⟨2 + ω, by linear_combination ω_sq_add_ω_add_one⟩

/-- The absolute norm `N(α) = #(O ⧸ (α))`. -/
noncomputable def N (α : O) : ℕ := Ideal.absNorm (Ideal.span {α})

theorem N_eq_natAbs_norm (α : O) : N α = (Algebra.norm ℤ α).natAbs :=
  Ideal.absNorm_span_singleton α

/-- `π` is primary if `π ≡ 1 (mod 3)`. -/
def IsPrimary (π : O) : Prop := (3 : O) ∣ π - 1

/-- A primary Eisenstein prime. -/
def IsPrimaryPrime (π : O) : Prop := Prime π ∧ IsPrimary π ∧ ¬ Associated π (1 - ω)

/-- A primary element is never associated to `1 - ω`. -/
theorem IsPrimary.not_associated {π : O} (h : IsPrimary π) : ¬ Associated π (1 - ω) := by
  intro ha
  have h1 : (1 - ω) ∣ π := ha.symm.dvd
  have h2 : (1 - ω) ∣ π - 1 := one_sub_ω_dvd_three.trans h
  have h3 : (1 - ω) ∣ 1 := by simpa using dvd_sub h1 h2
  exact prime_one_sub_ω.not_isUnit (isUnit_of_dvd_one h3)

theorem isPrimaryPrime_iff {π : O} : IsPrimaryPrime π ↔ Prime π ∧ IsPrimary π :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.not_associated⟩⟩

/-- `ζ₃ = exp (2πi/3) ∈ ℂ`. -/
noncomputable def ζ₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem isPrimitiveRoot_ζ₃ : IsPrimitiveRoot ζ₃ 3 := by
  simpa only [ζ₃, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The residue ring `O ⧸ (π)`. -/
abbrev Res (π : O) : Type := O ⧸ Ideal.span {π}

/-- Reduction modulo `π`. -/
noncomputable abbrev red (π : O) : O →+* Res π := Ideal.Quotient.mk _

/-- The exponent `(N(π) - 1) / 3`. -/
noncomputable def expo (π : O) : ℕ := (N π - 1) / 3

open Classical in
/-- The cubic character on `O ⧸ (π)`; the value `1` in the last branch is junk. -/
noncomputable def residueChar (π : O) (x : Res π) : ℂ :=
  if x = 0 then 0 else
    if h : ∃ k : ℕ, x ^ expo π = red π ω ^ k then ζ₃ ^ h.choose else 1

/-- The cubic residue symbol `(α / π)₃ ∈ {0, 1, ζ₃, ζ₃ ^ 2}`. -/
noncomputable def cubicRes (α π : O) : ℂ := residueChar π (red π α)

theorem red_eq_zero_iff {π α : O} : red π α = 0 ↔ π ∣ α := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem cubicRes_eq_zero_iff (α π : O) : cubicRes α π = 0 ↔ π ∣ α := by
  rw [← red_eq_zero_iff, cubicRes, residueChar]
  split_ifs with h0
  · exact iff_of_true rfl h0
  · exact iff_of_false (pow_ne_zero _ (isPrimitiveRoot_ζ₃.ne_zero (by norm_num))) h0
  · exact iff_of_false one_ne_zero h0

/-- Congruence invariance (no hypothesis on `π`). -/
theorem cubicRes_congr {α₁ α₂ π : O} (h : π ∣ α₁ - α₂) : cubicRes α₁ π = cubicRes α₂ π := by
  have : red π α₁ = red π α₂ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)
  simp only [cubicRes, this]

section Prime

variable {π : O}

theorem isMaximal_span (hπ : Prime π) : (Ideal.span {π}).IsMaximal :=
  ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ).isMaximal
    (by simpa [Ideal.span_singleton_eq_bot] using hπ.ne_zero)

/-- Fermat's little theorem in `O ⧸ (π)`. -/
theorem pow_N_sub_one (hπ : Prime π) {x : Res π} (hx : x ≠ 0) : x ^ (N π - 1) = 1 := by
  have := isMaximal_span hπ
  let := Ideal.Quotient.field (Ideal.span {π})
  have hfin : Finite (Res π) := (Ideal.absNorm_ne_zero_iff _).mp (by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero)
  let := Fintype.ofFinite (Res π)
  have hcard : N π = Fintype.card (Res π) := by
    rw [N, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hcard]
  exact FiniteField.pow_card_sub_one_eq_one x hx

theorem red_ω_cube (π : O) : red π ω ^ 3 = 1 := by
  rw [← map_pow, ω_cube, map_one]

theorem red_ω_ne_one (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) : red π ω ≠ 1 := by
  intro h
  apply hπω
  refine hπ.associated_of_dvd prime_one_sub_ω ?_
  rw [← red_eq_zero_iff, map_sub, map_one, h, sub_self]

theorem orderOf_red_ω (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) :
    orderOf (red π ω) = 3 :=
  orderOf_eq_prime (red_ω_cube π) (red_ω_ne_one hπ hπω)

theorem red_ω_ne_zero (hπ : Prime π) : red π ω ≠ 0 := by
  intro h
  have h3 := red_ω_cube π
  rw [h, zero_pow (by norm_num)] at h3
  exact hπ.not_isUnit (isUnit_of_dvd_one (red_eq_zero_iff.mp (by rw [map_one]; exact h3.symm)))

/-- `N(π) ≡ 1 (mod 3)`. -/
theorem three_dvd_N_sub_one (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) : 3 ∣ N π - 1 := by
  rw [← orderOf_red_ω hπ hπω]
  exact orderOf_dvd_of_pow_eq_one (pow_N_sub_one hπ (red_ω_ne_zero hπ))

theorem red_ω_pow_eq_iff (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {a b : ℕ} :
    red π ω ^ a = red π ω ^ b ↔ ζ₃ ^ a = ζ₃ ^ b := by
  have h1 : IsOfFinOrder (red π ω) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, red_ω_cube π⟩
  have h2 : IsOfFinOrder ζ₃ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, isPrimitiveRoot_ζ₃.pow_eq_one⟩
  rw [h1.pow_eq_pow_iff_modEq, h2.pow_eq_pow_iff_modEq, orderOf_red_ω hπ hπω,
    ← isPrimitiveRoot_ζ₃.eq_orderOf]

/-- The cube roots of unity in `O ⧸ (π)` are the powers of `ω`. -/
theorem exists_eq_red_ω_pow (hπ : Prime π) {y : Res π} (hy : y ^ 3 = 1) :
    ∃ k : ℕ, y = red π ω ^ k := by
  have := isMaximal_span hπ
  have hs : red π ω ^ 2 + red π ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (red π), ← map_add, ω_sq_add_ω_add_one, map_zero]
  have hfac : (y - 1) * (y - red π ω) * (y - red π ω ^ 2) = 0 := by
    linear_combination hy - (y ^ 2 - red π ω * y) * hs - red_ω_cube π
  rcases mul_eq_zero.mp hfac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨0, by rw [pow_zero]; exact sub_eq_zero.mp h⟩
    · exact ⟨1, by rw [pow_one]; exact sub_eq_zero.mp h⟩
  · exact ⟨2, sub_eq_zero.mp h⟩

theorem exists_pow_expo_eq (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {x : Res π}
    (hx : x ≠ 0) : ∃ k : ℕ, x ^ expo π = red π ω ^ k := by
  apply exists_eq_red_ω_pow hπ
  rw [← pow_mul, expo, Nat.div_mul_cancel (three_dvd_N_sub_one hπ hπω)]
  exact pow_N_sub_one hπ hx

theorem cubicRes_eq_of_pow (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {α : O}
    (hα : ¬ π ∣ α) {k : ℕ} (hk : red π α ^ expo π = red π ω ^ k) :
    cubicRes α π = ζ₃ ^ k := by
  have hx : red π α ≠ 0 := fun h => hα (red_eq_zero_iff.mp h)
  have hex : ∃ k : ℕ, red π α ^ expo π = red π ω ^ k := ⟨k, hk⟩
  rw [cubicRes, residueChar, ite_eq_right hx, dite_eq_left hex, ← red_ω_pow_eq_iff hπ hπω,
    ← hex.choose_spec, hk]

/-- Defining property: `α ^ ((N π - 1) / 3) ≡ ω ^ k (mod π)` and `cubicRes α π = ζ₃ ^ k`. -/
theorem cubicRes_spec (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {α : O}
    (hα : ¬ π ∣ α) :
    ∃ k : ℕ, red π α ^ expo π = red π ω ^ k ∧ cubicRes α π = ζ₃ ^ k := by
  have hx : red π α ≠ 0 := fun h => hα (red_eq_zero_iff.mp h)
  obtain ⟨k, hk⟩ := exists_pow_expo_eq hπ hπω hx
  exact ⟨k, hk, cubicRes_eq_of_pow hπ hπω hα hk⟩

/-- `cubicRes α π = ζ₃ ^ k` iff `α ^ ((N π - 1) / 3) ≡ ω ^ k (mod π)`. -/
theorem cubicRes_eq_pow_iff (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {α : O}
    (hα : ¬ π ∣ α) (k : ℕ) :
    cubicRes α π = ζ₃ ^ k ↔ red π α ^ expo π = red π ω ^ k := by
  obtain ⟨j, hj, hj'⟩ := cubicRes_spec hπ hπω hα
  rw [hj', hj, red_ω_pow_eq_iff hπ hπω]

theorem cubicRes_mul (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) (α β : O) :
    cubicRes (α * β) π = cubicRes α π * cubicRes β π := by
  by_cases hα : π ∣ α
  · rw [(cubicRes_eq_zero_iff _ _).mpr hα, zero_mul,
      (cubicRes_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left hα β)]
  by_cases hβ : π ∣ β
  · rw [(cubicRes_eq_zero_iff _ _).mpr hβ, mul_zero,
      (cubicRes_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hβ α)]
  have hαβ : ¬ π ∣ α * β := fun h => (hπ.dvd_or_dvd h).elim hα hβ
  obtain ⟨a, ha, ha'⟩ := cubicRes_spec hπ hπω hα
  obtain ⟨b, hb, hb'⟩ := cubicRes_spec hπ hπω hβ
  rw [ha', hb', ← pow_add]
  exact cubicRes_eq_of_pow hπ hπω hαβ (by rw [map_mul, mul_pow, ha, hb, pow_add])

theorem cubicRes_one (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) : cubicRes 1 π = 1 := by
  rw [← pow_zero ζ₃]
  exact cubicRes_eq_of_pow hπ hπω hπ.not_dvd_one (by rw [map_one, one_pow, pow_zero])

theorem cubicRes_pow (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) (α : O) (n : ℕ) :
    cubicRes (α ^ n) π = cubicRes α π ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cubicRes_one hπ hπω]
  | succ n ih => rw [pow_succ, cubicRes_mul hπ hπω, ih, pow_succ]

theorem cubicRes_pow_three (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {α : O}
    (hα : ¬ π ∣ α) : cubicRes α π ^ 3 = 1 := by
  obtain ⟨k, -, hk⟩ := cubicRes_spec hπ hπω hα
  rw [hk, ← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_ζ₃.pow_eq_one, one_pow]

/-- Cubes are cubic residues. -/
theorem cubicRes_cube (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) {β : O}
    (hβ : ¬ π ∣ β) : cubicRes (β ^ 3) π = 1 := by
  rw [cubicRes_pow hπ hπω, cubicRes_pow_three hπ hπω hβ]

/-- Supplementary law for `-1`: `(-1 / π)₃ = 1`. -/
theorem cubicRes_neg_one (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) :
    cubicRes (-1) π = 1 := by
  have h : ¬ π ∣ (-1 : O) := fun h => hπ.not_dvd_one (by simpa using h)
  have := cubicRes_cube hπ hπω h
  rwa [show ((-1 : O) ^ 3) = -1 by norm_num] at this

theorem not_dvd_ω (hπ : Prime π) : ¬ π ∣ ω := fun h =>
  hπ.not_dvd_one (by simpa [ω_cube] using dvd_pow h (n := 3) (by norm_num))

/-- Supplementary law for `ω`: `(ω / π)₃ = ζ₃ ^ ((N π - 1) / 3)`. -/
theorem cubicRes_ω (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) :
    cubicRes ω π = ζ₃ ^ expo π :=
  cubicRes_eq_of_pow hπ hπω (not_dvd_ω hπ) rfl

/-- `(ω / π)₃` depends only on `N π mod 9`. -/
theorem cubicRes_ω_eq_of_N_modEq {π₁ π₂ : O} (h₁ : Prime π₁) (h₁ω : ¬ Associated π₁ (1 - ω))
    (h₂ : Prime π₂) (h₂ω : ¬ Associated π₂ (1 - ω)) (h : N π₁ ≡ N π₂ [MOD 9]) :
    cubicRes ω π₁ = cubicRes ω π₂ := by
  have hpos : ∀ {p : O}, Prime p → 1 ≤ N p := fun {p} hp => by
    rw [Nat.one_le_iff_ne_zero, N, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hp.ne_zero
  have e₁ : N π₁ - 1 = 3 * expo π₁ := (Nat.mul_div_cancel' (three_dvd_N_sub_one h₁ h₁ω)).symm
  have e₂ : N π₂ - 1 = 3 * expo π₂ := (Nat.mul_div_cancel' (three_dvd_N_sub_one h₂ h₂ω)).symm
  have hsub : N π₁ - 1 ≡ N π₂ - 1 [MOD 3 * 3] := by
    refine Nat.ModEq.add_right_cancel' 1 ?_
    rwa [Nat.sub_add_cancel (hpos h₁), Nat.sub_add_cancel (hpos h₂)]
  rw [e₁, e₂] at hsub
  have hmod := Nat.ModEq.mul_left_cancel' (by norm_num) hsub
  have h2 : IsOfFinOrder ζ₃ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, isPrimitiveRoot_ζ₃.pow_eq_one⟩
  rw [cubicRes_ω h₁ h₁ω, cubicRes_ω h₂ h₂ω, h2.pow_eq_pow_iff_modEq,
    ← isPrimitiveRoot_ζ₃.eq_orderOf]
  exact hmod

/-- Value set: `cubicRes α π ∈ {0, 1, ζ₃, ζ₃ ^ 2}`. -/
theorem cubicRes_mem (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) (α : O) :
    cubicRes α π = 0 ∨ cubicRes α π = 1 ∨ cubicRes α π = ζ₃ ∨ cubicRes α π = ζ₃ ^ 2 := by
  by_cases hα : π ∣ α
  · exact Or.inl ((cubicRes_eq_zero_iff _ _).mpr hα)
  obtain ⟨k, -, hk⟩ := cubicRes_spec hπ hπω hα
  rw [hk, ← Nat.mod_add_div k 3, pow_add, pow_mul, isPrimitiveRoot_ζ₃.pow_eq_one, one_pow,
    mul_one]
  have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases k % 3 <;> simp

end Prime

section Inert

/-- `N(l) = l ^ 2` for `l : ℕ`. -/
theorem N_natCast (l : ℕ) : N (l : O) = l ^ 2 := by
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  rw [N_eq_natAbs_norm, ← map_natCast (algebraMap ℤ O) l, Algebra.norm_algebraMap, h2]
  simp [Int.natAbs_pow]

/-- Rational integers are cubic residues modulo an inert prime: if `l ≡ 2 (mod 3)` is prime,
`(l : O)` is prime and `l ∤ n`, then `(n / -l)₃ = 1`. -/
theorem cubicRes_intCast_inert {l : ℕ} (hl : l.Prime) (hl3 : l % 3 = 2) (hlO : Prime (l : O))
    {n : ℤ} (hn : ¬ (l : ℤ) ∣ n) : cubicRes (n : O) (-(l : O)) = 1 := by
  have h3 : 3 ∣ l + 1 := by omega
  obtain ⟨m, hm⟩ := h3
  have hl2 := hl.two_le
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hπ : Prime (-((k + 1 : ℕ) : O)) := hlO.neg
  have hprim : IsPrimary (-((k + 1 : ℕ) : O)) := by
    refine ⟨-(m : O), ?_⟩
    have : ((k + 1 + 1 : ℕ) : O) = ((3 * m : ℕ) : O) := by rw [hm]
    push_cast at this ⊢
    linear_combination -1 * this
  have hπω := hprim.not_associated
  have hexpo : expo (-((k + 1 : ℕ) : O)) = k * m := by
    rw [expo, N, Ideal.span_singleton_neg, ← N, N_natCast,
      show (k + 1) ^ 2 = k * m * 3 + 1 by rw [show k * m * 3 = k * (3 * m) by ring, ← hm]; ring,
      Nat.add_sub_cancel, Nat.mul_div_cancel _ (by norm_num)]
  have hF : ((k + 1 : ℕ) : ℤ) ∣ n ^ (k * m) - 1 := by
    have : Fact (k + 1).Prime := ⟨hl⟩
    have hne : (n : ZMod (k + 1)) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hk : (n : ZMod (k + 1)) ^ k = 1 := by
      simpa using ZMod.pow_card_sub_one_eq_one hne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one, pow_mul,
      hk, one_pow, sub_self]
  have hFO : ((k + 1 : ℕ) : O) ∣ (n : O) ^ (k * m) - 1 := by
    simpa using map_dvd (Int.castRingHom O) hF
  have hred : red (-((k + 1 : ℕ) : O)) (n : O) ^ expo (-((k + 1 : ℕ) : O)) = 1 := by
    rw [hexpo, ← map_pow, ← sub_eq_zero, ← map_one (red _), ← map_sub, red_eq_zero_iff, neg_dvd]
    exact hFO
  have hα : ¬ -((k + 1 : ℕ) : O) ∣ (n : O) := by
    intro h
    rw [hexpo, red_eq_zero_iff.mpr h, zero_pow (Nat.mul_ne_zero (by omega) (by omega))] at hred
    exact hπ.not_dvd_one (red_eq_zero_iff.mp (by rw [map_one]; exact hred.symm))
  rw [← pow_zero ζ₃]
  exact cubicRes_eq_of_pow hπ hπω hα (by rw [hred, pow_zero])

/-- Cubic reciprocity for two distinct inert primary primes `-l₁, -l₂` (`lᵢ ≡ 2 (mod 3)`):
both symbols are `1`. The primality of `(lᵢ : O)` is a hypothesis here. -/
theorem cubicRes_reciprocity_inert {l₁ l₂ : ℕ} (h₁ : l₁.Prime) (h₂ : l₂.Prime)
    (h₁₃ : l₁ % 3 = 2) (h₂₃ : l₂ % 3 = 2) (h₁O : Prime (l₁ : O)) (h₂O : Prime (l₂ : O))
    (hne : l₁ ≠ l₂) :
    cubicRes (-(l₁ : O)) (-(l₂ : O)) = cubicRes (-(l₂ : O)) (-(l₁ : O)) := by
  have key : ∀ {a b : ℕ}, a.Prime → b.Prime → b % 3 = 2 → Prime (b : O) → a ≠ b →
      cubicRes (-(a : O)) (-(b : O)) = 1 := by
    intro a b ha hb hb3 hbO hab
    have := cubicRes_intCast_inert hb hb3 hbO (n := -(a : ℤ)) (by
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact fun h => hab ((Nat.prime_dvd_prime_iff_eq hb ha).mp h).symm)
    simpa using this
  rw [key h₁ h₂ h₂₃ h₂O hne, key h₂ h₁ h₁₃ h₁O hne.symm]

end Inert

section Characters

instance isMaximal_of_fact (π : O) [hπ : Fact (IsPrimaryPrime π)] :
    (Ideal.span {π}).IsMaximal :=
  isMaximal_span hπ.out.1

/-- `O ⧸ (π)` is a field for a primary prime `π`. -/
noncomputable instance instFieldRes (π : O) [Fact (IsPrimaryPrime π)] : Field (Res π) :=
  Ideal.Quotient.field _

instance instFiniteRes (π : O) [hπ : Fact (IsPrimaryPrime π)] : Finite (Res π) :=
  (Ideal.absNorm_ne_zero_iff _).mp (by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hπ.out.1.ne_zero)

noncomputable instance instDecidableEqRes (π : O) : DecidableEq (Res π) := Classical.decEq _

noncomputable instance instFintypeRes (π : O) [Fact (IsPrimaryPrime π)] : Fintype (Res π) :=
  Fintype.ofFinite _

theorem N_eq_card (π : O) [Fact (IsPrimaryPrime π)] : N π = Fintype.card (Res π) := by
  rw [N, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

/-- The cubic residue character `χ_π` on `O ⧸ (π)` as a `MulChar`. -/
noncomputable def cubicChar (π : O) [hπ : Fact (IsPrimaryPrime π)] : MulChar (Res π) ℂ where
  toFun := residueChar π
  map_one' := by
    have h := cubicRes_one hπ.out.1 hπ.out.2.2
    simp only [cubicRes, map_one] at h
    exact h
  map_mul' x y := by
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := cubicRes_mul hπ.out.1 hπ.out.2.2 α β
    simp only [cubicRes, map_mul] at h
    exact h
  map_nonunit' x hx := by
    have hx0 : x = 0 := by_contra fun h => hx (Ne.isUnit h)
    simp [hx0, residueChar]

theorem cubicChar_red (π : O) [Fact (IsPrimaryPrime π)] (α : O) :
    cubicChar π (red π α) = cubicRes α π := rfl

theorem cubicChar_pow_three (π : O) [hπ : Fact (IsPrimaryPrime π)] : cubicChar π ^ 3 = 1 := by
  ext a
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (a : Res π)
  have hα' : ¬ π ∣ α := fun h => a.ne_zero (by rw [← hα]; exact red_eq_zero_iff.mpr h)
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.one_apply_coe, ← hα]
  exact cubicRes_pow_three hπ.out.1 hπ.out.2.2 hα'

theorem cubicChar_ne_one (π : O) [hπ : Fact (IsPrimaryPrime π)] : cubicChar π ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Res π)ˣ)
  have hord : orderOf g = 3 * expo π := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ← N_eq_card, expo, Nat.mul_div_cancel' (three_dvd_N_sub_one hπ.out.1 hπ.out.2.2)]
  have he : expo π ≠ 0 := by
    have := orderOf_pos g
    omega
  intro h
  have hg1 : cubicChar π g = 1 := by rw [h, MulChar.one_apply_coe]
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (g : Res π)
  have hα' : ¬ π ∣ α := fun h => g.ne_zero (by rw [← hα]; exact red_eq_zero_iff.mpr h)
  rw [← hα, cubicChar_red, ← pow_zero ζ₃, cubicRes_eq_pow_iff hπ.out.1 hπ.out.2.2 hα',
    pow_zero, hα] at hg1
  have hg2 : g ^ expo π = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hg1, Units.val_one])
  have hdvd := orderOf_dvd_of_pow_eq_one hg2
  rw [hord] at hdvd
  exact he (Nat.eq_zero_of_dvd_of_lt hdvd (by omega))

/-- `χ_π` has order exactly `3`. -/
theorem orderOf_cubicChar (π : O) [Fact (IsPrimaryPrime π)] : orderOf (cubicChar π) = 3 :=
  orderOf_eq_prime (cubicChar_pow_three π) (cubicChar_ne_one π)

theorem cubicChar_neg_one (π : O) [hπ : Fact (IsPrimaryPrime π)] : cubicChar π (-1) = 1 := by
  have h := cubicRes_neg_one hπ.out.1 hπ.out.2.2
  rw [← cubicChar_red, map_neg, map_one] at h
  exact h

/-- Gauss sum cube: `g(χ_π, ψ) ^ 3 = N(π) · J(χ_π, χ_π)` for every primitive `ψ`. -/
theorem gaussSum_cubicChar_pow_three (π : O) [Fact (IsPrimaryPrime π)]
    {ψ : AddChar (Res π) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (cubicChar π) ψ ^ 3 = N π * jacobiSum (cubicChar π) (cubicChar π) := by
  have h := gaussSum_pow_eq_prod_jacobiSum (χ := cubicChar π) (ψ := ψ)
    (by rw [orderOf_cubicChar]; norm_num) hψ
  have hI : Finset.Ico 1 (3 - 1) = {1} := by decide
  rw [orderOf_cubicChar, cubicChar_neg_one, one_mul, hI, Finset.prod_singleton, pow_one,
    ← N_eq_card] at h
  exact h

/-- `J(χ_π, χ_π) · J(χ_π⁻¹, χ_π⁻¹) = N(π)`. -/
theorem jacobiSum_mul_jacobiSum_inv_cubicChar (π : O) [Fact (IsPrimaryPrime π)] :
    jacobiSum (cubicChar π) (cubicChar π) * jacobiSum (cubicChar π)⁻¹ (cubicChar π)⁻¹ =
      N π := by
  have hsq : cubicChar π * cubicChar π ≠ 1 := by
    intro h
    have h2 : cubicChar π ^ 2 = 1 := by rw [sq]; exact h
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [orderOf_cubicChar] at h3
    norm_num at h3
  have hc : ringChar ℂ ≠ ringChar (Res π) := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite (R := Res π)).symm
  rw [jacobiSum_mul_jacobiSum_inv hc (cubicChar_ne_one π) (cubicChar_ne_one π) hsq, N_eq_card]

end Characters

section Embedding

theorem irreducible_cyclotomic_three : Irreducible (Polynomial.cyclotomic 3 ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by norm_num)

/-- The embedding `ℚ(ζ₃) → ℂ` sending the chosen root of unity to `ζ₃`. -/
noncomputable def ιK : CyclotomicField 3 ℚ →ₐ[ℚ] ℂ :=
  (zeta_spec.embeddingsEquivPrimitiveRoots ℂ irreducible_cyclotomic_three).symm
    ⟨ζ₃, (mem_primitiveRoots (by norm_num)).mpr isPrimitiveRoot_ζ₃⟩

theorem ιK_zeta : ιK (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) = ζ₃ := by
  rw [ιK, ← zeta_spec.embeddingsEquivPrimitiveRoots_apply_coe ℂ irreducible_cyclotomic_three,
    Equiv.apply_symm_apply]

/-- The embedding `ι : O → ℂ` with `ι ω = ζ₃`. -/
noncomputable def ιO : O →+* ℂ := ιK.toRingHom.comp (algebraMap O (CyclotomicField 3 ℚ))

theorem ιO_apply (x : O) : ιO x = ιK (x : CyclotomicField 3 ℚ) := rfl

theorem ιO_ω : ιO ω = ζ₃ := ιK_zeta

theorem ιO_injective : Function.Injective ιO :=
  ιK.toRingHom.injective.comp (IsFractionRing.injective O (CyclotomicField 3 ℚ))

theorem conj_eq_inv_of_pow_three {z : ℂ} (h : z ^ 3 = 1) : (starRingEnd ℂ) z = z⁻¹ := by
  have hn : ‖z‖ = 1 := by
    have h' := congrArg (‖·‖) h
    simp only [norm_pow, norm_one] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp h'
  have hz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  exact eq_inv_of_mul_eq_one_right hz

/-- The conjugate embedding. -/
noncomputable def ιK' : CyclotomicField 3 ℚ →ₐ[ℚ] ℂ :=
  ((starRingEnd ℂ).comp ιK.toRingHom).toRatAlgHom

theorem ιK_ne_ιK' : ιK ≠ ιK' := by
  intro h
  have h1 : ιK (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) =
      (starRingEnd ℂ) (ιK (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ))) :=
    congrArg (fun φ : CyclotomicField 3 ℚ →ₐ[ℚ] ℂ => φ (IsCyclotomicExtension.zeta 3 ℚ _)) h
  rw [ιK_zeta, conj_eq_inv_of_pow_three isPrimitiveRoot_ζ₃.pow_eq_one] at h1
  have hne : ζ₃ ≠ 0 := isPrimitiveRoot_ζ₃.ne_zero (by norm_num)
  have h2 : ζ₃ ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel₀ hne
  exact isPrimitiveRoot_ζ₃.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h2

/-- `N_{ℚ(ζ₃)/ℚ}(x) = ι x · conj (ι x)`. -/
theorem algebraMap_norm (x : CyclotomicField 3 ℚ) :
    algebraMap ℚ ℂ (Algebra.norm ℚ x) = ιK x * (starRingEnd ℂ) (ιK x) := by
  classical
  have hcard : Fintype.card (CyclotomicField 3 ℚ →ₐ[ℚ] ℂ) = 2 := by
    rw [Fintype.card_congr
        (zeta_spec.embeddingsEquivPrimitiveRoots ℂ irreducible_cyclotomic_three),
      Fintype.card_coe, Complex.card_primitiveRoots, Nat.totient_prime Nat.prime_three]
  have huniv : (Finset.univ : Finset (CyclotomicField 3 ℚ →ₐ[ℚ] ℂ)) = {ιK, ιK'} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair ιK_ne_ιK', hcard])).symm
  rw [Algebra.norm_eq_prod_embeddings, huniv, Finset.prod_pair ιK_ne_ιK']
  rfl

/-- `N(α) = |ι α| ^ 2`. -/
theorem N_eq_normSq (α : O) : (N α : ℝ) = Complex.normSq (ιO α) := by
  have h1 : ((Algebra.norm ℤ α : ℤ) : ℂ) = (Complex.normSq (ιO α) : ℂ) := by
    rw [← Complex.mul_conj, ιO_apply, ← algebraMap_norm, ← Algebra.coe_norm_int, eq_ratCast,
      Rat.cast_intCast]
  have h2 : ((Algebra.norm ℤ α : ℤ) : ℝ) = Complex.normSq (ιO α) := by exact_mod_cast h1
  rw [N_eq_natAbs_norm, Nat.cast_natAbs, Int.cast_abs, h2,
    abs_of_nonneg (Complex.normSq_nonneg _)]

theorem isUnit_of_normSq_eq_one {β : O} (h : Complex.normSq (ιO β) = 1) : IsUnit β := by
  have hN : N β = 1 := by exact_mod_cast (N_eq_normSq β).trans h
  rwa [N, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at hN

theorem not_isUnit_three : ¬ IsUnit (3 : O) := fun h =>
  prime_one_sub_ω.not_isUnit (isUnit_of_dvd_unit one_sub_ω_dvd_three h)

theorem three_dvd_one_sub_ω_sq : (3 : O) ∣ (1 - ω) ^ 2 :=
  ⟨-ω, by linear_combination ω_sq_add_ω_add_one⟩

theorem ω_sub_one_sq_dvd_three : (ω - 1) ^ 2 ∣ (3 : O) :=
  ⟨-ω ^ 2, by linear_combination ω_sq_add_ω_add_one + (ω - 2) * ω_cube⟩

theorem one_sub_ω_dvd_pow_sub_one (k : ℕ) : (1 - ω) ∣ ω ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow ω 1 k
  rw [one_pow] at h
  rw [← neg_sub, neg_dvd]
  exact h

/-- The only unit `u` with `u ≡ -1 (mod 3)` is `-1`. -/
theorem unit_eq_neg_one_of_three_dvd (u : Oˣ) (h : (3 : O) ∣ (u : O) + 1) : (u : O) = -1 := by
  have h9 : (ω - 1) ^ 2 ∣ (u : O) - ((-1 : ℤ) : O) := by
    have e : (u : O) - ((-1 : ℤ) : O) = (u : O) + 1 := by push_cast; ring
    rw [e]
    exact ω_sub_one_sq_dvd_three.trans h
  rcases IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent zeta_spec u
    ⟨-1, h9⟩ with h1 | h1
  · rw [h1, Units.val_one] at h
    have h3 : (3 : O) ∣ 1 := by
      have := dvd_sub (dvd_refl (3 : O)) h
      rwa [show (3 : O) - (1 + 1) = 1 by norm_num] at this
    exact absurd (isUnit_of_dvd_one h3) not_isUnit_three
  · rw [h1, Units.val_neg, Units.val_one]

end Embedding

section Jacobi

open Classical in
/-- The `O`-valued lift `x ↦ ω ^ k ∈ {0, 1, ω, ω ^ 2}` of the cubic character. -/
noncomputable def chiO (π : O) (x : Res π) : O :=
  if x = 0 then 0 else
    if h : ∃ k : ℕ, x ^ expo π = red π ω ^ k then ω ^ h.choose else 1

theorem ιO_chiO (π : O) (x : Res π) : ιO (chiO π x) = residueChar π x := by
  unfold chiO residueChar
  split_ifs <;> simp [ιO_ω]

theorem chiO_zero (π : O) : chiO π 0 = 0 := by simp [chiO]

theorem three_mul_expo (π : O) [hπ : Fact (IsPrimaryPrime π)] :
    3 * expo π = Fintype.card (Res π) - 1 := by
  rw [expo, Nat.mul_div_cancel' (three_dvd_N_sub_one hπ.out.1 hπ.out.2.2), N_eq_card]

theorem expo_ne_zero (π : O) [Fact (IsPrimaryPrime π)] : expo π ≠ 0 := by
  have h1 : 1 < Fintype.card (Res π) := Fintype.one_lt_card
  have h3 := three_mul_expo π
  omega

theorem red_chiO (π : O) [hπ : Fact (IsPrimaryPrime π)] (x : Res π) :
    red π (chiO π x) = x ^ expo π := by
  unfold chiO
  split_ifs with h0 h1
  · rw [h0, map_zero, zero_pow (expo_ne_zero π)]
  · rw [map_pow, ← h1.choose_spec]
  · exact absurd (exists_pow_expo_eq hπ.out.1 hπ.out.2.2 h0) h1

theorem chiO_eq_pow (π : O) [hπ : Fact (IsPrimaryPrime π)] {x : Res π} (hx : x ≠ 0) :
    ∃ k : ℕ, chiO π x = ω ^ k := by
  unfold chiO
  split_ifs with h0 h1
  · exact absurd h0 hx
  · exact ⟨_, rfl⟩
  · exact absurd (exists_pow_expo_eq hπ.out.1 hπ.out.2.2 hx) h1

theorem chiO_one (π : O) [Fact (IsPrimaryPrime π)] : chiO π 1 = 1 :=
  ιO_injective (by rw [ιO_chiO, map_one]; exact map_one (cubicChar π))

theorem sum_chiO (π : O) [Fact (IsPrimaryPrime π)] : ∑ x : Res π, chiO π x = 0 :=
  ιO_injective (by
    rw [map_sum, map_zero]
    simp only [ιO_chiO]
    exact MulChar.sum_eq_zero_of_ne_one (cubicChar_ne_one π))

/-- The Jacobi sum `J(χ_π, χ_π)` computed in `O`. -/
noncomputable def jacobiO (π : O) [Fact (IsPrimaryPrime π)] : O :=
  ∑ x : Res π, chiO π x * chiO π (1 - x)

theorem ιO_jacobiO (π : O) [Fact (IsPrimaryPrime π)] :
    ιO (jacobiO π) = jacobiSum (cubicChar π) (cubicChar π) := by
  rw [jacobiO, map_sum]
  simp only [map_mul, ιO_chiO]
  rfl

/-- `∑ₓ xᵉ (1 - x)ᵉ = 0` in `O ⧸ (π)`, as `2e < N π - 1`. -/
theorem sum_pow_expo_mul (π : O) [Fact (IsPrimaryPrime π)] :
    ∑ x : Res π, x ^ expo π * (1 - x) ^ expo π = 0 := by
  have h3 := three_mul_expo π
  have he := expo_ne_zero π
  calc ∑ x : Res π, x ^ expo π * (1 - x) ^ expo π
      = ∑ x : Res π, ∑ m ∈ Finset.range (expo π + 1),
          ((-1) ^ m * (expo π).choose m : Res π) * x ^ (expo π + m) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [neg_pow]
        ring
    _ = ∑ m ∈ Finset.range (expo π + 1),
          ((-1) ^ m * (expo π).choose m : Res π) * ∑ x : Res π, x ^ (expo π + m) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun m hm => by
        rw [Finset.mem_range] at hm
        have hs : ∑ x : Res π, x ^ (expo π + m) = 0 :=
          FiniteField.sum_pow_lt_card_sub_one (Res π) _ (by omega)
        rw [hs, mul_zero]

/-- `π ∣ J`. -/
theorem dvd_jacobiO (π : O) [Fact (IsPrimaryPrime π)] : π ∣ jacobiO π := by
  rw [← red_eq_zero_iff, jacobiO, map_sum]
  simp only [map_mul, red_chiO]
  exact sum_pow_expo_mul π

theorem three_dvd_term (π : O) [Fact (IsPrimaryPrime π)] (x : Res π) :
    (3 : O) ∣ (chiO π x - 1) * (chiO π (1 - x) - 1) := by
  by_cases h0 : x = 0
  · rw [h0, sub_zero, chiO_one, sub_self, mul_zero]
    exact dvd_zero _
  by_cases h1 : 1 - x = 0
  · rw [(sub_eq_zero.mp h1).symm, chiO_one, sub_self, zero_mul]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := chiO_eq_pow π h0
  obtain ⟨j, hj⟩ := chiO_eq_pow π h1
  rw [hk, hj]
  exact three_dvd_one_sub_ω_sq.trans (by
    rw [sq]
    exact mul_dvd_mul (one_sub_ω_dvd_pow_sub_one k) (one_sub_ω_dvd_pow_sub_one j))

/-- `J ≡ -1 (mod 3)`. -/
theorem three_dvd_jacobiO_add_one (π : O) [Fact (IsPrimaryPrime π)] :
    (3 : O) ∣ jacobiO π + 1 := by
  have h2 : ∑ x : Res π, chiO π (1 - x) = 0 := by
    rw [← sum_chiO π]
    exact (Equiv.subLeft (1 : Res π)).sum_comp (chiO π)
  have hJ : jacobiO π + 1 = ∑ x : Res π, (chiO π x - 1) * (chiO π (1 - x) - 1) -
      ((Fintype.card (Res π) : O) - 1) := by
    simp only [sub_one_mul, mul_sub_one, Finset.sum_sub_distrib, sum_chiO, h2,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, jacobiO]
    ring
  have h3card : (3 : O) ∣ (Fintype.card (Res π) : O) - 1 := by
    have h1 : 1 ≤ Fintype.card (Res π) := Fintype.card_pos
    refine ⟨(expo π : O), ?_⟩
    rw [← Nat.cast_one, ← Nat.cast_sub h1, ← three_mul_expo, Nat.cast_mul, Nat.cast_ofNat]
  rw [hJ]
  exact dvd_sub (Finset.dvd_sum fun x _ => three_dvd_term π x) h3card

theorem cubicChar_inv_apply (π : O) [Fact (IsPrimaryPrime π)] (x : Res π) :
    (cubicChar π)⁻¹ x = (starRingEnd ℂ) (cubicChar π x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, inv_zero, map_zero]
  · have h3 : cubicChar π x ^ 3 = 1 := by
      rw [← MulChar.pow_apply' _ (by norm_num), cubicChar_pow_three]
      exact MulChar.one_apply_coe (Units.mk0 x hx)
    exact (conj_eq_inv_of_pow_three h3).symm

/-- `|J(χ_π, χ_π)| ^ 2 = N(π)`. -/
theorem normSq_jacobiSum_cubicChar (π : O) [Fact (IsPrimaryPrime π)] :
    Complex.normSq (jacobiSum (cubicChar π) (cubicChar π)) = N π := by
  have h := jacobiSum_mul_jacobiSum_inv_cubicChar π
  have hc : jacobiSum (cubicChar π)⁻¹ (cubicChar π)⁻¹ =
      (starRingEnd ℂ) (jacobiSum (cubicChar π) (cubicChar π)) := by
    simp only [jacobiSum, cubicChar_inv_apply, map_sum, map_mul]
  rw [hc, Complex.mul_conj] at h
  exact_mod_cast h

/-- `J = -π` in `O` (for `π ≡ 1 (mod 3)`). -/
theorem jacobiO_eq_neg (π : O) [hπ : Fact (IsPrimaryPrime π)] : jacobiO π = -π := by
  obtain ⟨β, hβ⟩ := dvd_jacobiO π
  have hJ : Complex.normSq (ιO (jacobiO π)) = N π := by
    rw [ιO_jacobiO]
    exact normSq_jacobiSum_cubicChar π
  have hN0 : (N π : ℝ) ≠ 0 := by
    rw [N_eq_card]
    exact_mod_cast Fintype.card_ne_zero
  rw [hβ, map_mul, Complex.normSq_mul, ← N_eq_normSq π] at hJ
  obtain ⟨u, hu⟩ := isUnit_of_normSq_eq_one ((mul_eq_left₀ hN0).mp hJ)
  have h3 : (3 : O) ∣ (u : O) + 1 := by
    have h1 := three_dvd_jacobiO_add_one π
    rw [hβ, ← hu] at h1
    have e : (u : O) + 1 = (π * u + 1) - (π - 1) * u := by ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_of_dvd_left hπ.out.2.1 _)
  rw [hβ, ← hu, unit_eq_neg_one_of_three_dvd u h3, mul_neg_one]

/-- `J(χ_π, χ_π) = ι(-π)`. -/
theorem jacobiSum_cubicChar (π : O) [Fact (IsPrimaryPrime π)] :
    jacobiSum (cubicChar π) (cubicChar π) = ιO (-π) := by
  rw [← ιO_jacobiO, jacobiO_eq_neg]

/-- `g(χ_π, ψ) ^ 3 = N(π) · ι(-π)` for every primitive `ψ`. -/
theorem gaussSum_cubicChar_pow_three_eq (π : O) [Fact (IsPrimaryPrime π)]
    {ψ : AddChar (Res π) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (cubicChar π) ψ ^ 3 = N π * ιO (-π) := by
  rw [gaussSum_cubicChar_pow_three π hψ, jacobiSum_cubicChar]

end Jacobi

/-! ## Part 3: reciprocity via Gauss sums in characteristic `ℓ`

For primary primes `π, q` the Gauss sum of `χ_π` is formed in a field `S ⊇ O ⧸ (q)` that holds
the needed roots of unity. Frobenius gives `g ^ N(q) = χ_π(N q)⁻¹ g`, while `g ^ 3 = N(π) (-π)`.
Comparing gives `(N q / π)₃ (N π / q)₃ (π / q)₃ = 1`; swapping `π, q` and dividing gives
`(π / q)₃ = (q / π)₃` when `N π` and `N q` are coprime. -/

section Reciprocity

open AddChar

/-- `π ∣ N(π)` in `O`. -/
theorem dvd_N (π : O) : π ∣ (N π : O) :=
  Ideal.mem_span_singleton.mp (by unfold N; exact Ideal.absNorm_mem _)

theorem N_mul (α β : O) : N (α * β) = N α * N β := by
  simp only [N, ← Ideal.span_singleton_mul_span_singleton, map_mul]

theorem N_neg (α : O) : N (-α) = N α := by
  rw [N, N, Ideal.span_singleton_neg]

theorem N_dvd_of_dvd {α β : O} (h : α ∣ β) : N α ∣ N β :=
  Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr h)

theorem dvd_ringChar (π : O) [Fact (IsPrimaryPrime π)] : π ∣ (ringChar (Res π) : O) := by
  rw [← red_eq_zero_iff, map_natCast]
  exact ringChar.Nat.cast_ringChar

theorem N_eq_ringChar_pow (π : O) [Fact (IsPrimaryPrime π)] :
    ∃ n : ℕ+, (ringChar (Res π)).Prime ∧ N π = ringChar (Res π) ^ (n : ℕ) := by
  rw [N_eq_card]
  exact FiniteField.card (K := Res π) (ringChar (Res π))

theorem chiO_mul (π : O) [Fact (IsPrimaryPrime π)] (x y : Res π) :
    chiO π (x * y) = chiO π x * chiO π y :=
  ιO_injective (by rw [map_mul, ιO_chiO, ιO_chiO, ιO_chiO]; exact map_mul (cubicChar π) x y)

theorem chiO_neg_one (π : O) [Fact (IsPrimaryPrime π)] : chiO π (-1) = 1 :=
  ιO_injective (by rw [ιO_chiO, map_one]; exact cubicChar_neg_one π)

theorem chiO_pow_three (π : O) [Fact (IsPrimaryPrime π)] {x : Res π} (hx : x ≠ 0) :
    chiO π x ^ 3 = 1 := by
  obtain ⟨k, hk⟩ := chiO_eq_pow π hx
  rw [hk, ← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]

/-- `ω ^ a ≡ ω ^ b (mod q)` forces `ω ^ a = ω ^ b`. -/
theorem ω_pow_eq_of_red {q : O} (hq : Prime q) (hqω : ¬ Associated q (1 - ω)) {a b : ℕ}
    (h : red q (ω ^ a) = red q (ω ^ b)) : ω ^ a = ω ^ b := by
  rw [map_pow, map_pow, red_ω_pow_eq_iff hq hqω] at h
  exact ιO_injective (by rw [map_pow, map_pow, ιO_ω, h])

/-- The cubic character of `π` with values in `S`, through a ring hom `f : O →+* S`. -/
noncomputable def cubicCharS (π : O) [Fact (IsPrimaryPrime π)] {S : Type*} [CommRing S]
    (f : O →+* S) : MulChar (Res π) S where
  toFun x := f (chiO π x)
  map_one' := by simp only [chiO_one, map_one]
  map_mul' x y := by simp only [chiO_mul, map_mul]
  map_nonunit' x hx := by
    have hx0 : x = 0 := by_contra fun h => hx (Ne.isUnit h)
    simp [hx0, chiO_zero]

theorem cubicCharS_apply (π : O) [Fact (IsPrimaryPrime π)] {S : Type*} [CommRing S]
    (f : O →+* S) (x : Res π) : cubicCharS π f x = f (chiO π x) := rfl

theorem cubicCharS_pow_three (π : O) [Fact (IsPrimaryPrime π)] {S : Type*} [CommRing S]
    (f : O →+* S) : cubicCharS π f ^ 3 = 1 := by
  ext a
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.one_apply_coe, cubicCharS_apply, ← map_pow,
    chiO_pow_three π a.ne_zero, map_one]

theorem cubicCharS_ne_one (π : O) [Fact (IsPrimaryPrime π)] {S : Type*} [CommRing S]
    (f : O →+* S) (hf : ∀ k : ℕ, f (ω ^ k) = 1 → ω ^ k = 1) : cubicCharS π f ≠ 1 := by
  intro h
  apply cubicChar_ne_one π
  ext a
  obtain ⟨k, hk⟩ := chiO_eq_pow π a.ne_zero
  have h1 : f (ω ^ k) = 1 := by
    rw [← hk, ← cubicCharS_apply, h, MulChar.one_apply_coe]
  rw [MulChar.one_apply_coe]
  change residueChar π (a : Res π) = 1
  rw [← ιO_chiO, hk, hf k h1, map_one]

theorem jacobiSum_cubicCharS (π : O) [Fact (IsPrimaryPrime π)] {S : Type*} [CommRing S]
    (f : O →+* S) : jacobiSum (cubicCharS π f) (cubicCharS π f) = f (-π) := by
  rw [← jacobiO_eq_neg, jacobiO, map_sum]
  simp only [jacobiSum, cubicCharS_apply, map_mul]

/-- `g(χ, ψ) ^ 3 = N(π) · f(-π)` for the `S`-valued character `χ = f ∘ χ_π`. -/
theorem gaussSum_cubicCharS_pow_three (π : O) [Fact (IsPrimaryPrime π)] {S : Type*} [Field S]
    (f : O →+* S) (hf : ∀ k : ℕ, f (ω ^ k) = 1 → ω ^ k = 1) {ψ : AddChar (Res π) S}
    (hψ : ψ.IsPrimitive) : gaussSum (cubicCharS π f) ψ ^ 3 = f (N π * -π) := by
  have hord : orderOf (cubicCharS π f) = 3 :=
    orderOf_eq_prime (cubicCharS_pow_three π f) (cubicCharS_ne_one π f hf)
  have h := gaussSum_pow_eq_prod_jacobiSum (χ := cubicCharS π f) (ψ := ψ)
    (by rw [hord]; norm_num) hψ
  have hI : Finset.Ico 1 (3 - 1) = {1} := by decide
  rw [hord, cubicCharS_apply, chiO_neg_one, map_one, one_mul, hI, Finset.prod_singleton,
    pow_one, ← N_eq_card, jacobiSum_cubicCharS] at h
  rw [h, map_mul, map_natCast]

/-- Key identity, for a field `S ⊇ O ⧸ (q)` carrying a primitive additive character. -/
theorem cubicRes_N_mul_eq_one_aux (π q : O) [Fact (IsPrimaryPrime π)]
    [hq' : Fact (IsPrimaryPrime q)] (hq : ¬ q ∣ (N π : O)) (hπq : ¬ π ∣ (N q : O))
    {S : Type*} [Field S] [Algebra (Res q) S] {ψ : AddChar (Res π) S} (hψ : ψ.IsPrimitive) :
    cubicRes (N q) π * cubicRes (N π * -π) q = 1 := by
  let f : O →+* S := (algebraMap (Res q) S).comp (red q)
  have hf : ∀ x, f x = algebraMap (Res q) S (red q x) := fun _ => rfl
  have hfω : ∀ k : ℕ, f (ω ^ k) = 1 → ω ^ k = 1 := fun k h => by
    have h' : red q (ω ^ k) = red q (ω ^ 0) := by
      rw [pow_zero, map_one]
      exact (algebraMap (Res q) S).injective (by rw [map_one, ← hf]; exact h)
    simpa using ω_pow_eq_of_red hq'.out.1 hq'.out.2.2 h'
  have hndvd : ¬ q ∣ (N π : O) * -π := fun h =>
    (hq'.out.1.dvd_or_dvd h).elim hq fun h' => hq ((dvd_neg.mp h').trans (dvd_N π))
  have hc0 : f (N π * -π) ≠ 0 := by
    rw [hf, map_ne_zero, Ne, red_eq_zero_iff]
    exact hndvd
  have hg3 := gaussSum_cubicCharS_pow_three π f hfω hψ
  have hg0 : gaussSum (cubicCharS π f) ψ ≠ 0 := fun h => hc0 (by
    rw [← hg3, h, zero_pow three_ne_zero])
  obtain ⟨n, hℓ, hNq⟩ := N_eq_ringChar_pow q
  have : Fact (ringChar (Res q)).Prime := ⟨hℓ⟩
  have : CharP S (ringChar (Res q)) :=
    charP_of_injective_algebraMap (algebraMap (Res q) S).injective _
  have hfrob : ∀ m : ℕ, gaussSum (cubicCharS π f) ψ ^ ringChar (Res q) ^ m =
      gaussSum (cubicCharS π f ^ ringChar (Res q) ^ m) (ψ ^ ringChar (Res q) ^ m) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, pow_one]
    | succ m ih => rw [pow_succ, pow_mul, ih, gaussSum_frob, ← pow_mul, ← pow_mul]
  have hNe : N q = 3 * expo q + 1 := by
    have h1 := three_mul_expo q
    have h2 : 0 < Fintype.card (Res q) := Fintype.card_pos
    rw [N_eq_card]
    omega
  have hχ : cubicCharS π f ^ N q = cubicCharS π f := by
    rw [hNe, pow_succ, pow_mul, cubicCharS_pow_three, one_pow, one_mul]
  have hgN : gaussSum (cubicCharS π f) ψ ^ N q = gaussSum (cubicCharS π f) (ψ ^ N q) := by
    rw [hNq, hfrob, ← hNq, hχ]
  have hpow : gaussSum (cubicCharS π f) ψ ^ N q =
      f (N π * -π) ^ expo q * gaussSum (cubicCharS π f) ψ := by
    rw [hNe, pow_succ, pow_mul, hg3]
  have hu : (N q : Res π) ≠ 0 := by
    rw [← map_natCast (red π), Ne, red_eq_zero_iff]
    exact hπq
  have key := gaussSum_mulShift (cubicCharS π f) ψ (Units.mk0 _ hu)
  rw [Units.val_mk0, ← AddChar.pow_mulShift, ← hgN, hpow, ← mul_assoc] at key
  have key' : cubicCharS π f (N q) * f (N π * -π) ^ expo q = 1 :=
    mul_right_cancel₀ hg0 (key.trans (one_mul _).symm)
  obtain ⟨i, hi⟩ := chiO_eq_pow π hu
  have hr : red q ((N π : O) * -π) ≠ 0 := fun h => hndvd (red_eq_zero_iff.mp h)
  obtain ⟨j, hj⟩ := chiO_eq_pow q hr
  rw [cubicCharS_apply, ← map_pow, ← map_mul, hf, map_mul, map_pow, ← red_chiO, ← map_mul,
    hi, hj, ← pow_add] at key'
  have hO : ω ^ (i + j) = 1 := hfω _ (by rw [hf]; exact key')
  rw [cubicRes, cubicRes, ← ιO_chiO, ← ιO_chiO, map_natCast, hi, hj, ← map_mul, ← pow_add, hO,
    map_one]

/-- `(N q / π)₃ · (N π · (-π) / q)₃ = 1` for primary primes with `q ∤ N π`, `π ∤ N q`. -/
theorem cubicRes_N_mul_eq_one (π q : O) [Fact (IsPrimaryPrime π)] [Fact (IsPrimaryPrime q)]
    (hq : ¬ q ∣ (N π : O)) (hπq : ¬ π ∣ (N q : O)) :
    cubicRes (N q) π * cubicRes (N π * -π) q = 1 := by
  have hchar : ringChar (Res q) ≠ ringChar (Res π) := by
    intro h
    obtain ⟨n, -, hn⟩ := N_eq_ringChar_pow π
    apply hq
    rw [hn, Nat.cast_pow, ← h]
    exact dvd_pow (dvd_ringChar q) n.ne_zero
  obtain ⟨n, ψ, hψ⟩ := FiniteField.primitiveChar (Res π) (Res q) hchar
  exact cubicRes_N_mul_eq_one_aux π q hq hπq hψ

theorem not_dvd_natCast_of_coprime {π : O} (hπ : Prime π) {a b : ℕ} (h : Nat.Coprime a b)
    (hb : π ∣ (b : O)) : ¬ π ∣ (a : O) := fun ha =>
  hπ.not_isUnit (((Nat.isCoprime_iff_coprime.mpr h).map (Int.castRingHom O)).isUnit_of_dvd'
    (by simpa using ha) (by simpa using hb))

/-- Cubic reciprocity for primary primes with coprime norms. -/
theorem cubicRes_reciprocity_of_coprime (π q : O) [hπ : Fact (IsPrimaryPrime π)]
    [hq : Fact (IsPrimaryPrime q)] (h : Nat.Coprime (N π) (N q)) :
    cubicRes π q = cubicRes q π := by
  have hqπ := not_dvd_natCast_of_coprime hq.out.1 h (dvd_N q)
  have hπq := not_dvd_natCast_of_coprime hπ.out.1 h.symm (dvd_N π)
  have h1 := cubicRes_N_mul_eq_one π q hqπ hπq
  have h2 := cubicRes_N_mul_eq_one q π hπq hqπ
  rw [neg_eq_neg_one_mul, cubicRes_mul hq.out.1 hq.out.2.2, cubicRes_mul hq.out.1 hq.out.2.2,
    cubicRes_neg_one hq.out.1 hq.out.2.2, one_mul] at h1
  rw [neg_eq_neg_one_mul, cubicRes_mul hπ.out.1 hπ.out.2.2, cubicRes_mul hπ.out.1 hπ.out.2.2,
    cubicRes_neg_one hπ.out.1 hπ.out.2.2, one_mul] at h2
  linear_combination cubicRes q π * h1 - cubicRes π q * h2

theorem N_eq_of_N_eq_sq {π q : O} (hπ : Prime π) (hq : Prime q) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hπℓ : π ∣ (ℓ : O)) (hqℓ : q ∣ (ℓ : O)) (hN : N π = ℓ ^ 2) : N q = N π := by
  obtain ⟨β, hβ⟩ := hπℓ
  have hNβ : N β = 1 := by
    have h := congrArg N hβ
    rw [N_natCast, N_mul, hN] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ 2) (h.symm.trans (mul_one _).symm)
  have hβu : IsUnit β := by
    rwa [N, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top] at hNβ
  rw [hβ] at hqℓ
  have hqπ : q ∣ π := (hq.dvd_or_dvd hqℓ).resolve_right
    (fun h => hq.not_isUnit (isUnit_of_dvd_unit h hβu))
  rw [N, N, Ideal.span_singleton_eq_span_singleton.mpr (hq.associated_of_dvd hπ hqπ)]

/-- Primary primes with non-coprime norms have equal norms (they lie over one prime `ℓ`). -/
theorem N_eq_of_not_coprime (π q : O) [hπ : Fact (IsPrimaryPrime π)]
    [hq : Fact (IsPrimaryPrime q)] (h : ¬ Nat.Coprime (N π) (N q)) : N π = N q := by
  obtain ⟨a, ha1, ha⟩ := N_eq_ringChar_pow π
  obtain ⟨b, hb1, hb⟩ := N_eq_ringChar_pow q
  have hℓ : ringChar (Res π) = ringChar (Res q) := by
    by_contra hne
    exact h (by rw [ha, hb]; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes ha1 hb1).mpr hne))
  rw [hℓ] at ha
  have hπℓ : π ∣ (ringChar (Res q) : O) := by rw [← hℓ]; exact dvd_ringChar π
  have hqℓ := dvd_ringChar q
  have hπ2 : N π ∣ ringChar (Res q) ^ 2 := by rw [← N_natCast]; exact N_dvd_of_dvd hπℓ
  have hq2 : N q ∣ ringChar (Res q) ^ 2 := by rw [← N_natCast]; exact N_dvd_of_dvd hqℓ
  rw [ha, Nat.pow_dvd_pow_iff_le_right hb1.one_lt] at hπ2
  rw [hb, Nat.pow_dvd_pow_iff_le_right hb1.one_lt] at hq2
  have := a.pos
  have := b.pos
  rcases (by omega : (a : ℕ) = 2 ∨ (b : ℕ) = 2 ∨ ((a : ℕ) = 1 ∧ (b : ℕ) = 1)) with
    h2 | h2 | ⟨h1, h1'⟩
  · exact (N_eq_of_N_eq_sq hπ.out.1 hq.out.1 hb1.pos hπℓ hqℓ (by rw [ha, h2])).symm
  · exact N_eq_of_N_eq_sq hq.out.1 hπ.out.1 hb1.pos hqℓ hπℓ (by rw [hb, h2])
  · rw [ha, hb, h1, h1']

/-- **Cubic reciprocity**: `(π / q)₃ = (q / π)₃` for primary primes with `N π ≠ N q`. -/
theorem cubicRes_reciprocity (π q : O) [Fact (IsPrimaryPrime π)] [Fact (IsPrimaryPrime q)]
    (h : N π ≠ N q) : cubicRes π q = cubicRes q π := by
  apply cubicRes_reciprocity_of_coprime π q
  by_contra hc
  exact h (N_eq_of_not_coprime π q hc)

/-- Split–split reciprocity: `N π = p`, `N q = r` distinct primes. -/
theorem cubicRes_reciprocity_split (π q : O) [Fact (IsPrimaryPrime π)]
    [Fact (IsPrimaryPrime q)] (hπ : (N π).Prime) (hq : (N q).Prime) (hne : N π ≠ N q) :
    cubicRes π q = cubicRes q π :=
  cubicRes_reciprocity_of_coprime π q ((Nat.coprime_primes hπ hq).mpr hne)

theorem isPrimaryPrime_neg_natCast {l : ℕ} (hl3 : l % 3 = 2) (hlO : Prime (l : O)) :
    IsPrimaryPrime (-(l : O)) := by
  refine isPrimaryPrime_iff.mpr ⟨hlO.neg, ?_⟩
  show (3 : O) ∣ -(l : O) - 1
  refine ⟨-(((l + 1) / 3 : ℕ) : O), ?_⟩
  have h : l + 1 = 3 * ((l + 1) / 3) := by omega
  have hc : (l : O) + 1 = 3 * (((l + 1) / 3 : ℕ) : O) := by exact_mod_cast h
  linear_combination -hc

/-- Split–inert reciprocity: `(π / -l)₃ = (-l / π)₃` for `N π` prime, `l ≡ 2 (mod 3)`. -/
theorem cubicRes_reciprocity_split_inert (π : O) [hπ : Fact (IsPrimaryPrime π)] {l : ℕ}
    (hl : l.Prime) (hl3 : l % 3 = 2) (hlO : Prime (l : O)) (hp : (N π).Prime) :
    cubicRes π (-(l : O)) = cubicRes (-(l : O)) π := by
  have : Fact (IsPrimaryPrime (-(l : O))) := ⟨isPrimaryPrime_neg_natCast hl3 hlO⟩
  have h3 := three_dvd_N_sub_one hπ.out.1 hπ.out.2.2
  have hne : N π ≠ l := fun h => by rw [h] at h3; omega
  apply cubicRes_reciprocity_of_coprime π (-(l : O))
  rw [N_neg, N_natCast]
  exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp hl).mpr hne)

theorem expo_aux {l e : ℕ} (hl : 2 ≤ l) (hl3 : l % 3 = 2) (he : 3 * e = l ^ 2 - 1) :
    e = (l - 1) * ((l + 1) / 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hm : k + 2 = 3 * ((k + 1 + 1) / 3) := by omega
  have hsq : (k + 1) ^ 2 - 1 = k * (k + 2) := by
    rw [Nat.sub_eq_of_eq_add]
    ring
  rw [hsq, hm, show k * (3 * ((k + 1 + 1) / 3)) =
    3 * (k * ((k + 1 + 1) / 3)) by ring] at he
  rw [Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) he

theorem one_sub_pow_sub_one {K : Type*} [Field K] {l : ℕ} [Fact l.Prime] [CharP K l]
    (hl3 : l % 3 = 2) {w : K} (hw3 : w ^ 3 = 1) (hx : 1 - w ≠ 0) :
    (1 - w) ^ (l - 1) = -w ^ 2 := by
  have hwl : w ^ l = w ^ 2 := by
    rw [show l = 3 * (l / 3) + 2 by omega, pow_add, pow_mul, hw3, one_pow, one_mul]
  have h1 : (1 - w) ^ l = 1 - w ^ l := by
    have := map_sub (frobenius K l) 1 w
    simp only [frobenius_def, one_pow] at this
    exact this
  have h3 : (1 - w) ^ (l - 1) * (1 - w) = -w ^ 2 * (1 - w) := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : l.Prime).one_le, h1, hwl]
    linear_combination -hw3
  exact mul_right_cancel₀ hx h3

/-- Inert supplement: `(1 - ω / -l)₃ = ζ₃ ^ (2 (l + 1) / 3)` for `l ≡ 2 (mod 3)`. -/
theorem cubicRes_one_sub_ω_inert {l : ℕ} (hl : l.Prime) (hl3 : l % 3 = 2)
    (hlO : Prime (l : O)) : cubicRes (1 - ω) (-(l : O)) = ζ₃ ^ (2 * ((l + 1) / 3)) := by
  have hq := isPrimaryPrime_neg_natCast hl3 hlO
  have : Fact l.Prime := ⟨hl⟩
  have : Fact (IsPrimaryPrime (-(l : O))) := ⟨hq⟩
  have h0 : ((l : ℕ) : Res (-(l : O))) = 0 := by
    rw [← map_natCast (red (-(l : O))), red_eq_zero_iff]
    exact ⟨-1, by ring⟩
  have : CharP (Res (-(l : O))) l := (CharP.charP_iff_prime_eq_zero hl).mpr h0
  have hndvd : ¬ -(l : O) ∣ 1 - ω := fun h =>
    hq.2.2 (hq.1.associated_of_dvd prime_one_sub_ω h)
  have hx0 : red (-(l : O)) (1 - ω) ≠ 0 := fun h => hndvd (red_eq_zero_iff.mp h)
  rw [map_sub, map_one] at hx0
  have key := one_sub_pow_sub_one hl3 (red_ω_cube (-(l : O))) hx0
  have he : expo (-(l : O)) = (l - 1) * ((l + 1) / 3) := by
    apply expo_aux hl.two_le hl3
    rw [three_mul_expo, ← N_eq_card, N_neg, N_natCast]
  have hm1 : (-1 : Res (-(l : O))) ^ ((l + 1) / 3) = 1 := by
    rcases hl.eq_two_or_odd with h2 | h2
    · rw [show (l + 1) / 3 = 1 by omega, pow_one]
      have h2' : ((2 : ℕ) : Res (-(l : O))) = 0 :=
        (congrArg (Nat.cast : ℕ → Res (-(l : O))) h2).symm.trans h0
      rw [Nat.cast_ofNat] at h2'
      linear_combination -h2'
    · exact (Nat.even_iff.mpr (by omega)).neg_one_pow
  apply cubicRes_eq_of_pow hq.1 hq.2.2 hndvd
  rw [he, pow_mul, pow_mul, map_sub, map_one, key, neg_pow, hm1, one_mul]

theorem ζ₃_pow_mod (k : ℕ) : ζ₃ ^ k = ζ₃ ^ (k % 3) := by
  conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, isPrimitiveRoot_ζ₃.pow_eq_one,
    one_pow, mul_one]

/-- The inert supplement depends only on `l mod 9`. -/
theorem cubicRes_one_sub_ω_inert_mod_nine {l₁ l₂ : ℕ} (h₁ : l₁.Prime) (h₂ : l₂.Prime)
    (h₁3 : l₁ % 3 = 2) (h₂3 : l₂ % 3 = 2) (h₁O : Prime (l₁ : O)) (h₂O : Prime (l₂ : O))
    (h : l₁ % 9 = l₂ % 9) : cubicRes (1 - ω) (-(l₁ : O)) = cubicRes (1 - ω) (-(l₂ : O)) := by
  rw [cubicRes_one_sub_ω_inert h₁ h₁3 h₁O, cubicRes_one_sub_ω_inert h₂ h₂3 h₂O,
    ζ₃_pow_mod (2 * ((l₁ + 1) / 3)), ζ₃_pow_mod (2 * ((l₂ + 1) / 3))]
  congr 1
  omega

end Reciprocity

end HeckeOnERH.CubicReciprocity
