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
import HeckeOnERH.CubicSupplements
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Eisenstein Quadratic Reciprocity, 2-Supplement, and Arbitrary-Conductor Quadratic Hecke Characters

Self-contained elementary formalization of quadratic reciprocity in the Eisenstein integers
`O = ℤ[ω]` (`K = ℚ(√-3)`), using only Mathlib's `jacobiSym` (zero Gauss sums / zero CFT):

1. **Quadratic-primary normalization & 2-adic Hilbert sign**:
   `IsQuadPrimary α ↔ (2 : O) ∣ α - 1` (`a` odd, `b` even for `α = a + b ω`). Every odd `α ∈ O`
   has a unique unit `ω^k` (`k ∈ Fin 3`) with `IsQuadPrimary (ω^k * α)` (`quadPrimPart α`).
   The symmetric bimultiplicative 2-adic Hilbert symbol on `IsQuadPrimary` elements is
   `hilbertSign2 α β = (-1)^(u₁ v₂ + v₁ u₂ + v₁ v₂)`, where `u = ((a-1)/2) % 2`, `v = (b/2) % 2`.
2. **Quadratic residue symbol `quadRes α π ∈ {0, 1, -1}`** for all odd primes `π` of `O`:
   - For primes of odd prime norm `N π = p` (split `p ≡ 1 mod 3` AND `1 - ω` with `p = 3`):
     `quadRes (c + d ω) (a + b ω) = J(b | p) * J(b * c - a * d | p)`.
   - For inert odd primes `p ≡ 2 (mod 3)`: `quadRes α p = J(N α | p)`.
   - **2-Supplement**: `quadRes 2 π = ZMod.χ₈ (N π)` for every odd prime `π` of `O`.
3. **Eisenstein Quadratic Reciprocity (`quadRes_reciprocity`)**:
   For all non-associated `IsQuadPrimary` primes `π, q`,
   `quadRes π q * quadRes q π = hilbertSign2 π q`, proved via the exact identity
   `b₀² r - d₀² p = D₀ (b₀ c + a d₀ - g b₀ d₀)` which collapses all odd Jacobi symbols to `+1`.
4. **Composite `quadJacobi` & Quadratic Hecke Characters**:
   - `quadHeckeChar c hc` of modulus `Ideal.span {4 * c}` for EVERY nonzero `c : O`,
   - `quadHeckeCharPrim c hc hc2 hc4` of primitive modulus `Ideal.span {c}` when `c` is unramified
     at `2` (`¬ (2 : O) ∣ c ∧ (4 : O) ∣ quadPrimPart c - 1`), with `IsInducedBy` transfer and
     exact value `ZMod.χ₈ (N c)` at `v = ⟨2⟩`.
-/

set_option autoImplicit false

namespace HeckeOnERH.QuadraticReciprocity

open Algebra Complex Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeOnERH.CubicSupplements HeckeBridge
open OAI.SevenEighths.HeckeFamily (K Character coordinateElement omega elementCoeff LFunction)
open scoped BigOperators
open Classical

noncomputable section

/-! ### Section 1: Prime `2`, `IsQuadPrimary`, `quadPrimPart`, and `hilbertSign2` -/

lemma N_two_O : N (2 : O) = 4 := by
  rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, N_natCast]
  norm_num

private lemma isUnit_ω : IsUnit ω :=
  ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩

private lemma associated_mul_left_of_isUnit {u α : O} (hu : IsUnit u) :
    Associated (u * α) α := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨v⁻¹, by simp [mul_comm, mul_assoc]⟩

private lemma dvd_of_eq_mul_isUnit {a b u : O} (h : a = b * u) (hu : IsUnit u) : a ∣ b := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨(v⁻¹ : Oˣ), by rw [h, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩

private lemma charP_of_prime_eq_zero {R : Type*} [Field R] {p : ℕ} (hp : p.Prime)
    (h0 : (p : R) = 0) : CharP R p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    by_contra hnd
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hbez : (Nat.gcdA n p : ℤ) * (n : ℤ) + (Nat.gcdB n p : ℤ) * (p : ℤ) = 1 := by
      have := Nat.gcd_eq_gcd_ab n p
      rw [hcop.gcd_eq_one] at this
      push_cast at this
      linarith
    have h1 : (1 : R) = 0 := by
      have hcast := congrArg (Int.cast (R := R)) hbez
      push_cast at hcast
      rw [hn, h0, mul_zero, mul_zero, add_zero] at hcast
      exact hcast.symm
    exact one_ne_zero h1
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, h0, zero_mul]

private lemma legendreSym_eq_jacobiSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = jacobiSym a p := by
  simp [jacobiSym, Nat.primeFactorsList_prime (Fact.out : p.Prime)]

lemma prime_two_O : Prime (2 : O) := by
  have h := prime_natCast_of_mod_three_eq_two Nat.prime_two (by norm_num)
  simpa using h

lemma two_dvd_coordinateElement_iff (a b : ℤ) :
    (2 : O) ∣ coordinateElement a b ↔ (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  rw [show (2 : O) = ((2 : ℤ) : O) by norm_num]
  exact intCast_dvd_coordinateElement_iff 2 a b

lemma four_dvd_coordinateElement_iff (a b : ℤ) :
    (4 : O) ∣ coordinateElement a b ↔ (4 : ℤ) ∣ a ∧ (4 : ℤ) ∣ b := by
  rw [show (4 : O) = ((4 : ℤ) : O) by norm_num]
  exact intCast_dvd_coordinateElement_iff 4 a b

lemma odd_N_iff_not_two_dvd (α : O) : Odd (N α) ↔ ¬ (2 : O) ∣ α := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
  rw [coordEquiv_apply, two_dvd_coordinateElement_iff]
  have hcast := N_coordinateElement_cast a b
  constructor
  · rintro ⟨k, hk⟩ ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
    have : (2 * k + 1 : ℤ) = 4 * (a' ^ 2 - a' * b' + b' ^ 2) := by
      have h1 : (N (coordinateElement (2 * a') (2 * b')) : ℤ) = 2 * k + 1 := by
        exact_mod_cast hk
      linarith [hcast]
    omega
  · intro hnd
    have h2 : ¬ ((2 : ℤ) ∣ a ^ 2 - a * b + b ^ 2) := by
      intro hd
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      obtain ⟨t, ht⟩ := hd
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hnd ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩
      · have hmod : (a ^ 2 - a * b + b ^ 2) % 2 = 1 := by
          have : a = 2 * (a / 2) := by omega
          have : b = 2 * (b / 2) + 1 := by omega
          rw [‹a = _›, ‹b = _›]; ring_nf; omega
        omega
      · have hmod : (a ^ 2 - a * b + b ^ 2) % 2 = 1 := by
          have : a = 2 * (a / 2) + 1 := by omega
          have : b = 2 * (b / 2) := by omega
          rw [‹a = _›, ‹b = _›]; ring_nf; omega
        omega
      · have hmod : (a ^ 2 - a * b + b ^ 2) % 2 = 1 := by
          have : a = 2 * (a / 2) + 1 := by omega
          have : b = 2 * (b / 2) + 1 := by omega
          rw [‹a = _›, ‹b = _›]; ring_nf; omega
        omega
    have hNmod : (N (coordinateElement a b) : ℤ) % 2 = 1 := by rw [hcast]; omega
    change Odd (N (coordinateElement a b))
    exact ⟨N (coordinateElement a b) / 2, by omega⟩

/-- An Eisenstein integer `α` is quadratic-primary if `2 ∣ α - 1` (i.e. `α = a + b ω` with
`a` odd and `b` even). -/
def IsQuadPrimary (α : O) : Prop :=
  (2 : O) ∣ α - 1

lemma isQuadPrimary_coordinateElement_iff (a b : ℤ) :
    IsQuadPrimary (coordinateElement a b) ↔ (2 : ℤ) ∣ a - 1 ∧ (2 : ℤ) ∣ b := by
  have hsub : coordinateElement a b - 1 = coordinateElement (a - 1) b := by
    rw [show (1 : O) = coordinateElement 1 0 by simp [coordinateElement], coordinateElement_sub,
      sub_zero]
  rw [IsQuadPrimary, hsub, two_dvd_coordinateElement_iff]

lemma isQuadPrimary_one : IsQuadPrimary (1 : O) := by
  rw [IsQuadPrimary, sub_self]; exact dvd_zero _

lemma isQuadPrimary_neg_iff {α : O} : IsQuadPrimary (-α) ↔ IsQuadPrimary α := by
  have heq : (-α) - 1 = -(α - 1) - 2 := by ring
  rw [IsQuadPrimary, IsQuadPrimary, heq, dvd_sub_left dvd_rfl, dvd_neg]

lemma isQuadPrimary_mul {α β : O} (hα : IsQuadPrimary α) (hβ : IsQuadPrimary β) :
    IsQuadPrimary (α * β) := by
  obtain ⟨u, hu⟩ := hα
  obtain ⟨v, hv⟩ := hβ
  refine ⟨u + v + 2 * u * v, ?_⟩
  have h1 : α = 1 + 2 * u := by linear_combination hu
  have h2 : β = 1 + 2 * v := by linear_combination hv
  rw [h1, h2]; ring

lemma not_two_dvd_of_isQuadPrimary {α : O} (hα : IsQuadPrimary α) : ¬ (2 : O) ∣ α := by
  intro h2
  have h1 : (2 : O) ∣ (1 : O) := by
    have := dvd_sub h2 hα
    simpa using this
  exact prime_two_O.not_isUnit (isUnit_of_dvd_one h1)

lemma ne_zero_of_isQuadPrimary {α : O} (hα : IsQuadPrimary α) : α ≠ 0 :=
  fun h => not_two_dvd_of_isQuadPrimary hα (by rw [h]; exact dvd_zero _)

lemma isQuadPrimary_exists_coords {α : O} (hα : IsQuadPrimary α) :
    ∃ a b : ℤ, a % 2 = 1 ∧ b % 2 = 0 ∧ α = coordinateElement a b := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
  rw [coordEquiv_apply] at hα ⊢
  obtain ⟨ha, hb⟩ := (isQuadPrimary_coordinateElement_iff a b).mp hα
  exact ⟨a, b, by omega, by omega, rfl⟩

/-- Every odd Eisenstein integer `α` has a unique `k : Fin 3` such that `ω^k * α` is
quadratic-primary. -/
lemma exists_unique_quadPrimary_pow {α : O} (h : ¬ (2 : O) ∣ α) :
    ∃! k : Fin 3, IsQuadPrimary (ω ^ (k : ℕ) * α) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
  rw [coordEquiv_apply, two_dvd_coordinateElement_iff] at h
  rw [coordEquiv_apply]
  have hω : ω = coordinateElement 0 1 := by simp [coordinateElement, omega_eq_ω]
  have hω2 : ω ^ 2 = coordinateElement (-1) (-1) := by
    have hsq : ω ^ 2 = -ω - 1 := by linear_combination ω_sq_add_ω_add_one
    rw [hsq]; simp [coordinateElement, omega_eq_ω, sub_eq_add_neg, add_comm]
  have h0 : ω ^ 0 * coordinateElement a b = coordinateElement a b := by simp
  have h1 : ω ^ 1 * coordinateElement a b = coordinateElement (-b) (a - b) := by
    rw [pow_one, hω, coordinateElement_mul]
    exact congrArg₂ coordinateElement (by ring) (by ring)
  have h2 : ω ^ 2 * coordinateElement a b = coordinateElement (-a + b) (-a) := by
    rw [hω2, coordinateElement_mul]
    exact congrArg₂ coordinateElement (by ring) (by ring)
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩ h
  · refine ⟨2, ?_, fun k hk => ?_⟩
    · dsimp only
      rw [Fin.val_two, h2, isQuadPrimary_coordinateElement_iff]; omega
    · fin_cases k
      · simp only [h0, isQuadPrimary_coordinateElement_iff] at hk; omega
      · simp only [h1, isQuadPrimary_coordinateElement_iff] at hk; omega
      · rfl
  · refine ⟨0, ?_, fun k hk => ?_⟩
    · dsimp only
      rw [Fin.val_zero, h0, isQuadPrimary_coordinateElement_iff]; omega
    · fin_cases k
      · rfl
      · simp only [h1, isQuadPrimary_coordinateElement_iff] at hk; omega
      · simp only [h2, isQuadPrimary_coordinateElement_iff] at hk; omega
  · refine ⟨1, ?_, fun k hk => ?_⟩
    · dsimp only
      rw [Fin.val_one, h1, isQuadPrimary_coordinateElement_iff]; omega
    · fin_cases k
      · simp only [h0, isQuadPrimary_coordinateElement_iff] at hk; omega
      · rfl
      · simp only [h2, isQuadPrimary_coordinateElement_iff] at hk; omega

/-- Canonical quadratic-primary associate `ω^k * α` (`k ∈ Fin 3`) of any odd `α ∈ O`. -/
def quadPrimPart (α : O) : O :=
  if h : ¬ (2 : O) ∣ α then ω ^ ((exists_unique_quadPrimary_pow h).choose : ℕ) * α else α

lemma quadPrimPart_isQuadPrimary {α : O} (h : ¬ (2 : O) ∣ α) : IsQuadPrimary (quadPrimPart α) := by
  rw [quadPrimPart, dite_eq_left h]
  exact (exists_unique_quadPrimary_pow h).choose_spec.1

lemma quadPrimPart_associated (α : O) : Associated (quadPrimPart α) α := by
  by_cases h : ¬ (2 : O) ∣ α
  · rw [quadPrimPart, dite_eq_left h]
    exact associated_mul_left_of_isUnit (isUnit_ω.pow _)
  · rw [quadPrimPart, dite_eq_right h]

lemma quadPrimPart_eq_self {α : O} (h : IsQuadPrimary α) : quadPrimPart α = α := by
  have hnd := not_two_dvd_of_isQuadPrimary h
  rw [quadPrimPart, dite_eq_left hnd]
  have hk0 : (exists_unique_quadPrimary_pow hnd).choose = 0 :=
    ((exists_unique_quadPrimary_pow hnd).choose_spec.2 0 (by simpa using h)).symm
  rw [hk0]; simp

lemma quadPrimPart_mul {α β : O} (hα : ¬ (2 : O) ∣ α) (hβ : ¬ (2 : O) ∣ β) :
    quadPrimPart (α * β) = quadPrimPart α * quadPrimPart β := by
  have hαβ : ¬ (2 : O) ∣ α * β := fun h => (prime_two_O.dvd_or_dvd h).elim hα hβ
  set k₁ := (exists_unique_quadPrimary_pow hα).choose
  set k₂ := (exists_unique_quadPrimary_pow hβ).choose
  have hp1 : IsQuadPrimary (ω ^ (k₁ : ℕ) * α) :=
    (exists_unique_quadPrimary_pow hα).choose_spec.1
  have hp2 : IsQuadPrimary (ω ^ (k₂ : ℕ) * β) :=
    (exists_unique_quadPrimary_pow hβ).choose_spec.1
  set k : Fin 3 := ⟨((k₁ : ℕ) + (k₂ : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hωk : ω ^ (k : ℕ) = ω ^ (k₁ : ℕ) * ω ^ (k₂ : ℕ) := by
    rw [← pow_add]
    have hdiv : (k₁ : ℕ) + (k₂ : ℕ) = 3 * (((k₁ : ℕ) + (k₂ : ℕ)) / 3) + (k : ℕ) :=
      (Nat.div_add_mod _ 3).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, ω_cube, one_pow, one_mul]
  have hpk : IsQuadPrimary (ω ^ (k : ℕ) * (α * β)) := by
    rw [hωk, show ω ^ (k₁ : ℕ) * ω ^ (k₂ : ℕ) * (α * β) =
      (ω ^ (k₁ : ℕ) * α) * (ω ^ (k₂ : ℕ) * β) by ring]
    exact isQuadPrimary_mul hp1 hp2
  have hkeq : (exists_unique_quadPrimary_pow hαβ).choose = k :=
    ((exists_unique_quadPrimary_pow hαβ).choose_spec.2 k hpk).symm
  rw [quadPrimPart, dite_eq_left hαβ, quadPrimPart, dite_eq_left hα, quadPrimPart, dite_eq_left hβ,
    hkeq, hωk]
  ring

/-- A quadratic-primary prime of `O = ℤ[ω]`. -/
def IsQuadPrimaryPrime (π : O) : Prop :=
  Prime π ∧ IsQuadPrimary π

lemma quadPrimPart_isQuadPrimaryPrime {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) :
    IsQuadPrimaryPrime (quadPrimPart π) :=
  ⟨(quadPrimPart_associated π).symm.prime hπ, quadPrimPart_isQuadPrimary hπ2⟩

/-- 2-adic coordinates `(u₂, v₂) ∈ {0, 1}²` for `α = a + b ω` (`a` odd, `b` even). -/
def u2 (α : O) : ℤ := (((coordEquiv.symm α).1 - 1) / 2) % 2
def v2 (α : O) : ℤ := ((coordEquiv.symm α).2 / 2) % 2

/-- Symmetric bimultiplicative 2-adic Hilbert symbol `(-1)^(u₁ v₂ + v₁ u₂ + v₁ v₂)` on
`IsQuadPrimary` elements of `O = ℤ[ω]`. -/
def hilbertSign2 (α β : O) : ℤ :=
  (-1 : ℤ) ^ (((u2 α * v2 β + v2 α * u2 β + v2 α * v2 β) % 2).toNat)

lemma u2_coordinateElement (a b : ℤ) : u2 (coordinateElement a b) = ((a - 1) / 2) % 2 := by
  simp [u2, coordEquiv_symm_coordinateElement]

lemma v2_coordinateElement (a b : ℤ) : v2 (coordinateElement a b) = (b / 2) % 2 := by
  simp [v2, coordEquiv_symm_coordinateElement]

lemma hilbertSign2_symm (α β : O) : hilbertSign2 α β = hilbertSign2 β α := by
  unfold hilbertSign2
  congr 3
  ring

private lemma hilbertSign2_intCast (m n : ℤ) : hilbertSign2 (m : O) (n : O) = 1 := by
  have hm : (m : O) = coordinateElement m 0 := by simp [coordinateElement]
  have hn : (n : O) = coordinateElement n 0 := by simp [coordinateElement]
  rw [hm, hn, hilbertSign2, u2_coordinateElement, v2_coordinateElement, u2_coordinateElement,
    v2_coordinateElement]
  norm_num

lemma hilbertSign2_sq (α β : O) : hilbertSign2 α β ^ 2 = 1 := by
  unfold hilbertSign2
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

lemma hilbertSign2_one_left (β : O) : hilbertSign2 1 β = 1 := by
  have h1 : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
  rw [hilbertSign2, h1, u2_coordinateElement, v2_coordinateElement]
  norm_num

lemma hilbertSign2_neg_one_left {β : O} (hβ : IsQuadPrimary β) :
    hilbertSign2 (-1) β = ZMod.χ₄ (N β) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := isQuadPrimary_exists_coords hβ
  have hm1 : (-1 : O) = coordinateElement (-1) 0 := by simp [coordinateElement]
  rw [hilbertSign2, hm1, u2_coordinateElement, v2_coordinateElement, u2_coordinateElement,
    v2_coordinateElement]
  have hNcast := N_coordinateElement_cast a b
  have hN4 : N (coordinateElement a b) % 4 = if (b / 2) % 2 = 0 then 1 else 3 := by
    have ha' : a = 2 * (a / 2) + 1 := by omega
    have hb' : b = 2 * (b / 2) := by omega
    have hZ : (N (coordinateElement a b) : ℤ) % 4 = if (b / 2) % 2 = 0 then 1 else 3 := by
      rw [hNcast, ha', hb']
      split_ifs with h <;> ring_nf <;> omega
    split_ifs at hZ ⊢ <;> omega
  have hvm : (b / 2) % 2 = 0 ∨ (b / 2) % 2 = 1 := by omega
  rcases hvm with h | h
  · rw [ite_eq_left h] at hN4
    rw [ZMod.χ₄_nat_one_mod_four hN4, h]
    norm_num
  · rw [ite_eq_right (by omega : ¬ (b / 2) % 2 = 0)] at hN4
    rw [ZMod.χ₄_nat_three_mod_four hN4, h]
    norm_num

private lemma neg_one_pow_int_emod_two_add (x y : ℤ) :
    (-1 : ℤ) ^ ((x % 2).toNat) * (-1 : ℤ) ^ ((y % 2).toNat) =
      (-1 : ℤ) ^ (((x + y) % 2).toNat) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [hx, hy, show (x + y) % 2 = (x % 2 + y % 2) % 2 by omega]

lemma hilbertSign2_mul_left {α₁ α₂ : O} (h₁ : IsQuadPrimary α₁) (h₂ : IsQuadPrimary α₂)
    (β : O) : hilbertSign2 (α₁ * α₂) β = hilbertSign2 α₁ β * hilbertSign2 α₂ β := by
  obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := isQuadPrimary_exists_coords h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := isQuadPrimary_exists_coords h₂
  rw [coordinateElement_mul, hilbertSign2, hilbertSign2, hilbertSign2,
    u2_coordinateElement, v2_coordinateElement, u2_coordinateElement, v2_coordinateElement,
    u2_coordinateElement, v2_coordinateElement, neg_one_pow_int_emod_two_add]
  congr 2
  have ha1' : a₁ = 2 * (a₁ / 2) + 1 := by omega
  have ha2' : a₂ = 2 * (a₂ / 2) + 1 := by omega
  have hb1' : b₁ = 2 * (b₁ / 2) := by omega
  have hb2' : b₂ = 2 * (b₂ / 2) := by omega
  have hu : ((a₁ * a₂ - b₁ * b₂ - 1) / 2) % 2 = (((a₁ - 1) / 2) % 2 + ((a₂ - 1) / 2) % 2) % 2 := by
    have h4 : a₁ * a₂ - b₁ * b₂ - 1 = 2 * (a₁ / 2 + a₂ / 2) +
        4 * ((a₁ / 2) * (a₂ / 2) - (b₁ / 2) * (b₂ / 2)) := by
      conv_lhs => rw [ha1', ha2', hb1', hb2']
      ring
    omega
  have hv : ((a₁ * b₂ + b₁ * a₂ - b₁ * b₂) / 2) % 2 = ((b₁ / 2) % 2 + (b₂ / 2) % 2) % 2 := by
    have h4 : a₁ * b₂ + b₁ * a₂ - b₁ * b₂ = 2 * (b₁ / 2 + b₂ / 2) +
        4 * ((a₁ / 2) * (b₂ / 2) + (b₁ / 2) * (a₂ / 2) - (b₁ / 2) * (b₂ / 2)) := by
      conv_lhs => rw [ha1', ha2', hb1', hb2']
      ring
    omega
  rw [hu, hv]
  set x₁ := ((a₁ - 1) / 2) % 2
  set x₂ := ((a₂ - 1) / 2) % 2
  set y₁ := (b₁ / 2) % 2
  set y₂ := (b₂ / 2) % 2
  set ub := u2 β
  set vb := v2 β
  have hx1 : x₁ = 0 ∨ x₁ = 1 := by omega
  have hx2 : x₂ = 0 ∨ x₂ = 1 := by omega
  have hy1 : y₁ = 0 ∨ y₁ = 1 := by omega
  have hy2 : y₂ = 0 ∨ y₂ = 1 := by omega
  have hub : ub = 0 ∨ ub = 1 := by unfold ub u2; omega
  have hvb : vb = 0 ∨ vb = 1 := by unfold vb v2; omega
  clear_value x₁ x₂ y₁ y₂ ub vb
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
    rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;>
    rcases hub with rfl | rfl <;> rcases hvb with rfl | rfl <;> norm_num

lemma hilbertSign2_congr_left {α₁ α₂ : O} (h₁ : IsQuadPrimary α₁) (h₂ : IsQuadPrimary α₂)
    (h : (4 : O) ∣ α₁ - α₂) (β : O) : hilbertSign2 α₁ β = hilbertSign2 α₂ β := by
  obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := isQuadPrimary_exists_coords h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := isQuadPrimary_exists_coords h₂
  rw [coordinateElement_sub, four_dvd_coordinateElement_iff] at h
  obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := h
  rw [hilbertSign2, hilbertSign2, u2_coordinateElement, v2_coordinateElement,
    u2_coordinateElement, v2_coordinateElement]
  have hu : ((a₁ - 1) / 2) % 2 = ((a₂ - 1) / 2) % 2 := by omega
  have hv : (b₁ / 2) % 2 = (b₂ / 2) % 2 := by omega
  rw [hu, hv]

lemma hilbertSign2_eq_one_of_four_dvd {α : O} (h4 : (4 : O) ∣ α - 1) (β : O) :
    hilbertSign2 α β = 1 := by
  have hα : IsQuadPrimary α := dvd_trans ⟨2, by norm_num⟩ h4
  rw [hilbertSign2_congr_left hα isQuadPrimary_one h4 β, hilbertSign2_one_left]

/-! ### Section 2: Quadratic residue symbol `quadRes` on odd primes of `O = ℤ[ω]` -/

/-- The quadratic residue symbol `(α / π)₂ ∈ {0, 1, -1}` for any odd prime `π` of `O`. -/
def quadRes (α π : O) : ℤ :=
  if Prime π ∧ ¬ (2 : O) ∣ π then
    if π ∣ α then 0
    else if (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α) ^ ((N π - 1) / 2) = 1 then 1
    else -1
  else 0

private lemma odd_pow_half_eq_one_or_neg_one {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π)
    {x : O ⧸ Ideal.span ({π} : Set O)} (hx : x ≠ 0) :
    x ^ ((N π - 1) / 2) = 1 ∨ x ^ ((N π - 1) / 2) = -1 := by
  let : (Ideal.span ({π} : Set O)).IsMaximal := isMaximal_span hπ
  let : Field (O ⧸ Ideal.span ({π} : Set O)) := Ideal.Quotient.field _
  have hodd : Odd (N π) := (odd_N_iff_not_two_dvd π).mpr hπ2
  have hsq : (x ^ ((N π - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (N π - 1) / 2 * 2 = N π - 1 := by obtain ⟨k, hk⟩ := hodd; omega
    rw [h2]
    exact pow_N_sub_one hπ hx
  have hfac : (x ^ ((N π - 1) / 2) - 1) * (x ^ ((N π - 1) / 2) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private lemma one_ne_neg_one_mod_odd_prime {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) :
    (1 : O ⧸ Ideal.span ({π} : Set O)) ≠ -1 := by
  intro h
  have h2 : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (2 : O) = 0 := by
    rw [show (2 : O) = 1 + 1 by norm_num, map_add, map_one]
    linear_combination h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  obtain ⟨u, hu⟩ := h2
  rcases prime_two_O.irreducible.isUnit_or_isUnit hu with h1 | h2'
  · exact hπ.not_isUnit h1
  · exact hπ2 (dvd_of_eq_mul_isUnit hu h2')

lemma quadRes_eq_zero_iff {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) (α : O) :
    quadRes α π = 0 ↔ π ∣ α := by
  rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩]
  split_ifs with h1 h2 <;> simp [h1]

lemma quadRes_congr {α₁ α₂ π : O} (h : π ∣ α₁ - α₂) : quadRes α₁ π = quadRes α₂ π := by
  by_cases hcond : Prime π ∧ ¬ (2 : O) ∣ π
  · rw [quadRes, ite_eq_left hcond, quadRes, ite_eq_left hcond]
    have hdvd : π ∣ α₁ ↔ π ∣ α₂ :=
      ⟨fun h1 => by simpa using dvd_sub h1 h, fun h2 => by simpa using dvd_add h h2⟩
    have hmk : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α₁ =
        Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α₂ := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h
    simp only [hdvd, hmk]
  · rw [quadRes, ite_eq_right hcond, quadRes, ite_eq_right hcond]

lemma quadRes_associated_right {π₁ π₂ : O} (hass : Associated π₁ π₂) (α : O) :
    quadRes α π₁ = quadRes α π₂ := by
  have hspan : Ideal.span ({π₁} : Set O) = Ideal.span ({π₂} : Set O) :=
    Ideal.span_singleton_eq_span_singleton.mpr hass
  have hN : N π₁ = N π₂ := by simp only [N, hspan]
  have hpr : Prime π₁ ↔ Prime π₂ := ⟨hass.prime, hass.symm.prime⟩
  have h2 : (2 : O) ∣ π₁ ↔ (2 : O) ∣ π₂ :=
    ⟨fun h => h.trans hass.dvd, fun h => h.trans hass.symm.dvd⟩
  have hdvd : π₁ ∣ α ↔ π₂ ∣ α := ⟨fun h => hass.symm.dvd.trans h, fun h => hass.dvd.trans h⟩
  unfold quadRes
  by_cases hc1 : Prime π₁ ∧ ¬ (2 : O) ∣ π₁
  · have hc2 : Prime π₂ ∧ ¬ (2 : O) ∣ π₂ := ⟨hpr.mp hc1.1, fun h => hc1.2 (h2.mpr h)⟩
    rw [ite_eq_left hc1, ite_eq_left hc2]
    by_cases hα : π₁ ∣ α
    · rw [ite_eq_left hα, ite_eq_left (hdvd.mp hα)]
    · rw [ite_eq_right hα, ite_eq_right (mt hdvd.mpr hα)]
      have heq_aux : ∀ I₁ I₂ : Ideal O, I₁ = I₂ →
          ((Ideal.Quotient.mk I₁ α) ^ ((N π₁ - 1) / 2) = 1 ↔
            (Ideal.Quotient.mk I₂ α) ^ ((N π₂ - 1) / 2) = 1) := by
        rintro I _ rfl
        rw [hN]
      have heq := heq_aux _ _ hspan
      by_cases h1 : (Ideal.Quotient.mk (Ideal.span ({π₁} : Set O)) α) ^ ((N π₁ - 1) / 2) = 1
      · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
  · have hc2 : ¬ (Prime π₂ ∧ ¬ (2 : O) ∣ π₂) :=
      fun h => hc1 ⟨hpr.mpr h.1, fun h' => h.2 (h2.mp h')⟩
    rw [ite_eq_right hc1, ite_eq_right hc2]

lemma quadRes_mul_left (α₁ α₂ π : O) : quadRes (α₁ * α₂) π = quadRes α₁ π * quadRes α₂ π := by
  by_cases hcond : Prime π ∧ ¬ (2 : O) ∣ π
  · rcases hcond with ⟨hπ, hπ2⟩
    by_cases h1 : π ∣ α₁
    · rw [(quadRes_eq_zero_iff hπ hπ2 _).mpr (dvd_mul_of_dvd_left h1 _),
        (quadRes_eq_zero_iff hπ hπ2 _).mpr h1, zero_mul]
    · by_cases h2 : π ∣ α₂
      · rw [(quadRes_eq_zero_iff hπ hπ2 _).mpr (dvd_mul_of_dvd_right h2 _),
          (quadRes_eq_zero_iff hπ hπ2 _).mpr h2, mul_zero]
      · have h12 : ¬ π ∣ α₁ * α₂ := fun h => (hπ.dvd_or_dvd h).elim h1 h2
        have hmk1 : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α₁ ≠ 0 := by
          rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hmk2 : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α₂ ≠ 0 := by
          rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hne := one_ne_neg_one_mod_odd_prime hπ hπ2
        rcases odd_pow_half_eq_one_or_neg_one hπ hπ2 hmk1 with e1 | e1 <;>
          rcases odd_pow_half_eq_one_or_neg_one hπ hπ2 hmk2 with e2 | e2
        · rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h12, map_mul, mul_pow, e1, e2, mul_one,
            ite_eq_left rfl, quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h1, ite_eq_left e1,
            quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h2, ite_eq_left e2, mul_one]
        · rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h12, map_mul, mul_pow, e1, e2, one_mul,
            ite_eq_right hne.symm, quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h1, ite_eq_left e1,
            quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h2, e2, ite_eq_right hne.symm, one_mul]
        · rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h12, map_mul, mul_pow, e1, e2, mul_one,
            ite_eq_right hne.symm, quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h1, e1,
            ite_eq_right hne.symm, quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h2, ite_eq_left e2,
            mul_one]
        · rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h12, map_mul, mul_pow, e1, e2,
            neg_mul_neg, mul_one, ite_eq_left rfl, quadRes, ite_eq_left ⟨hπ, hπ2⟩,
            ite_eq_right h1, e1, ite_eq_right hne.symm, quadRes, ite_eq_left ⟨hπ, hπ2⟩,
            ite_eq_right h2, e2, ite_eq_right hne.symm, neg_mul_neg, mul_one]
  · simp [quadRes, hcond]

lemma quadRes_one {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) : quadRes 1 π = 1 := by
  have h1 : ¬ π ∣ 1 := fun h => hπ.not_isUnit (isUnit_of_dvd_one h)
  simp [quadRes, hπ, hπ2, h1]

lemma quadRes_sq_of_not_dvd {π α : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) (h : ¬ π ∣ α) :
    quadRes α π ^ 2 = 1 := by
  rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h]
  split_ifs <;> norm_num

lemma quadRes_pow_two_of_not_dvd {π α : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) (h : ¬ π ∣ α) :
    quadRes (α ^ 2) π = 1 := by
  rw [sq, quadRes_mul_left, ← sq, quadRes_sq_of_not_dvd hπ hπ2 h]

lemma quadRes_ω {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) : quadRes ω π = 1 := by
  have hω : ω = (ω ^ 2) ^ 2 := by linear_combination -ω * ω_cube
  rw [hω]
  exact quadRes_pow_two_of_not_dvd hπ hπ2 (fun h => not_dvd_ω hπ (hπ.dvd_of_dvd_pow h))

lemma quadRes_neg_one {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) :
    quadRes (-1) π = ZMod.χ₄ (N π) := by
  have h1 : ¬ π ∣ (-1 : O) := fun h => hπ.not_isUnit (isUnit_of_dvd_unit h isUnit_one.neg)
  have hodd : Odd (N π) := (odd_N_iff_not_two_dvd π).mpr hπ2
  have hne := one_ne_neg_one_mod_odd_prime hπ hπ2
  rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h1, map_neg, map_one,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hodd)]
  have hdiv : (N π - 1) / 2 = N π / 2 := by obtain ⟨k, hk⟩ := hodd; omega
  rw [hdiv]
  rcases Nat.even_or_odd (N π / 2) with he | ho
  · rw [he.neg_one_pow, he.neg_one_pow, ite_eq_left rfl]
  · rw [ho.neg_one_pow, ho.neg_one_pow, ite_eq_right hne.symm]

lemma quadRes_eq_one_iff_exists_sq {π α : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π)
    (h : ¬ π ∣ α) :
    quadRes α π = 1 ↔ ∃ r : O, Ideal.Quotient.mk (Ideal.span ({π} : Set O)) r ^ 2 =
      Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α := by
  let : (Ideal.span ({π} : Set O)).IsMaximal := isMaximal_span hπ
  let : Field (O ⧸ Ideal.span ({π} : Set O)) := Ideal.Quotient.field _
  have : Finite (O ⧸ Ideal.span ({π} : Set O)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero)
  let : Fintype (O ⧸ Ideal.span ({π} : Set O)) := Fintype.ofFinite _
  have hodd : Odd (N π) := (odd_N_iff_not_two_dvd π).mpr hπ2
  have h2 : 2 * ((N π - 1) / 2) = N π - 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have hmk_ne : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hq : quadRes α π = 1 ↔
      (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) α) ^ ((N π - 1) / 2) = 1 := by
    rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right h]
    split_ifs with hp <;> simp [hp]
  rw [hq]
  constructor
  · intro hpow1
    let u : (O ⧸ Ideal.span ({π} : Set O))ˣ := Units.mk0 _ hmk_ne
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (O ⧸ Ideal.span ({π} : Set O))ˣ)
    have hord : orderOf g = 2 * ((N π - 1) / 2) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hcard : Fintype.card (O ⧸ Ideal.span ({π} : Set O)) = N π := by
        rw [← Nat.card_eq_fintype_card, N, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rw [hcard, h2]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hgk : g ^ (k * (((N π - 1) / 2 : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hk]
      apply Units.ext
      rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]
      exact hpow1
    have hord_dvd : (orderOf g : ℤ) ∣ k * (((N π - 1) / 2 : ℕ) : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hgk
    rw [hord] at hord_dvd
    have hhalf_pos : 0 < (N π - 1) / 2 := by have := orderOf_pos g; omega
    have h2k : (2 : ℤ) ∣ k := by
      obtain ⟨t, ht⟩ := hord_dvd
      refine ⟨t, ?_⟩
      have hne : (((N π - 1) / 2 : ℕ) : ℤ) ≠ 0 := by omega
      rw [Nat.cast_mul, Nat.cast_ofNat] at ht
      exact mul_right_cancel₀ hne (by linarith)
    obtain ⟨m, rfl⟩ := h2k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      ((g ^ m : (O ⧸ Ideal.span ({π} : Set O))ˣ) : O ⧸ Ideal.span ({π} : Set O))
    refine ⟨r, ?_⟩
    have hsq : ((g ^ m : (O ⧸ Ideal.span ({π} : Set O))ˣ) : O ⧸ Ideal.span ({π} : Set O)) ^ 2 =
        (u : _) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_ofNat, hk]
    simpa [u, hr] using hsq
  · rintro ⟨r, hr⟩
    have hr0 : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) r ≠ 0 := fun h0 =>
      hmk_ne (by rw [← hr, h0, zero_pow (by norm_num)])
    rw [← hr, ← pow_mul, h2]
    exact pow_N_sub_one hπ hr0

/-! ### Section 3: Evaluation on prime-norm and inert primes, classification, and 2-supplement -/

/-- For any odd prime `π` with prime norm `p = N π`, `quadRes (k : O) π = J(k | p)`. -/
theorem quadRes_intCast_of_prime_N {π : O} (hπ : Prime π) (hp : Nat.Prime (N π))
    (hp2 : N π ≠ 2) (k : ℤ) : quadRes (k : O) π = jacobiSym k (N π) := by
  have : Fact (N π).Prime := ⟨hp⟩
  let : (Ideal.span ({π} : Set O)).IsMaximal := isMaximal_span hπ
  let : Field (O ⧸ Ideal.span ({π} : Set O)) := Ideal.Quotient.field _
  have hodd : Odd (N π) := hp.odd_of_ne_two hp2
  have hπ2 : ¬ (2 : O) ∣ π := (odd_N_iff_not_two_dvd π).mp hodd
  have hNp_mem : ((N π : ℕ) : O) ∈ Ideal.span ({π} : Set O) := by
    rw [Ideal.mem_span_singleton]
    obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective π
    rw [coordEquiv_apply]
    refine ⟨conjO (coordinateElement a b), ?_⟩
    rw [mul_conjO_coordinateElement]
    have hN : (N (coordinateElement a b) : ℤ) = normForm (a, b) := by
      rw [N_coordinateElement_cast]; simp [normForm]
    rw [← hN]; exact (Int.cast_natCast _).symm
  have hNp0 : ((N π : ℕ) : O ⧸ Ideal.span ({π} : Set O)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span ({π} : Set O))),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hNp_mem
  have : CharP (O ⧸ Ideal.span ({π} : Set O)) (N π) := charP_of_prime_eq_zero hp hNp0
  let φ : ZMod (N π) →+* O ⧸ Ideal.span ({π} : Set O) := ZMod.castHom dvd_rfl _
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_int : ∀ m : ℤ,
      φ (m : ZMod (N π)) = Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (m : O) :=
    fun m => by rw [map_intCast, map_intCast]
  rw [← legendreSym_eq_jacobiSym (N π) k]
  by_cases hpk : ((N π : ℕ) : ℤ) ∣ k
  · have hπk : π ∣ (k : O) := by
      obtain ⟨t, rfl⟩ := hpk
      rw [Int.cast_mul, Int.cast_natCast]
      exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hNp_mem) _
    rw [(quadRes_eq_zero_iff hπ hπ2 _).mpr hπk]
    have hz : (k : ZMod (N π)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k (N π)).mpr hpk
    rw [(legendreSym.eq_zero_iff (N π) k).mpr hz]
  · have hz : (k : ZMod (N π)) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hπk : ¬ π ∣ (k : O) := by
      intro hd
      have h0 : φ (k : ZMod (N π)) = 0 := by
        rw [hφ_int, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hd
      exact hz (hφ_inj (by rwa [map_zero]))
    have hdiv : (N π - 1) / 2 = N π / 2 := by obtain ⟨m, hm⟩ := hodd; omega
    have hpow := legendreSym.eq_pow (N π) k
    rw [quadRes, ite_eq_left ⟨hπ, hπ2⟩, ite_eq_right hπk, hdiv]
    rcases legendreSym.eq_one_or_neg_one (N π) hz with h1 | hm1
    · rw [h1] at hpow ⊢
      have hmk1 : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (k : O) ^ (N π / 2) = 1 := by
        rw [← hφ_int, ← map_pow, ← hpow, Int.cast_one, map_one]
      rw [ite_eq_left hmk1]
    · rw [hm1] at hpow ⊢
      have hmk_neg : Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (k : O) ^ (N π / 2) = -1 := by
        rw [← hφ_int, ← map_pow, ← hpow, Int.cast_neg, Int.cast_one, map_neg, map_one]
      rw [hmk_neg, ite_eq_right (one_ne_neg_one_mod_odd_prime hπ hπ2).symm]

/-- **Split / prime-norm formula**: for `π = a + b ω` with odd prime norm `p = N π`,
`p ∤ b` and `quadRes (c + d ω) π = J(b | p) * J(b * c - a * d | p)`. -/
theorem quadRes_of_prime_N {a b c d : ℤ} (hπ : Prime (coordinateElement a b))
    (hp : Nat.Prime (N (coordinateElement a b))) (hp2 : N (coordinateElement a b) ≠ 2) :
    ¬ ((N (coordinateElement a b) : ℕ) : ℤ) ∣ b ∧
    quadRes (coordinateElement c d) (coordinateElement a b) =
      jacobiSym b (N (coordinateElement a b)) *
        jacobiSym (b * c - a * d) (N (coordinateElement a b)) := by
  set π := coordinateElement a b
  set p := N π
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hπ2 : ¬ (2 : O) ∣ π := (odd_N_iff_not_two_dvd π).mp hodd
  have hpb : ¬ ((p : ℕ) : ℤ) ∣ b := by
    intro hdiv
    have hpa2 : ((p : ℕ) : ℤ) ∣ a ^ 2 := by
      have hcast := N_coordinateElement_cast a b
      have h1 : a ^ 2 = (p : ℤ) + b * (a - b) := by linarith [hcast]
      rw [h1]
      exact dvd_add dvd_rfl (dvd_mul_of_dvd_left hdiv _)
    have hpa : ((p : ℕ) : ℤ) ∣ a := by
      have hnat : p ∣ a.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        simpa [sq_abs] using hpa2
      exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hnat)
    obtain ⟨ka, hka⟩ := hpa
    obtain ⟨kb, hkb⟩ := hdiv
    have hcast := N_coordinateElement_cast a b
    conv_rhs at hcast => rw [hka, hkb]
    have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
      refine ⟨ka ^ 2 - ka * kb + kb ^ 2, ?_⟩
      push_cast
      linarith [hcast]
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (Int.ofNat_dvd.mp hp2_dvd)
    nlinarith [hp.two_le]
  refine ⟨hpb, ?_⟩
  have hcongr : π ∣ (b : O) * coordinateElement c d - ((b * c - a * d : ℤ) : O) := by
    refine ⟨(d : O), ?_⟩
    simp only [π, coordinateElement, Int.cast_sub, Int.cast_mul]
    ring
  have hmul : quadRes (b : O) π * quadRes (coordinateElement c d) π =
      quadRes ((b * c - a * d : ℤ) : O) π := by
    rw [← quadRes_mul_left, quadRes_congr hcongr]
  rw [quadRes_intCast_of_prime_N hπ hp hp2 b,
    quadRes_intCast_of_prime_N hπ hp hp2 (b * c - a * d)] at hmul
  have hcop : b.gcd p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hnd : ¬ p ∣ b.natAbs := fun h => hpb (Int.natCast_dvd.mpr h)
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hsq : jacobiSym b p ^ 2 = 1 := jacobiSym.sq_one hcop
  calc quadRes (coordinateElement c d) π
      = jacobiSym b p ^ 2 * quadRes (coordinateElement c d) π := by rw [hsq, one_mul]
    _ = jacobiSym b p * (jacobiSym b p * quadRes (coordinateElement c d) π) := by ring
    _ = jacobiSym b p * jacobiSym (b * c - a * d) p := by rw [hmul]

/-- **Inert odd prime formula**: for every odd rational prime `p ≡ 2 (mod 3)`,
`quadRes α (p : O) = J(N α | p)`. -/
theorem quadRes_inert {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (α : O) :
    quadRes α (p : O) = jacobiSym (N α : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpO : Prime (p : O) := prime_natCast_of_mod_three_eq_two hp hp3
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpN : N (p : O) = p ^ 2 := N_natCast p
  have hp_not2 : ¬ (2 : O) ∣ (p : O) := (odd_N_iff_not_two_dvd (p : O)).mp (by
    rw [hpN]; exact hodd.pow)
  let : (Ideal.span ({(p : O)} : Set O)).IsMaximal := isMaximal_span hpO
  let : Field (O ⧸ Ideal.span ({(p : O)} : Set O)) := Ideal.Quotient.field _
  set mkp := Ideal.Quotient.mk (Ideal.span ({(p : O)} : Set O))
  have hp0 : ((p : ℕ) : O ⧸ Ideal.span ({(p : O)} : Set O)) = 0 := by
    rw [← map_natCast mkp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have : CharP (O ⧸ Ideal.span ({(p : O)} : Set O)) p :=
    charP_of_prime_eq_zero hp hp0
  -- Frobenius on `O / (p)`: `(mkp α)^p = mkp (conjO α)` since `p % 3 = 2`!
  have hω_frob : (mkp ω) ^ p = mkp (conjO ω) := by
    have hdiv : p = 3 * (p / 3) + 2 := by omega
    have hconj_ω : conjO ω = ω ^ 2 := by
      have h1 : ω = coordinateElement 0 1 := by simp [coordinateElement, omega_eq_ω]
      have h2 : ω ^ 2 = coordinateElement (-1) (-1) := by
        have hsq : ω ^ 2 = -ω - 1 := by linear_combination ω_sq_add_ω_add_one
        rw [hsq]; simp [coordinateElement, omega_eq_ω, sub_eq_add_neg, add_comm]
      conv_lhs => rw [h1, conjO_coordinateElement]
      rw [h2]
      exact congrArg₂ coordinateElement (by norm_num) (by norm_num)
    rw [hconj_ω, show (mkp ω) ^ p = (mkp ω) ^ (3 * (p / 3) + 2) by congr 1,
      pow_add, pow_mul, ← map_pow, ω_cube, map_one, one_pow, one_mul, map_pow]
  have hfrob : (mkp α) ^ p = mkp (conjO α) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
    rw [coordEquiv_apply, conjO_coordinateElement]
    have hmk_coord : ∀ x y : ℤ, mkp (coordinateElement x y) = (x : _) + (y : _) * mkp ω :=
      fun x y => by simp [coordinateElement, omega_eq_ω]
    rw [hmk_coord, add_pow_char, mul_pow, hω_frob]
    have hza : ((a : O ⧸ Ideal.span ({(p : O)} : Set O))) ^ p = (a : _) := by
      have hφ : ZMod.castHom dvd_rfl (O ⧸ Ideal.span ({(p : O)} : Set O)) (a : ZMod p) = (a : _) :=
        map_intCast _ a
      rw [← hφ, ← map_pow, ZMod.pow_card]
    have hzb : ((b : O ⧸ Ideal.span ({(p : O)} : Set O))) ^ p = (b : _) := by
      have hφ : ZMod.castHom dvd_rfl (O ⧸ Ideal.span ({(p : O)} : Set O)) (b : ZMod p) = (b : _) :=
        map_intCast _ b
      rw [← hφ, ← map_pow, ZMod.pow_card]
    rw [hza, hzb]
    have hω_conj : mkp (conjO ω) = -1 - mkp ω := by
      have h1 : conjO ω = -1 - ω := by
        have h1' : ω = coordinateElement 0 1 := by simp [coordinateElement, omega_eq_ω]
        rw [h1', conjO_coordinateElement]
        simp [coordinateElement, omega_eq_ω, sub_eq_add_neg]
      rw [h1, map_sub, map_neg, map_one]
    rw [hω_conj, hmk_coord]
    push_cast
    ring
  -- `mkp α ^ ((p^2 - 1)/2) = mkp (N α) ^ (p / 2)`
  have hpow_eq : (mkp α) ^ ((N (p : O) - 1) / 2) = (mkp ((N α : ℕ) : O)) ^ (p / 2) := by
    have hmul_conj : α * conjO α = ((N α : ℕ) : O) := by
      obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
      rw [coordEquiv_apply, mul_conjO_coordinateElement]
      have hN : (N (coordinateElement a b) : ℤ) = normForm (a, b) := by
        rw [N_coordinateElement_cast]; simp [normForm]
      rw [← hN]; exact (Int.cast_natCast _).symm
    have hexp : (N (p : O) - 1) / 2 = (p + 1) * (p / 2) := by
      rw [hpN]
      obtain ⟨k, hk⟩ := hodd
      have h1 : ((2 * k + 1) ^ 2 - 1) / 2 = (2 * k + 2) * k := by
        have hsq : (2 * k + 1) ^ 2 = 2 * ((2 * k + 2) * k) + 1 := by ring
        omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [hk, h1, h2]
    rw [hexp, pow_mul, pow_add, pow_one, hfrob, ← map_mul, mul_comm (conjO α) α, hmul_conj]
  -- Compare with `legendreSym p (N α)`
  rw [← legendreSym_eq_jacobiSym p (N α : ℤ)]
  let φ : ZMod p →+* O ⧸ Ideal.span ({(p : O)} : Set O) := ZMod.castHom dvd_rfl _
  have hφ_nat : ∀ n : ℕ, φ (n : ZMod p) = mkp (n : O) := fun n => by rw [map_natCast, map_natCast]
  by_cases hpdvd : p ∣ N α
  · have hpα : (p : O) ∣ α := by
      have hmul_conj : (p : O) ∣ α * conjO α := by
        obtain ⟨k, hk⟩ := hpdvd
        have hmc : α * conjO α = ((N α : ℕ) : O) := by
          obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
          rw [coordEquiv_apply, mul_conjO_coordinateElement]
          have hN : (N (coordinateElement a b) : ℤ) = normForm (a, b) := by
            rw [N_coordinateElement_cast]; simp [normForm]
          rw [← hN]; exact (Int.cast_natCast _).symm
        rw [hmc, hk, Nat.cast_mul]; exact dvd_mul_right _ _
      rcases hpO.dvd_or_dvd hmul_conj with h | h
      · exact h
      · obtain ⟨w, hw⟩ := h
        refine ⟨conjO w, ?_⟩
        have hconj_eq := congrArg conjO hw
        have hconj_conj : ∀ z : O, conjO (conjO z) = z := fun z => by
          obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective z
          rw [coordEquiv_apply, conjO_coordinateElement, conjO_coordinateElement]
          exact congrArg₂ coordinateElement (by ring) (by ring)
        have hconj_mul : ∀ x y : O, conjO (x * y) = conjO x * conjO y := fun x y => by
          obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective x
          obtain ⟨⟨c, d⟩, rfl⟩ := coordEquiv.surjective y
          simp only [coordEquiv_apply, coordinateElement_mul, conjO_coordinateElement]
          exact congrArg₂ coordinateElement (by ring) (by ring)
        have hconj_nat : conjO (p : O) = (p : O) := by
          rw [show (p : O) = coordinateElement (p : ℤ) 0 by simp [coordinateElement],
            conjO_coordinateElement]
          exact congrArg₂ coordinateElement (by ring) (by ring)
        rw [hconj_conj, hconj_mul, hconj_nat] at hconj_eq
        exact hconj_eq
    rw [(quadRes_eq_zero_iff hpO hp_not2 _).mpr hpα]
    have hz : ((N α : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.ofNat_dvd.mpr hpdvd
    rw [(legendreSym.eq_zero_iff p (N α : ℤ)).mpr hz]
  · have hpα : ¬ (p : O) ∣ α := fun h => by
      have hN := N_dvd_of_dvd h
      rw [hpN] at hN
      exact hpdvd (dvd_trans (dvd_pow_self p (by norm_num)) hN)
    have hz : ((N α : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact fun h => hpdvd (Int.ofNat_dvd.mp h)
    have hpow := legendreSym.eq_pow p (N α : ℤ)
    rw [quadRes, ite_eq_left ⟨hpO, hp_not2⟩, ite_eq_right hpα, hpow_eq]
    rcases legendreSym.eq_one_or_neg_one p hz with h1 | hm1
    · rw [h1] at hpow ⊢
      have hmk1 : mkp ((N α : ℕ) : O) ^ (p / 2) = 1 := by
        rw [← hφ_nat, ← map_pow]
        have hpow' : ((N α : ZMod p)) ^ (p / 2) = 1 := by simpa using hpow.symm
        rw [hpow', map_one]
      rw [ite_eq_left hmk1]
    · rw [hm1] at hpow ⊢
      have hmk_neg : mkp ((N α : ℕ) : O) ^ (p / 2) = -1 := by
        rw [← hφ_nat, ← map_pow]
        have hpow' : ((N α : ZMod p)) ^ (p / 2) = -1 := by simpa using hpow.symm
        rw [hpow', map_neg, map_one]
      rw [hmk_neg, ite_eq_right (one_ne_neg_one_mod_odd_prime hpO hp_not2).symm]

/-- **Classification of odd primes of `O = ℤ[ω]`**: every odd prime `π` either has odd prime norm
`p = N π` (split prime or `1 - ω`), OR is associated to a rational inert odd prime `p ≡ 2 mod 3`. -/
theorem odd_prime_cases {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) :
    (Nat.Prime (N π) ∧ N π ≠ 2) ∨
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 ∧ Associated π (p : O) := by
  have hNgt : 1 < N π := by
    have hpos := N_pos hπ.ne_zero
    have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
    omega
  set p := (N π).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N π := Nat.minFac_dvd (N π)
  have hodd : Odd (N π) := (odd_N_iff_not_two_dvd π).mpr hπ2
  have hp2 : p ≠ 2 := fun h2 => by
    rw [h2] at hp_dvd
    obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := hp_dvd; omega
  have hπp : π ∣ (p : O) := by
    have hmc : π * conjO π = ((N π : ℕ) : O) := by
      obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective π
      rw [coordEquiv_apply, mul_conjO_coordinateElement]
      have hN : (N (coordinateElement a b) : ℤ) = normForm (a, b) := by
        rw [N_coordinateElement_cast]; simp [normForm]
      rw [← hN]; exact (Int.cast_natCast _).symm
    have hex : ∃ r : ℕ, r.Prime ∧ π ∣ (r : O) := by
      have hπN : π ∣ ((N π : ℕ) : O) := ⟨conjO π, hmc.symm⟩
      have haux : ∀ n : ℕ, 0 < n → π ∣ (n : O) → ∃ r : ℕ, r.Prime ∧ π ∣ (r : O) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn hπn
          by_cases hn1 : n = 1
          · subst hn1; simp only [Nat.cast_one] at hπn
            exact absurd (isUnit_of_dvd_one hπn) hπ.not_isUnit
          · set r := n.minFac
            have hr : r.Prime := Nat.minFac_prime hn1
            obtain ⟨s, hs⟩ := Nat.minFac_dvd n
            have hs_pos : 0 < s := by
              rcases Nat.eq_zero_or_pos s with rfl | hsp
              · simp at hs; omega
              · exact hsp
            have hs_lt : s < n := by nlinarith [hr.two_le]
            rw [hs, Nat.cast_mul] at hπn
            rcases hπ.dvd_or_dvd hπn with hπr | hπs
            · exact ⟨r, hr, hπr⟩
            · exact ih s hs_lt hs_pos hπs
      exact haux (N π) (N_pos hπ.ne_zero) hπN
    obtain ⟨r, hr, hπr⟩ := hex
    have hN_dvd_r2 : N π ∣ r ^ 2 := by
      have := N_dvd_of_dvd hπr; rwa [N_natCast] at this
    have hr_eq_p : r = p := by
      have hpow := (Nat.dvd_prime_pow hr).mp hN_dvd_r2
      rcases hpow with ⟨k, hk2, hNk⟩
      have hp_dvd_rk : p ∣ r ^ k := by rwa [← hNk]
      have hp_dvd_r : p ∣ r := hp.dvd_of_dvd_pow hp_dvd_rk
      exact ((Nat.dvd_prime hr).mp hp_dvd_r).resolve_left hp.ne_one |>.symm
    rwa [← hr_eq_p]
  have hN_dvd_p2 : N π ∣ p ^ 2 := by have := N_dvd_of_dvd hπp; rwa [N_natCast] at this
  rcases (Nat.dvd_prime_pow hp).mp hN_dvd_p2 with ⟨k, hk2, hNk⟩
  have hk_cases : k = 1 ∨ k = 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hNk; omega
    omega
  rcases hk_cases with rfl | rfl
  · left
    rw [pow_one] at hNk
    exact ⟨hNk ▸ hp, hNk ▸ hp2⟩
  · right
    obtain ⟨u, hu⟩ := hπp
    have hNu : N u = 1 := by
      have := congrArg N hu
      rw [N_natCast, N_mul, hNk] at this
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have hu_unit : IsUnit u := (isUnit_iff_N_eq_one u).mpr hNu
    have hass : Associated π (p : O) := ⟨hu_unit.unit, hu.symm⟩
    have hpO : Prime (p : O) := hass.prime hπ
    have hp3_ne0 : p % 3 ≠ 0 := by
      intro h0
      have hp3 : p = 3 := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left
        (by norm_num) |>.symm
      rw [hp3] at hpO
      have h3eq : (3 : O) = (1 - ω) ^ 2 * (-ω ^ 2) := by
        have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
        rw [hsq]; linear_combination -3 * ω_cube
      rw [show ((3 : ℕ) : O) = (3 : O) by norm_num, h3eq] at hpO
      rcases hpO.irreducible.isUnit_or_isUnit (show (1 - ω) ^ 2 * (-ω ^ 2) =
          (1 - ω) * ((1 - ω) * (-ω ^ 2)) by ring) with h1 | h2
      · exact prime_one_sub_ω.not_isUnit h1
      · exact prime_one_sub_ω.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right _ _) h2)
    have hp3_ne1 : p % 3 ≠ 1 := by
      intro h1
      have : Fact p.Prime := ⟨hp⟩
      have hleg : legendreSym p (-3) = 1 := by
        have h3ne : p ≠ 3 := by omega
        have hrec := legendreSym.quadratic_reciprocity hp2 (by norm_num : (3 : ℕ) ≠ 2) h3ne
        have hmod : legendreSym 3 p = 1 := by
          rw [legendreSym.mod 3 (p : ℤ), Nat.cast_ofNat, show (p : ℤ) % 3 = 1 by omega]
          exact legendreSym.at_one 3
        have hneg := legendreSym.at_neg_one hp2
        have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
          rw [show (-3 : ℤ) = -1 * 3 by norm_num, legendreSym.mul]
        rw [hmul, hneg]
        have h3div : (3 : ℕ) / 2 = 1 := rfl
        rw [h3div, mul_one, hmod, one_mul, Nat.cast_ofNat] at hrec
        have hrec' : legendreSym p 3 = ZMod.χ₄ p := by
          rw [hrec, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (hp.odd_of_ne_two hp2))]
        rw [hrec']
        have h4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2; omega
        rcases h4 with h4 | h4
        · rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
        · rw [ZMod.χ₄_nat_three_mod_four h4]; norm_num
      obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p (by
        intro hz
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
        have h3p : p ∣ 3 := Int.ofNat_dvd.mp (by simpa using dvd_neg.mp hz)
        have := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3p).resolve_left hp.ne_one
        omega)).mp hleg
      obtain ⟨t, ht⟩ : ∃ t : ℤ, ((2 * t + 1 : ℤ) : ZMod p) = r := by
        obtain ⟨y, hy⟩ := ZMod.intCast_surjective ((r - 1) * (2 : ZMod p)⁻¹)
        refine ⟨y, ?_⟩
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
          exact hp2 (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hp.ne_one)
        push_cast
        rw [hy]
        field_simp [h2ne]
        ring
      have hquad_zmod : ((t ^ 2 + t + 1 : ℤ) : ZMod p) = 0 := by
        have h4ne : (4 : ZMod p) ≠ 0 := by
          intro h40
          have : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h40)
          have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using this)
          exact hp2 (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hp.ne_one)
        have h4mul : (4 : ZMod p) * ((t ^ 2 + t + 1 : ℤ) : ZMod p) = 0 := by
          have h1' : ((2 * t + 1 : ℤ) : ZMod p) ^ 2 = ((-3 : ℤ) : ZMod p) := by
            rw [ht, sq, ← hr]
          push_cast at h1' ⊢
          linear_combination h1'
        exact (mul_eq_zero.mp h4mul).resolve_left h4ne
      have hquad : ((p : ℕ) : ℤ) ∣ t ^ 2 + t + 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hquad_zmod
      have hdvd_prod : (p : O) ∣ (ω - (t : O)) * (ω ^ 2 - (t : O)) := by
        have hfac : (ω - (t : O)) * (ω ^ 2 - (t : O)) = ((t ^ 2 + t + 1 : ℤ) : O) := by
          push_cast
          linear_combination -(t : O) * ω_sq_add_ω_add_one + ω_cube
        rw [hfac]
        obtain ⟨m, hm⟩ := hquad
        exact ⟨(m : O), by rw [hm, Int.cast_mul, Int.cast_natCast]⟩
      rcases hpO.dvd_or_dvd hdvd_prod with h1' | h2'
      · have h1c : ω - (t : O) = coordinateElement (-t) 1 := by
          simp [coordinateElement, omega_eq_ω, sub_eq_add_neg, add_comm]
        rw [h1c, show (p : O) = ((p : ℤ) : O) by norm_num, intCast_dvd_coordinateElement_iff] at h1'
        have hp1 : p ∣ 1 := Int.ofNat_dvd.mp h1'.2
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      · have h2c : ω ^ 2 - (t : O) = coordinateElement (-t - 1) (-1) := by
          have hsq : ω ^ 2 = -ω - 1 := by linear_combination ω_sq_add_ω_add_one
          rw [hsq]; simp [coordinateElement, omega_eq_ω, sub_eq_add_neg]; ring
        rw [h2c, show (p : O) = ((p : ℤ) : O) by norm_num, intCast_dvd_coordinateElement_iff] at h2'
        have hp1 : p ∣ 1 := Int.ofNat_dvd.mp (dvd_neg.mp h2'.2)
        exact hp.ne_one (Nat.dvd_one.mp hp1)
    exact ⟨p, hp, by omega, hp2, hass⟩

/-- **2-Supplement in `O = ℤ[ω]`**: for EVERY odd prime `π` of `O`,
`quadRes 2 π = ZMod.χ₈ (N π)`. -/
theorem quadRes_two {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) :
    quadRes 2 π = ZMod.χ₈ (N π) := by
  rcases odd_prime_cases hπ hπ2 with ⟨hp, hp2⟩ | ⟨p, hp, hp3, hp2, hass⟩
  · have hodd : Odd (N π) := hp.odd_of_ne_two hp2
    rw [show (2 : O) = ((2 : ℤ) : O) by norm_num, quadRes_intCast_of_prime_N hπ hp hp2 2,
      jacobiSym.at_two hodd]
  · have hN : N π = p ^ 2 := by
      rw [show N π = N (p : O) by simp only [N, Ideal.span_singleton_eq_span_singleton.mpr hass],
        N_natCast]
    rw [quadRes_associated_right hass, quadRes_inert hp hp3 hp2, N_two_O, hN]
    have h4 : jacobiSym (4 : ℤ) p = 1 := jacobiSym.at_four (hp.odd_of_ne_two hp2)
    rw [show ((4 : ℕ) : ℤ) = 4 by norm_num, h4]
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
    have hsq8 : p ^ 2 % 8 = 1 := by
      rcases hp8 with h | h | h | h <;>
        (have : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm;
         rw [this, h]; ring_nf; omega)
    rw [ZMod.χ₈_nat_mod_eight, hsq8]
    rfl

/-! ### Section 4: Eisenstein Quadratic Reciprocity (`quadRes_reciprocity`) -/

/-- Odd-integer Jacobi reciprocity helper: for odd `x : ℤ` and odd `n : ℕ`,
`J(x | n) = (if x % 4 = 3 ∧ n % 4 = 3 then -1 else 1) * J(n | x.natAbs)`. -/
private lemma jacobiSym_odd_int_eq {x : ℤ} {n : ℕ} (hx : x % 2 = 1) (hn : n % 2 = 1) :
    jacobiSym x n = (if x % 4 = 3 ∧ n % 4 = 3 then -1 else 1) * jacobiSym (n : ℤ) x.natAbs := by
  have hodd_n : Odd n := Nat.odd_iff.mpr hn
  have hodd_x : x.natAbs % 2 = 1 := by omega
  have hrec := jacobiSym.quadratic_reciprocity_if hodd_x hn
  by_cases hneg : x < 0
  · have hx_eq : x = -1 * (x.natAbs : ℤ) := by omega
    conv_lhs => rw [hx_eq]
    rw [jacobiSym.mul_left, jacobiSym.at_neg_one hodd_n, ← hrec]
    have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
    have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hx4 with hx4 | hx4 <;> rcases hn4 with hn4 | hn4
    · have hna : x.natAbs % 4 = 3 := by omega
      rw [ZMod.χ₄_nat_one_mod_four hn4]
      simp [hx4, hn4, hna]
    · have hna : x.natAbs % 4 = 3 := by omega
      rw [ZMod.χ₄_nat_three_mod_four hn4]
      simp [hx4, hn4, hna]
    · have hna : x.natAbs % 4 = 1 := by omega
      rw [ZMod.χ₄_nat_one_mod_four hn4]
      simp [hx4, hn4, hna]
    · have hna : x.natAbs % 4 = 1 := by omega
      rw [ZMod.χ₄_nat_three_mod_four hn4]
      simp [hx4, hn4, hna]
  · have hx_eq : x = (x.natAbs : ℤ) := by omega
    have hna : x.natAbs % 4 = x % 4 := by omega
    conv_lhs => rw [hx_eq]
    rw [← hrec]
    by_cases h3 : x % 4 = 3 ∧ n % 4 = 3
    · have h3' : x.natAbs % 4 = 3 ∧ n % 4 = 3 := ⟨by omega, h3.2⟩
      simp [h3, h3']
    · have h3' : ¬ (x.natAbs % 4 = 3 ∧ n % 4 = 3) := fun h => h3 ⟨by omega, h.2⟩
      simp [h3, h3']

private lemma exists_two_pow_mul_odd {x : ℤ} (hx : x ≠ 0) :
    ∃ (k : ℕ) (m : ℤ), m % 2 = 1 ∧ x = (2 : ℤ) ^ k * m := by
  set n := x.natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hx
  set k := n.factorization 2
  have h2k : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  obtain ⟨u, hu⟩ := h2k
  have hu_odd : u % 2 = 1 := by
    by_contra hev
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      obtain ⟨v, rfl⟩ := h2u; exact ⟨v, by rw [hu, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  by_cases hneg : x < 0
  · refine ⟨k, -(u : ℤ), by omega, ?_⟩
    have : x = -(n : ℤ) := by omega
    rw [this, hu]; push_cast; ring
  · refine ⟨k, (u : ℤ), by omega, ?_⟩
    have : x = (n : ℤ) := by omega
    rw [this, hu]; push_cast; ring

/-- Factor out `2^k` and apply odd-integer Jacobi reciprocity when `J(n | m.natAbs) = 1`. -/
private lemma jacobiSym_eq_of_odd_part_one {x m : ℤ} {k n : ℕ}
    (hx : x = (2 : ℤ) ^ k * m) (hm : m % 2 = 1) (hn : n % 2 = 1)
    (h1 : jacobiSym (n : ℤ) m.natAbs = 1) :
    jacobiSym x n =
      (ZMod.χ₈ n) ^ k * (if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1) := by
  rw [hx, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two (Nat.odd_iff.mpr hn),
    jacobiSym_odd_int_eq hm hn, h1, mul_one]

private lemma coprime_coords_of_prime_N {x y : ℤ} {p : ℕ} (hp : p.Prime)
    (hN : (p : ℤ) = x ^ 2 - x * y + y ^ 2) : Nat.Coprime x.natAbs y.natAbs := by
  by_contra hnc
  set l := (Nat.gcd x.natAbs y.natAbs).minFac
  have hl : l.Prime := Nat.minFac_prime hnc
  have hlx : (l : ℤ) ∣ x :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
  have hly : (l : ℤ) ∣ y :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
  obtain ⟨kx, hkx⟩ := hlx; obtain ⟨ky, hky⟩ := hly
  have hl2 : ((l ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) :=
    ⟨kx ^ 2 - kx * ky + ky ^ 2, by rw [hN, hkx, hky]; push_cast; ring⟩
  have hl2_nat : l ^ 2 ∣ p := Int.ofNat_dvd.mp hl2
  have hle : l ^ 2 ≤ p := Nat.le_of_dvd hp.pos hl2_nat
  have hlp : l ∣ p := Nat.dvd_of_pow_dvd (by norm_num : 1 ≤ 2) hl2_nat
  have hleq : l = p := ((Nat.dvd_prime hp).mp hlp).resolve_left hl.ne_one
  nlinarith [hl.two_le]

private lemma χ₈_val_of_odd {n : ℕ} (hn : n % 2 = 1) :
    ZMod.χ₈ n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega : ¬ n % 2 = 0)]

private lemma χ₄_val_of_odd {n : ℕ} (hn : n % 2 = 1) :
    ZMod.χ₄ n = if n % 4 = 1 then 1 else -1 := by
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, ite_eq_left h]
  · rw [ZMod.χ₄_nat_three_mod_four h, ite_eq_right (by omega : ¬ n % 4 = 1)]

private lemma N_coord_mod8 {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 0) :
    (N (coordinateElement x y) : ℤ) % 8 = (1 - (x % 4) * (y % 8) + (y % 8) ^ 2) % 8 := by
  have hcast := N_coordinateElement_cast x y
  have hx' : x = 4 * (x / 4) + x % 4 := (Int.mul_ediv_add_emod x 4).symm
  have hy' : y = 8 * (y / 8) + y % 8 := (Int.mul_ediv_add_emod y 8).symm
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hy8 : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  conv_lhs => rw [hcast, hx', hy']
  rcases hx4 with hx4 | hx4 <;> rcases hy8 with hy8 | hy8 | hy8 | hy8 <;>
    (rw [hx4, hy8]; ring_nf; omega)

private lemma N_coord_mod4 {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 0) :
    N (coordinateElement x y) % 4 = if y % 4 = 0 then 1 else 3 := by
  have h8 := N_coord_mod8 hx hy
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hy8 : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hx4 with hx4 | hx4 <;> rcases hy8 with hy8 | hy8 | hy8 | hy8 <;>
    (rw [hx4, hy8] at h8; norm_num at h8; split_ifs <;> omega)

private lemma N_coord_mod8_of_four {x y : ℤ} (hx : x % 2 = 1) (hy4 : y % 4 = 0) :
    N (coordinateElement x y) % 8 = if y % 8 = 0 then 1 else 5 := by
  have h8 := N_coord_mod8 hx (show y % 2 = 0 by omega)
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hy8 : y % 8 = 0 ∨ y % 8 = 4 := by omega
  rcases hx4 with hx4 | hx4 <;> rcases hy8 with hy8 | hy8 <;>
    (rw [hx4, hy8] at h8; norm_num at h8; split_ifs <;> omega)

private lemma hilbertSign2_coord_val (a b c d : ℤ) :
    hilbertSign2 (coordinateElement a b) (coordinateElement c d) =
      if (((a - 1) / 2) % 2 * ((d / 2) % 2) + ((b / 2) % 2) * ((c - 1) / 2 % 2) +
          ((b / 2) % 2) * ((d / 2) % 2)) % 2 = 0 then 1 else -1 := by
  simp only [hilbertSign2, u2_coordinateElement, v2_coordinateElement]
  have hmod : (((a - 1) / 2 % 2 * (d / 2 % 2) + b / 2 % 2 * ((c - 1) / 2 % 2) +
      b / 2 % 2 * (d / 2 % 2)) % 2) = 0 ∨
    (((a - 1) / 2 % 2 * (d / 2 % 2) + b / 2 % 2 * ((c - 1) / 2 % 2) +
      b / 2 % 2 * (d / 2 % 2)) % 2) = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma quadRes_2adic_case1 {a b c d b0 d0 mD : ℤ} {g kD : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1) (hd : d % 2 = 0)
    (h2g : 2 ∣ g) (hb_eq : b = (g : ℤ) * b0) (hd_eq : d = (g : ℤ) * d0)
    (hmb_odd : b0 % 2 = 1) (hmd_odd : d0 % 2 = 1) (hmD_odd : mD % 2 = 1)
    (hD0_fac : b0 * c - a * d0 = (2 : ℤ) ^ kD * mD) :
    let p := N (coordinateElement a b)
    let r := N (coordinateElement c d)
    (if b0 % 4 = 3 ∧ p % 4 = 3 then (-1 : ℤ) else 1) *
      (if d0 % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) *
      ((if r % 4 = 1 then (1 : ℤ) else -1) *
        (if (p * r) % 8 = 1 ∨ (p * r) % 8 = 7 then (1 : ℤ) else -1) ^ kD *
        (if mD % 4 = 3 ∧ (p * r) % 4 = 3 then (-1 : ℤ) else 1)) =
      if (((a - 1) / 2) % 2 * ((d / 2) % 2) + ((b / 2) % 2) * ((c - 1) / 2 % 2) +
          ((b / 2) % 2) * ((d / 2) % 2)) % 2 = 0 then 1 else -1 := by
  intro p r
  set D0 : ℤ := b0 * c - a * d0
  by_cases hg4 : 4 ∣ g
  · have hb4 : b % 4 = 0 := by
      obtain ⟨t, ht⟩ := hg4
      exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * b0, by rw [hb_eq, ht]; push_cast; ring⟩
    have hd4 : d % 4 = 0 := by
      obtain ⟨t, ht⟩ := hg4
      exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * d0, by rw [hd_eq, ht]; push_cast; ring⟩
    have hp4 : p % 4 = 1 := by
      have := N_coord_mod4 ha hb; rw [ite_eq_left hb4] at this; exact this
    have hr4 : r % 4 = 1 := by
      have := N_coord_mod4 hc hd; rw [ite_eq_left hd4] at this; exact this
    have hpr4 : (p * r) % 4 = 1 := by
      have : (p * r) % 4 = ((p % 4) * (r % 4)) % 4 := Nat.mul_mod p r 4
      rw [this, hp4, hr4]
    have hpr8 : (p * r) % 8 = 1 := by
      have hmul : (p * r) % 8 = ((p % 8) * (r % 8)) % 8 := Nat.mul_mod p r 8
      by_cases hg8 : 8 ∣ g
      · have hb8 : b % 8 = 0 := by
          obtain ⟨t, ht⟩ := hg8
          exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * b0, by rw [hb_eq, ht]; push_cast; ring⟩
        have hd8 : d % 8 = 0 := by
          obtain ⟨t, ht⟩ := hg8
          exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * d0, by rw [hd_eq, ht]; push_cast; ring⟩
        have hp1 : p % 8 = 1 := by
          have := N_coord_mod8_of_four ha hb4; rw [ite_eq_left hb8] at this; exact this
        have hr1 : r % 8 = 1 := by
          have := N_coord_mod8_of_four hc hd4; rw [ite_eq_left hd8] at this; exact this
        rw [hmul, hp1, hr1]
      · have hg4_8 : g % 8 = 4 := by obtain ⟨t, ht⟩ := hg4; omega
        have hb8 : b % 8 = 4 := by
          have h1 : b % 8 = (((g : ℤ) % 8) * (b0 % 8)) % 8 := by rw [hb_eq, Int.mul_emod]
          have h2 : (g : ℤ) % 8 = 4 := by omega
          rw [h1, h2]; omega
        have hd8 : d % 8 = 4 := by
          have h1 : d % 8 = (((g : ℤ) % 8) * (d0 % 8)) % 8 := by rw [hd_eq, Int.mul_emod]
          have h2 : (g : ℤ) % 8 = 4 := by omega
          rw [h1, h2]; omega
        have hp5 : p % 8 = 5 := by
          have := N_coord_mod8_of_four ha hb4
          rw [ite_eq_right (by omega : ¬ b % 8 = 0)] at this; exact this
        have hr5 : r % 8 = 5 := by
          have := N_coord_mod8_of_four hc hd4
          rw [ite_eq_right (by omega : ¬ d % 8 = 0)] at this; exact this
        rw [hmul, hp5, hr5]
    have hv1 : (b / 2) % 2 = 0 := by omega
    have hv2 : (d / 2) % 2 = 0 := by omega
    simp [hp4, hr4, hpr4, hpr8, hv1, hv2]
  · have hg2 : g % 4 = 2 := by obtain ⟨t, ht⟩ := h2g; omega
    have hb4 : b % 4 = 2 := by
      have h1 : b % 4 = (((g : ℤ) % 4) * (b0 % 4)) % 4 := by rw [hb_eq, Int.mul_emod]
      have h2 : (g : ℤ) % 4 = 2 := by omega
      rw [h1, h2]; omega
    have hd4 : d % 4 = 2 := by
      have h1 : d % 4 = (((g : ℤ) % 4) * (d0 % 4)) % 4 := by rw [hd_eq, Int.mul_emod]
      have h2 : (g : ℤ) % 4 = 2 := by omega
      rw [h1, h2]; omega
    have hp4 : p % 4 = 3 := by
      have := N_coord_mod4 ha hb
      rw [ite_eq_right (by omega : ¬ b % 4 = 0)] at this; exact this
    have hr4 : r % 4 = 3 := by
      have := N_coord_mod4 hc hd
      rw [ite_eq_right (by omega : ¬ d % 4 = 0)] at this; exact this
    have hpr4 : (p * r) % 4 = 1 := by
      have : (p * r) % 4 = ((p % 4) * (r % 4)) % 4 := Nat.mul_mod p r 4
      rw [this, hp4, hr4]
    have hv1 : (b / 2) % 2 = 1 := by omega
    have hv2 : (d / 2) % 2 = 1 := by omega
    have hmod8_step : ∀ (x y y0 : ℤ), x % 2 = 1 → y0 % 2 = 1 → y = (g : ℤ) * y0 →
        N (coordinateElement x y) % 8 =
          if (g % 8 = 2 ∧ (x * y0) % 4 = 1) ∨ (g % 8 = 6 ∧ (x * y0) % 4 = 3)
          then 3 else 7 := by
      intro x y y0 hx hy0 hy_eq
      have hy2 : y % 2 = 0 := Int.emod_eq_zero_of_dvd
        (dvd_trans (Int.ofNat_dvd.mpr h2g) ⟨y0, hy_eq⟩)
      have h8 := N_coord_mod8 hx hy2
      have hy8 : y % 8 = (((g : ℤ) % 8) * (y0 % 4)) % 8 := by
        obtain ⟨t, ht⟩ := h2g
        have hsub : (8 : ℤ) ∣ y - (g : ℤ) * (y0 % 4) :=
          ⟨(t : ℤ) * (y0 / 4), by
            have hdiv : y0 = 4 * (y0 / 4) + y0 % 4 := (Int.mul_ediv_add_emod y0 4).symm
            rw [hy_eq, ht]; push_cast; linear_combination 2 * (t : ℤ) * hdiv⟩
        have h1 : y % 8 = ((g : ℤ) * (y0 % 4)) % 8 :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
        rw [h1, Int.mul_emod, show (y0 % 4) % 8 = y0 % 4 by omega]
      have hg8 : g % 8 = 2 ∨ g % 8 = 6 := by omega
      have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
      have hy04 : y0 % 4 = 1 ∨ y0 % 4 = 3 := by omega
      have hxy4 : (x * y0) % 4 = ((x % 4) * (y0 % 4)) % 4 := Int.mul_emod x y0 4
      rcases hg8 with hg8 | hg8 <;> rcases hx4 with hx4 | hx4 <;>
        rcases hy04 with hy04 | hy04
      all_goals
        have hg8Z : (g : ℤ) % 8 = (g % 8 : ℕ) := by omega
        rw [hg8Z, hg8, hy04] at hy8
        norm_num at hy8
        rw [hx4, hy8] at h8
        norm_num at h8
        rw [hx4, hy04] at hxy4
        norm_num at hxy4
        simp only [hg8, hxy4]
        norm_num
        omega
    have hp8_v := hmod8_step a b b0 ha hmb_odd hb_eq
    have hr8_v := hmod8_step c d d0 hc hmd_odd hd_eq
    have hpr8_eq : (p * r) % 8 = ((p % 8) * (r % 8)) % 8 := Nat.mul_mod p r 8
    have hab_odd : (a * b0) % 2 = 1 := by rw [Int.mul_emod, ha, hmb_odd]; norm_num
    have hcd_odd : (c * d0) % 2 = 1 := by rw [Int.mul_emod, hc, hmd_odd]; norm_num
    have hpr8_val : (p * r) % 8 = if (a * b0) % 4 = (c * d0) % 4 then 1 else 5 := by
      have hg8 : g % 8 = 2 ∨ g % 8 = 6 := by omega
      have hab4 : (a * b0) % 4 = 1 ∨ (a * b0) % 4 = 3 := by omega
      have hcd4 : (c * d0) % 4 = 1 ∨ (c * d0) % 4 = 3 := by omega
      rcases hg8 with hg8 | hg8 <;> rcases hab4 with hab4 | hab4 <;>
        rcases hcd4 with hcd4 | hcd4 <;>
        (simp only [hg8, hab4, hcd4] at hp8_v hr8_v ⊢; norm_num at hp8_v hr8_v ⊢;
         rw [hpr8_eq, hp8_v, hr8_v])
    let s : ℤ → ℤ := fun x => if x % 4 = 1 then 1 else -1
    have hs_mul : ∀ x y : ℤ, x % 2 = 1 → y % 2 = 1 → s (x * y) = s x * s y := by
      intro x y hx hy
      have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
      have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by omega
      have hxy : (x * y) % 4 = ((x % 4) * (y % 4)) % 4 := Int.mul_emod x y 4
      rcases hx4 with hx4 | hx4 <;> rcases hy4 with hy4 | hy4 <;>
        (simp only [s, hxy, hx4, hy4]; norm_num)
    have hs_sq : ∀ x : ℤ, s x * s x = 1 := fun x => by dsimp only [s]; split_ifs <;> norm_num
    have hs_eq3 : ∀ x : ℤ, x % 2 = 1 → (if x % 4 = 3 then (-1 : ℤ) else 1) = s x := by
      intro x hx; dsimp only [s]; split_ifs <;> omega
    have hRHS_eq : (if (((a - 1) / 2) % 2 + ((c - 1) / 2) % 2 + 1) % 2 = 0
        then (1 : ℤ) else -1) = -(s a * s c) := by
      have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
      have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
      rcases ha4 with ha4 | ha4 <;> rcases hc4 with hc4 | hc4
      · have hu1 : ((a - 1) / 2) % 2 = 0 := by omega
        have hu2 : ((c - 1) / 2) % 2 = 0 := by omega
        dsimp only [s]; simp [ha4, hc4, hu1, hu2]
      · have hu1 : ((a - 1) / 2) % 2 = 0 := by omega
        have hu2 : ((c - 1) / 2) % 2 = 1 := by omega
        dsimp only [s]; simp [ha4, hc4, hu1, hu2]
      · have hu1 : ((a - 1) / 2) % 2 = 1 := by omega
        have hu2 : ((c - 1) / 2) % 2 = 0 := by omega
        dsimp only [s]; simp [ha4, hc4, hu1, hu2]
      · have hu1 : ((a - 1) / 2) % 2 = 1 := by omega
        have hu2 : ((c - 1) / 2) % 2 = 1 := by omega
        dsimp only [s]; simp [ha4, hc4, hu1, hu2]
    have hD0_mod4 : (a * b0) % 4 ≠ (c * d0) % 4 → D0 % 4 = 2 := by
      intro hne
      have hbdD : (b0 * d0 * D0) % 4 = ((c * d0) % 4 - (a * b0) % 4) % 4 := by
        have h1 : b0 * d0 * D0 = b0 ^ 2 * (c * d0) - d0 ^ 2 * (a * b0) := by
          dsimp only [D0]; ring
        have hb0sq : (b0 ^ 2) % 4 = 1 := by
          rw [sq, Int.mul_emod]
          have : b0 % 4 = 1 ∨ b0 % 4 = 3 := by omega
          rcases this with h | h <;> rw [h] <;> norm_num
        have hd0sq : (d0 ^ 2) % 4 = 1 := by
          rw [sq, Int.mul_emod]
          have : d0 % 4 = 1 ∨ d0 % 4 = 3 := by omega
          rcases this with h | h <;> rw [h] <;> norm_num
        rw [h1, Int.sub_emod, Int.mul_emod (b0 ^ 2), Int.mul_emod (d0 ^ 2),
          hb0sq, hd0sq, one_mul, one_mul, Int.emod_emod, Int.emod_emod]
      have h2 : (b0 * d0 * D0) % 4 = 2 := by rw [hbdD]; omega
      have h3 : (b0 * d0 * D0) % 4 = (((b0 * d0) % 4) * (D0 % 4)) % 4 := Int.mul_emod _ _ 4
      have hbd_odd : (b0 * d0) % 2 = 1 := by rw [Int.mul_emod, hmb_odd, hmd_odd]; norm_num
      have hbd4 : (b0 * d0) % 4 = 1 ∨ (b0 * d0) % 4 = 3 := by omega
      rcases hbd4 with hbd4 | hbd4 <;> (rw [hbd4] at h3; omega)
    have hkD_eq1_of_mod4 : D0 % 4 = 2 → kD = 1 := fun hD2 => by
      by_contra hk1
      have hk_cases : kD = 0 ∨ 2 ≤ kD := by omega
      rcases hk_cases with rfl | hk2
      · rw [pow_zero, one_mul] at hD0_fac; omega
      · have h4D : (4 : ℤ) ∣ D0 := ⟨(2 : ℤ) ^ (kD - 2) * mD, by
          rw [hD0_fac, ← mul_assoc, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
            Nat.add_sub_cancel' hk2]⟩
        omega
    simp only [hp4, hr4, hpr4, hv1, hv2, and_true,
      show ¬ (3 : ℕ) = 1 by decide, show ¬ (1 : ℕ) = 3 by decide, and_false,
      ite_false, mul_one, one_mul]
    rw [hs_eq3 b0 hmb_odd, hs_eq3 d0 hmd_odd, hRHS_eq]
    by_cases heq : (a * b0) % 4 = (c * d0) % 4
    · have hpr8_1 : (p * r) % 8 = 1 := by rw [hpr8_val, ite_eq_left heq]
      have hs_eq : s a * s b0 = s c * s d0 := by
        rw [← hs_mul a b0 ha hmb_odd, ← hs_mul c d0 hc hmd_odd]
        dsimp only [s]; rw [heq]
      have hbd_ac : s b0 * s d0 = s a * s c := by
        calc s b0 * s d0 = (s a * s a) * (s b0 * s d0) := by rw [hs_sq, one_mul]
          _ = s a * (s a * s b0) * s d0 := by ring
          _ = s a * (s c * s d0) * s d0 := by rw [hs_eq]
          _ = s a * s c * (s d0 * s d0) := by ring
          _ = s a * s c := by rw [hs_sq, mul_one]
      simp only [hpr8_1, true_or, ite_true, one_pow, mul_one]
      linarith [hbd_ac]
    · have hpr8_5 : (p * r) % 8 = 5 := by rw [hpr8_val, ite_eq_right heq]
      have hk1 : kD = 1 := hkD_eq1_of_mod4 (hD0_mod4 heq)
      have hs_neg : s a * s b0 = -(s c * s d0) := by
        rw [← hs_mul a b0 ha hmb_odd, ← hs_mul c d0 hc hmd_odd]
        dsimp only [s]
        have hab4 : (a * b0) % 4 = 1 ∨ (a * b0) % 4 = 3 := by omega
        have hcd4 : (c * d0) % 4 = 1 ∨ (c * d0) % 4 = 3 := by omega
        rcases hab4 with h1 | h1 <;> rcases hcd4 with h2 | h2
        · exact absurd (h1.trans h2.symm) heq
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h1.trans h2.symm) heq
      have hbd_ac : s b0 * s d0 = -(s a * s c) := by
        calc s b0 * s d0 = (s a * s a) * (s b0 * s d0) := by rw [hs_sq, one_mul]
          _ = s a * (s a * s b0) * s d0 := by ring
          _ = s a * (-(s c * s d0)) * s d0 := by rw [hs_neg]
          _ = -(s a * s c * (s d0 * s d0)) := by ring
          _ = -(s a * s c) := by rw [hs_sq, mul_one]
      simp only [hpr8_5, hk1, pow_one, show ¬ ((5 : ℕ) = 1 ∨ (5 : ℕ) = 7) by decide,
        ite_false]
      linarith [hbd_ac]

private lemma quadRes_2adic_case3 {a b c d b0 d0 md mD : ℤ} {g kd kD : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1) (hd : d % 2 = 0)
    (h2g : 2 ∣ g) (hb_eq : b = (g : ℤ) * b0) (hd_eq : d = (g : ℤ) * d0)
    (hmb_odd : b0 % 2 = 1) (hmd_odd : md % 2 = 1)
    (hkd0 : kd ≠ 0) (hd0_fac : d0 = (2 : ℤ) ^ kd * md)
    (hD0_fac : b0 * c - a * d0 = (2 : ℤ) ^ kD * mD) :
    let p := N (coordinateElement a b)
    let r := N (coordinateElement c d)
    (if b0 % 4 = 3 ∧ p % 4 = 3 then (-1 : ℤ) else 1) *
      ((if r % 8 = 1 ∨ r % 8 = 7 then (1 : ℤ) else -1) ^ kd *
        (if md % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1)) *
      ((if r % 4 = 1 then (1 : ℤ) else -1) *
        (if (p * r) % 8 = 1 ∨ (p * r) % 8 = 7 then (1 : ℤ) else -1) ^ kD *
        (if mD % 4 = 3 ∧ (p * r) % 4 = 3 then (-1 : ℤ) else 1)) =
      if (((a - 1) / 2) % 2 * ((d / 2) % 2) + ((b / 2) % 2) * ((c - 1) / 2 % 2) +
          ((b / 2) % 2) * ((d / 2) % 2)) % 2 = 0 then 1 else -1 := by
  intro p r
  set D0 : ℤ := b0 * c - a * d0
  have hd0_even : d0 % 2 = 0 := by
    have : (2 : ℤ) ∣ d0 := ⟨(2 : ℤ) ^ (kd - 1) * md, by
      rw [hd0_fac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
    omega
  have hD0_odd : D0 % 2 = 1 := by
    dsimp only [D0]
    rw [Int.sub_emod, Int.mul_emod b0 c, Int.mul_emod a d0, hmb_odd, hc, hd0_even]
    norm_num
  have hkD0 : kD = 0 := by
    by_contra hne
    have : (2 : ℤ) ∣ D0 := ⟨(2 : ℤ) ^ (kD - 1) * mD, by
      rw [hD0_fac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
    omega
  subst hkD0
  simp only [pow_zero, one_mul] at hD0_fac ⊢
  have hmD_eq : mD = D0 := hD0_fac.symm
  rw [hmD_eq]
  have hd4 : d % 4 = 0 := by
    obtain ⟨t, ht⟩ := h2g
    exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * (d0 / 2), by
      have h3 : d0 = 2 * (d0 / 2) := by omega
      conv_lhs => rw [hd_eq, ht, h3]
      push_cast; ring⟩
  have hr4 : r % 4 = 1 := by
    have := N_coord_mod4 hc hd; rw [ite_eq_left hd4] at this; exact this
  have hv2 : (d / 2) % 2 = 0 := by omega
  by_cases hg4 : 4 ∣ g
  · have hb4 : b % 4 = 0 := by
      obtain ⟨t, ht⟩ := hg4
      exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * b0, by rw [hb_eq, ht]; push_cast; ring⟩
    have hd8 : d % 8 = 0 := by
      obtain ⟨t, ht⟩ := hg4
      exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * (d0 / 2), by
        have h3 : d0 = 2 * (d0 / 2) := by omega
        conv_lhs => rw [hd_eq, ht, h3]
        push_cast; ring⟩
    have hp4 : p % 4 = 1 := by
      have := N_coord_mod4 ha hb; rw [ite_eq_left hb4] at this; exact this
    have hpr4 : (p * r) % 4 = 1 := by
      have : (p * r) % 4 = ((p % 4) * (r % 4)) % 4 := Nat.mul_mod p r 4
      rw [this, hp4, hr4]
    have hr8' : r % 8 = 1 := by
      have := N_coord_mod8_of_four hc hd4; rw [ite_eq_left hd8] at this; exact this
    have hv1 : (b / 2) % 2 = 0 := by omega
    simp [hp4, hr4, hpr4, hr8', hv1, hv2]
  · have hg2 : g % 4 = 2 := by obtain ⟨t, ht⟩ := h2g; omega
    have hb4 : b % 4 = 2 := by
      have h1 : b % 4 = (((g : ℤ) % 4) * (b0 % 4)) % 4 := by rw [hb_eq, Int.mul_emod]
      have h2 : (g : ℤ) % 4 = 2 := by omega
      rw [h1, h2]; omega
    have hp4 : p % 4 = 3 := by
      have := N_coord_mod4 ha hb
      rw [ite_eq_right (by omega : ¬ b % 4 = 0)] at this; exact this
    have hpr4 : (p * r) % 4 = 3 := by
      have : (p * r) % 4 = ((p % 4) * (r % 4)) % 4 := Nat.mul_mod p r 4
      rw [this, hp4, hr4]
    have hv1 : (b / 2) % 2 = 1 := by omega
    by_cases hkd1 : kd = 1
    · subst hkd1
      have hd04 : d0 % 4 = 2 := by rw [hd0_fac]; omega
      have hd8 : d % 8 = 4 := by
        have h1 : d % 8 = (((g : ℤ) % 8) * (d0 % 8)) % 8 := by rw [hd_eq, Int.mul_emod]
        have hg8 : (g : ℤ) % 8 = 2 ∨ (g : ℤ) % 8 = 6 := by omega
        have hd08 : d0 % 8 = 2 ∨ d0 % 8 = 6 := by omega
        rcases hg8 with hg8 | hg8 <;> rcases hd08 with hd08 | hd08 <;>
          (rw [h1, hg8, hd08]; norm_num)
      have hr8' : r % 8 = 5 := by
        have := N_coord_mod8_of_four hc hd4
        rw [ite_eq_right (by omega : ¬ d % 8 = 0)] at this; exact this
      have hD0_mod4 : D0 % 4 = ((b0 % 4) * (c % 4) - 2) % 4 := by
        dsimp only [D0]
        rw [Int.sub_emod, Int.mul_emod b0 c, Int.mul_emod a d0, hd04,
          show ((a % 4) * 2) % 4 = 2 % 4 by omega, ← Int.sub_emod]
      have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
      have hb04 : b0 % 4 = 1 ∨ b0 % 4 = 3 := by omega
      rcases hc4 with hc4 | hc4 <;> rcases hb04 with hb04 | hb04
      · have hu2 : ((c - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
      · have hu2 : ((c - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
      · have hu2 : ((c - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
      · have hu2 : ((c - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
    · have hkd2 : 2 ≤ kd := by omega
      have hd04 : d0 % 4 = 0 := by
        have : (4 : ℤ) ∣ d0 := ⟨(2 : ℤ) ^ (kd - 2) * md, by
          rw [hd0_fac, ← mul_assoc, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
            Nat.add_sub_cancel' hkd2]⟩
        omega
      have hd8 : d % 8 = 0 := by
        obtain ⟨t, ht⟩ := h2g
        exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * (d0 / 4), by
          have h3 : d0 = 4 * (d0 / 4) := by omega
          conv_lhs => rw [hd_eq, ht, h3]
          push_cast; ring⟩
      have hr8' : r % 8 = 1 := by
        have := N_coord_mod8_of_four hc hd4; rw [ite_eq_left hd8] at this; exact this
      have hD0_mod4 : D0 % 4 = ((b0 % 4) * (c % 4)) % 4 := by
        dsimp only [D0]
        rw [Int.sub_emod, Int.mul_emod b0 c, Int.mul_emod a d0, hd04, mul_zero,
          Int.zero_emod, sub_zero, Int.emod_emod]
      have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by omega
      have hb04 : b0 % 4 = 1 ∨ b0 % 4 = 3 := by omega
      rcases hc4 with hc4 | hc4 <;> rcases hb04 with hb04 | hb04
      · have hu2 : ((c - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
      · have hu2 : ((c - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
      · have hu2 : ((c - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]
      · have hu2 : ((c - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, hc4, hb04]; norm_num
        simp [hb04, hp4, hr4, hpr4, hr8', hv1, hv2, hD0_v, hu2]

private lemma quadRes_2adic_case2 {a b c d b0 d0 mb mD : ℤ} {g kb kD : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1) (hd : d % 2 = 0)
    (h2g : 2 ∣ g) (hb_eq : b = (g : ℤ) * b0) (hd_eq : d = (g : ℤ) * d0)
    (hmb_odd : mb % 2 = 1) (hmd_odd : d0 % 2 = 1)
    (hkb0 : kb ≠ 0) (hb0_fac : b0 = (2 : ℤ) ^ kb * mb)
    (hD0_fac : b0 * c - a * d0 = (2 : ℤ) ^ kD * mD) :
    let p := N (coordinateElement a b)
    let r := N (coordinateElement c d)
    ((if p % 8 = 1 ∨ p % 8 = 7 then (1 : ℤ) else -1) ^ kb *
        (if mb % 4 = 3 ∧ p % 4 = 3 then (-1 : ℤ) else 1)) *
      (if d0 % 4 = 3 ∧ r % 4 = 3 then (-1 : ℤ) else 1) *
      ((if r % 4 = 1 then (1 : ℤ) else -1) *
        (if (p * r) % 8 = 1 ∨ (p * r) % 8 = 7 then (1 : ℤ) else -1) ^ kD *
        (if mD % 4 = 3 ∧ (p * r) % 4 = 3 then (-1 : ℤ) else 1)) =
      if (((a - 1) / 2) % 2 * ((d / 2) % 2) + ((b / 2) % 2) * ((c - 1) / 2 % 2) +
          ((b / 2) % 2) * ((d / 2) % 2)) % 2 = 0 then 1 else -1 := by
  intro p r
  set D0 : ℤ := b0 * c - a * d0
  have hb0_even : b0 % 2 = 0 := by
    have : (2 : ℤ) ∣ b0 := ⟨(2 : ℤ) ^ (kb - 1) * mb, by
      rw [hb0_fac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
    omega
  have hD0_odd : D0 % 2 = 1 := by
    dsimp only [D0]
    rw [Int.sub_emod, Int.mul_emod b0 c, Int.mul_emod a d0, hb0_even, ha, hmd_odd]
    norm_num
  have hkD0 : kD = 0 := by
    by_contra hne
    have : (2 : ℤ) ∣ D0 := ⟨(2 : ℤ) ^ (kD - 1) * mD, by
      rw [hD0_fac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
    omega
  subst hkD0
  simp only [pow_zero, one_mul] at hD0_fac ⊢
  have hmD_eq : mD = D0 := hD0_fac.symm
  rw [hmD_eq]
  have hb4 : b % 4 = 0 := by
    obtain ⟨t, ht⟩ := h2g
    exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * (b0 / 2), by
      have h3 : b0 = 2 * (b0 / 2) := by omega
      conv_lhs => rw [hb_eq, ht, h3]
      push_cast; ring⟩
  have hp4 : p % 4 = 1 := by
    have := N_coord_mod4 ha hb; rw [ite_eq_left hb4] at this; exact this
  have hv1 : (b / 2) % 2 = 0 := by omega
  by_cases hg4 : 4 ∣ g
  · have hd4 : d % 4 = 0 := by
      obtain ⟨t, ht⟩ := hg4
      exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * d0, by rw [hd_eq, ht]; push_cast; ring⟩
    have hb8 : b % 8 = 0 := by
      obtain ⟨t, ht⟩ := hg4
      exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * (b0 / 2), by
        have h3 : b0 = 2 * (b0 / 2) := by omega
        conv_lhs => rw [hb_eq, ht, h3]
        push_cast; ring⟩
    have hr4 : r % 4 = 1 := by
      have := N_coord_mod4 hc hd; rw [ite_eq_left hd4] at this; exact this
    have hpr4 : (p * r) % 4 = 1 := by
      have : (p * r) % 4 = ((p % 4) * (r % 4)) % 4 := Nat.mul_mod p r 4
      rw [this, hp4, hr4]
    have hp8' : p % 8 = 1 := by
      have := N_coord_mod8_of_four ha hb4; rw [ite_eq_left hb8] at this; exact this
    have hv2 : (d / 2) % 2 = 0 := by omega
    simp [hp4, hr4, hpr4, hp8', hv1, hv2]
  · have hg2 : g % 4 = 2 := by obtain ⟨t, ht⟩ := h2g; omega
    have hd4 : d % 4 = 2 := by
      have h1 : d % 4 = (((g : ℤ) % 4) * (d0 % 4)) % 4 := by rw [hd_eq, Int.mul_emod]
      have h2 : (g : ℤ) % 4 = 2 := by omega
      rw [h1, h2]; omega
    have hr4 : r % 4 = 3 := by
      have := N_coord_mod4 hc hd
      rw [ite_eq_right (by omega : ¬ d % 4 = 0)] at this; exact this
    have hpr4 : (p * r) % 4 = 3 := by
      have : (p * r) % 4 = ((p % 4) * (r % 4)) % 4 := Nat.mul_mod p r 4
      rw [this, hp4, hr4]
    have hv2 : (d / 2) % 2 = 1 := by omega
    by_cases hkb1 : kb = 1
    · subst hkb1
      have hb04 : b0 % 4 = 2 := by rw [hb0_fac]; omega
      have hb8 : b % 8 = 4 := by
        have h1 : b % 8 = (((g : ℤ) % 8) * (b0 % 8)) % 8 := by rw [hb_eq, Int.mul_emod]
        have hg8 : (g : ℤ) % 8 = 2 ∨ (g : ℤ) % 8 = 6 := by omega
        have hb08 : b0 % 8 = 2 ∨ b0 % 8 = 6 := by omega
        rcases hg8 with hg8 | hg8 <;> rcases hb08 with hb08 | hb08 <;>
          (rw [h1, hg8, hb08]; norm_num)
      have hp8' : p % 8 = 5 := by
        have := N_coord_mod8_of_four ha hb4
        rw [ite_eq_right (by omega : ¬ b % 8 = 0)] at this; exact this
      have hD0_mod4 : D0 % 4 = (2 - (a % 4) * (d0 % 4)) % 4 := by
        dsimp only [D0]
        rw [Int.sub_emod, Int.mul_emod b0 c, Int.mul_emod a d0, hb04,
          show (2 * (c % 4)) % 4 = 2 % 4 by omega, ← Int.sub_emod]
      have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
      have hd04 : d0 % 4 = 1 ∨ d0 % 4 = 3 := by omega
      rcases ha4 with ha4 | ha4 <;> rcases hd04 with hd04 | hd04
      · have hu1 : ((a - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
      · have hu1 : ((a - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
      · have hu1 : ((a - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
      · have hu1 : ((a - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
    · have hkb2 : 2 ≤ kb := by omega
      have hb04 : b0 % 4 = 0 := by
        have : (4 : ℤ) ∣ b0 := ⟨(2 : ℤ) ^ (kb - 2) * mb, by
          rw [hb0_fac, ← mul_assoc, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
            Nat.add_sub_cancel' hkb2]⟩
        omega
      have hb8 : b % 8 = 0 := by
        obtain ⟨t, ht⟩ := h2g
        exact Int.emod_eq_zero_of_dvd ⟨(t : ℤ) * (b0 / 4), by
          have h3 : b0 = 4 * (b0 / 4) := by omega
          conv_lhs => rw [hb_eq, ht, h3]
          push_cast; ring⟩
      have hp8' : p % 8 = 1 := by
        have := N_coord_mod8_of_four ha hb4; rw [ite_eq_left hb8] at this; exact this
      have hD0_mod4 : D0 % 4 = (-(a % 4) * (d0 % 4)) % 4 := by
        dsimp only [D0]
        rw [Int.sub_emod, Int.mul_emod b0 c, Int.mul_emod a d0, hb04, zero_mul,
          Int.zero_emod, ← Int.zero_emod 4, ← Int.sub_emod, zero_sub, neg_mul]
      have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
      have hd04 : d0 % 4 = 1 ∨ d0 % 4 = 3 := by omega
      rcases ha4 with ha4 | ha4 <;> rcases hd04 with hd04 | hd04
      · have hu1 : ((a - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
      · have hu1 : ((a - 1) / 2) % 2 = 0 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
      · have hu1 : ((a - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 1 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]
      · have hu1 : ((a - 1) / 2) % 2 = 1 := by omega
        have hD0_v : D0 % 4 = 3 := by rw [hD0_mod4, ha4, hd04]; norm_num
        simp [hd04, hp4, hr4, hpr4, hp8', hv1, hv2, hD0_v, hu1]

/-- **Subcase D2 (distinct prime norms)**: pure `jacobiSym` proof of Eisenstein quadratic
reciprocity for non-associated `IsQuadPrimary` primes `π, q` with distinct odd prime norms! -/
private lemma quadRes_reciprocity_distinct_prime_N {a b c d : ℤ}
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1) (hd : d % 2 = 0)
    (hπ : Prime (coordinateElement a b)) (hq : Prime (coordinateElement c d))
    (hp : Nat.Prime (N (coordinateElement a b))) (hr : Nat.Prime (N (coordinateElement c d)))
    (hp2 : N (coordinateElement a b) ≠ 2) (hr2 : N (coordinateElement c d) ≠ 2)
    (hpr_ne : N (coordinateElement a b) ≠ N (coordinateElement c d)) :
    quadRes (coordinateElement a b) (coordinateElement c d) *
      quadRes (coordinateElement c d) (coordinateElement a b) =
      hilbertSign2 (coordinateElement a b) (coordinateElement c d) := by
  set π := coordinateElement a b
  set q := coordinateElement c d
  set p := N π
  set r := N q
  have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hodd_r : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have hodd_pr : (p * r) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_r]
  obtain ⟨hpb, hqπ⟩ := quadRes_of_prime_N (c := c) (d := d) hπ hp hp2
  obtain ⟨hrd, hπq⟩ := quadRes_of_prime_N (c := a) (d := b) hq hr hr2
  have hb0_ne : b ≠ 0 := fun h0 => hpb (by rw [h0]; exact dvd_zero _)
  have hd0_ne : d ≠ 0 := fun h0 => hrd (by rw [h0]; exact dvd_zero _)
  -- Factor out `g = Nat.gcd b.natAbs d.natAbs`
  set g : ℕ := Nat.gcd b.natAbs d.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hb0_ne)
  have hgb_nat : g ∣ b.natAbs := Nat.gcd_dvd_left _ _
  have hgd_nat : g ∣ d.natAbs := Nat.gcd_dvd_right _ _
  have hgb : (g : ℤ) ∣ b := Int.natCast_dvd.mpr hgb_nat
  have hgd : (g : ℤ) ∣ d := Int.natCast_dvd.mpr hgd_nat
  set b0 : ℤ := b / g
  set d0 : ℤ := d / g
  have hb_eq : b = (g : ℤ) * b0 := (Int.mul_ediv_cancel' hgb).symm
  have hd_eq : d = (g : ℤ) * d0 := (Int.mul_ediv_cancel' hgd).symm
  have hcop_bd : Nat.Coprime b0.natAbs d0.natAbs := by
    have hbabs : b.natAbs = g * b0.natAbs := by
      have := congrArg Int.natAbs hb_eq; simpa [Int.natAbs_mul] using this
    have hdabs : d.natAbs = g * d0.natAbs := by
      have := congrArg Int.natAbs hd_eq; simpa [Int.natAbs_mul] using this
    have hgcd := Nat.gcd_mul_left g b0.natAbs d0.natAbs
    rw [← hbabs, ← hdabs] at hgcd
    have : g * Nat.gcd b0.natAbs d0.natAbs = g * 1 := by rw [← hgcd, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have h2g : 2 ∣ g := Nat.dvd_gcd (by omega) (by omega)
  have hb0_nz : b0 ≠ 0 := fun h0 => hb0_ne (by rw [hb_eq, h0, mul_zero])
  have hd0_nz : d0 ≠ 0 := fun h0 => hd0_ne (by rw [hd_eq, h0, mul_zero])
  set D0 : ℤ := b0 * c - a * d0
  have hD_eq : b * c - a * d = (g : ℤ) * D0 := by rw [hb_eq, hd_eq]; dsimp only [D0]; ring
  have hD_neg : d * a - c * b = (g : ℤ) * (-D0) := by rw [hb_eq, hd_eq]; dsimp only [D0]; ring
  -- Cancel `g` from both `jacobiSym` products (`p ∤ g` and `r ∤ g`)!
  have hpg_cop : (g : ℤ).gcd p = 1 := by
    have hnd : ¬ p ∣ g := fun h => hpb (dvd_trans (Int.ofNat_dvd.mpr h) hgb)
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hrg_cop : (g : ℤ).gcd r = 1 := by
    have hnd : ¬ r ∣ g := fun h => hrd (dvd_trans (Int.ofNat_dvd.mpr h) hgd)
    exact (hr.coprime_iff_not_dvd.mpr hnd).symm
  have hlhs_simp : quadRes π q * quadRes q π =
      jacobiSym b0 p * jacobiSym d0 r * jacobiSym D0 p * jacobiSym (-D0) r := by
    rw [hπq, hqπ]
    change jacobiSym d r * jacobiSym (d * a - c * b) r *
        (jacobiSym b p * jacobiSym (b * c - a * d) p) = _
    rw [hD_eq, hD_neg, hb_eq, hd_eq, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.mul_left, jacobiSym.mul_left]
    have hsq_p : jacobiSym (g : ℤ) p ^ 2 = 1 := jacobiSym.sq_one hpg_cop
    have hsq_r : jacobiSym (g : ℤ) r ^ 2 = 1 := jacobiSym.sq_one hrg_cop
    linear_combination
      (jacobiSym b0 p * jacobiSym d0 r * jacobiSym D0 p * jacobiSym (-D0) r) *
        (hsq_p * jacobiSym (g : ℤ) r ^ 2 + hsq_r)
  -- Key polynomial identity `b0^2 * r - d0^2 * p = D0 * (b0 * c + a * d0 - g * b0 * d0)`!
  have hNp_Z : (p : ℤ) = a ^ 2 - a * b + b ^ 2 := N_coordinateElement_cast a b
  have hNr_Z : (r : ℤ) = c ^ 2 - c * d + d ^ 2 := N_coordinateElement_cast c d
  have hpoly_id : b0 ^ 2 * (r : ℤ) - d0 ^ 2 * (p : ℤ) =
      D0 * (b0 * c + a * d0 - (g : ℤ) * b0 * d0) := by
    rw [hNp_Z, hNr_Z, hb_eq, hd_eq]; dsimp only [D0]; ring
  have hD0_nz : D0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_eq_zero] at hpoly_id
    have hpr_dvd : p ∣ b0.natAbs ^ 2 * r := by
      have hZ : (p : ℤ) ∣ b0 ^ 2 * (r : ℤ) := ⟨d0 ^ 2, by linarith⟩
      exact Int.ofNat_dvd.mp (by simpa [sq_abs] using hZ)
    rcases hp.dvd_mul.mp hpr_dvd with hpb0 | hpr'
    · exact hpb (dvd_trans (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hpb0))
        ⟨(g : ℤ), by rw [hb_eq]; ring⟩)
    · exact hpr_ne (((Nat.dvd_prime hr).mp hpr').resolve_left hp.ne_one)
  -- Extract 2-adic parts `b0 = 2^kb * mb`, `d0 = 2^kd * md`, `D0 = 2^kD * mD`
  obtain ⟨kb, mb, hmb_odd, hb0_fac⟩ := exists_two_pow_mul_odd hb0_nz
  obtain ⟨kd, md, hmd_odd, hd0_fac⟩ := exists_two_pow_mul_odd hd0_nz
  obtain ⟨kD, mD, hmD_odd, hD0_fac⟩ := exists_two_pow_mul_odd hD0_nz
  -- Prove the 3 odd-part Jacobi = +1 identities!
  have hcop_a_b : Nat.Coprime a.natAbs b.natAbs := coprime_coords_of_prime_N hp hNp_Z
  have hcop_c_d : Nat.Coprime c.natAbs d.natAbs := coprime_coords_of_prime_N hr hNr_Z
  -- 1) `J(p | mb.natAbs) = 1`
  have hJ_p_mb : jacobiSym (p : ℤ) mb.natAbs = 1 := by
    have hmb_dvd_b : (mb.natAbs : ℤ) ∣ b := by
      have h1 : mb ∣ b := ⟨(g : ℤ) * (2 : ℤ) ^ kb, by rw [hb_eq, hb0_fac]; ring⟩
      exact Int.natAbs_dvd.mpr h1
    have hmod : (p : ℤ) % (mb.natAbs : ℤ) = a ^ 2 % (mb.natAbs : ℤ) := by
      have hsub : (mb.natAbs : ℤ) ∣ (p : ℤ) - a ^ 2 := by
        rw [hNp_Z]; exact dvd_trans hmb_dvd_b ⟨b - a, by ring⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
    rw [jacobiSym.mod_left' hmod]
    have hcop : a.gcd mb.natAbs = 1 :=
      Nat.Coprime.coprime_dvd_right (Int.natCast_dvd.mp hmb_dvd_b) hcop_a_b
    exact jacobiSym.sq_one' hcop
  -- 2) `J(r | md.natAbs) = 1`
  have hJ_r_md : jacobiSym (r : ℤ) md.natAbs = 1 := by
    have hmd_dvd_d : (md.natAbs : ℤ) ∣ d := by
      have h1 : md ∣ d := ⟨(g : ℤ) * (2 : ℤ) ^ kd, by rw [hd_eq, hd0_fac]; ring⟩
      exact Int.natAbs_dvd.mpr h1
    have hmod : (r : ℤ) % (md.natAbs : ℤ) = c ^ 2 % (md.natAbs : ℤ) := by
      have hsub : (md.natAbs : ℤ) ∣ (r : ℤ) - c ^ 2 := by
        rw [hNr_Z]; exact dvd_trans hmd_dvd_d ⟨d - c, by ring⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
    rw [jacobiSym.mod_left' hmod]
    have hcop : c.gcd md.natAbs = 1 :=
      Nat.Coprime.coprime_dvd_right (Int.natCast_dvd.mp hmd_dvd_d) hcop_c_d
    exact jacobiSym.sq_one' hcop
  -- 3) `J(p * r | mD.natAbs) = 1`
  have hJ_pr_mD : jacobiSym ((p * r : ℕ) : ℤ) mD.natAbs = 1 := by
    have hmD_dvd_D0 : (mD.natAbs : ℤ) ∣ D0 :=
      Int.natAbs_dvd.mpr ⟨(2 : ℤ) ^ kD, by rw [hD0_fac]; ring⟩
    have hcop_b0_mD : b0.gcd mD.natAbs = 1 := by
      by_contra hnc
      set l := (Nat.gcd b0.natAbs mD.natAbs).minFac
      have hl : l.Prime := Nat.minFac_prime hnc
      have hlb0 : (l : ℤ) ∣ b0 :=
        Int.natCast_dvd.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      have hlD0 : (l : ℤ) ∣ D0 :=
        dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (Nat.minFac_dvd _)
          (Nat.gcd_dvd_right _ _))) hmD_dvd_D0
      have hlad0 : (l : ℤ) ∣ a * d0 := by
        have := dvd_sub (dvd_mul_of_dvd_left hlb0 c) hlD0
        have h1 : b0 * c - D0 = a * d0 := by dsimp only [D0]; ring
        rwa [h1] at this
      have hlad0_nat : l ∣ a.natAbs * d0.natAbs := by
        have := Int.natCast_dvd.mp hlad0; rwa [Int.natAbs_mul] at this
      rcases hl.dvd_mul.mp hlad0_nat with hla | hld0
      · have hlb : l ∣ b.natAbs := by
          have : b.natAbs = g * b0.natAbs := by
            have := congrArg Int.natAbs hb_eq; simpa [Int.natAbs_mul] using this
          rw [this]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp hlb0) g
        exact hl.ne_one (Nat.dvd_one.mp (hcop_a_b ▸ Nat.dvd_gcd hla hlb))
      · exact hl.ne_one (Nat.dvd_one.mp (hcop_bd ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hlb0) hld0))
    have hcop_d0_mD : d0.gcd mD.natAbs = 1 := by
      by_contra hnc
      set l := (Nat.gcd d0.natAbs mD.natAbs).minFac
      have hl : l.Prime := Nat.minFac_prime hnc
      have hld0 : (l : ℤ) ∣ d0 :=
        Int.natCast_dvd.mpr (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      have hlD0 : (l : ℤ) ∣ D0 :=
        dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (Nat.minFac_dvd _)
          (Nat.gcd_dvd_right _ _))) hmD_dvd_D0
      have hlb0c : (l : ℤ) ∣ b0 * c := by
        have := dvd_add hlD0 (dvd_mul_of_dvd_right hld0 a)
        have h1 : D0 + a * d0 = b0 * c := by dsimp only [D0]; ring
        rwa [h1] at this
      have hlb0c_nat : l ∣ b0.natAbs * c.natAbs := by
        have := Int.natCast_dvd.mp hlb0c; rwa [Int.natAbs_mul] at this
      rcases hl.dvd_mul.mp hlb0c_nat with hlb0 | hlc
      · exact hl.ne_one (Nat.dvd_one.mp (hcop_bd ▸ Nat.dvd_gcd hlb0 (Int.natCast_dvd.mp hld0)))
      · have hld : l ∣ d.natAbs := by
          have : d.natAbs = g * d0.natAbs := by
            have := congrArg Int.natAbs hd_eq; simpa [Int.natAbs_mul] using this
          rw [this]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp hld0) g
        exact hl.ne_one (Nat.dvd_one.mp (hcop_c_d ▸ Nat.dvd_gcd hlc hld))
    have hcop_p_mD : (p : ℤ).gcd mD.natAbs = 1 := by
      by_contra hnc
      have hgdvd : Nat.gcd p mD.natAbs = p :=
        ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p mD.natAbs)).resolve_left (fun h1 => hnc h1)
      have hpmD : p ∣ mD.natAbs := hgdvd ▸ Nat.gcd_dvd_right p mD.natAbs
      have hpD0 : (p : ℤ) ∣ D0 := dvd_trans (Int.ofNat_dvd.mpr hpmD) hmD_dvd_D0
      have hpb0r : (p : ℤ) ∣ b0 ^ 2 * (r : ℤ) := by
        have h1 : b0 ^ 2 * (r : ℤ) =
            d0 ^ 2 * (p : ℤ) + D0 * (b0 * c + a * d0 - (g : ℤ) * b0 * d0) := by
          linarith [hpoly_id]
        rw [h1]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hpD0 _)
      have hnat : p ∣ b0.natAbs ^ 2 * r := Int.ofNat_dvd.mp (by simpa [sq_abs] using hpb0r)
      rcases hp.dvd_mul.mp hnat with hpb0 | hpr'
      · exact hpb (dvd_trans (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hpb0))
          ⟨(g : ℤ), by rw [hb_eq]; ring⟩)
      · exact hpr_ne (((Nat.dvd_prime hr).mp hpr').resolve_left hp.ne_one)
    have hmod_pr : (b0 ^ 2 * ((p * r : ℕ) : ℤ)) % (mD.natAbs : ℤ) =
        ((d0 * (p : ℤ)) ^ 2) % (mD.natAbs : ℤ) := by
      have hsub : (mD.natAbs : ℤ) ∣ b0 ^ 2 * ((p * r : ℕ) : ℤ) - (d0 * (p : ℤ)) ^ 2 := by
        have h1 : b0 ^ 2 * ((p * r : ℕ) : ℤ) - (d0 * (p : ℤ)) ^ 2 =
            (p : ℤ) * (b0 ^ 2 * (r : ℤ) - d0 ^ 2 * (p : ℤ)) := by push_cast; ring
        rw [h1, hpoly_id]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hmD_dvd_D0 _) _
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
    have hcop_dp : (d0 * (p : ℤ)).gcd mD.natAbs = 1 := by
      simpa [Int.gcd, Int.natAbs_mul] using Nat.Coprime.mul_left hcop_d0_mD hcop_p_mD
    have hsq_b0 : jacobiSym b0 mD.natAbs ^ 2 = 1 := jacobiSym.sq_one hcop_b0_mD
    have hJmul : jacobiSym (b0 ^ 2 * ((p * r : ℕ) : ℤ)) mD.natAbs = 1 := by
      rw [jacobiSym.mod_left' hmod_pr]
      exact jacobiSym.sq_one' hcop_dp
    rw [jacobiSym.mul_left, jacobiSym.pow_left, hsq_b0, one_mul] at hJmul
    exact hJmul
  -- Collapse all four Jacobi symbols using `jacobiSym_eq_of_odd_part_one`!
  have hJb0 := jacobiSym_eq_of_odd_part_one hb0_fac hmb_odd hodd_p hJ_p_mb
  have hJd0 := jacobiSym_eq_of_odd_part_one hd0_fac hmd_odd hodd_r hJ_r_md
  have hJD0 : jacobiSym D0 p * jacobiSym (-D0) r =
      ZMod.χ₄ r * (ZMod.χ₈ ((p * r : ℕ) : ZMod 8)) ^ kD *
        (if mD % 4 = 3 ∧ (p * r) % 4 = 3 then -1 else 1) := by
    have hneg : jacobiSym (-D0) r = ZMod.χ₄ r * jacobiSym D0 r := by
      rw [show -D0 = -1 * D0 by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr hodd_r)]
    have hprod : jacobiSym D0 p * jacobiSym D0 r = jacobiSym D0 (p * r) :=
      (jacobiSym.mul_right' D0 hp.ne_zero hr.ne_zero).symm
    rw [hneg, show jacobiSym D0 p * (ZMod.χ₄ r * jacobiSym D0 r) =
      ZMod.χ₄ r * (jacobiSym D0 p * jacobiSym D0 r) by ring, hprod,
      jacobiSym_eq_of_odd_part_one hD0_fac hmD_odd hodd_pr hJ_pr_mD]
    ring
  rw [hlhs_simp, show jacobiSym b0 p * jacobiSym d0 r * jacobiSym D0 p * jacobiSym (-D0) r =
      jacobiSym b0 p * jacobiSym d0 r * (jacobiSym D0 p * jacobiSym (-D0) r) by ring,
    hJb0, hJd0, hJD0]
  -- Finish purely by 2-adic / mod-8 arithmetic using the 3 standalone helpers!
  have hkb_kd_zero : kb = 0 ∨ kd = 0 := by
    by_contra hboth
    push Not at hboth
    have h2b0 : 2 ∣ b0.natAbs := by
      have : (2 : ℤ) ∣ b0 := ⟨(2 : ℤ) ^ (kb - 1) * mb, by
        rw [hb0_fac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
      exact Int.natCast_dvd.mp this
    have h2d0 : 2 ∣ d0.natAbs := by
      have : (2 : ℤ) ∣ d0 := ⟨(2 : ℤ) ^ (kd - 1) * md, by
        rw [hd0_fac, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
      exact Int.natCast_dvd.mp this
    exact (by norm_num : ¬ (2 : ℕ) ∣ 1) (hcop_bd ▸ Nat.dvd_gcd h2b0 h2d0)
  rw [hilbertSign2_coord_val, χ₄_val_of_odd hodd_r, χ₈_val_of_odd hodd_p,
    χ₈_val_of_odd hodd_r, χ₈_val_of_odd hodd_pr]
  by_cases hkb0 : kb = 0
  · subst hkb0
    simp only [pow_zero, one_mul] at hb0_fac ⊢
    have hmb_eq : mb = b0 := hb0_fac.symm
    rw [hmb_eq] at hmb_odd ⊢
    by_cases hkd0 : kd = 0
    · subst hkd0
      simp only [pow_zero, one_mul] at hd0_fac ⊢
      have hmd_eq : md = d0 := hd0_fac.symm
      rw [hmd_eq] at hmd_odd ⊢
      exact quadRes_2adic_case1 ha hb hc hd h2g hb_eq hd_eq hmb_odd hmd_odd hmD_odd hD0_fac
    · exact quadRes_2adic_case3 ha hb hc hd h2g hb_eq hd_eq hmb_odd hmd_odd hkd0
        hd0_fac hD0_fac
  · have hkd0 : kd = 0 := hkb_kd_zero.resolve_left hkb0
    subst hkd0
    simp only [pow_zero, one_mul] at hd0_fac ⊢
    have hmd_eq : md = d0 := hd0_fac.symm
    rw [hmd_eq] at hmd_odd ⊢
    exact quadRes_2adic_case2 ha hb hc hd h2g hb_eq hd_eq hmb_odd hmd_odd hkb0
      hb0_fac hD0_fac

/-- **Eisenstein Quadratic Reciprocity Law**: for EVERY pair of non-associated quadratic-primary
primes `π, q` of `O = ℤ[ω]`, `quadRes π q * quadRes q π = hilbertSign2 π q`! -/
theorem quadRes_reciprocity {π q : O} (hπ : IsQuadPrimaryPrime π) (hq : IsQuadPrimaryPrime q)
    (hne : ¬ Associated π q) : quadRes π q * quadRes q π = hilbertSign2 π q := by
  have hπ2 := not_two_dvd_of_isQuadPrimary hπ.2
  have hq2 := not_two_dvd_of_isQuadPrimary hq.2
  -- Helper for inert quad-primary prime: `π = ±p`
  have hinert_eq : ∀ {x : O} {p : ℕ}, IsQuadPrimary x → p % 2 = 1 → Associated x (p : O) →
      x = (p : O) ∨ x = -(p : O) := fun {x} {p} hx hpodd hass => by
    obtain ⟨u, hu⟩ := hass.symm
    obtain ⟨s, k, hs, hk, hus⟩ := unit_eq_pm_ω_pow u
    have hpx : x = (s : O) * ω ^ k * (p : O) := by
      have : x = (u : O) * (p : O) := by rw [← hu, mul_comm]
      rw [this, hus]
    have hodd_p : ¬ (2 : O) ∣ (p : O) := by
      rw [show (p : O) = coordinateElement (p : ℤ) 0 by simp [coordinateElement],
        two_dvd_coordinateElement_iff]
      omega
    have hk0 : k = 0 := by
      have hsp : IsQuadPrimary ((s : O) * (p : O)) := by
        rcases hs with rfl | rfl
        · rw [Int.cast_one, one_mul,
            show (p : O) = coordinateElement (p : ℤ) 0 by simp [coordinateElement],
            isQuadPrimary_coordinateElement_iff]; omega
        · rw [Int.cast_neg, Int.cast_one, neg_one_mul, isQuadPrimary_neg_iff,
            show (p : O) = coordinateElement (p : ℤ) 0 by simp [coordinateElement],
            isQuadPrimary_coordinateElement_iff]; omega
      have hnd := not_two_dvd_of_isQuadPrimary hsp
      have huniq := exists_unique_quadPrimary_pow hnd
      have h0 := huniq.choose_spec.2 0 (by simpa using hsp)
      have hk' := huniq.choose_spec.2 ⟨k, hk⟩ (by
        change IsQuadPrimary (ω ^ k * ((s : O) * (p : O)))
        have : ω ^ k * ((s : O) * (p : O)) = x := by rw [hpx]; ring
        rwa [this])
      have : (⟨k, hk⟩ : Fin 3) = 0 := hk'.trans h0.symm
      exact congrArg Fin.val this
    rcases hs with rfl | rfl <;> rw [hpx, hk0] <;> simp
  -- Helper for inert × prime-norm case
  have hinert_primeN : ∀ {x y : O} {p : ℕ}, IsQuadPrimaryPrime x → IsQuadPrimaryPrime y →
      p.Prime → p % 3 = 2 → p ≠ 2 → Associated x (p : O) →
      Nat.Prime (N y) → N y ≠ 2 →
      quadRes x y * quadRes y x = hilbertSign2 x y := by
    intro x y p hx hy hp hp3 hp2 hass_x hr hr2
    have hodd_p : Odd p := hp.odd_of_ne_two hp2
    have hodd_r : Odd (N y) := hr.odd_of_ne_two hr2
    obtain ⟨c, d, hc, hd, hy_eq⟩ := isQuadPrimary_exists_coords hy.2
    have hN4_y : N y % 4 = if (d / 2) % 2 = 0 then 1 else 3 := by
      have hcast := N_coordinateElement_cast c d
      rw [← hy_eq] at hcast
      have hc' : c = 2 * (c / 2) + 1 := by omega
      have hd' : d = 2 * (d / 2) := by omega
      have hZ : (N y : ℤ) % 4 = if (d / 2) % 2 = 0 then 1 else 3 := by
        rw [hcast, hc', hd']; split_ifs with h <;> ring_nf <;> omega
      split_ifs at hZ ⊢ <;> omega
    have hyx : quadRes y x = jacobiSym (N y : ℤ) p := by
      rw [quadRes_associated_right hass_x, quadRes_inert hp hp3 hp2]
    rcases hinert_eq hx.2 (Nat.odd_iff.mp hodd_p) hass_x with rfl | rfl
    · have hxy : quadRes (p : O) y = jacobiSym (p : ℤ) (N y) := by
        simpa using quadRes_intCast_of_prime_N hy.1 hr hr2 (p : ℤ)
      rw [hxy, hyx,
        ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hodd_p) (Nat.odd_iff.mp hodd_r)]
      have hcop : (N y : ℤ).gcd p = 1 := by
        have hne_pr : N y ≠ p := fun h => by
          have : p % 3 = 1 ∨ p = 3 := by
            have hcast := N_coordinateElement_cast c d
            rw [← hy_eq, h] at hcast
            have hc3 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
            have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
            have h3 : (c ^ 2 - c * d + d ^ 2) % 3 = 0 ∨ (c ^ 2 - c * d + d ^ 2) % 3 = 1 := by
              rcases hc3 with hc3 | hc3 | hc3 <;> rcases hd3 with hd3 | hd3 | hd3 <;>
                (have h1 : c = 3 * (c / 3) + c % 3 := (Int.mul_ediv_add_emod c 3).symm;
                 have h2 : d = 3 * (d / 3) + d % 3 := (Int.mul_ediv_add_emod d 3).symm;
                 rw [h1, h2, hc3, hd3]; ring_nf; omega)
            omega
          omega
        have hnd : ¬ p ∣ N y :=
          fun h => hne_pr (((Nat.dvd_prime hr).mp h).resolve_left hp.ne_one).symm
        exact (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hsq : jacobiSym (N y : ℤ) p ^ 2 = 1 := jacobiSym.sq_one hcop
      have hmul_if : (if p % 4 = 3 ∧ N y % 4 = 3 then -jacobiSym (N y : ℤ) p
            else jacobiSym (N y : ℤ) p) * jacobiSym (N y : ℤ) p =
          if p % 4 = 3 ∧ N y % 4 = 3 then -1 else 1 := by
        split_ifs
        · rw [neg_mul, ← sq, hsq]
        · rw [← sq, hsq]
      rw [hmul_if, show (p : O) = coordinateElement (p : ℤ) 0 by simp [coordinateElement], hy_eq,
        hilbertSign2, u2_coordinateElement, v2_coordinateElement, u2_coordinateElement,
        v2_coordinateElement]
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hodd_p; omega
      have hv2 : (d / 2) % 2 = 0 ∨ (d / 2) % 2 = 1 := by omega
      rw [hy_eq] at hN4_y
      rcases hp4 with hp4 | hp4 <;> rcases hv2 with hv2 | hv2 <;>
        simp [hp4, hv2, hN4_y, show (((p : ℤ) - 1) / 2) % 2 = if p % 4 = 1 then 0 else 1 by omega]
    · have hxy : quadRes (-(p : O)) y = ZMod.χ₄ (N y) * jacobiSym (p : ℤ) (N y) := by
        rw [show -(p : O) = (-1 : O) * (p : O) by ring, quadRes_mul_left,
          quadRes_neg_one hy.1 (not_two_dvd_of_isQuadPrimary hy.2)]
        simpa using congrArg (ZMod.χ₄ (N y) * ·) (quadRes_intCast_of_prime_N hy.1 hr hr2 (p : ℤ))
      rw [hxy, hyx, mul_assoc,
        ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hodd_p) (Nat.odd_iff.mp hodd_r)]
      have hcop : (N y : ℤ).gcd p = 1 := by
        have hne_pr : N y ≠ p := fun h => by
          have hcast := N_coordinateElement_cast c d
          rw [← hy_eq, h] at hcast
          have hc3 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
          have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
          rcases hc3 with hc3 | hc3 | hc3 <;> rcases hd3 with hd3 | hd3 | hd3 <;>
            (have h1 : c = 3 * (c / 3) + c % 3 := (Int.mul_ediv_add_emod c 3).symm;
             have h2 : d = 3 * (d / 3) + d % 3 := (Int.mul_ediv_add_emod d 3).symm;
             rw [h1, h2, hc3, hd3] at hcast; ring_nf at hcast; omega)
        have hnd : ¬ p ∣ N y :=
          fun h => hne_pr (((Nat.dvd_prime hr).mp h).resolve_left hp.ne_one).symm
        exact (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hsq : jacobiSym (N y : ℤ) p ^ 2 = 1 := jacobiSym.sq_one hcop
      have hmul_if : (if p % 4 = 3 ∧ N y % 4 = 3 then -jacobiSym (N y : ℤ) p
            else jacobiSym (N y : ℤ) p) * jacobiSym (N y : ℤ) p =
          if p % 4 = 3 ∧ N y % 4 = 3 then -1 else 1 := by
        split_ifs
        · rw [neg_mul, ← sq, hsq]
        · rw [← sq, hsq]
      rw [hmul_if, show -(p : O) = coordinateElement (-(p : ℤ)) 0 by simp [coordinateElement],
        hy_eq, hilbertSign2, u2_coordinateElement, v2_coordinateElement, u2_coordinateElement,
        v2_coordinateElement]
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hodd_p; omega
      have hv2 : (d / 2) % 2 = 0 ∨ (d / 2) % 2 = 1 := by omega
      rw [hy_eq] at hN4_y
      rcases hp4 with hp4 | hp4 <;> rcases hv2 with hv2 | hv2
      · rw [ite_eq_left hv2] at hN4_y
        rw [ZMod.χ₄_nat_one_mod_four hN4_y]
        simp [hp4, hv2, hN4_y,
          show ((-(p : ℤ) - 1) / 2) % 2 = 1 by omega]
      · rw [ite_eq_right (by omega : ¬ (d / 2) % 2 = 0)] at hN4_y
        rw [ZMod.χ₄_nat_three_mod_four hN4_y]
        simp [hp4, hv2, hN4_y,
          show ((-(p : ℤ) - 1) / 2) % 2 = 1 by omega]
      · rw [ite_eq_left hv2] at hN4_y
        rw [ZMod.χ₄_nat_one_mod_four hN4_y]
        simp [hp4, hv2, hN4_y,
          show ((-(p : ℤ) - 1) / 2) % 2 = 0 by omega]
      · rw [ite_eq_right (by omega : ¬ (d / 2) % 2 = 0)] at hN4_y
        rw [ZMod.χ₄_nat_three_mod_four hN4_y]
        simp [hp4, hv2, hN4_y,
          show ((-(p : ℤ) - 1) / 2) % 2 = 0 by omega]
  rcases odd_prime_cases hπ.1 hπ2 with ⟨hp, hp2⟩ | ⟨p, hp, hp3, hp2, hass_p⟩ <;>
    rcases odd_prime_cases hq.1 hq2 with ⟨hr, hr2⟩ | ⟨r, hr, hr3, hr2, hass_r⟩
  · -- BOTH prime norm
    by_cases hpr_eq : N π = N q
    · -- Subcase D1: same prime norm `N π = N q = p` ⇒ `q = ±conjO π`!
      obtain ⟨a, b, ha, hb, rfl⟩ := isQuadPrimary_exists_coords hπ.2
      have hconj_prim : IsQuadPrimary (conjO (coordinateElement a b)) := by
        rw [conjO_coordinateElement, isQuadPrimary_coordinateElement_iff]; omega
      have hconj_dvd : q ∣ coordinateElement a b * conjO (coordinateElement a b) := by
        have hmc : coordinateElement a b * conjO (coordinateElement a b) =
            ((N (coordinateElement a b) : ℕ) : O) := by
          rw [mul_conjO_coordinateElement]
          have hN : (N (coordinateElement a b) : ℤ) = normForm (a, b) := by
            rw [N_coordinateElement_cast]; simp [normForm]
          rw [← hN]; exact (Int.cast_natCast _).symm
        rw [hmc, hpr_eq]
        obtain ⟨⟨c, d⟩, rfl⟩ := coordEquiv.surjective q
        rw [coordEquiv_apply]
        refine ⟨conjO (coordinateElement c d), ?_⟩
        rw [mul_conjO_coordinateElement]
        have hN : (N (coordinateElement c d) : ℤ) = normForm (c, d) := by
          rw [N_coordinateElement_cast]; simp [normForm]
        rw [← hN]; exact (Int.cast_natCast _).symm
      have hq_conj : Associated q (conjO (coordinateElement a b)) := by
        rcases hq.1.dvd_or_dvd hconj_dvd with h1 | h2
        · obtain ⟨u, hu⟩ := h1
          rcases hπ.1.irreducible.isUnit_or_isUnit hu with hqu | huu
          · exact absurd hqu hq.1.not_isUnit
          · exact absurd (⟨huu.unit, hu.symm⟩ : Associated q _)
              (fun h : Associated q (coordinateElement a b) => hne h.symm)
        · obtain ⟨u, hu⟩ := h2
          have hNconj : N (conjO (coordinateElement a b)) = N (coordinateElement a b) := by
            rw [conjO_coordinateElement, N_coordinateElement, N_coordinateElement]
            congr 1; ring
          have hNu : N u = 1 := by
            have := congrArg N hu
            rw [N_mul, hNconj, hpr_eq] at this
            have hpos := N_pos hq.1.ne_zero
            nlinarith
          exact ⟨((isUnit_iff_N_eq_one u).mpr hNu).unit, hu.symm⟩
      -- Since both `q` and `conjO π` are `IsQuadPrimary` and associated, `q = ±conjO π`!
      have hq_pm : q = conjO (coordinateElement a b) ∨ q = -conjO (coordinateElement a b) := by
        obtain ⟨u, hu⟩ := hq_conj.symm
        obtain ⟨s, k, hs, hk, hus⟩ := unit_eq_pm_ω_pow u
        have hqeq : q = (s : O) * ω ^ k * conjO (coordinateElement a b) := by
          have : q = (u : O) * conjO (coordinateElement a b) := by rw [← hu, mul_comm]
          rw [this, hus]
        have hsc : IsQuadPrimary ((s : O) * conjO (coordinateElement a b)) := by
          rcases hs with rfl | rfl
          · simpa using hconj_prim
          · simpa [isQuadPrimary_neg_iff] using hconj_prim
        have huniq := exists_unique_quadPrimary_pow (not_two_dvd_of_isQuadPrimary hsc)
        have h0 := huniq.choose_spec.2 0 (by simpa using hsc)
        have hk' := huniq.choose_spec.2 ⟨k, hk⟩ (by
          change IsQuadPrimary (ω ^ k * ((s : O) * conjO (coordinateElement a b)))
          have : ω ^ k * ((s : O) * conjO (coordinateElement a b)) = q := by rw [hqeq]; ring
          rw [this]; exact hq.2)
        have hk0 : k = 0 := congrArg Fin.val (hk'.trans h0.symm)
        rcases hs with rfl | rfl <;> rw [hqeq, hk0] <;> simp
      have hsum : coordinateElement a b + conjO (coordinateElement a b) =
          ((2 * a - b : ℤ) : O) := by
        rw [conjO_coordinateElement, coordinateElement_add,
          show ((2 * a - b : ℤ) : O) = coordinateElement (2 * a - b) 0 by simp [coordinateElement]]
        exact congrArg₂ coordinateElement (by ring) (by ring)
      have hcongr1 : coordinateElement a b ∣
          conjO (coordinateElement a b) - ((2 * a - b : ℤ) : O) :=
        ⟨-1, by linear_combination hsum⟩
      have hcongr2 : conjO (coordinateElement a b) ∣
          coordinateElement a b - ((2 * a - b : ℤ) : O) :=
        ⟨-1, by linear_combination hsum⟩
      have hndvd : ¬ coordinateElement a b ∣ conjO (coordinateElement a b) := by
        intro hd
        obtain ⟨u, hu⟩ := hd
        have hNconj : N (conjO (coordinateElement a b)) = N (coordinateElement a b) := by
          rw [conjO_coordinateElement, N_coordinateElement, N_coordinateElement]; congr 1; ring
        have hNu : N u = 1 := by
          have := congrArg N hu; rw [N_mul, hNconj] at this
          have := N_pos hπ.1.ne_zero; nlinarith
        exact hne
          (Associated.trans ⟨((isUnit_iff_N_eq_one u).mpr hNu).unit, hu.symm⟩ hq_conj.symm)
      have hprod_conj : quadRes (coordinateElement a b) (conjO (coordinateElement a b)) *
          quadRes (conjO (coordinateElement a b)) (coordinateElement a b) = 1 := by
        have hconj_pr : Prime (conjO (coordinateElement a b)) := hq_conj.prime hq.1
        have hconj_N : N (conjO (coordinateElement a b)) = N (coordinateElement a b) := by
          rw [conjO_coordinateElement, N_coordinateElement, N_coordinateElement]; congr 1; ring
        rw [quadRes_congr hcongr1, quadRes_congr hcongr2,
          quadRes_intCast_of_prime_N hπ.1 hp hp2 (2 * a - b),
          quadRes_intCast_of_prime_N hconj_pr (hconj_N ▸ hp) (hconj_N ▸ hp2) (2 * a - b),
          hconj_N, ← sq]
        have hnz : quadRes (conjO (coordinateElement a b)) (coordinateElement a b) ≠ 0 :=
          (quadRes_eq_zero_iff hπ.1 hπ2 _).not.mpr hndvd
        rw [quadRes_congr hcongr1, quadRes_intCast_of_prime_N hπ.1 hp hp2 (2 * a - b)] at hnz
        have hcop : (2 * a - b).gcd (N (coordinateElement a b)) = 1 := by
          by_contra hnc
          exact hnz (jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero, hnc⟩)
        exact jacobiSym.sq_one hcop
      have hH_conj : hilbertSign2 (coordinateElement a b) (conjO (coordinateElement a b)) = 1 := by
        rw [conjO_coordinateElement, hilbertSign2, u2_coordinateElement, v2_coordinateElement,
          u2_coordinateElement, v2_coordinateElement]
        have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        have hb4 : b % 4 = 0 ∨ b % 4 = 2 := by omega
        rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4 <;>
          (have hu1 : ((a - 1) / 2) % 2 = if a % 4 = 1 then 0 else 1 := by omega
           have hv1 : (b / 2) % 2 = if b % 4 = 0 then 0 else 1 := by omega
           have hu2 : ((a - b - 1) / 2) % 2 = if (a - b) % 4 = 1 then 0 else 1 := by omega
           have hv2 : ((-b) / 2) % 2 = if b % 4 = 0 then 0 else 1 := by omega
           simp [ha4, hb4, hu1, hv1, hu2, hv2, show (a - b) % 4 = (a % 4 - b % 4) % 4 by omega])
      rcases hq_pm with rfl | rfl
      · rw [hprod_conj, hH_conj]
      · rw [quadRes_associated_right (⟨-1, by simp⟩ : Associated (-conjO (coordinateElement a b))
            (conjO (coordinateElement a b))),
          show -conjO (coordinateElement a b) = (-1 : O) * conjO (coordinateElement a b) by ring,
          quadRes_mul_left, quadRes_neg_one hπ.1 hπ2,
          show quadRes (coordinateElement a b) (conjO (coordinateElement a b)) *
            (ZMod.χ₄ (N (coordinateElement a b)) *
              quadRes (conjO (coordinateElement a b)) (coordinateElement a b)) =
            ZMod.χ₄ (N (coordinateElement a b)) *
              (quadRes (coordinateElement a b) (conjO (coordinateElement a b)) *
                quadRes (conjO (coordinateElement a b)) (coordinateElement a b)) by ring,
          hprod_conj, mul_one,
          hilbertSign2_symm,
          hilbertSign2_mul_left (isQuadPrimary_neg_iff.mpr isQuadPrimary_one) hconj_prim,
          hilbertSign2_neg_one_left hπ.2, hilbertSign2_symm, hH_conj, mul_one]
    · -- Subcase D2: distinct prime norms!
      obtain ⟨a, b, ha, hb, rfl⟩ := isQuadPrimary_exists_coords hπ.2
      obtain ⟨c, d, hc, hd, rfl⟩ := isQuadPrimary_exists_coords hq.2
      exact quadRes_reciprocity_distinct_prime_N ha hb hc hd hπ.1 hq.1 hp hr hp2 hr2 hpr_eq
  · -- `π` prime norm, `q` inert
    rw [mul_comm, hilbertSign2_symm]
    exact hinert_primeN hq hπ hr hr3 hr2 hass_r hp hp2
  · -- `π` inert, `q` prime norm
    exact hinert_primeN hπ hq hp hp3 hp2 hass_p hr hr2
  · -- BOTH inert (`π = ±p`, `q = ±r`, `p ≠ r`!)
    have hpr_ne : p ≠ r := fun h => by
      subst h; exact hne (hass_p.trans hass_r.symm)
    have hcop_pr : (p : ℤ).gcd r = 1 :=
      (hr.coprime_iff_not_dvd.mpr fun h =>
        hpr_ne (((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one).symm).symm
    have hcop_rp : (r : ℤ).gcd p = 1 :=
      (hp.coprime_iff_not_dvd.mpr fun h =>
        hpr_ne (((Nat.dvd_prime hr).mp h).resolve_left hp.ne_one)).symm
    have h1 : quadRes π q = 1 := by
      rw [quadRes_associated_right hass_r, quadRes_inert hr hr3 hr2]
      have hN : N π = p ^ 2 := by
        rw [show N π = N (p : O) by
              simp only [N, Ideal.span_singleton_eq_span_singleton.mpr hass_p],
          N_natCast]
      rw [hN, Nat.cast_pow]
      exact jacobiSym.sq_one' hcop_pr
    have h2 : quadRes q π = 1 := by
      rw [quadRes_associated_right hass_p, quadRes_inert hp hp3 hp2]
      have hN : N q = r ^ 2 := by
        rw [show N q = N (r : O) by
              simp only [N, Ideal.span_singleton_eq_span_singleton.mpr hass_r],
          N_natCast]
      rw [hN, Nat.cast_pow]
      exact jacobiSym.sq_one' hcop_rp
    rw [h1, h2, mul_one]
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hrodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    rcases hinert_eq hπ.2 hpodd hass_p with rfl | rfl <;>
      rcases hinert_eq hq.2 hrodd hass_r with rfl | rfl
    · rw [show (p : O) = ((p : ℤ) : O) by simp, show (r : O) = ((r : ℤ) : O) by simp,
        hilbertSign2_intCast]
    · rw [show (p : O) = ((p : ℤ) : O) by simp, show -(r : O) = ((-(r : ℤ) : ℤ) : O) by simp,
        hilbertSign2_intCast]
    · rw [show -(p : O) = ((-(p : ℤ) : ℤ) : O) by simp, show (r : O) = ((r : ℤ) : O) by simp,
        hilbertSign2_intCast]
    · rw [show -(p : O) = ((-(p : ℤ) : ℤ) : O) by simp,
        show -(r : O) = ((-(r : ℤ) : ℤ) : O) by simp, hilbertSign2_intCast]

/-! ### Section 5: Composite `quadJacobi` and Quadratic Hecke Characters -/

/-- Composite Eisenstein quadratic Jacobi symbol `(α / β)₂` for any odd `β ≠ 0`. -/
def quadJacobi (α β : O) : ℤ :=
  if β ≠ 0 ∧ ¬ (2 : O) ∣ β then
    ((UniqueFactorizationMonoid.factors β).map fun ρ => quadRes α ρ).prod
  else 0

private lemma prod_map_quadRes_of_rel (α : O) {s t : Multiset O}
    (h : Multiset.Rel Associated s t) :
    (s.map fun ρ => quadRes α ρ).prod = (t.map fun ρ => quadRes α ρ).prod := by
  induction h with
  | zero => simp
  | cons hab _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, quadRes_associated_right hab, ih]

lemma quadJacobi_associated_right (α : O) {β₁ β₂ : O} (hass : Associated β₁ β₂) :
    quadJacobi α β₁ = quadJacobi α β₂ := by
  have hnz : β₁ ≠ 0 ↔ β₂ ≠ 0 := ⟨fun h0 h => h0 (hass.eq_zero_iff.mpr h),
    fun h0 h => h0 (hass.eq_zero_iff.mp h)⟩
  have h2 : (2 : O) ∣ β₁ ↔ (2 : O) ∣ β₂ :=
    ⟨fun h => h.trans hass.dvd, fun h => h.trans hass.symm.dvd⟩
  by_cases hc1 : β₁ ≠ 0 ∧ ¬ (2 : O) ∣ β₁
  · have hc2 : β₂ ≠ 0 ∧ ¬ (2 : O) ∣ β₂ := ⟨hnz.mp hc1.1, fun h => hc1.2 (h2.mpr h)⟩
    rw [quadJacobi, ite_eq_left hc1, quadJacobi, ite_eq_left hc2]
    exact prod_map_quadRes_of_rel α (UniqueFactorizationMonoid.factors_unique
      (fun p hp => (UniqueFactorizationMonoid.prime_of_factor p hp).irreducible)
      (fun p hp => (UniqueFactorizationMonoid.prime_of_factor p hp).irreducible)
      ((UniqueFactorizationMonoid.factors_prod hc1.1).trans
        (hass.trans (UniqueFactorizationMonoid.factors_prod hc2.1).symm)))
  · have hc2 : ¬ (β₂ ≠ 0 ∧ ¬ (2 : O) ∣ β₂) := fun h => hc1 ⟨hnz.mpr h.1, fun h' => h.2 (h2.mp h')⟩
    rw [quadJacobi, ite_eq_right hc1, quadJacobi, ite_eq_right hc2]

lemma quadJacobi_one_right (α : O) : quadJacobi α 1 = 1 := by
  have hcond : (1 : O) ≠ 0 ∧ ¬ (2 : O) ∣ (1 : O) :=
    ⟨one_ne_zero, fun h => prime_two_O.not_isUnit (isUnit_of_dvd_one h)⟩
  rw [quadJacobi, ite_eq_left hcond, UniqueFactorizationMonoid.factors_one]
  simp

lemma quadJacobi_prime {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) (α : O) :
    quadJacobi α π = quadRes α π := by
  have hcond : π ≠ 0 ∧ ¬ (2 : O) ∣ π := ⟨hπ.ne_zero, hπ2⟩
  rw [quadJacobi, ite_eq_left hcond]
  have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors π) {π} :=
    UniqueFactorizationMonoid.factors_unique
      (fun p hp => (UniqueFactorizationMonoid.prime_of_factor p hp).irreducible)
      (fun p hp => by
        rw [Multiset.mem_singleton.mp hp]
        exact hπ.irreducible)
      ((UniqueFactorizationMonoid.factors_prod hπ.ne_zero).trans (by
        rw [Multiset.prod_singleton]; exact Associated.refl π))
  rw [prod_map_quadRes_of_rel α hrel, Multiset.map_singleton, Multiset.prod_singleton]

lemma quadJacobi_mul_right (α : O) {β₁ β₂ : O} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0)
    (h₁2 : ¬ (2 : O) ∣ β₁) (h₂2 : ¬ (2 : O) ∣ β₂) :
    quadJacobi α (β₁ * β₂) = quadJacobi α β₁ * quadJacobi α β₂ := by
  have h12_nz : β₁ * β₂ ≠ 0 := mul_ne_zero h₁ h₂
  have h12_2 : ¬ (2 : O) ∣ β₁ * β₂ := fun h => (prime_two_O.dvd_or_dvd h).elim h₁2 h₂2
  rw [quadJacobi, ite_eq_left ⟨h12_nz, h12_2⟩, quadJacobi, ite_eq_left ⟨h₁, h₁2⟩,
    quadJacobi, ite_eq_left ⟨h₂, h₂2⟩, ← Multiset.prod_add, ← Multiset.map_add]
  exact prod_map_quadRes_of_rel α (UniqueFactorizationMonoid.factors_mul h₁ h₂)

lemma quadJacobi_mul_left (α₁ α₂ : O) {β : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β) :
    quadJacobi (α₁ * α₂) β = quadJacobi α₁ β * quadJacobi α₂ β := by
  rw [quadJacobi, ite_eq_left ⟨hβ, hβ2⟩, quadJacobi, ite_eq_left ⟨hβ, hβ2⟩,
    quadJacobi, ite_eq_left ⟨hβ, hβ2⟩, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun ρ _ => quadRes_mul_left α₁ α₂ ρ

lemma quadJacobi_pow_left (α : O) (n : ℕ) {β : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β) :
    quadJacobi (α ^ n) β = quadJacobi α β ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, quadJacobi, ite_eq_left ⟨hβ, hβ2⟩]
    refine Multiset.prod_eq_one fun z hz => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hz
    have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
    have hρ2 : ¬ (2 : O) ∣ ρ := fun h => hβ2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
      (UniqueFactorizationMonoid.factors_prod hβ).dvd))
    exact quadRes_one hρp hρ2
  | succ n ih => rw [pow_succ, pow_succ, quadJacobi_mul_left _ _ hβ hβ2, ih]

lemma quadJacobi_one_left {β : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β) : quadJacobi 1 β = 1 := by
  simpa using quadJacobi_pow_left 1 0 hβ hβ2

lemma quadJacobi_ω {β : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β) : quadJacobi ω β = 1 := by
  rw [quadJacobi, ite_eq_left ⟨hβ, hβ2⟩]
  refine Multiset.prod_eq_one fun z hz => ?_
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hz
  have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
  have hρ2 : ¬ (2 : O) ∣ ρ := fun h => hβ2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
    (UniqueFactorizationMonoid.factors_prod hβ).dvd))
  exact quadRes_ω hρp hρ2

lemma quadJacobi_neg_one {β : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β) :
    quadJacobi (-1) β = ZMod.χ₄ (N β) := by
  have haux : ∀ s : Multiset O, (∀ ρ ∈ s, Prime ρ ∧ ¬ (2 : O) ∣ ρ) →
      (s.map fun ρ => quadRes (-1) ρ).prod = ZMod.χ₄ (N s.prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [N_one]
    | cons ρ s ih =>
      intro hs
      have hρ := hs ρ (Multiset.mem_cons_self ρ s)
      have hs' : ∀ q ∈ s, Prime q ∧ ¬ (2 : O) ∣ q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, N_mul, Nat.cast_mul,
        map_mul, quadRes_neg_one hρ.1 hρ.2, ih hs']
  rw [quadJacobi, ite_eq_left ⟨hβ, hβ2⟩, haux]
  · have hass := UniqueFactorizationMonoid.factors_prod hβ
    have hN : N (UniqueFactorizationMonoid.factors β).prod = N β := by
      simp only [N, Ideal.span_singleton_eq_span_singleton.mpr hass]
    rw [hN]
  · intro ρ hρ
    exact ⟨UniqueFactorizationMonoid.prime_of_factor ρ hρ,
      fun h => hβ2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hβ).dvd))⟩

lemma quadJacobi_two {β : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β) :
    quadJacobi 2 β = ZMod.χ₈ (N β) := by
  have haux : ∀ s : Multiset O, (∀ ρ ∈ s, Prime ρ ∧ ¬ (2 : O) ∣ ρ) →
      (s.map fun ρ => quadRes 2 ρ).prod = ZMod.χ₈ (N s.prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [N_one]
    | cons ρ s ih =>
      intro hs
      have hρ := hs ρ (Multiset.mem_cons_self ρ s)
      have hs' : ∀ q ∈ s, Prime q ∧ ¬ (2 : O) ∣ q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, N_mul, Nat.cast_mul,
        map_mul, quadRes_two hρ.1 hρ.2, ih hs']
  rw [quadJacobi, ite_eq_left ⟨hβ, hβ2⟩, haux]
  · have hass := UniqueFactorizationMonoid.factors_prod hβ
    have hN : N (UniqueFactorizationMonoid.factors β).prod = N β := by
      simp only [N, Ideal.span_singleton_eq_span_singleton.mpr hass]
    rw [hN]
  · intro ρ hρ
    exact ⟨UniqueFactorizationMonoid.prime_of_factor ρ hρ,
      fun h => hβ2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hβ).dvd))⟩

lemma quadJacobi_congr {α₁ α₂ β : O} (h : β ∣ α₁ - α₂) : quadJacobi α₁ β = quadJacobi α₂ β := by
  by_cases hcond : β ≠ 0 ∧ ¬ (2 : O) ∣ β
  · rw [quadJacobi, ite_eq_left hcond, quadJacobi, ite_eq_left hcond]
    congr 1
    refine Multiset.map_congr rfl fun ρ hρ => quadRes_congr
      (dvd_trans (dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hcond.1).dvd) h)
  · rw [quadJacobi, ite_eq_right hcond, quadJacobi, ite_eq_right hcond]

lemma quadJacobi_eq_zero_of_prime_dvd {α β π : O} (hβ : β ≠ 0) (hβ2 : ¬ (2 : O) ∣ β)
    (hπ : Prime π) (hπα : π ∣ α) (hπβ : π ∣ β) : quadJacobi α β = 0 := by
  rw [quadJacobi, ite_eq_left ⟨hβ, hβ2⟩]
  have hex := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hβ hπ.irreducible hπβ
  obtain ⟨ρ, hρ, hass⟩ := hex
  have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
  have hρ2 : ¬ (2 : O) ∣ ρ := fun h => hβ2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
    (UniqueFactorizationMonoid.factors_prod hβ).dvd))
  refine Multiset.prod_eq_zero ?_
  rw [Multiset.mem_map]
  exact ⟨ρ, hρ, (quadRes_eq_zero_iff hρp hρ2 α).mpr (hass.symm.dvd.trans hπα)⟩

private lemma prod_quadPrimPart_factors_eq_pm {α : O} (hα : IsQuadPrimary α) :
    ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod = α ∨
    ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod = -α := by
  have hnz := ne_zero_of_isQuadPrimary hα
  have h2 := not_two_dvd_of_isQuadPrimary hα
  have hprim : IsQuadPrimary ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod := by
    have haux : ∀ s : Multiset O, (∀ ρ ∈ s, ¬ (2 : O) ∣ ρ) →
        IsQuadPrimary (s.map quadPrimPart).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simpa using isQuadPrimary_one
      | cons ρ s ih =>
        intro hs
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact isQuadPrimary_mul (quadPrimPart_isQuadPrimary (hs ρ (Multiset.mem_cons_self _ _)))
          (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    exact haux _ fun ρ hρ h => h2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
      (UniqueFactorizationMonoid.factors_prod hnz).dvd))
  have hass : Associated ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod α := by
    have h1 : Associated ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod
        (UniqueFactorizationMonoid.factors α).prod := by
      have haux : ∀ s : Multiset O, Associated (s.map quadPrimPart).prod s.prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons ρ s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
          exact (quadPrimPart_associated ρ).mul_mul ih
      exact haux _
    exact h1.trans (UniqueFactorizationMonoid.factors_prod hnz)
  obtain ⟨u, hu⟩ := hass.symm
  obtain ⟨s, k, hs, hk, hus⟩ := unit_eq_pm_ω_pow u
  have heq : ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod =
      (s : O) * ω ^ k * α := by
    have : ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod = (u : O) * α := by
      rw [← hu, mul_comm]
    rw [this, hus]
  have hsα : IsQuadPrimary ((s : O) * α) := by
    rcases hs with rfl | rfl
    · simpa using hα
    · simpa [isQuadPrimary_neg_iff] using hα
  have huniq := exists_unique_quadPrimary_pow (not_two_dvd_of_isQuadPrimary hsα)
  have h0 := huniq.choose_spec.2 0 (by simpa using hsα)
  have hk' := huniq.choose_spec.2 ⟨k, hk⟩ (by
    change IsQuadPrimary (ω ^ k * ((s : O) * α))
    have : ω ^ k * ((s : O) * α) =
        ((UniqueFactorizationMonoid.factors α).map quadPrimPart).prod := by
      rw [heq]; ring
    rwa [this])
  have hk0 : k = 0 := congrArg Fin.val (hk'.trans h0.symm)
  rcases hs with rfl | rfl <;> rw [heq, hk0] <;> simp

/-- **Composite Eisenstein Quadratic Reciprocity**: for ALL coprime `IsQuadPrimary` `α, β`,
`quadJacobi α β * quadJacobi β α = hilbertSign2 α β`! -/
theorem quadJacobi_reciprocity_of_not_associated {α β : O}
    (hα : IsQuadPrimary α) (hβ : IsQuadPrimary β)
    (hdisj : ∀ ρ ∈ UniqueFactorizationMonoid.factors α,
      ∀ σ ∈ UniqueFactorizationMonoid.factors β, ¬ Associated ρ σ) :
    quadJacobi α β * quadJacobi β α = hilbertSign2 α β := by
  have hprod_prim : ∀ s : Multiset O, (∀ π ∈ s, IsQuadPrimaryPrime π) → IsQuadPrimary s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact isQuadPrimary_one
    | cons π s ih =>
      intro hs
      rw [Multiset.prod_cons]
      exact isQuadPrimary_mul (hs π (Multiset.mem_cons_self _ _)).2
        (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq))
  have haux : ∀ s t : Multiset O,
      (∀ π ∈ s, IsQuadPrimaryPrime π) → (∀ q ∈ t, IsQuadPrimaryPrime q) →
      (∀ π ∈ s, ∀ q ∈ t, ¬ Associated π q) →
      quadJacobi s.prod t.prod * quadJacobi t.prod s.prod = hilbertSign2 s.prod t.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro t _ ht _
      have htp := hprod_prim t ht
      rw [Multiset.prod_zero, quadJacobi_one_left (ne_zero_of_isQuadPrimary htp)
        (not_two_dvd_of_isQuadPrimary htp), quadJacobi_one_right, one_mul, hilbertSign2_one_left]
    | cons π s ih =>
      intro t hs ht hne
      have hπ := hs π (Multiset.mem_cons_self π s)
      have hs' : ∀ ρ ∈ s, IsQuadPrimaryPrime ρ := fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)
      have hsp := hprod_prim s hs'
      have htp := hprod_prim t ht
      have hπ_rec : quadJacobi π t.prod * quadJacobi t.prod π = hilbertSign2 π t.prod := by
        have hinner : ∀ u : Multiset O, (∀ q ∈ u, IsQuadPrimaryPrime q) →
            (∀ q ∈ u, ¬ Associated π q) →
            quadJacobi π u.prod * quadJacobi u.prod π = hilbertSign2 π u.prod := by
          intro u
          induction u using Multiset.induction_on with
          | empty =>
            intro _ _
            rw [Multiset.prod_zero, quadJacobi_one_right,
              quadJacobi_one_left hπ.1.ne_zero (not_two_dvd_of_isQuadPrimary hπ.2), one_mul,
              hilbertSign2_symm, hilbertSign2_one_left]
          | cons q u ihu =>
            intro hu hqne
            have hq := hu q (Multiset.mem_cons_self q u)
            have hu' : ∀ r ∈ u, IsQuadPrimaryPrime r :=
              fun r hr => hu r (Multiset.mem_cons_of_mem hr)
            have hup := hprod_prim u hu'
            rw [Multiset.prod_cons,
              quadJacobi_mul_right π hq.1.ne_zero (ne_zero_of_isQuadPrimary hup)
                (not_two_dvd_of_isQuadPrimary hq.2) (not_two_dvd_of_isQuadPrimary hup),
              quadJacobi_mul_left q u.prod hπ.1.ne_zero (not_two_dvd_of_isQuadPrimary hπ.2),
              quadJacobi_prime hq.1 (not_two_dvd_of_isQuadPrimary hq.2),
              quadJacobi_prime hπ.1 (not_two_dvd_of_isQuadPrimary hπ.2),
              hilbertSign2_symm π (q * u.prod),
              hilbertSign2_mul_left hq.2 hup π,
              hilbertSign2_symm q π, hilbertSign2_symm u.prod π]
            have h1 := quadRes_reciprocity hπ hq (hqne q (Multiset.mem_cons_self q u))
            have h2 := ihu hu' fun r hr => hqne r (Multiset.mem_cons_of_mem hr)
            calc quadRes π q * quadJacobi π u.prod * (quadRes q π * quadJacobi u.prod π)
                = (quadRes π q * quadRes q π) *
                  (quadJacobi π u.prod * quadJacobi u.prod π) := by ring
              _ = hilbertSign2 π q * hilbertSign2 π u.prod := by rw [h1, h2]
        exact hinner t ht (fun q hq => hne π (Multiset.mem_cons_self π s) q hq)
      have hs_rec := ih t hs' ht fun ρ hρ q hq => hne ρ (Multiset.mem_cons_of_mem hρ) q hq
      rw [Multiset.prod_cons,
        quadJacobi_mul_left π s.prod (ne_zero_of_isQuadPrimary htp)
          (not_two_dvd_of_isQuadPrimary htp),
        quadJacobi_mul_right t.prod hπ.1.ne_zero (ne_zero_of_isQuadPrimary hsp)
          (not_two_dvd_of_isQuadPrimary hπ.2) (not_two_dvd_of_isQuadPrimary hsp),
        hilbertSign2_mul_left hπ.2 hsp t.prod]
      calc quadJacobi π t.prod * quadJacobi s.prod t.prod *
            (quadJacobi t.prod π * quadJacobi t.prod s.prod)
          = (quadJacobi π t.prod * quadJacobi t.prod π) *
            (quadJacobi s.prod t.prod * quadJacobi t.prod s.prod) := by ring
        _ = hilbertSign2 π t.prod * hilbertSign2 s.prod t.prod := by rw [hπ_rec, hs_rec]
  set s := (UniqueFactorizationMonoid.factors α).map quadPrimPart
  set t := (UniqueFactorizationMonoid.factors β).map quadPrimPart
  have hαnz := ne_zero_of_isQuadPrimary hα
  have hβnz := ne_zero_of_isQuadPrimary hβ
  have hα2 := not_two_dvd_of_isQuadPrimary hα
  have hβ2 := not_two_dvd_of_isQuadPrimary hβ
  have hs_pr : ∀ π ∈ s, IsQuadPrimaryPrime π := by
    intro π hπ
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hπ
    have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
    have hρ2 : ¬ (2 : O) ∣ ρ := fun h => hα2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
      (UniqueFactorizationMonoid.factors_prod hαnz).dvd))
    exact quadPrimPart_isQuadPrimaryPrime hρp hρ2
  have ht_pr : ∀ q ∈ t, IsQuadPrimaryPrime q := by
    intro q hq
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hq
    have hσp := UniqueFactorizationMonoid.prime_of_factor σ hσ
    have hσ2 : ¬ (2 : O) ∣ σ := fun h => hβ2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hσ)
      (UniqueFactorizationMonoid.factors_prod hβnz).dvd))
    exact quadPrimPart_isQuadPrimaryPrime hσp hσ2
  have hst_ne : ∀ π ∈ s, ∀ q ∈ t, ¬ Associated π q := by
    intro π hπ q hq hass
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hπ
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hq
    exact hdisj ρ hρ σ hσ
      ((quadPrimPart_associated ρ).symm.trans (hass.trans (quadPrimPart_associated σ)))
  have hst := haux s t hs_pr ht_pr hst_ne
  have hχ4_sq : ∀ x : O, IsQuadPrimary x → ZMod.χ₄ (N x) * ZMod.χ₄ (N x) = 1 := fun x hx => by
    have hodd : Odd (N x) := (odd_N_iff_not_two_dvd x).mpr (not_two_dvd_of_isQuadPrimary hx)
    have h4 : N x % 4 = 1 ∨ N x % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    rcases h4 with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four h]; norm_num
  have hneg_l : ∀ x y : O, IsQuadPrimary x → IsQuadPrimary y →
      (quadJacobi (-x) y * quadJacobi y (-x) = hilbertSign2 (-x) y ↔
       quadJacobi x y * quadJacobi y x = hilbertSign2 x y) := fun x y hx hy => by
    rw [show -x = (-1 : O) * x by ring,
      quadJacobi_mul_left (-1) x (ne_zero_of_isQuadPrimary hy) (not_two_dvd_of_isQuadPrimary hy),
      quadJacobi_neg_one (ne_zero_of_isQuadPrimary hy) (not_two_dvd_of_isQuadPrimary hy),
      quadJacobi_associated_right y (show Associated ((-1 : O) * x) x from ⟨-1, by simp⟩),
      hilbertSign2_mul_left (isQuadPrimary_neg_iff.mpr isQuadPrimary_one) hx y,
      hilbertSign2_neg_one_left hy, mul_assoc]
    have hsq := hχ4_sq y hy
    constructor
    · intro h
      have h1 := congrArg (ZMod.χ₄ (N y) * ·) h
      rw [← mul_assoc, hsq, one_mul, ← mul_assoc, hsq, one_mul] at h1
      exact h1
    · intro h; rw [h]
  have hneg_r : ∀ x y : O, IsQuadPrimary x → IsQuadPrimary y →
      (quadJacobi x (-y) * quadJacobi (-y) x = hilbertSign2 x (-y) ↔
       quadJacobi x y * quadJacobi y x = hilbertSign2 x y) := fun x y hx hy => by
    rw [mul_comm (quadJacobi x (-y)), mul_comm (quadJacobi x y), hilbertSign2_symm x (-y),
      hilbertSign2_symm x y]
    exact hneg_l y x hy hx
  rcases prod_quadPrimPart_factors_eq_pm hα with hs_eq | hs_eq <;>
    rcases prod_quadPrimPart_factors_eq_pm hβ with ht_eq | ht_eq
  · rwa [hs_eq, ht_eq] at hst
  · rw [hs_eq, ht_eq] at hst; exact (hneg_r α β hα hβ).mp hst
  · rw [hs_eq, ht_eq] at hst; exact (hneg_l α β hα hβ).mp hst
  · rw [hs_eq, ht_eq] at hst
    exact (hneg_l α β hα hβ).mp ((hneg_r (-α) β (isQuadPrimary_neg_iff.mpr hα) hβ).mp hst)

private lemma exists_two_pow_mul_quadPrimary (c : O) (hc : c ≠ 0) :
    ∃ (e : ℕ) (k : Fin 3) (c₀ : O), IsQuadPrimary c₀ ∧ c = (2 : O) ^ e * ω ^ (k : ℕ) * c₀ := by
  have haux : ∀ n : ℕ, ∀ z : O, z ≠ 0 → N z = n →
      ∃ (e : ℕ) (z₀ : O), ¬ (2 : O) ∣ z₀ ∧ z = (2 : O) ^ e * z₀ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hz hNz
      by_cases h2 : (2 : O) ∣ z
      · obtain ⟨w, rfl⟩ := h2
        have hw0 : w ≠ 0 := right_ne_zero_of_mul hz
        have hNw_lt : N w < n := by
          rw [← hNz, N_mul, N_two_O]
          have := N_pos hw0
          omega
        obtain ⟨e, z₀, hz₀, hw_eq⟩ := ih (N w) hNw_lt w hw0 rfl
        exact ⟨e + 1, z₀, hz₀, by rw [hw_eq, pow_succ]; ring⟩
      · exact ⟨0, z, h2, by simp⟩
  obtain ⟨e, z₀, hz₀, hcz⟩ := haux (N c) c hc rfl
  set c₀ := quadPrimPart z₀
  have hc₀ : IsQuadPrimary c₀ := quadPrimPart_isQuadPrimary hz₀
  set j := (exists_unique_quadPrimary_pow hz₀).choose
  have hc₀_eq : c₀ = ω ^ (j : ℕ) * z₀ := by
    dsimp only [c₀]; rw [quadPrimPart, dite_eq_left hz₀]
  set k : Fin 3 := ⟨(3 - (j : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hωjk : ω ^ (k : ℕ) * ω ^ (j : ℕ) = 1 := by
    rw [← pow_add]
    have hj3 : (j : ℕ) < 3 := j.2
    have hdiv : ((3 - (j : ℕ)) % 3 + (j : ℕ)) % 3 = 0 := by omega
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hdiv
    change ω ^ ((3 - (j : ℕ)) % 3 + (j : ℕ)) = 1
    rw [hm, pow_mul, ω_cube, one_pow]
  refine ⟨e, k, c₀, hc₀, ?_⟩
  rw [hcz, hc₀_eq]
  calc (2 : O) ^ e * z₀ = (2 : O) ^ e * ((ω ^ (k : ℕ) * ω ^ (j : ℕ)) * z₀) := by rw [hωjk, one_mul]
    _ = (2 : O) ^ e * ω ^ (k : ℕ) * (ω ^ (j : ℕ) * z₀) := by ring

private lemma N_modEq_eight_of_eight_dvd {α₁ α₂ : O} (h : (8 : O) ∣ α₁ - α₂) :
    N α₁ % 8 = N α₂ % 8 := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := coordEquiv.surjective α₁
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := coordEquiv.surjective α₂
  rw [coordEquiv_apply, coordEquiv_apply] at h ⊢
  rw [coordinateElement_sub, show (8 : O) = ((8 : ℤ) : O) by norm_num,
    intCast_dvd_coordinateElement_iff] at h
  obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := h
  have h1 := N_coordinateElement_cast a₁ b₁
  have h2 := N_coordinateElement_cast a₂ b₂
  have hdiff : (N (coordinateElement a₁ b₁) : ℤ) - (N (coordinateElement a₂ b₂) : ℤ) =
      8 * (ka * (a₁ + a₂ - b₁) + kb * (b₁ + b₂ - a₂)) := by
    have ha : a₁ = a₂ + 8 * ka := by linarith
    have hb : b₁ = b₂ + 8 * kb := by linarith
    rw [h1, h2, ha, hb]; ring
  change N (coordinateElement a₁ b₁) % 8 = N (coordinateElement a₂ b₂) % 8
  omega

/-- **Modulus `4 * c` stability theorem**: for EVERY nonzero `c : O` and ALL odd `α₁, α₂` with
`(4 * c : O) ∣ α₁ - α₂`, `quadJacobi c α₁ = quadJacobi c α₂`! -/
theorem quadJacobi_eq_of_modEq_four_mul {c α₁ α₂ : O} (hc : c ≠ 0)
    (h₁2 : ¬ (2 : O) ∣ α₁) (_h₂2 : ¬ (2 : O) ∣ α₂) (h : (4 * c : O) ∣ α₁ - α₂) :
    quadJacobi c α₁ = quadJacobi c α₂ := by
  -- Shift both `α₁, α₂` by the SAME `ω^k` to make both `IsQuadPrimary`!
  set k := (exists_unique_quadPrimary_pow h₁2).choose
  set β₁ := ω ^ (k : ℕ) * α₁
  set β₂ := ω ^ (k : ℕ) * α₂
  have hβ₁ : IsQuadPrimary β₁ := (exists_unique_quadPrimary_pow h₁2).choose_spec.1
  have h4 : (4 : O) ∣ α₁ - α₂ := dvd_trans (dvd_mul_right 4 c) h
  have h2 : (2 : O) ∣ α₁ - α₂ := dvd_trans ⟨2, by norm_num⟩ h4
  have hβ₂ : IsQuadPrimary β₂ := by
    have hsub : (2 : O) ∣ β₁ - β₂ := by
      rw [show β₁ - β₂ = ω ^ (k : ℕ) * (α₁ - α₂) by ring]
      exact dvd_mul_of_dvd_right h2 _
    have := dvd_sub hβ₁ hsub
    simpa [IsQuadPrimary] using this
  have hβ_4c : (4 * c : O) ∣ β₁ - β₂ := by
    rw [show β₁ - β₂ = ω ^ (k : ℕ) * (α₁ - α₂) by ring]
    exact dvd_mul_of_dvd_right h _
  have hω_unit : IsUnit (ω ^ (k : ℕ)) := isUnit_ω.pow (k : ℕ)
  have hass₁ : Associated β₁ α₁ := associated_mul_left_of_isUnit hω_unit
  have hass₂ : Associated β₂ α₂ := associated_mul_left_of_isUnit hω_unit
  rw [← quadJacobi_associated_right c hass₁, ← quadJacobi_associated_right c hass₂]
  obtain ⟨e, j, c₀, hc₀, hcfac⟩ := exists_two_pow_mul_quadPrimary c hc
  have hβ₁nz := ne_zero_of_isQuadPrimary hβ₁
  have hβ₂nz := ne_zero_of_isQuadPrimary hβ₂
  have hβ₁2 := not_two_dvd_of_isQuadPrimary hβ₁
  have hβ₂2 := not_two_dvd_of_isQuadPrimary hβ₂
  have hc₀_dvd : c₀ ∣ β₁ - β₂ :=
    dvd_trans ⟨4 * (2 : O) ^ e * ω ^ (j : ℕ), by rw [hcfac]; ring⟩ hβ_4c
  have hβ_4 : (4 : O) ∣ β₁ - β₂ := dvd_trans (dvd_mul_right 4 c) hβ_4c
  by_cases hcom : ∃ σ ∈ UniqueFactorizationMonoid.factors c₀, σ ∣ β₁
  · obtain ⟨σ, hσ, hσβ₁⟩ := hcom
    have hσp := UniqueFactorizationMonoid.prime_of_factor σ hσ
    have hσc₀ : σ ∣ c₀ := dvd_trans (Multiset.dvd_prod hσ)
      (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isQuadPrimary hc₀)).dvd
    have hσc : σ ∣ c := dvd_trans hσc₀ ⟨(2 : O) ^ e * ω ^ (j : ℕ), by rw [hcfac]; ring⟩
    have hσβ₂ : σ ∣ β₂ := by
      have := dvd_sub hσβ₁ (dvd_trans hσc₀ hc₀_dvd)
      simpa using this
    rw [quadJacobi_eq_zero_of_prime_dvd hβ₁nz hβ₁2 hσp hσc hσβ₁,
      quadJacobi_eq_zero_of_prime_dvd hβ₂nz hβ₂2 hσp hσc hσβ₂]
  · push Not at hcom
    have hdisj₁ : ∀ σ ∈ UniqueFactorizationMonoid.factors c₀,
        ∀ ρ ∈ UniqueFactorizationMonoid.factors β₁, ¬ Associated σ ρ := fun σ hσ ρ hρ hass =>
      hcom σ hσ (dvd_trans hass.dvd (dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hβ₁nz).dvd))
    have hdisj₂ : ∀ σ ∈ UniqueFactorizationMonoid.factors c₀,
        ∀ ρ ∈ UniqueFactorizationMonoid.factors β₂, ¬ Associated σ ρ := fun σ hσ ρ hρ hass => by
      have hσβ₂ : σ ∣ β₂ := dvd_trans hass.dvd (dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hβ₂nz).dvd)
      have hσc₀ : σ ∣ c₀ := dvd_trans (Multiset.dvd_prod hσ)
        (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isQuadPrimary hc₀)).dvd
      exact hcom σ hσ (by simpa using dvd_add (dvd_trans hσc₀ hc₀_dvd) hσβ₂)
    rw [hcfac,
      quadJacobi_mul_left _ _ hβ₁nz hβ₁2, quadJacobi_mul_left _ _ hβ₁nz hβ₁2,
      quadJacobi_mul_left _ _ hβ₂nz hβ₂2, quadJacobi_mul_left _ _ hβ₂nz hβ₂2,
      quadJacobi_pow_left _ _ hβ₁nz hβ₁2, quadJacobi_pow_left _ _ hβ₂nz hβ₂2,
      quadJacobi_pow_left _ _ hβ₁nz hβ₁2, quadJacobi_pow_left _ _ hβ₂nz hβ₂2,
      quadJacobi_ω hβ₁nz hβ₁2, quadJacobi_ω hβ₂nz hβ₂2, one_pow, mul_one, mul_one]
    have h2_eq : quadJacobi 2 β₁ ^ e = quadJacobi 2 β₂ ^ e := by
      cases e with
      | zero => simp
      | succ e' =>
        have h8 : (8 : O) ∣ β₁ - β₂ :=
          dvd_trans ⟨(2 : O) ^ e' * ω ^ (j : ℕ) * c₀, by
            rw [hcfac, pow_succ]; ring⟩ hβ_4c
        rw [quadJacobi_two hβ₁nz hβ₁2, quadJacobi_two hβ₂nz hβ₂2,
          ZMod.χ₈_nat_mod_eight (N β₁), ZMod.χ₈_nat_mod_eight (N β₂),
          N_modEq_eight_of_eight_dvd h8]
    have hc₀_eq : quadJacobi c₀ β₁ = quadJacobi c₀ β₂ := by
      have hr1 := quadJacobi_reciprocity_of_not_associated hc₀ hβ₁ hdisj₁
      have hr2 := quadJacobi_reciprocity_of_not_associated hc₀ hβ₂ hdisj₂
      have hsq1 : quadJacobi β₁ c₀ * quadJacobi β₁ c₀ = 1 := by
        have hq : quadJacobi β₁ c₀ = 1 ∨ quadJacobi β₁ c₀ = -1 := by
          have hnz : quadJacobi β₁ c₀ ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr1
            have := hilbertSign2_sq c₀ β₁; rw [← hr1] at this; norm_num at this
          have hmem : ∀ s : Multiset O, (∀ ρ ∈ s, Prime ρ ∧ ¬ (2 : O) ∣ ρ) →
              (s.map fun ρ => quadRes β₁ ρ).prod = 0 ∨
              (s.map fun ρ => quadRes β₁ ρ).prod = 1 ∨
              (s.map fun ρ => quadRes β₁ ρ).prod = -1 := by
            intro s
            induction s using Multiset.induction_on with
            | empty => intro _; right; left; simp
            | cons ρ s ih =>
              intro hs
              have hρ := hs ρ (Multiset.mem_cons_self _ _)
              have h1 : quadRes β₁ ρ = 0 ∨ quadRes β₁ ρ = 1 ∨ quadRes β₁ ρ = -1 := by
                rw [quadRes, ite_eq_left hρ]; split_ifs <;> simp
              rcases h1 with h1 | h1 | h1 <;>
                rcases ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)) with h2 | h2 | h2 <;>
                simp [h1, h2]
          have h01 := hmem (UniqueFactorizationMonoid.factors c₀) fun ρ hρ =>
            ⟨UniqueFactorizationMonoid.prime_of_factor ρ hρ,
              fun h => not_two_dvd_of_isQuadPrimary hc₀
                (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
                (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isQuadPrimary hc₀)).dvd))⟩
          rw [quadJacobi,
            ite_eq_left ⟨ne_zero_of_isQuadPrimary hc₀, not_two_dvd_of_isQuadPrimary hc₀⟩] at hnz ⊢
          exact h01.resolve_left hnz
        rcases hq with hq | hq <;> rw [hq] <;> norm_num
      have hcongr : quadJacobi β₁ c₀ = quadJacobi β₂ c₀ := quadJacobi_congr hc₀_dvd
      have hH : hilbertSign2 c₀ β₁ = hilbertSign2 c₀ β₂ := by
        rw [hilbertSign2_symm c₀ β₁, hilbertSign2_symm c₀ β₂]
        exact hilbertSign2_congr_left hβ₁ hβ₂ hβ_4 c₀
      have hmul1 : quadJacobi c₀ β₁ = hilbertSign2 c₀ β₁ * quadJacobi β₁ c₀ := by
        calc quadJacobi c₀ β₁ = quadJacobi c₀ β₁ * (quadJacobi β₁ c₀ * quadJacobi β₁ c₀) := by
              rw [hsq1, mul_one]
          _ = (quadJacobi c₀ β₁ * quadJacobi β₁ c₀) * quadJacobi β₁ c₀ := by ring
          _ = hilbertSign2 c₀ β₁ * quadJacobi β₁ c₀ := by rw [hr1]
      have hmul2 : quadJacobi c₀ β₂ = hilbertSign2 c₀ β₂ * quadJacobi β₂ c₀ := by
        rw [← hcongr]
        calc quadJacobi c₀ β₂ = quadJacobi c₀ β₂ * (quadJacobi β₁ c₀ * quadJacobi β₁ c₀) := by
              rw [hsq1, mul_one]
          _ = (quadJacobi c₀ β₂ * quadJacobi β₂ c₀) * quadJacobi β₁ c₀ := by rw [hcongr]; ring
          _ = hilbertSign2 c₀ β₂ * quadJacobi β₁ c₀ := by rw [hr2]
      rw [hmul1, hmul2, hH, hcongr]
    rw [h2_eq, hc₀_eq]

private lemma not_two_dvd_of_isUnit_mk_four {c α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α)) : ¬ (2 : O) ∣ α := by
  intro h2
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : (4 * c : O) ∣ α * β - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
      map_one, hy, sub_self]
  have h1 : (2 : O) ∣ (1 : O) := by
    have := dvd_sub (dvd_mul_of_dvd_left h2 β) (dvd_trans ⟨2 * c, by ring⟩ hsub)
    simpa using this
  exact prime_two_O.not_isUnit (isUnit_of_dvd_one h1)

/-- The quadratic `MulChar` on `O ⧸ (4 * c)` induced by `α ↦ (quadJacobi c α : ℂ)`. -/
def quadResidueMulChar (c : O) (hc : c ≠ 0) :
    MulChar (O ⧸ Ideal.span ({4 * c} : Set O)) ℂ where
  toFun x :=
    if IsUnit x then
      (quadJacobi c (Ideal.Quotient.mk_surjective x).choose : ℂ)
    else 0
  map_one' := by
    have h1 : IsUnit (1 : O ⧸ Ideal.span ({4 * c} : Set O)) := isUnit_one
    rw [ite_eq_left h1]
    set α := (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({4 * c} : Set O))).choose
    have hα_mk : Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α = 1 :=
      (Ideal.Quotient.mk_surjective _).choose_spec
    have hdvd : (4 * c : O) ∣ α - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hα_mk,
        map_one, sub_self]
    have hα2 : ¬ (2 : O) ∣ α := not_two_dvd_of_isUnit_mk_four (hα_mk ▸ h1)
    have h12 : ¬ (2 : O) ∣ (1 : O) := fun h => prime_two_O.not_isUnit (isUnit_of_dvd_one h)
    rw [quadJacobi_eq_of_modEq_four_mul hc hα2 h12 hdvd, quadJacobi_one_right, Int.cast_one]
  map_mul' x y := by
    by_cases hxy : IsUnit (x * y)
    · have hx : IsUnit x := isUnit_of_mul_isUnit_left hxy
      have hy : IsUnit y := isUnit_of_mul_isUnit_right hxy
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, ← Int.cast_mul]
      congr 1
      set α := (Ideal.Quotient.mk_surjective x).choose
      set β := (Ideal.Quotient.mk_surjective y).choose
      set γ := (Ideal.Quotient.mk_surjective (x * y)).choose
      have hα_mk : Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α = x :=
        (Ideal.Quotient.mk_surjective x).choose_spec
      have hβ_mk : Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) β = y :=
        (Ideal.Quotient.mk_surjective y).choose_spec
      have hγ_mk : Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) γ = x * y :=
        (Ideal.Quotient.mk_surjective (x * y)).choose_spec
      have hα2 := not_two_dvd_of_isUnit_mk_four (hα_mk ▸ hx)
      have hβ2 := not_two_dvd_of_isUnit_mk_four (hβ_mk ▸ hy)
      have hγ2 := not_two_dvd_of_isUnit_mk_four (hγ_mk ▸ hxy)
      have hαβ2 : ¬ (2 : O) ∣ α * β := fun h => (prime_two_O.dvd_or_dvd h).elim hα2 hβ2
      have hα0 : α ≠ 0 := fun h0 => hα2 (by rw [h0]; exact dvd_zero _)
      have hβ0 : β ≠ 0 := fun h0 => hβ2 (by rw [h0]; exact dvd_zero _)
      have hdvd : (4 * c : O) ∣ γ - α * β := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
          hγ_mk, hα_mk, hβ_mk, sub_self]
      rw [quadJacobi_eq_of_modEq_four_mul hc hγ2 hαβ2 hdvd,
        quadJacobi_mul_right c hα0 hβ0 hα2 hβ2]
    · have hnot : ¬ IsUnit x ∨ ¬ IsUnit y := by
        by_contra h; push Not at h; exact hxy (h.1.mul h.2)
      rw [ite_eq_right hxy]
      rcases hnot with hnx | hny
      · rw [ite_eq_right hnx, zero_mul]
      · rw [ite_eq_right hny, mul_zero]
  map_nonunit' x hx := ite_eq_right hx

lemma quadResidueMulChar_mk_of_isUnit {c : O} (hc : c ≠ 0) {α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α)) :
    quadResidueMulChar c hc (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α) =
      (quadJacobi c α : ℂ) := by
  change (if IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α) then
      (quadJacobi c (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α)).choose : ℂ)
    else 0) = (quadJacobi c α : ℂ)
  rw [ite_eq_left hu]
  congr 1
  set β := (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α)).choose
  have hβ_mk : Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) β =
      Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α :=
    (Ideal.Quotient.mk_surjective _).choose_spec
  have hα2 := not_two_dvd_of_isUnit_mk_four hu
  have hβ2 := not_two_dvd_of_isUnit_mk_four (hβ_mk ▸ hu)
  have hdvd : (4 * c : O) ∣ β - α := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hβ_mk, sub_self]
  exact quadJacobi_eq_of_modEq_four_mul hc hβ2 hα2 hdvd

private lemma natCast_N_eq_mul_conjO (z : O) : ((N z : ℕ) : O) = z * conjO z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply, mul_conjO_coordinateElement]
  have hN : (N (coordinateElement x y) : ℤ) = normForm (x, y) := by
    rw [N_coordinateElement_cast]; simp [normForm]
  rw [← hN]; exact (Int.cast_natCast _).symm

/-- **Arbitrary-conductor quadratic Hecke character** `χ_c^{(2)}` of modulus `Ideal.span {4 * c}`
and period `4 * N c`, defined for EVERY nonzero `c : O`! -/
def quadHeckeChar (c : O) (hc : c ≠ 0) : Character where
  modulus := Ideal.span ({4 * c} : Set O)
  modulus_ne_bot := Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero (by norm_num) hc)
  residue := quadResidueMulChar c hc
  unit_trivial u := by
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) (u : O)) :=
      u.isUnit.map (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)))
    rw [quadResidueMulChar_mk_of_isUnit hc hu,
      quadJacobi_associated_right c (associated_one_iff_isUnit.mpr u.isUnit),
      quadJacobi_one_right, Int.cast_one]
  period := 4 * N c
  period_pos := Nat.mul_pos (by norm_num) (N_pos hc)
  period_mem := by
    rw [Ideal.mem_span_singleton]
    refine ⟨conjO c, ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, natCast_N_eq_mul_conjO c]
    ring

theorem quadHeckeChar_residue_pow_two (c : O) (hc : c ≠ 0) :
    (quadHeckeChar c hc).residue ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply' _ (by norm_num)]
  set u : O ⧸ Ideal.span ({4 * c} : Set O) := x.1
  have hu_unit : IsUnit u := x.isUnit
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective u
  have hx : IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) α) := hα ▸ hu_unit
  change quadResidueMulChar c hc u ^ 2 =
    (1 : MulChar (O ⧸ Ideal.span ({4 * c} : Set O)) ℂ) u
  rw [← hα, MulChar.one_apply hx, quadResidueMulChar_mk_of_isUnit hc hx]
  have hα2 := not_two_dvd_of_isUnit_mk_four hx
  have hα0 : α ≠ 0 := fun h0 => hα2 (by rw [h0]; exact dvd_zero _)
  have hcop : ∀ ρ ∈ UniqueFactorizationMonoid.factors α, ¬ ρ ∣ c := by
    intro ρ hρ hρc
    have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
    have hρα : ρ ∣ α := dvd_trans (Multiset.dvd_prod hρ)
      (UniqueFactorizationMonoid.factors_prod hα0).dvd
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : (4 * c : O) ∣ α * β - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        map_one, hy, sub_self]
    have hρ1 : ρ ∣ (1 : O) := by
      have := dvd_sub (dvd_mul_of_dvd_left hρα β) (dvd_trans (dvd_mul_of_dvd_right hρc 4) hsub)
      simpa using this
    exact hρp.not_isUnit (isUnit_of_dvd_one hρ1)
  have hsqZ : quadJacobi c α ^ 2 = 1 := by
    rw [quadJacobi, ite_eq_left ⟨hα0, hα2⟩, ← Multiset.prod_map_pow]
    refine Multiset.prod_eq_one fun z hz => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hz
    have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
    have hρ2 : ¬ (2 : O) ∣ ρ := fun h => hα2 (dvd_trans h (dvd_trans (Multiset.dvd_prod hρ)
      (UniqueFactorizationMonoid.factors_prod hα0).dvd))
    exact quadRes_sq_of_not_dvd hρp hρ2 (hcop ρ hρ)
  exact_mod_cast hsqZ

lemma idealChar_quadHeckeChar_eq_zero_of_dvd {c q : O} (hc : c ≠ 0) (hq : Prime q)
    (hdvd : q ∣ 2 * c) : idealChar (quadHeckeChar c hc) (Ideal.span ({q} : Set O)) = 0 := by
  have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) q) := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : (4 * c : O) ∣ q * β - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        map_one, hy, sub_self]
    have hq1 : q ∣ (1 : O) := by
      have := dvd_sub (dvd_mul_right q β) (dvd_trans (dvd_trans hdvd ⟨2, by ring⟩) hsub)
      simpa using this
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  rw [idealChar_span_singleton _ hq.ne_zero]
  exact MulChar.map_nonunit _ hnu

lemma idealChar_quadHeckeChar_span_odd_prime {c q : O} (hc : c ≠ 0) (hq : Prime q)
    (hq2 : ¬ (2 : O) ∣ q) :
    idealChar (quadHeckeChar c hc) (Ideal.span ({q} : Set O)) = (quadRes c q : ℂ) := by
  by_cases hqc : q ∣ c
  · rw [idealChar_quadHeckeChar_eq_zero_of_dvd hc hq (dvd_mul_of_dvd_right hqc 2),
      (quadRes_eq_zero_iff hq hq2 c).mpr hqc, Int.cast_zero]
  · have hq4c : ¬ q ∣ 4 * c := fun h => by
      rcases hq.dvd_or_dvd h with h4 | h'
      · have hq2' : q ∣ (2 : O) := hq.dvd_of_dvd_pow (by
          rw [show (2 : O) ^ 2 = 4 by norm_num]; exact h4)
        obtain ⟨u, hu⟩ := hq2'
        rcases prime_two_O.irreducible.isUnit_or_isUnit hu with h1 | h2
        · exact hq.not_isUnit h1
        · exact hq2 (dvd_of_eq_mul_isUnit hu h2)
      · exact hqc h'
    have hmax : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
    have hsup : Ideal.span ({q} : Set O) ⊔ Ideal.span ({4 * c} : Set O) = ⊤ := by
      by_contra hne
      have heq := hmax.eq_of_le hne le_sup_left
      have hmem : (4 * c : O) ∈ Ideal.span ({q} : Set O) ⊔ Ideal.span ({4 * c} : Set O) :=
        Ideal.mem_sup_right (Ideal.subset_span rfl)
      rw [← heq] at hmem
      exact hq4c (Ideal.mem_span_singleton.mp hmem)
    have h1mem : (1 : O) ∈ Ideal.span ({q} : Set O) ⊔ Ideal.span ({4 * c} : Set O) := by
      rw [hsup]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨x, hx, y, hy, hxy⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hx hy
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({4 * c} : Set O)) q) := by
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-v, by linear_combination hxy⟩
    rw [idealChar_span_singleton _ hq.ne_zero]
    change quadResidueMulChar c hc (Ideal.Quotient.mk _ q) = (quadRes c q : ℂ)
    rw [quadResidueMulChar_mk_of_isUnit hc hu, quadJacobi_prime hq hq2]

/-- **Primitive modulus-`c` quadratic Hecke character** for conductors `c` unramified at `2`
(`¬ (2 : O) ∣ c ∧ (4 : O) ∣ quadPrimPart c - 1`)! -/
def quadResidueMulCharPrim (c : O) (hc2 : ¬ (2 : O) ∣ c) :
    MulChar (O ⧸ Ideal.span ({c} : Set O)) ℂ where
  toFun x :=
    if IsUnit x then
      (quadJacobi (Ideal.Quotient.mk_surjective x).choose (quadPrimPart c) : ℂ)
    else 0
  map_one' := by
    have h1 : IsUnit (1 : O ⧸ Ideal.span ({c} : Set O)) := isUnit_one
    rw [ite_eq_left h1]
    set α := (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({c} : Set O))).choose
    have hα_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α = 1 :=
      (Ideal.Quotient.mk_surjective _).choose_spec
    have hdvd : quadPrimPart c ∣ α - 1 := by
      have hc_dvd : c ∣ α - 1 := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hα_mk,
          map_one, sub_self]
      exact (quadPrimPart_associated c).dvd.trans hc_dvd
    have hc' := quadPrimPart_isQuadPrimary hc2
    rw [quadJacobi_congr hdvd, quadJacobi_one_left (ne_zero_of_isQuadPrimary hc')
      (not_two_dvd_of_isQuadPrimary hc'), Int.cast_one]
  map_mul' x y := by
    by_cases hxy : IsUnit (x * y)
    · have hx : IsUnit x := isUnit_of_mul_isUnit_left hxy
      have hy : IsUnit y := isUnit_of_mul_isUnit_right hxy
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, ← Int.cast_mul]
      congr 1
      set α := (Ideal.Quotient.mk_surjective x).choose
      set β := (Ideal.Quotient.mk_surjective y).choose
      set γ := (Ideal.Quotient.mk_surjective (x * y)).choose
      have hα_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α = x :=
        (Ideal.Quotient.mk_surjective x).choose_spec
      have hβ_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) β = y :=
        (Ideal.Quotient.mk_surjective y).choose_spec
      have hγ_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) γ = x * y :=
        (Ideal.Quotient.mk_surjective (x * y)).choose_spec
      have hdvd : quadPrimPart c ∣ γ - α * β := by
        have hc_dvd : c ∣ γ - α * β := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
            hγ_mk, hα_mk, hβ_mk, sub_self]
        exact (quadPrimPart_associated c).dvd.trans hc_dvd
      have hc' := quadPrimPart_isQuadPrimary hc2
      rw [quadJacobi_congr hdvd, quadJacobi_mul_left α β (ne_zero_of_isQuadPrimary hc')
        (not_two_dvd_of_isQuadPrimary hc')]
    · have hnot : ¬ IsUnit x ∨ ¬ IsUnit y := by
        by_contra h; push Not at h; exact hxy (h.1.mul h.2)
      rw [ite_eq_right hxy]
      rcases hnot with hnx | hny
      · rw [ite_eq_right hnx, zero_mul]
      · rw [ite_eq_right hny, mul_zero]
  map_nonunit' x hx := ite_eq_right hx

lemma quadResidueMulCharPrim_mk_of_isUnit {c : O} (hc2 : ¬ (2 : O) ∣ c) {α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)) :
    quadResidueMulCharPrim c hc2 (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α) =
      (quadJacobi α (quadPrimPart c) : ℂ) := by
  change (if IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α) then
      (quadJacobi (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)).choose (quadPrimPart c) : ℂ)
    else 0) = (quadJacobi α (quadPrimPart c) : ℂ)
  rw [ite_eq_left hu]
  congr 1
  set β := (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)).choose
  have hβ_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) β =
      Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α :=
    (Ideal.Quotient.mk_surjective _).choose_spec
  have hdvd : quadPrimPart c ∣ β - α := by
    have hc_dvd : c ∣ β - α := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hβ_mk, sub_self]
    exact (quadPrimPart_associated c).dvd.trans hc_dvd
  exact quadJacobi_congr hdvd

/-- Primitive modulus-`c` quadratic Hecke character when `c` is unramified at `2`. -/
def quadHeckeCharPrim (c : O) (hc : c ≠ 0) (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) : Character where
  modulus := Ideal.span ({c} : Set O)
  modulus_ne_bot := Ideal.span_singleton_eq_bot.not.mpr hc
  residue := quadResidueMulCharPrim c hc2
  unit_trivial u := by
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) (u : O)) :=
      u.isUnit.map (Ideal.Quotient.mk (Ideal.span ({c} : Set O)))
    rw [quadResidueMulCharPrim_mk_of_isUnit hc2 hu]
    have hc' := quadPrimPart_isQuadPrimary hc2
    have hc'nz := ne_zero_of_isQuadPrimary hc'
    have hc'2 := not_two_dvd_of_isQuadPrimary hc'
    obtain ⟨s, k, hs, _, hus⟩ := unit_eq_pm_ω_pow u
    rw [hus, quadJacobi_mul_left _ _ hc'nz hc'2, quadJacobi_pow_left _ _ hc'nz hc'2,
      quadJacobi_ω hc'nz hc'2, one_pow, mul_one]
    rcases hs with rfl | rfl
    · rw [Int.cast_one, quadJacobi_one_left hc'nz hc'2, Int.cast_one]
    · rw [Int.cast_neg, Int.cast_one, quadJacobi_neg_one hc'nz hc'2]
      have hN4 : N (quadPrimPart c) % 4 = 1 := by
        obtain ⟨a, b, ha, hb, hcb⟩ := isQuadPrimary_exists_coords hc'
        rw [hcb, show (1 : O) = coordinateElement 1 0 by simp [coordinateElement],
          coordinateElement_sub, sub_zero, four_dvd_coordinateElement_iff] at hc4
        have hcast := N_coordinateElement_cast a b
        rw [← hcb] at hcast
        obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := hc4
        have hZ : (N (quadPrimPart c) : ℤ) % 4 = 1 := by
          have ha' : a = 4 * ka + 1 := by linarith
          have hb' : b = 4 * kb := by linarith
          rw [hcast, ha', hb']; ring_nf; omega
        omega
      rw [ZMod.χ₄_nat_one_mod_four hN4, Int.cast_one]
  period := N c
  period_pos := N_pos hc
  period_mem := by
    rw [Ideal.mem_span_singleton]
    exact ⟨conjO c, natCast_N_eq_mul_conjO c⟩

lemma idealChar_quadHeckeCharPrim_two {c : O} (hc : c ≠ 0) (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) :
    idealChar (quadHeckeCharPrim c hc hc2 hc4) (Ideal.span ({(2 : O)} : Set O)) =
      (ZMod.χ₈ (N c) : ℂ) := by
  have hmax : (Ideal.span ({(2 : O)} : Set O)).IsMaximal := isMaximal_span prime_two_O
  have hsup : Ideal.span ({(2 : O)} : Set O) ⊔ Ideal.span ({c} : Set O) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_left
    have hmem : c ∈ Ideal.span ({(2 : O)} : Set O) ⊔ Ideal.span ({c} : Set O) :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    rw [← heq] at hmem
    exact hc2 (Ideal.mem_span_singleton.mp hmem)
  have h1mem : (1 : O) ∈ Ideal.span ({(2 : O)} : Set O) ⊔ Ideal.span ({c} : Set O) := by
    rw [hsup]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at h1mem
  obtain ⟨x, hx, y, hy, hxy⟩ := h1mem
  rw [Ideal.mem_span_singleton] at hx hy
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) (2 : O)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-v, by linear_combination hxy⟩
  have hc' := quadPrimPart_isQuadPrimary hc2
  have hNc : N (quadPrimPart c) = N c := by
    simp only [N, Ideal.span_singleton_eq_span_singleton.mpr (quadPrimPart_associated c)]
  rw [idealChar_span_singleton _ prime_two_O.ne_zero]
  change quadResidueMulCharPrim c hc2 (Ideal.Quotient.mk _ 2) = _
  rw [quadResidueMulCharPrim_mk_of_isUnit hc2 hu,
    quadJacobi_two (ne_zero_of_isQuadPrimary hc') (not_two_dvd_of_isQuadPrimary hc'), hNc]

lemma idealChar_quadHeckeCharPrim_eq_zero_of_dvd {c q : O} (hc : c ≠ 0) (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) (hq : Prime q) (hqc : q ∣ c) :
    idealChar (quadHeckeCharPrim c hc hc2 hc4) (Ideal.span ({q} : Set O)) = 0 := by
  have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) q) := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : c ∣ q * β - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        map_one, hy, sub_self]
    have hq1 : q ∣ (1 : O) := by
      have := dvd_sub (dvd_mul_right q β) (dvd_trans hqc hsub)
      simpa using this
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  rw [idealChar_span_singleton _ hq.ne_zero]
  exact MulChar.map_nonunit _ hnu

lemma idealChar_quadHeckeCharPrim_span_odd_prime {c q : O} (hc : c ≠ 0) (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) (hq : Prime q) (hq2 : ¬ (2 : O) ∣ q) :
    idealChar (quadHeckeCharPrim c hc hc2 hc4) (Ideal.span ({q} : Set O)) = (quadRes c q : ℂ) := by
  by_cases hqc : q ∣ c
  · rw [idealChar_quadHeckeCharPrim_eq_zero_of_dvd hc hc2 hc4 hq hqc,
      (quadRes_eq_zero_iff hq hq2 c).mpr hqc, Int.cast_zero]
  · have hmax : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
    have hsup : Ideal.span ({q} : Set O) ⊔ Ideal.span ({c} : Set O) = ⊤ := by
      by_contra hne
      have heq := hmax.eq_of_le hne le_sup_left
      have hmem : c ∈ Ideal.span ({q} : Set O) ⊔ Ideal.span ({c} : Set O) :=
        Ideal.mem_sup_right (Ideal.subset_span rfl)
      rw [← heq] at hmem
      exact hqc (Ideal.mem_span_singleton.mp hmem)
    have h1mem : (1 : O) ∈ Ideal.span ({q} : Set O) ⊔ Ideal.span ({c} : Set O) := by
      rw [hsup]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨x, hx, y, hy, hxy⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hx hy
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) q) := by
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-v, by linear_combination hxy⟩
    rw [idealChar_span_singleton _ hq.ne_zero]
    change quadResidueMulCharPrim c hc2 (Ideal.Quotient.mk _ q) = (quadRes c q : ℂ)
    rw [quadResidueMulCharPrim_mk_of_isUnit hc2 hu]
    congr 1
    set q' := quadPrimPart q
    have hq' := quadPrimPart_isQuadPrimaryPrime hq hq2
    have hc' := quadPrimPart_isQuadPrimary hc2
    have hdisj : ∀ ρ ∈ UniqueFactorizationMonoid.factors q',
        ∀ σ ∈ UniqueFactorizationMonoid.factors (quadPrimPart c), ¬ Associated ρ σ := by
      intro ρ hρ σ hσ hass
      have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
      have hρq'_dvd : ρ ∣ q' := dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hq'.1.ne_zero).dvd
      have hρq' : Associated ρ q' := by
        obtain ⟨w, hw⟩ := hρq'_dvd
        rcases hq'.1.irreducible.isUnit_or_isUnit hw with h1 | h2
        · exact absurd h1 hρp.not_isUnit
        · exact ⟨h2.unit, hw.symm⟩
      have hσc' : σ ∣ quadPrimPart c := dvd_trans (Multiset.dvd_prod hσ)
        (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isQuadPrimary hc')).dvd
      have hqc' : q ∣ c :=
        dvd_trans (quadPrimPart_associated q).symm.dvd
          (dvd_trans hρq'.symm.dvd
            (dvd_trans hass.dvd (hσc'.trans (quadPrimPart_associated c).dvd)))
      exact hqc hqc'
    have hrec := quadJacobi_reciprocity_of_not_associated hq'.2 hc' hdisj
    rw [hilbertSign2_symm, hilbertSign2_eq_one_of_four_dvd hc4] at hrec
    have hq'q : quadJacobi q (quadPrimPart c) = quadJacobi q' (quadPrimPart c) := by
      rw [show q' = ω ^ ((exists_unique_quadPrimary_pow hq2).choose : ℕ) * q by
        dsimp only [q']; rw [quadPrimPart, dite_eq_left hq2],
        quadJacobi_mul_left _ _ (ne_zero_of_isQuadPrimary hc') (not_two_dvd_of_isQuadPrimary hc'),
        quadJacobi_pow_left _ _ (ne_zero_of_isQuadPrimary hc') (not_two_dvd_of_isQuadPrimary hc'),
        quadJacobi_ω (ne_zero_of_isQuadPrimary hc') (not_two_dvd_of_isQuadPrimary hc'),
        one_pow, one_mul]
    have hc'c : quadJacobi (quadPrimPart c) q' = quadRes c q := by
      rw [quadJacobi_prime hq'.1 (not_two_dvd_of_isQuadPrimary hq'.2),
        quadRes_associated_right (quadPrimPart_associated q),
        show quadPrimPart c = ω ^ ((exists_unique_quadPrimary_pow hc2).choose : ℕ) * c by
          rw [quadPrimPart, dite_eq_left hc2],
        quadRes_mul_left]
      have hωpow : quadRes (ω ^ ((exists_unique_quadPrimary_pow hc2).choose : ℕ)) q = 1 := by
        induction (exists_unique_quadPrimary_pow hc2).choose.val with
        | zero => rw [pow_zero]; exact quadRes_one hq hq2
        | succ n ih => rw [pow_succ, quadRes_mul_left, ih, quadRes_ω hq hq2, one_mul]
      rw [hωpow, one_mul]
    have hsq : quadRes c q ^ 2 = 1 := quadRes_sq_of_not_dvd hq hq2 hqc
    rw [hq'q]
    calc quadJacobi q' (quadPrimPart c)
        = quadJacobi q' (quadPrimPart c) * (quadRes c q * quadRes c q) := by
            rw [← sq, hsq, mul_one]
      _ = (quadJacobi q' (quadPrimPart c) * quadJacobi (quadPrimPart c) q') * quadRes c q := by
            rw [hc'c]; ring
      _ = quadRes c q := by rw [hrec, one_mul]

/-- The modulus-`4c` character `quadHeckeChar c` is induced by the primitive modulus-`c`
character `quadHeckeCharPrim c`, differing only at the single prime `v = ⟨2⟩`. -/
theorem isInducedBy_quadHeckeChar_quadHeckeCharPrim {c : O} (hc : c ≠ 0) (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) :
    IsInducedBy (quadHeckeChar c hc) (quadHeckeCharPrim c hc hc2 hc4) := by
  let v2 : HeightOneSpectrum O :=
    ⟨Ideal.span ({(2 : O)} : Set O),
      (Ideal.span_singleton_prime prime_two_O.ne_zero).mpr prime_two_O,
      Ideal.span_singleton_eq_bot.not.mpr prime_two_O.ne_zero⟩
  refine ⟨{v2}, fun v hv => ?_, fun v hv => ?_⟩
  · have hveq : v = v2 := Finset.mem_singleton.mp hv
    subst hveq
    exact idealChar_quadHeckeChar_eq_zero_of_dvd hc prime_two_O (dvd_mul_right 2 c)
  · set q := Submodule.IsPrincipal.generator v.asIdeal
    have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
      (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
    have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
    have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hvq ▸ v.isPrime)
    have hq2 : ¬ (2 : O) ∣ q := fun hd => by
      apply hv
      rw [Finset.mem_singleton]
      ext1
      change v.asIdeal = Ideal.span ({(2 : O)} : Set O)
      rw [hvq]
      obtain ⟨u, hu⟩ := hd
      rcases hqp.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 prime_two_O.not_isUnit
      · obtain ⟨v, rfl⟩ := h2
        exact Ideal.span_singleton_eq_span_singleton.mpr ⟨v⁻¹, by
          change q * ((v⁻¹ : Oˣ) : O) = 2
          rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
    rw [hvq, idealChar_quadHeckeChar_span_odd_prime hc hqp hq2,
      idealChar_quadHeckeCharPrim_span_odd_prime hc hc2 hc4 hqp hq2]

end

end HeckeOnERH.QuadraticReciprocity

