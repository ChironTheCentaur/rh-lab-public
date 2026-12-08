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
import HeckeOnERH.EisensteinPID
import HeckeOnERH.CubicReciprocity

/-!
# Cubic Reciprocity Supplements, Cubic Jacobi Symbol, and Arbitrary-Conductor Hecke Characters

Completes the Eisenstein cubic reciprocity package on top of `HeckeOnERH.EisensteinPID` and
`HeckeOnERH.CubicReciprocity`:

1. **Inert & split primes in `O = ℤ[ω]`**:
   - `prime_natCast_of_mod_three_eq_two`: every rational prime `l ≡ 2 (mod 3)` is prime in `O`.
   - `exists_primary_prime_of_mod_three_eq_one`: every rational prime `p ≡ 1 (mod 3)` splits as
     `p = π * conjO π` with `IsPrimaryPrime π` and `N π = p`.
   - `exists_unique_primary_unit` and `primPart`: every `z ∈ O` with `(1 - ω) ∤ z` has a unique
     unit multiple `primPart z ≡ 1 (mod 3)`.
   - `N_modEq_nine_of_modEq_nine` and `cubicRes_ω_eq_of_modEq_nine`: `(9 : O) ∣ α - β` implies
     `N α ≡ N β (mod 9)` and `(ω / π₁)₃ = (ω / π₂)₃`.
2. **Conjugation and Cubic Jacobi Symbol (`cubicJacobi`)**:
   - `cubicRes_conjO`: `(conjO α / conjO π)₃ = starRingEnd ℂ (α / π)₃`.
   - `cubicJacobi α β`: multiplicative cubic Jacobi symbol via PID prime factorization, with
     `cubicJacobi_ω` and coprime reciprocity `cubicJacobi_reciprocity_of_coprime`.
3. **Full `(1 - ω)` Supplementary Law (split, inert, and composite)**:
   - `cubicRes_one_sub_ω`: for every primary prime `π = (3m + 1) + 3n ω`,
     `cubicRes (1 - ω) π = ζ₃ ^ (Int.emod m 3).toNat`, proved via cubic Jacobi reciprocity and the
     `N = 7` prime `1 + 3ω` (zero cyclotomy).
   - `cubicJacobi_one_sub_ω` and `cubicJacobi_one_sub_ω_eq_of_modEq_nine`.
4. **Conjugate Self-Reciprocity and Unconditional Reciprocity**:
   - `cubicRes_conjO_self`: `(conjO π / π)₃ = 1` for every split primary prime `π`.
   - `cubicRes_reciprocity_of_ne`: `(π / q)₃ = (q / π)₃` for all distinct primary primes `π ≠ q`
     (including conjugate pairs `q = conjO π`).
   - `cubicJacobi_reciprocity_of_not_associated`: full reciprocity for coprime primary elements.
5. **Modulus `9 * c` Theorem and Arbitrary-Conductor Hecke Character**:
   - `cubicJacobi_eq_of_modEq_nine_mul` and `cubicRes_eq_of_modEq_nine_mul`: for every `c ≠ 0` and
     primary `α₁ ≡ α₂ (mod 9 * c)`, `cubicJacobi c α₁ = cubicJacobi c α₂`.
   - `cubicHeckeChar (c : O) (hc : c ≠ 0) : OAI.SevenEighths.HeckeFamily.Character`: Hecke
     character of modulus `Ideal.span {9 * c}` and period `9 * N c` evaluating to `cubicRes c q`
     on every primary prime `q`.
-/

set_option autoImplicit false

namespace HeckeOnERH.CubicSupplements

open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeBridge
open OAI.SevenEighths.HeckeFamily (Character coordinateElement omega elementCoeff)
open scoped BigOperators
open Classical

noncomputable section

/-! ### Section 1: Alignment, coordinates, norm mod 9, primary units, inert & split primes -/

lemma omega_eq_ω : omega = ω := rfl

lemma N_eq_eisensteinNorm (z : O) : N z = eisensteinNorm z :=
  absNorm_span_singleton_O z

lemma N_coordinateElement (a b : ℤ) :
    N (coordinateElement a b) = (a ^ 2 - a * b + b ^ 2).natAbs := by
  rw [N_eq_eisensteinNorm, eisensteinNorm_coordinateElement, normForm]

lemma N_coordinateElement_cast (a b : ℤ) :
    (N (coordinateElement a b) : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  rw [N_eq_eisensteinNorm, eisensteinNorm_cast_eq, coordEquiv_symm_coordinateElement, normForm]

lemma N_eq_zero_iff (z : O) : N z = 0 ↔ z = 0 := by
  rw [N_eq_eisensteinNorm, eisensteinNorm_eq_zero_iff]

lemma N_pos {z : O} (hz : z ≠ 0) : 0 < N z :=
  Nat.pos_of_ne_zero (mt (N_eq_zero_iff z).mp hz)

lemma isUnit_iff_N_eq_one (z : O) : IsUnit z ↔ N z = 1 := by
  rw [N_eq_eisensteinNorm, isUnit_iff_eisensteinNorm_eq_one]

lemma N_one : N 1 = 1 := by
  rw [N_eq_eisensteinNorm, eisensteinNorm_one]

lemma N_one_sub_ω : N (1 - ω) = 3 := by
  have h : (1 - ω : O) = coordinateElement 1 (-1) := by
    simp [coordinateElement, omega_eq_ω, sub_eq_add_neg]
  rw [h, N_coordinateElement]
  norm_num

lemma N_intCast (k : ℤ) : N (k : O) = k.natAbs ^ 2 := by
  have h : (k : O) = coordinateElement k 0 := by simp [coordinateElement]
  rw [h, N_coordinateElement]
  simp [sq, Int.natAbs_mul]

private lemma prime_iff_irreducible_O {x : O} : Prime x ↔ Irreducible x :=
  ⟨Prime.irreducible, UniqueFactorizationMonoid.irreducible_iff_prime.mp⟩

private lemma associated_of_dvd_prime_O {p q : O} (hp : Prime p) (hq : Prime q) (h : q ∣ p) :
    Associated q p := by
  obtain ⟨u, hu⟩ := h
  rcases hp.irreducible.isUnit_or_isUnit hu with hqu | huu
  · exact absurd hqu hq.not_isUnit
  · exact ⟨huu.unit, hu.symm⟩

lemma coordinateElement_add (a₁ b₁ a₂ b₂ : ℤ) :
    coordinateElement a₁ b₁ + coordinateElement a₂ b₂ =
      coordinateElement (a₁ + a₂) (b₁ + b₂) := by
  simp only [coordinateElement, Int.cast_add]
  ring

lemma coordinateElement_sub (a₁ b₁ a₂ b₂ : ℤ) :
    coordinateElement a₁ b₁ - coordinateElement a₂ b₂ =
      coordinateElement (a₁ - a₂) (b₁ - b₂) := by
  simp only [coordinateElement, Int.cast_sub]
  ring

lemma coordinateElement_neg (a b : ℤ) :
    -coordinateElement a b = coordinateElement (-a) (-b) := by
  simp only [coordinateElement, Int.cast_neg]
  ring

lemma coordinateElement_intCast (k : ℤ) :
    coordinateElement k 0 = (k : O) := by
  simp [coordinateElement]

lemma coordinateElement_intCast_mul (d a b : ℤ) :
    (d : O) * coordinateElement a b = coordinateElement (d * a) (d * b) := by
  simp only [coordinateElement, Int.cast_mul]
  ring

lemma coordinateElement_inj {a₁ b₁ a₂ b₂ : ℤ}
    (h : coordinateElement a₁ b₁ = coordinateElement a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h' : coordEquiv (a₁, b₁) = coordEquiv (a₂, b₂) := h
  exact Prod.mk.inj (coordEquiv.injective h')

lemma intCast_dvd_coordinateElement_iff (d a b : ℤ) :
    (d : O) ∣ coordinateElement a b ↔ d ∣ a ∧ d ∣ b := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := coordEquiv.surjective w
    rw [coordEquiv_apply, coordinateElement_intCast_mul] at hw
    obtain ⟨ha, hb⟩ := coordinateElement_inj hw
    exact ⟨⟨u, ha⟩, ⟨v, hb⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact ⟨coordinateElement u v, (coordinateElement_intCast_mul d u v).symm⟩

lemma isPrimary_coordinateElement_iff (a b : ℤ) :
    IsPrimary (coordinateElement a b) ↔ (3 : ℤ) ∣ a - 1 ∧ (3 : ℤ) ∣ b := by
  have h1 : coordinateElement a b - 1 = coordinateElement (a - 1) b := by
    have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
    rw [this, coordinateElement_sub, sub_zero]
  rw [IsPrimary, h1, show (3 : O) = ((3 : ℤ) : O) by norm_num]
  exact intCast_dvd_coordinateElement_iff 3 (a - 1) b

lemma isPrimary_exists_coords {α : O} (hα : IsPrimary α) :
    ∃ m n : ℤ, α = coordinateElement (3 * m + 1) (3 * n) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
  rw [coordEquiv_apply] at hα ⊢
  dsimp only at hα ⊢
  rw [isPrimary_coordinateElement_iff] at hα
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hα
  exact ⟨m, n, by rw [show a = 3 * m + 1 by linarith, hn]⟩

lemma isPrimary_one : IsPrimary (1 : O) := ⟨0, by simp⟩

lemma isPrimary_mul {α β : O} (hα : IsPrimary α) (hβ : IsPrimary β) : IsPrimary (α * β) := by
  obtain ⟨u, hu⟩ := hα
  obtain ⟨v, hv⟩ := hβ
  refine ⟨u * β + v, ?_⟩
  linear_combination hu * β + hv

lemma not_dvd_one_sub_ω_of_isPrimary {α : O} (hα : IsPrimary α) : ¬ (1 - ω) ∣ α := by
  intro hdvd
  have h1 : (1 - ω) ∣ α - 1 := dvd_trans one_sub_ω_dvd_three hα
  have h2 : (1 - ω) ∣ (1 : O) := by
    have := dvd_sub hdvd h1
    simpa using this
  exact prime_one_sub_ω.not_isUnit (isUnit_of_dvd_one h2)

lemma ne_zero_of_isPrimary {α : O} (hα : IsPrimary α) : α ≠ 0 := by
  intro h0
  exact not_dvd_one_sub_ω_of_isPrimary hα (by rw [h0]; exact dvd_zero _)

lemma isPrimary_intCast_iff (k : ℤ) : IsPrimary (k : O) ↔ (3 : ℤ) ∣ k - 1 := by
  rw [← coordinateElement_intCast, isPrimary_coordinateElement_iff]
  simp

/-- Congruence mod `9` in `O` implies norm congruence mod `9` in `ℕ`. -/
theorem N_modEq_nine_of_modEq_nine {α β : O} (h : (9 : O) ∣ α - β) : N α ≡ N β [MOD 9] := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := coordEquiv.surjective α
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := coordEquiv.surjective β
  simp only [coordEquiv_apply] at h ⊢
  rw [coordinateElement_sub, show (9 : O) = ((9 : ℤ) : O) by norm_num,
    intCast_dvd_coordinateElement_iff] at h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  have hsub : (N (coordinateElement a₁ b₁) : ℤ) - (N (coordinateElement a₂ b₂) : ℤ) =
      9 * (u * (a₁ + a₂ - b₁) + v * (b₁ + b₂ - a₂)) := by
    rw [N_coordinateElement_cast, N_coordinateElement_cast]
    linear_combination (a₁ + a₂ - b₁) * hu + (b₁ + b₂ - a₂) * hv
  have hzmod : (N (coordinateElement a₁ b₁) : ℤ) ≡ (N (coordinateElement a₂ b₂) : ℤ) [ZMOD 9] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(u * (a₁ + a₂ - b₁) + v * (b₁ + b₂ - a₂)), by linarith⟩
  exact Int.natCast_modEq_iff.mp hzmod

/-- `(ω / π)₃` depends only on `π mod 9`. -/
theorem cubicRes_ω_eq_of_modEq_nine {π₁ π₂ : O} (h₁ : Prime π₁) (h₁ω : ¬ Associated π₁ (1 - ω))
    (h₂ : Prime π₂) (h₂ω : ¬ Associated π₂ (1 - ω)) (h : (9 : O) ∣ π₁ - π₂) :
    cubicRes ω π₁ = cubicRes ω π₂ :=
  cubicRes_ω_eq_of_N_modEq h₁ h₁ω h₂ h₂ω (N_modEq_nine_of_modEq_nine h)

lemma one_sub_ω_dvd_intCast_iff (k : ℤ) : (1 - ω) ∣ (k : O) ↔ (3 : ℤ) ∣ k := by
  constructor
  · intro h
    have hN : N (1 - ω) ∣ N (k : O) := N_dvd_of_dvd h
    rw [N_one_sub_ω, N_intCast] at hN
    have h3 : 3 ∣ k.natAbs := Nat.prime_three.dvd_of_dvd_pow hN
    exact Int.natCast_dvd.mpr h3
  · rintro ⟨m, rfl⟩
    push_cast
    exact dvd_mul_of_dvd_left one_sub_ω_dvd_three (m : O)

lemma one_sub_ω_dvd_coordinateElement_iff (a b : ℤ) :
    (1 - ω) ∣ coordinateElement a b ↔ (3 : ℤ) ∣ a + b := by
  have heq : coordinateElement a b = ((a + b : ℤ) : O) - (b : O) * (1 - ω) := by
    simp only [coordinateElement, Int.cast_add, omega_eq_ω]
    ring
  rw [heq, dvd_sub_left (dvd_mul_left (1 - ω) (b : O))]
  exact one_sub_ω_dvd_intCast_iff (a + b)

/-- Every `z ∈ O` not divisible by `1 - ω` has a unique primary unit multiple
`u * z ≡ 1 (mod 3)`. -/
theorem exists_unique_primary_unit {z : O} (hz : ¬ (1 - ω) ∣ z) :
    ∃! u : Oˣ, IsPrimary ((u : O) * z) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective z
  simp only [coordEquiv_apply] at hz ⊢
  rw [one_sub_ω_dvd_coordinateElement_iff] at hz
  have hω_unit : IsUnit ω :=
    ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩
  let u1 : Oˣ := 1
  let un1 : Oˣ := -1
  let uω : Oˣ := hω_unit.unit
  let unω : Oˣ := -hω_unit.unit
  let uω2 : Oˣ := hω_unit.unit ^ 2
  let unω2 : Oˣ := -(hω_unit.unit ^ 2)
  have hex : ∃ u : Oˣ, IsPrimary ((u : O) * coordinateElement a b) := by
    have hmod : (a + b) % 3 ≠ 0 := fun h => hz (Int.dvd_of_emod_eq_zero h)
    have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hmul_ω : ∀ x y : ℤ, ω * coordinateElement x y = coordinateElement (-y) (x - y) := by
      intro x y
      have h0 : ω = coordinateElement 0 1 := by simp [coordinateElement, omega_eq_ω]
      rw [h0, coordinateElement_mul]; congr 1 <;> ring
    have hmul_ω2 : ω ^ 2 * coordinateElement a b = coordinateElement (b - a) (-a) := by
      rw [sq, mul_assoc, hmul_ω, hmul_ω]; congr 1 <;> ring
    rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb
    · exfalso; omega
    · refine ⟨uω2, ?_⟩
      change IsPrimary (ω ^ 2 * coordinateElement a b)
      rw [hmul_ω2, isPrimary_coordinateElement_iff]
      exact ⟨by omega, by omega⟩
    · refine ⟨unω2, ?_⟩
      change IsPrimary (-(ω ^ 2) * coordinateElement a b)
      rw [neg_mul, hmul_ω2, coordinateElement_neg, isPrimary_coordinateElement_iff]
      exact ⟨by omega, by omega⟩
    · refine ⟨u1, ?_⟩
      change IsPrimary (1 * coordinateElement a b)
      rw [one_mul, isPrimary_coordinateElement_iff]
      exact ⟨by omega, by omega⟩
    · refine ⟨unω, ?_⟩
      change IsPrimary (-ω * coordinateElement a b)
      rw [neg_mul, hmul_ω, coordinateElement_neg, isPrimary_coordinateElement_iff]
      exact ⟨by omega, by omega⟩
    · exfalso; omega
    · refine ⟨un1, ?_⟩
      change IsPrimary (-1 * coordinateElement a b)
      rw [neg_one_mul, coordinateElement_neg, isPrimary_coordinateElement_iff]
      exact ⟨by omega, by omega⟩
    · exfalso; omega
    · refine ⟨uω, ?_⟩
      change IsPrimary (ω * coordinateElement a b)
      rw [hmul_ω, isPrimary_coordinateElement_iff]
      exact ⟨by omega, by omega⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, fun v hv => ?_⟩
  have hsub : (3 : O) ∣ ((v : O) * (u⁻¹ : Oˣ) - 1) := by
    have h1 : (3 : O) ∣ (v : O) * coordinateElement a b - 1 := hv
    have h2 : (3 : O) ∣ (u : O) * coordinateElement a b - 1 := hu
    have h3 : (3 : O) ∣ ((v : O) * (u⁻¹ : Oˣ)) * ((u : O) * coordinateElement a b - 1) :=
      dvd_mul_of_dvd_right h2 _
    have h4 : (3 : O) ∣
        ((v : O) * coordinateElement a b - 1) -
          ((v : O) * (u⁻¹ : Oˣ)) * ((u : O) * coordinateElement a b - 1) :=
      dvd_sub h1 h3
    have hsimp :
        ((v : O) * coordinateElement a b - 1) -
          ((v : O) * (u⁻¹ : Oˣ)) * ((u : O) * coordinateElement a b - 1) =
          (v : O) * (u⁻¹ : Oˣ) - 1 := by
      have huv : ((u⁻¹ : Oˣ) : O) * (u : O) = 1 := by exact_mod_cast u.inv_mul
      calc
        ((v : O) * coordinateElement a b - 1) -
            ((v : O) * (u⁻¹ : Oˣ)) * ((u : O) * coordinateElement a b - 1)
            = (v : O) * coordinateElement a b - 1 -
                (v : O) * ((((u⁻¹ : Oˣ) : O) * (u : O)) * coordinateElement a b) +
                (v : O) * (u⁻¹ : Oˣ) := by ring
        _ = (v : O) * (u⁻¹ : Oˣ) - 1 := by rw [huv, one_mul]; ring
    rwa [hsimp] at h4
  have hneg : (3 : O) ∣ ((-(v * u⁻¹) : Oˣ) : O) + 1 := by
    have : ((-(v * u⁻¹) : Oˣ) : O) + 1 = -((v : O) * (u⁻¹ : Oˣ) - 1) := by
      simp [Units.val_mul]; ring
    rw [this]
    exact dvd_neg.mpr hsub
  have heq := unit_eq_neg_one_of_three_dvd (-(v * u⁻¹)) hneg
  have hv1 : (v * u⁻¹ : Oˣ) = 1 := by
    apply Units.ext
    simp only [Units.val_neg, Units.val_mul, Units.val_one] at heq ⊢
    linear_combination -heq
  exact eq_of_mul_inv_eq_one hv1

/-- The unique primary associate of `z` (for `(1 - ω) ∤ z`; returns `z` otherwise). -/
noncomputable def primPart (z : O) : O :=
  if h : ¬ (1 - ω) ∣ z then ((exists_unique_primary_unit h).choose : O) * z else z

lemma primPart_isPrimary {z : O} (hz : ¬ (1 - ω) ∣ z) : IsPrimary (primPart z) := by
  rw [primPart, dite_eq_left hz]
  exact (exists_unique_primary_unit hz).choose_spec.1

lemma primPart_associated (z : O) : Associated (primPart z) z := by
  by_cases hz : ¬ (1 - ω) ∣ z
  · rw [primPart, dite_eq_left hz]
    exact ⟨(exists_unique_primary_unit hz).choose⁻¹, by
      rw [mul_assoc, mul_comm z, ← mul_assoc]; simp⟩
  · rw [primPart, dite_eq_right hz]

lemma N_primPart (z : O) : N (primPart z) = N z := by
  obtain ⟨u, hu⟩ := primPart_associated z
  have h := congrArg N hu
  rw [N_mul, (isUnit_iff_N_eq_one _).mp u.isUnit, mul_one] at h
  exact h

lemma eq_primPart_of_associated_of_isPrimary {α z : O} (hass : Associated α z)
    (hα : IsPrimary α) : α = primPart z := by
  have hz : ¬ (1 - ω) ∣ z := fun h =>
    not_dvd_one_sub_ω_of_isPrimary hα (hass.dvd_iff_dvd_right.mpr h)
  obtain ⟨u, hu⟩ := hass.symm
  have hu' : IsPrimary ((u : O) * z) := by rwa [mul_comm, hu]
  have heq : u = (exists_unique_primary_unit hz).choose :=
    (exists_unique_primary_unit hz).choose_spec.2 u hu'
  rw [primPart, dite_eq_left hz, ← heq, mul_comm, hu]

lemma primPart_eq_self {z : O} (hz : IsPrimary z) : primPart z = z :=
  (eq_primPart_of_associated_of_isPrimary (Associated.refl z) hz).symm

lemma primPart_of_associated {z w : O} (h : Associated z w) (hz : ¬ (1 - ω) ∣ z) :
    primPart z = primPart w :=
  eq_primPart_of_associated_of_isPrimary ((primPart_associated z).trans h) (primPart_isPrimary hz)

lemma primPart_unit_mul (u : Oˣ) {z : O} (hz : ¬ (1 - ω) ∣ z) :
    primPart ((u : O) * z) = primPart z :=
  primPart_of_associated ⟨u⁻¹, by rw [mul_comm, ← mul_assoc]; simp⟩
    (fun h => hz ((associated_unit_mul_left z (u : O) u.isUnit).dvd_iff_dvd_right.mp h))

lemma primPart_mul {z w : O} (hz : ¬ (1 - ω) ∣ z) (hw : ¬ (1 - ω) ∣ w) :
    primPart (z * w) = primPart z * primPart w :=
  (eq_primPart_of_associated_of_isPrimary
    ((primPart_associated z).mul_mul (primPart_associated w))
    (isPrimary_mul (primPart_isPrimary hz) (primPart_isPrimary hw))).symm

lemma primPart_one : primPart 1 = 1 :=
  primPart_eq_self isPrimary_one

lemma primPart_isPrimaryPrime {π : O} (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) :
    IsPrimaryPrime (primPart π) := by
  have hndvd : ¬ (1 - ω) ∣ π := fun h =>
    hπω ((associated_of_dvd_prime_O hπ prime_one_sub_ω h).symm)
  rw [isPrimaryPrime_iff]
  exact ⟨(primPart_associated π).symm.prime hπ, primPart_isPrimary hndvd⟩

lemma unit_eq_pm_ω_pow (u : Oˣ) :
    ∃ (s : ℤ) (k : ℕ), (s = 1 ∨ s = -1) ∧ k < 3 ∧ (u : O) = (s : O) * ω ^ k := by
  obtain ⟨⟨x, y⟩, hxy⟩ := coordEquiv.surjective (u : O)
  rw [coordEquiv_apply] at hxy
  dsimp only at hxy
  have hN1 : N (coordinateElement x y) = 1 := by
    rw [hxy]; exact (isUnit_iff_N_eq_one _).mp u.isUnit
  have hnf : x ^ 2 - x * y + y ^ 2 = 1 := by
    have h1 := N_coordinateElement_cast x y
    rw [hN1] at h1
    exact_mod_cast h1.symm
  have h4 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 4 := by linarith
  have hy_bnd : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * x - y)],
    by nlinarith [sq_nonneg (2 * x - y)]⟩
  have hx_bnd : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * y - x)],
    by nlinarith [sq_nonneg (2 * y - x)]⟩
  rcases hy_bnd with ⟨hy1, hy2⟩
  rcases hx_bnd with ⟨hx1, hx2⟩
  interval_cases y <;> interval_cases x
  · refine ⟨1, 2, Or.inl rfl, by norm_num, ?_⟩
    rw [← hxy]; simp only [coordinateElement, Int.cast_neg, Int.cast_one, neg_one_mul, omega_eq_ω]
    linear_combination -ω_sq_add_ω_add_one
  · refine ⟨-1, 1, Or.inr rfl, by norm_num, ?_⟩
    rw [← hxy]; simp [coordinateElement, omega_eq_ω]
  · norm_num at hnf
  · refine ⟨-1, 0, Or.inr rfl, by norm_num, ?_⟩
    rw [← hxy]; simp [coordinateElement]
  · norm_num at hnf
  · refine ⟨1, 0, Or.inl rfl, by norm_num, ?_⟩
    rw [← hxy]; simp [coordinateElement]
  · norm_num at hnf
  · refine ⟨1, 1, Or.inl rfl, by norm_num, ?_⟩
    rw [← hxy]; simp [coordinateElement, omega_eq_ω]
  · refine ⟨-1, 2, Or.inr rfl, by norm_num, ?_⟩
    rw [← hxy]; simp only [coordinateElement, Int.cast_one, one_mul, Int.cast_neg, omega_eq_ω]
    linear_combination ω_sq_add_ω_add_one

/-- Every rational prime `l ≡ 2 (mod 3)` remains prime (inert) in `O = ℤ[ω]`. -/
theorem prime_natCast_of_mod_three_eq_two {l : ℕ} (hl : l.Prime) (hl3 : l % 3 = 2) :
    Prime (l : O) := by
  rw [prime_iff_irreducible_O]
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_N_eq_one, N_natCast]
    have := hl.two_le
    nlinarith
  · intro x y hxy
    have hN : l ^ 2 = N x * N y := by rw [← N_natCast, hxy, N_mul]
    have hx_dvd : N x ∣ l ^ 2 := ⟨N y, hN⟩
    rw [Nat.dvd_prime_pow hl] at hx_dvd
    rcases hx_dvd with ⟨k, hk2, hNx⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact Or.inl ((isUnit_iff_N_eq_one x).mpr (by simpa using hNx))
    · exfalso
      rw [pow_one] at hNx
      obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective x
      rw [coordEquiv_apply] at hNx
      have hZ : (l : ℤ) = a ^ 2 - a * b + b ^ 2 := by
        rw [← hNx, N_coordinateElement_cast]
      have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      have hmod : (a ^ 2 - a * b + b ^ 2) % 3 = (l : ℤ) % 3 := by rw [hZ]
      have hlZ : (l : ℤ) % 3 = 2 := by omega
      have hsq : (a ^ 2 - a * b + b ^ 2) % 3 =
          ((a % 3) ^ 2 - (a % 3) * (b % 3) + (b % 3) ^ 2) % 3 := by
        have h1 := Int.emod_add_mul_ediv a 3
        have h2 := Int.emod_add_mul_ediv b 3
        have h1' : a - a % 3 = 3 * (a / 3) := by linarith
        have h2' : b - b % 3 = 3 * (b / 3) := by linarith
        have hdiff : (a ^ 2 - a * b + b ^ 2) -
            ((a % 3) ^ 2 - (a % 3) * (b % 3) + (b % 3) ^ 2) =
            3 * ((a / 3) * (a + a % 3 - b) + (b / 3) * (b + b % 3 - a % 3)) := by
          linear_combination (a + a % 3 - b) * h1' + (b + b % 3 - a % 3) * h2'
        omega
      rw [hsq, hlZ] at hmod
      rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb <;>
        rw [ha, hb] at hmod <;> norm_num at hmod
    · right
      rw [isUnit_iff_N_eq_one]
      rw [hNx] at hN
      nlinarith [pow_pos hl.pos 2]

theorem isPrimaryPrime_neg_natCast_of_mod_three_eq_two {l : ℕ} (hl : l.Prime) (hl3 : l % 3 = 2) :
    IsPrimaryPrime (-(l : O)) :=
  isPrimaryPrime_neg_natCast hl3 (prime_natCast_of_mod_three_eq_two hl hl3)

lemma mul_conjO (z : O) : z * conjO z = (N z : O) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply]
  dsimp only
  rw [mul_conjO_coordinateElement]
  have hcast : (normForm (a, b) : ℤ) = (N (coordinateElement a b) : ℤ) := by
    rw [N_coordinateElement_cast, normForm]
  have hO := congrArg (Int.cast (R := O)) hcast
  simpa using hO

/-- Every rational prime `p ≡ 1 (mod 3)` splits in `O` as `p = π * conjO π` with `IsPrimaryPrime π`
and `N π = p`. -/
theorem exists_primary_prime_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ π : O, IsPrimaryPrime π ∧ N π = p ∧ π * conjO π = (p : O) := by
  have : Fact p.Prime := ⟨hp⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    have hpow : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    calc
      (u : ZMod p) ^ 3 = ((u ^ 3 : (ZMod p)ˣ) : ZMod p) := (Units.val_pow_eq_pow_val u 3).symm
      _ = 1 := by rw [hpow, Units.val_one]
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    omega
  have hpoly : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hu3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
  set x : ℤ := ((u : ZMod p).val : ℤ)
  have hpdvdZ : (p : ℤ) ∣ x ^ 2 + x + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [x]
    simpa [ZMod.natCast_zmod_val] using hpoly
  have hpdvdO : (p : O) ∣ ((x : O) - ω) * ((x : O) - ω ^ 2) := by
    have hfac : ((x : O) - ω) * ((x : O) - ω ^ 2) = (x : O) ^ 2 + (x : O) + 1 := by
      linear_combination -(x : O) * ω_sq_add_ω_add_one + ω_cube
    rw [hfac]
    have hmap := map_dvd (Int.castRingHom O) hpdvdZ
    simpa using hmap
  have hnot1 : ¬ (p : O) ∣ (x : O) - ω := by
    have hco : (x : O) - ω = coordinateElement x (-1) := by
      simp [coordinateElement, omega_eq_ω, sub_eq_add_neg]
    rw [hco, show (p : O) = ((p : ℤ) : O) by norm_num, intCast_dvd_coordinateElement_iff]
    rintro ⟨_, h1⟩
    have hle := Int.le_of_dvd (by norm_num) (dvd_neg.mp h1)
    have := hp.two_le
    omega
  have hnot2 : ¬ (p : O) ∣ (x : O) - ω ^ 2 := by
    have hco : (x : O) - ω ^ 2 = coordinateElement (x + 1) 1 := by
      simp only [coordinateElement, Int.cast_add, Int.cast_one, one_mul, omega_eq_ω]
      linear_combination -ω_sq_add_ω_add_one
    rw [hco, show (p : O) = ((p : ℤ) : O) by norm_num, intCast_dvd_coordinateElement_iff]
    rintro ⟨_, h1⟩
    have hle := Int.le_of_dvd (by norm_num) h1
    have := hp.two_le
    omega
  have hnotprime : ¬ Prime (p : O) := fun hpr =>
    (hpr.dvd_or_dvd hpdvdO).elim hnot1 hnot2
  have hnotirr : ¬ Irreducible (p : O) := fun hirr =>
    hnotprime (prime_iff_irreducible_O.mpr hirr)
  have hnotu : ¬ IsUnit (p : O) := by
    rw [isUnit_iff_N_eq_one, N_natCast]
    have := hp.two_le
    nlinarith
  have hdecomp : ∃ a b : O, (p : O) = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra h
    push Not at h
    exact hnotirr ⟨hnotu, fun a b hab => by_contra fun h' => by
      push Not at h'
      exact h'.2 (h a b hab h'.1)⟩
  obtain ⟨a, b, hab, hau, hbu⟩ := hdecomp
  have hNab : p ^ 2 = N a * N b := by rw [← N_natCast, hab, N_mul]
  have ha_dvd : N a ∣ p ^ 2 := ⟨N b, hNab⟩
  rw [Nat.dvd_prime_pow hp] at ha_dvd
  rcases ha_dvd with ⟨k, hk2, hNa⟩
  have hk : k = 1 := by
    have h1 : k ≠ 0 := by
      rintro rfl
      exact hau ((isUnit_iff_N_eq_one a).mpr (by simpa using hNa))
    have h2 : k ≠ 2 := by
      rintro rfl
      rw [hNa] at hNab
      have hNb : N b = 1 := by nlinarith [pow_pos hp.pos 2]
      exact hbu ((isUnit_iff_N_eq_one b).mpr hNb)
    omega
  subst hk
  rw [pow_one] at hNa
  have ha_prime : Prime a := by
    rw [prime_iff_irreducible_O]
    refine ⟨hau, fun u v huv => ?_⟩
    have hNuv : p = N u * N v := by rw [← hNa, huv, N_mul]
    rcases (Nat.dvd_prime hp).mp ⟨N v, hNuv⟩ with hu1 | hup
    · exact Or.inl ((isUnit_iff_N_eq_one u).mpr hu1)
    · right
      rw [isUnit_iff_N_eq_one]
      rw [hup] at hNuv
      nlinarith [hp.pos]
  have haω : ¬ Associated a (1 - ω) := by
    intro hass
    obtain ⟨u, hu⟩ := hass
    have : N a = 3 := by
      have h1 := congrArg N hu
      rw [N_mul, (isUnit_iff_N_eq_one _).mp u.isUnit, mul_one, N_one_sub_ω] at h1
      exact h1
    omega
  refine ⟨primPart a, primPart_isPrimaryPrime ha_prime haω, by rw [N_primPart, hNa], ?_⟩
  rw [mul_conjO, N_primPart, hNa]

private lemma exists_nat_prime_dvd_of_prime {π : O} (hπ : Prime π) :
    ∀ n : ℕ, 0 < n → π ∣ (n : O) → ∃ q : ℕ, q.Prime ∧ π ∣ (q : O) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnd
    by_cases hn1 : n = 1
    · subst hn1
      exact absurd (isUnit_of_dvd_one (by simpa using hnd)) hπ.not_isUnit
    · set q := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      obtain ⟨r, hr⟩ := Nat.minFac_dvd n
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp at hr; omega
        · exact hpos
      have hr_lt : r < n := by nlinarith [hq.two_le]
      have hd : π ∣ (q : O) * (r : O) := by rw [← Nat.cast_mul, ← hr]; exact hnd
      rcases hπ.dvd_or_dvd hd with hq' | hr'
      · exact ⟨q, hq, hq'⟩
      · exact ih r hr_lt hr_pos hr'

/-- Every primary prime `π` is either split (`Nat.Prime (N π)`) or inert (`π = -(l : O)` with
`l.Prime` and `l % 3 = 2`). -/
theorem isPrimaryPrime_cases {π : O} (hπ : IsPrimaryPrime π) :
    Nat.Prime (N π) ∨ ∃ l : ℕ, l.Prime ∧ l % 3 = 2 ∧ π = -(l : O) := by
  obtain ⟨p, hp, hπdvdp⟩ := exists_nat_prime_dvd_of_prime hπ.1 (N π) (N_pos hπ.1.ne_zero) (dvd_N π)
  have hNdvd : N π ∣ p ^ 2 := by
    have := N_dvd_of_dvd hπdvdp
    rwa [N_natCast] at this
  rw [Nat.dvd_prime_pow hp] at hNdvd
  rcases hNdvd with ⟨k, hk2, hNπ⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hπ.1.not_isUnit ((isUnit_iff_N_eq_one π).mpr (by simpa using hNπ))
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · left; rwa [hNπ, pow_one]
  · right
    have hp3_ne0 : p ≠ 3 := by
      rintro rfl
      have h3 := three_dvd_N_sub_one hπ.1 hπ.2.2
      rw [hNπ] at h3
      omega
    have hp3_ne1 : p % 3 ≠ 1 := by
      intro hp1
      obtain ⟨ρ, hρ, hNρ, hmul⟩ := exists_primary_prime_of_mod_three_eq_one hp hp1
      have hdvd : π ∣ ρ * conjO ρ := by rwa [hmul]
      rcases hπ.1.dvd_or_dvd hdvd with h | h
      · have hle : N π ∣ N ρ := N_dvd_of_dvd h
        rw [hNπ, hNρ] at hle
        have := Nat.le_of_dvd hp.pos hle
        nlinarith [hp.two_le]
      · have hle : N π ∣ N (conjO ρ) := N_dvd_of_dvd h
        have hNc : N (conjO ρ) = p := by
          have := congrArg N hmul
          rw [N_mul, hNρ, N_natCast] at this
          nlinarith [hp.pos]
        rw [hNπ, hNc] at hle
        have := Nat.le_of_dvd hp.pos hle
        nlinarith [hp.two_le]
    have hp3 : p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h => hp3_ne0 ((Nat.dvd_prime hp).mp
        (Nat.dvd_of_mod_eq_zero h) |>.resolve_left (by norm_num)).symm
      omega
    obtain ⟨u, hu⟩ := hπdvdp
    have hu1 : IsUnit u := by
      rw [isUnit_iff_N_eq_one]
      have h1 := congrArg N hu
      rw [N_natCast, N_mul, hNπ] at h1
      nlinarith [pow_pos hp.pos 2]
    have hass : Associated π (-(p : O)) := by
      have h1 : Associated π (p : O) := ⟨hu1.unit, hu.symm⟩
      exact h1.trans ⟨-1, by simp⟩
    have hprim_neg : IsPrimary (-(p : O)) :=
      (isPrimaryPrime_neg_natCast_of_mod_three_eq_two hp hp3).2.1
    have heq : π = -(p : O) := by
      rw [eq_primPart_of_associated_of_isPrimary hass hπ.2.1, primPart_eq_self hprim_neg]
    exact ⟨p, hp, hp3, heq⟩

/-! ### Section 2: `conjO` as a ring equivalence and conjugation law for `cubicRes` -/

lemma conjO_add (z w : O) : conjO (z + w) = conjO z + conjO w := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := coordEquiv.surjective z
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := coordEquiv.surjective w
  simp only [coordEquiv_apply, coordinateElement_add, conjO_coordinateElement]
  congr 1 <;> ring

lemma conjO_mul (z w : O) : conjO (z * w) = conjO z * conjO w := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := coordEquiv.surjective z
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := coordEquiv.surjective w
  simp only [coordEquiv_apply, coordinateElement_mul, conjO_coordinateElement]
  congr 1 <;> ring

lemma conjO_one : conjO 1 = 1 := by
  have h1 : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
  rw [h1, conjO_coordinateElement]; simp [coordinateElement]

lemma conjO_conjO (z : O) : conjO (conjO z) = z := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective z
  simp only [coordEquiv_apply, conjO_coordinateElement]
  congr 1 <;> ring

/-- Complex conjugation `x + yω ↦ (x - y) - yω` as a ring automorphism `O ≃+* O`. -/
def conjOEquiv : O ≃+* O where
  toFun := conjO
  invFun := conjO
  left_inv := conjO_conjO
  right_inv := conjO_conjO
  map_mul' := conjO_mul
  map_add' := conjO_add

lemma conjO_intCast (k : ℤ) : conjO (k : O) = (k : O) :=
  map_intCast conjOEquiv k

lemma conjO_natCast (n : ℕ) : conjO (n : O) = (n : O) :=
  map_natCast conjOEquiv n

lemma conjO_neg (z : O) : conjO (-z) = -conjO z :=
  map_neg conjOEquiv z

lemma conjO_sub (z w : O) : conjO (z - w) = conjO z - conjO w :=
  map_sub conjOEquiv z w

lemma conjO_pow (z : O) (n : ℕ) : conjO (z ^ n) = conjO z ^ n :=
  map_pow conjOEquiv z n

lemma conjO_ω : conjO ω = ω ^ 2 := by
  have h0 : ω = coordinateElement 0 1 := by simp [coordinateElement, omega_eq_ω]
  rw [h0, conjO_coordinateElement]
  simp only [coordinateElement, zero_sub, Int.cast_neg, Int.cast_one, neg_one_mul, omega_eq_ω]
  linear_combination -ω_sq_add_ω_add_one

lemma N_conjO (z : O) : N (conjO z) = N z := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply, conjO_coordinateElement, N_coordinateElement, N_coordinateElement]
  congr 1
  ring

lemma conjO_dvd_conjO_iff {α β : O} : conjO α ∣ conjO β ↔ α ∣ β := by
  constructor
  · intro h
    have := map_dvd conjOEquiv h
    simpa [conjOEquiv, conjO_conjO] using this
  · intro h
    exact map_dvd conjOEquiv h

lemma conjO_prime {π : O} (hπ : Prime π) : Prime (conjO π) := by
  refine ⟨fun h0 => hπ.ne_zero (by rw [← conjO_conjO π, h0]; exact map_zero conjOEquiv),
    fun hu => hπ.not_isUnit (by
      have := hu.map conjOEquiv.toRingHom
      simpa [conjOEquiv, conjO_conjO] using this),
    fun a b hab => ?_⟩
  have h1 : π ∣ conjO a * conjO b := by
    rw [← conjO_mul, ← conjO_dvd_conjO_iff, conjO_conjO]
    exact hab
  rcases hπ.dvd_or_dvd h1 with ha | hb
  · left; rwa [← conjO_dvd_conjO_iff, conjO_conjO] at ha
  · right; rwa [← conjO_dvd_conjO_iff, conjO_conjO] at hb

lemma conjO_isPrimary {α : O} (hα : IsPrimary α) : IsPrimary (conjO α) := by
  obtain ⟨u, hu⟩ := hα
  refine ⟨conjO u, ?_⟩
  have h := congrArg conjO hu
  rw [conjO_sub, conjO_one, conjO_mul, show conjO (3 : O) = 3 by
    simpa using conjO_natCast 3] at h
  exact h

lemma conjO_isPrimaryPrime {π : O} (hπ : IsPrimaryPrime π) : IsPrimaryPrime (conjO π) :=
  isPrimaryPrime_iff.mpr ⟨conjO_prime hπ.1, conjO_isPrimary hπ.2.1⟩

lemma star_ζ₃ : starRingEnd ℂ ζ₃ = ζ₃ ^ 2 := by
  have hnorm : ‖ζ₃‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3 : ℝ) * Complex.I := by
      push_cast; ring
    rw [ζ₃, harg, Complex.norm_exp_ofReal_mul_I]
  have h1 : ζ₃ * starRingEnd ℂ ζ₃ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h2 : ζ₃ * ζ₃ ^ 2 = 1 := by
    rw [← pow_succ', isPrimitiveRoot_ζ₃.pow_eq_one]
  exact mul_left_cancel₀ (isPrimitiveRoot_ζ₃.ne_zero (by norm_num)) (h1.trans h2.symm)

lemma mul_star_cubicRes {α π : O} (hπ : Prime π) (hπω : ¬ Associated π (1 - ω))
    (hα : ¬ π ∣ α) : cubicRes α π * starRingEnd ℂ (cubicRes α π) = 1 := by
  obtain ⟨k, -, hk⟩ := cubicRes_spec hπ hπω hα
  rw [hk, map_pow, star_ζ₃, ← pow_mul, ← pow_add, show k + 2 * k = 3 * k by ring, pow_mul,
    isPrimitiveRoot_ζ₃.pow_eq_one, one_pow]

private lemma not_associated_conjO_one_sub_ω {π : O} (hπ : Prime π)
    (hπω : ¬ Associated π (1 - ω)) : ¬ Associated (conjO π) (1 - ω) := by
  intro hass
  obtain ⟨u, hu⟩ := hass
  have hN : N (conjO π) = 3 := by
    have := congrArg N hu
    rw [N_mul, (isUnit_iff_N_eq_one _).mp u.isUnit, mul_one, N_one_sub_ω] at this
    exact this
  rw [N_conjO] at hN
  have h3 := three_dvd_N_sub_one hπ hπω
  omega

/-- Complex conjugation law for the cubic residue symbol:
`(conjO α / conjO π)₃ = starRingEnd ℂ (α / π)₃`. -/
theorem cubicRes_conjO {π : O} (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) (α : O) :
    cubicRes (conjO α) (conjO π) = starRingEnd ℂ (cubicRes α π) := by
  have hcπ : Prime (conjO π) := conjO_prime hπ
  have hcπω : ¬ Associated (conjO π) (1 - ω) := not_associated_conjO_one_sub_ω hπ hπω
  by_cases hα : π ∣ α
  · have hcα : conjO π ∣ conjO α := conjO_dvd_conjO_iff.mpr hα
    rw [(cubicRes_eq_zero_iff _ _).mpr hcα, (cubicRes_eq_zero_iff _ _).mpr hα, map_zero]
  · have hcα : ¬ conjO π ∣ conjO α := mt conjO_dvd_conjO_iff.mp hα
    obtain ⟨k, hk, hres⟩ := cubicRes_spec hπ hπω hα
    have hdvd : π ∣ α ^ expo π - ω ^ k := by
      rw [← red_eq_zero_iff, map_sub, map_pow, map_pow, sub_eq_zero]
      exact hk
    have hcdvd : conjO π ∣ conjO α ^ expo (conjO π) - ω ^ (2 * k) := by
      have h1 := conjO_dvd_conjO_iff.mpr hdvd
      rw [conjO_sub, conjO_pow, conjO_pow, conjO_ω, ← pow_mul] at h1
      rwa [expo, N_conjO, ← expo]
    have hcreq : red (conjO π) (conjO α) ^ expo (conjO π) = red (conjO π) ω ^ (2 * k) := by
      rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub, red_eq_zero_iff]
      exact hcdvd
    rw [cubicRes_eq_of_pow hcπ hcπω hcα hcreq, hres, map_pow, star_ζ₃, ← pow_mul]

lemma cubicRes_intCast_mul_conjO {π : O} (hπ : Prime π) (hπω : ¬ Associated π (1 - ω))
    {k : ℤ} (hk : ¬ π ∣ (k : O)) :
    cubicRes (k : O) π * cubicRes (k : O) (conjO π) = 1 := by
  have h1 : cubicRes (k : O) (conjO π) = starRingEnd ℂ (cubicRes (k : O) π) := by
    calc
      cubicRes (k : O) (conjO π) = cubicRes (conjO (k : O)) (conjO π) := by rw [conjO_intCast]
      _ = starRingEnd ℂ (cubicRes (k : O) π) := cubicRes_conjO hπ hπω (k : O)
  rw [h1]
  exact mul_star_cubicRes hπ hπω hk

lemma cubicRes_mul_conjO_of_conjO_eq_neg {π α : O} (hπ : Prime π) (hπω : ¬ Associated π (1 - ω))
    (hneg : conjO α = -α) (hα : ¬ π ∣ α) :
    cubicRes α π * cubicRes α (conjO π) = 1 := by
  have hcπ : Prime (conjO π) := conjO_prime hπ
  have hcπω : ¬ Associated (conjO π) (1 - ω) := not_associated_conjO_one_sub_ω hπ hπω
  have h1 : cubicRes α (conjO π) = starRingEnd ℂ (cubicRes α π) := by
    have hα_eq : α = (-1) * conjO α := by rw [hneg]; ring
    calc
      cubicRes α (conjO π) = cubicRes ((-1) * conjO α) (conjO π) := by rw [← hα_eq]
      _ = cubicRes (-1) (conjO π) * cubicRes (conjO α) (conjO π) := cubicRes_mul hcπ hcπω _ _
      _ = 1 * starRingEnd ℂ (cubicRes α π) := by
        rw [cubicRes_neg_one hcπ hcπω, cubicRes_conjO hπ hπω]
      _ = starRingEnd ℂ (cubicRes α π) := one_mul _
  rw [h1]
  exact mul_star_cubicRes hπ hπω hα

/-! ### Section 3: Cubic Jacobi symbol `cubicJacobi` and coprime reciprocity -/

lemma ζ₃_pow_int_emod_add (a b : ℤ) :
    ζ₃ ^ (a % 3).toNat * ζ₃ ^ (b % 3).toNat = ζ₃ ^ ((a + b) % 3).toNat := by
  rw [← pow_add, ζ₃_pow_mod]
  congr 1
  omega

lemma ζ₃_pow_natCast_eq_int_emod (n : ℕ) (k : ℤ) (h : (n : ℤ) % 3 = k % 3) :
    ζ₃ ^ n = ζ₃ ^ (k % 3).toNat := by
  rw [ζ₃_pow_mod]
  congr 1
  omega

private lemma multiset_map_primPart_eq_of_rel {s t : Multiset O}
    (hrel : Multiset.Rel Associated s t) (hs : ∀ ρ ∈ s, ¬ (1 - ω) ∣ ρ) :
    s.map primPart = t.map primPart := by
  induction hrel with
  | zero => simp
  | cons hab hrest ih =>
    rename_i a b s' t'
    simp only [Multiset.map_cons]
    have ha : ¬ (1 - ω) ∣ a := hs a (Multiset.mem_cons_self a s')
    rw [primPart_of_associated hab ha, ih (fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ))]

private lemma not_dvd_one_sub_ω_of_mem_factors {β ρ : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β)
    (hρ : ρ ∈ UniqueFactorizationMonoid.factors β) : ¬ (1 - ω) ∣ ρ := by
  intro h
  have hprod := UniqueFactorizationMonoid.factors_prod hβ
  have hρβ : ρ ∣ β := dvd_trans (Multiset.dvd_prod hρ) hprod.dvd
  exact hβω (dvd_trans h hρβ)

private lemma not_associated_one_sub_ω_of_mem_factors {β ρ : O} (hβ : β ≠ 0)
    (hβω : ¬ (1 - ω) ∣ β) (hρ : ρ ∈ UniqueFactorizationMonoid.factors β) :
    ¬ Associated ρ (1 - ω) := fun hass =>
  not_dvd_one_sub_ω_of_mem_factors hβ hβω hρ hass.symm.dvd

private lemma factors_rel_of_associated {β₁ β₂ : O} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0)
    (hass : Associated β₁ β₂) :
    Multiset.Rel Associated (UniqueFactorizationMonoid.factors β₁)
      (UniqueFactorizationMonoid.factors β₂) :=
  UniqueFactorizationMonoid.factors_unique
    (fun x hx => (UniqueFactorizationMonoid.prime_of_factor x hx).irreducible)
    (fun x hx => (UniqueFactorizationMonoid.prime_of_factor x hx).irreducible)
    ((UniqueFactorizationMonoid.factors_prod h₁).trans
      (hass.trans (UniqueFactorizationMonoid.factors_prod h₂).symm))

private lemma factors_rel_singleton {π : O} (hπ : Prime π) :
    Multiset.Rel Associated (UniqueFactorizationMonoid.factors π) {π} :=
  UniqueFactorizationMonoid.factors_unique
    (fun x hx => (UniqueFactorizationMonoid.prime_of_factor x hx).irreducible)
    (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hπ.irreducible)
    (by simp [UniqueFactorizationMonoid.factors_prod hπ.ne_zero])

private lemma factors_rel_mul {β₁ β₂ : O} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0) :
    Multiset.Rel Associated (UniqueFactorizationMonoid.factors (β₁ * β₂))
      (UniqueFactorizationMonoid.factors β₁ + UniqueFactorizationMonoid.factors β₂) :=
  UniqueFactorizationMonoid.factors_unique
    (fun x hx => (UniqueFactorizationMonoid.prime_of_factor x hx).irreducible)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h <;>
        exact (UniqueFactorizationMonoid.prime_of_factor x h).irreducible)
    (by
      rw [Multiset.prod_add]
      exact (UniqueFactorizationMonoid.factors_prod (mul_ne_zero h₁ h₂)).trans
        ((UniqueFactorizationMonoid.factors_prod h₁).symm.mul_mul
          (UniqueFactorizationMonoid.factors_prod h₂).symm))

/-- The cubic Jacobi symbol `(α / β)₃` for `β ∈ O` with `(1 - ω) ∤ β`, defined as the product
of `cubicRes α (primPart ρ)` over the prime factors `ρ` of `β` (with multiplicity), and `0`
otherwise. -/
noncomputable def cubicJacobi (α β : O) : ℂ :=
  if _ : β ≠ 0 ∧ ¬ (1 - ω) ∣ β then
    ((UniqueFactorizationMonoid.factors β).map fun ρ => cubicRes α (primPart ρ)).prod
  else 0

lemma cubicJacobi_of_associated {β₁ β₂ : O} (hass : Associated β₁ β₂) (α : O) :
    cubicJacobi α β₁ = cubicJacobi α β₂ := by
  have hnz : β₁ ≠ 0 ↔ β₂ ≠ 0 := by
    constructor <;> intro h h0
    · exact h (hass.eq_zero_iff.mpr h0)
    · exact h (hass.eq_zero_iff.mp h0)
  have hω : ¬ (1 - ω) ∣ β₁ ↔ ¬ (1 - ω) ∣ β₂ := not_congr hass.dvd_iff_dvd_right
  by_cases h₁ : β₁ ≠ 0 ∧ ¬ (1 - ω) ∣ β₁
  · have h₂ : β₂ ≠ 0 ∧ ¬ (1 - ω) ∣ β₂ := ⟨hnz.mp h₁.1, hω.mp h₁.2⟩
    rw [cubicJacobi, dite_eq_left h₁, cubicJacobi, dite_eq_left h₂]
    have hmap := multiset_map_primPart_eq_of_rel (factors_rel_of_associated h₁.1 h₂.1 hass)
      (fun ρ hρ => not_dvd_one_sub_ω_of_mem_factors h₁.1 h₁.2 hρ)
    rw [show ((UniqueFactorizationMonoid.factors β₁).map fun ρ => cubicRes α (primPart ρ)) =
        ((UniqueFactorizationMonoid.factors β₁).map primPart).map (cubicRes α) by
          rw [Multiset.map_map]; rfl,
      show ((UniqueFactorizationMonoid.factors β₂).map fun ρ => cubicRes α (primPart ρ)) =
        ((UniqueFactorizationMonoid.factors β₂).map primPart).map (cubicRes α) by
          rw [Multiset.map_map]; rfl, hmap]
  · have h₂ : ¬ (β₂ ≠ 0 ∧ ¬ (1 - ω) ∣ β₂) := fun h => h₁ ⟨hnz.mpr h.1, hω.mpr h.2⟩
    rw [cubicJacobi, dite_eq_right h₁, cubicJacobi, dite_eq_right h₂]

lemma cubicJacobi_one_right (α : O) : cubicJacobi α 1 = 1 := by
  have h1 : (1 : O) ≠ 0 ∧ ¬ (1 - ω) ∣ (1 : O) :=
    ⟨one_ne_zero, fun h => prime_one_sub_ω.not_isUnit (isUnit_of_dvd_one h)⟩
  rw [cubicJacobi, dite_eq_left h1]
  have hf : UniqueFactorizationMonoid.factors (1 : O) = 0 := by
    have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (1 : O)) 0 :=
      UniqueFactorizationMonoid.factors_unique
        (fun x hx => (UniqueFactorizationMonoid.prime_of_factor x hx).irreducible)
        (fun x hx => by simp at hx)
        (by simp)
    exact Multiset.rel_zero_right.mp hrel
  simp [hf]

lemma cubicJacobi_prime {π : O} (hπ : Prime π) (hπω : ¬ Associated π (1 - ω)) (α : O) :
    cubicJacobi α π = cubicRes α (primPart π) := by
  have hndvd : ¬ (1 - ω) ∣ π := fun h =>
    hπω ((associated_of_dvd_prime_O hπ prime_one_sub_ω h).symm)
  have hcond : π ≠ 0 ∧ ¬ (1 - ω) ∣ π := ⟨hπ.ne_zero, hndvd⟩
  rw [cubicJacobi, dite_eq_left hcond]
  have hmap := multiset_map_primPart_eq_of_rel (factors_rel_singleton hπ)
    (fun ρ hρ => not_dvd_one_sub_ω_of_mem_factors hπ.ne_zero hndvd hρ)
  rw [show ((UniqueFactorizationMonoid.factors π).map fun ρ => cubicRes α (primPart ρ)) =
      ((UniqueFactorizationMonoid.factors π).map primPart).map (cubicRes α) by
        rw [Multiset.map_map]; rfl, hmap]
  simp

lemma cubicJacobi_primPrime {π : O} (hπ : IsPrimaryPrime π) (α : O) :
    cubicJacobi α π = cubicRes α π := by
  rw [cubicJacobi_prime hπ.1 hπ.2.2, primPart_eq_self hπ.2.1]

lemma cubicJacobi_mul_right (α : O) {β₁ β₂ : O} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0)
    (h₁ω : ¬ (1 - ω) ∣ β₁) (h₂ω : ¬ (1 - ω) ∣ β₂) :
    cubicJacobi α (β₁ * β₂) = cubicJacobi α β₁ * cubicJacobi α β₂ := by
  have h12 : β₁ * β₂ ≠ 0 ∧ ¬ (1 - ω) ∣ β₁ * β₂ :=
    ⟨mul_ne_zero h₁ h₂, fun h => (prime_one_sub_ω.dvd_or_dvd h).elim h₁ω h₂ω⟩
  have hc1 : β₁ ≠ 0 ∧ ¬ (1 - ω) ∣ β₁ := ⟨h₁, h₁ω⟩
  have hc2 : β₂ ≠ 0 ∧ ¬ (1 - ω) ∣ β₂ := ⟨h₂, h₂ω⟩
  rw [cubicJacobi, dite_eq_left h12, cubicJacobi, dite_eq_left hc1, cubicJacobi, dite_eq_left hc2]
  have hmap := multiset_map_primPart_eq_of_rel (factors_rel_mul h₁ h₂)
    (fun ρ hρ => not_dvd_one_sub_ω_of_mem_factors h12.1 h12.2 hρ)
  rw [show ((UniqueFactorizationMonoid.factors (β₁ * β₂)).map fun ρ => cubicRes α (primPart ρ)) =
      ((UniqueFactorizationMonoid.factors (β₁ * β₂)).map primPart).map (cubicRes α) by
        rw [Multiset.map_map]; rfl,
    hmap, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
    Multiset.map_map]
  rfl

lemma cubicJacobi_mul_left (α₁ α₂ : O) {β : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β) :
    cubicJacobi (α₁ * α₂) β = cubicJacobi α₁ β * cubicJacobi α₂ β := by
  have hcond : β ≠ 0 ∧ ¬ (1 - ω) ∣ β := ⟨hβ, hβω⟩
  rw [cubicJacobi, dite_eq_left hcond, cubicJacobi, dite_eq_left hcond, cubicJacobi,
    dite_eq_left hcond, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun ρ hρ => ?_
  have hρp := primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
    (not_associated_one_sub_ω_of_mem_factors hβ hβω hρ)
  exact cubicRes_mul hρp.1 hρp.2.2 α₁ α₂

lemma cubicJacobi_one_left {β : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β) :
    cubicJacobi 1 β = 1 := by
  have hcond : β ≠ 0 ∧ ¬ (1 - ω) ∣ β := ⟨hβ, hβω⟩
  rw [cubicJacobi, dite_eq_left hcond]
  refine Multiset.prod_eq_one fun z hz => ?_
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hz
  have hρp := primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
    (not_associated_one_sub_ω_of_mem_factors hβ hβω hρ)
  exact cubicRes_one hρp.1 hρp.2.2

lemma cubicJacobi_pow_left (α : O) (n : ℕ) {β : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β) :
    cubicJacobi (α ^ n) β = cubicJacobi α β ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cubicJacobi_one_left hβ hβω]
  | succ n ih => rw [pow_succ, cubicJacobi_mul_left _ _ hβ hβω, ih, pow_succ]

lemma cubicJacobi_neg_one {β : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β) :
    cubicJacobi (-1) β = 1 := by
  have hcond : β ≠ 0 ∧ ¬ (1 - ω) ∣ β := ⟨hβ, hβω⟩
  rw [cubicJacobi, dite_eq_left hcond]
  refine Multiset.prod_eq_one fun z hz => ?_
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hz
  have hρp := primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
    (not_associated_one_sub_ω_of_mem_factors hβ hβω hρ)
  exact cubicRes_neg_one hρp.1 hρp.2.2

lemma cubicJacobi_neg_left (α : O) {β : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β) :
    cubicJacobi (-α) β = cubicJacobi α β := by
  rw [show -α = (-1) * α by ring, cubicJacobi_mul_left _ _ hβ hβω,
    cubicJacobi_neg_one hβ hβω, one_mul]

lemma cubicJacobi_congr {α₁ α₂ β : O} (h : β ∣ α₁ - α₂) :
    cubicJacobi α₁ β = cubicJacobi α₂ β := by
  by_cases hcond : β ≠ 0 ∧ ¬ (1 - ω) ∣ β
  · rw [cubicJacobi, dite_eq_left hcond, cubicJacobi, dite_eq_left hcond]
    congr 1
    refine Multiset.map_congr rfl fun ρ hρ => ?_
    have hprod := UniqueFactorizationMonoid.factors_prod hcond.1
    have hρβ : primPart ρ ∣ β :=
      dvd_trans (primPart_associated ρ).dvd (dvd_trans (Multiset.dvd_prod hρ) hprod.dvd)
    exact cubicRes_congr (dvd_trans hρβ h)
  · rw [cubicJacobi, dite_eq_right hcond, cubicJacobi, dite_eq_right hcond]

lemma cubicJacobi_pow_three {α β : O} (hβ : β ≠ 0) (hβω : ¬ (1 - ω) ∣ β)
    (hndvd : ∀ ρ ∈ UniqueFactorizationMonoid.factors β, ¬ ρ ∣ α) :
    cubicJacobi α β ^ 3 = 1 := by
  have hcond : β ≠ 0 ∧ ¬ (1 - ω) ∣ β := ⟨hβ, hβω⟩
  rw [cubicJacobi, dite_eq_left hcond, ← Multiset.prod_map_pow]
  refine Multiset.prod_eq_one fun z hz => ?_
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hz
  have hρp := primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
    (not_associated_one_sub_ω_of_mem_factors hβ hβω hρ)
  have hnd : ¬ primPart ρ ∣ α := fun h =>
    hndvd ρ hρ ((primPart_associated ρ).symm.dvd.trans h)
  exact cubicRes_pow_three hρp.1 hρp.2.2 hnd

private lemma prod_primPart_factors_eq {β : O} (hβ : IsPrimary β) :
    ((UniqueFactorizationMonoid.factors β).map primPart).prod = β := by
  have hprod : Associated ((UniqueFactorizationMonoid.factors β).map primPart).prod β := by
    have hmap : Multiset.Rel Associated ((UniqueFactorizationMonoid.factors β).map primPart)
        (UniqueFactorizationMonoid.factors β) := by
      have : ∀ s : Multiset O, Multiset.Rel Associated (s.map primPart) s := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons]
          exact Multiset.Rel.cons (primPart_associated a) ih
      exact this _
    have hprod_rel : ∀ {s t : Multiset O}, Multiset.Rel Associated s t →
        Associated s.prod t.prod := by
      intro s t hr
      induction hr with
      | zero => exact Associated.refl 1
      | cons hab _ ih =>
        simp only [Multiset.prod_cons]
        exact hab.mul_mul ih
    exact (hprod_rel hmap).trans (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isPrimary hβ))
  have hprim : IsPrimary ((UniqueFactorizationMonoid.factors β).map primPart).prod := by
    have : ∀ s : Multiset O, (∀ x ∈ s, IsPrimary x) → IsPrimary s.prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => exact isPrimary_one
      | cons a s ih =>
        rw [Multiset.prod_cons]
        exact isPrimary_mul (hs a (Multiset.mem_cons_self a s))
          (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    refine this _ fun x hx => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
    exact primPart_isPrimary (not_dvd_one_sub_ω_of_mem_factors (ne_zero_of_isPrimary hβ)
      (not_dvd_one_sub_ω_of_isPrimary hβ) hρ)
  rw [eq_primPart_of_associated_of_isPrimary hprod hprim, primPart_eq_self hβ]

lemma three_dvd_N_sub_one_of_isPrimary {β : O} (hβ : IsPrimary β) : 3 ∣ N β - 1 := by
  obtain ⟨m, n, rfl⟩ := isPrimary_exists_coords hβ
  have hN : (N (coordinateElement (3 * m + 1) (3 * n)) : ℤ) =
      (3 * m + 1) ^ 2 - (3 * m + 1) * (3 * n) + (3 * n) ^ 2 := N_coordinateElement_cast _ _
  have hpos : 1 ≤ N (coordinateElement (3 * m + 1) (3 * n)) := N_pos (ne_zero_of_isPrimary hβ)
  have h3Z : (3 : ℤ) ∣ (N (coordinateElement (3 * m + 1) (3 * n)) : ℤ) - 1 :=
    ⟨3 * m ^ 2 + 2 * m - 3 * m * n - n + 3 * n ^ 2, by rw [hN]; ring⟩
  obtain ⟨k, hk⟩ := h3Z
  omega

/-- Supplementary law for `ω` on any primary element `β`:
`cubicJacobi ω β = ζ₃ ^ ((N β - 1) / 3)`. -/
theorem cubicJacobi_ω {β : O} (hβ : IsPrimary β) :
    cubicJacobi ω β = ζ₃ ^ ((N β - 1) / 3) := by
  have haux : ∀ s : Multiset O, (∀ π ∈ s, IsPrimaryPrime π) →
      (s.map fun π => cubicRes ω π).prod = ζ₃ ^ ((N s.prod - 1) / 3) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp [N_one]
    | cons π s ih =>
      have hπ := hs π (Multiset.mem_cons_self π s)
      have hs' : ∀ q ∈ s, IsPrimaryPrime q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      have hspr : IsPrimary s.prod := by
        clear ih hπ hs
        induction s using Multiset.induction_on with
        | empty => exact isPrimary_one
        | cons a t iht =>
          rw [Multiset.prod_cons]
          exact isPrimary_mul (hs' a (Multiset.mem_cons_self a t)).2.1
            (iht fun q hq => hs' q (Multiset.mem_cons_of_mem hq))
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih hs',
        cubicRes_ω hπ.1 hπ.2.2, expo, ← pow_add, N_mul, ζ₃_pow_mod,
        ζ₃_pow_mod ((N π * N s.prod - 1) / 3)]
      congr 1
      have h1 : 3 ∣ N π - 1 := three_dvd_N_sub_one hπ.1 hπ.2.2
      have h2 : 3 ∣ N s.prod - 1 := three_dvd_N_sub_one_of_isPrimary hspr
      have hp1 : 1 ≤ N π := N_pos hπ.1.ne_zero
      have hp2 : 1 ≤ N s.prod := N_pos (ne_zero_of_isPrimary hspr)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have hN1 : N π = 3 * a + 1 := by omega
      have hN2 : N s.prod = 3 * b + 1 := by omega
      rw [hN1, hN2]
      have hmul : (3 * a + 1) * (3 * b + 1) - 1 = 3 * (3 * a * b + a + b) := by
        zify [show 1 ≤ (3 * a + 1) * (3 * b + 1) by nlinarith]
        ring
      rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
      have hdiv1 : (3 * a + 1 - 1) / 3 = a := by omega
      have hdiv2 : (3 * b + 1 - 1) / 3 = b := by omega
      rw [hdiv1, hdiv2, show 3 * a * b + a + b = a + b + 3 * (a * b) by ring,
        Nat.add_mul_mod_self_left]
  have hfac := prod_primPart_factors_eq hβ
  have hcond : β ≠ 0 ∧ ¬ (1 - ω) ∣ β :=
    ⟨ne_zero_of_isPrimary hβ, not_dvd_one_sub_ω_of_isPrimary hβ⟩
  have h1 := haux ((UniqueFactorizationMonoid.factors β).map primPart) (fun x hx => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
    exact primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
      (not_associated_one_sub_ω_of_mem_factors hcond.1 hcond.2 hρ))
  rw [hfac, Multiset.map_map] at h1
  rw [cubicJacobi, dite_eq_left hcond]
  simpa only [Function.comp_def] using h1

lemma cubicJacobi_ω_eq_of_modEq_nine {α₁ α₂ : O} (h₁ : IsPrimary α₁) (h₂ : IsPrimary α₂)
    (h : (9 : O) ∣ α₁ - α₂) : cubicJacobi ω α₁ = cubicJacobi ω α₂ := by
  rw [cubicJacobi_ω h₁, cubicJacobi_ω h₂, ζ₃_pow_mod, ζ₃_pow_mod ((N α₂ - 1) / 3)]
  congr 1
  have hmod := N_modEq_nine_of_modEq_nine h
  obtain ⟨a, ha⟩ := three_dvd_N_sub_one_of_isPrimary h₁
  obtain ⟨b, hb⟩ := three_dvd_N_sub_one_of_isPrimary h₂
  have hp1 := N_pos (ne_zero_of_isPrimary h₁)
  have hp2 := N_pos (ne_zero_of_isPrimary h₂)
  rw [Nat.ModEq] at hmod
  omega

/-- Cubic Jacobi reciprocity for primary elements with coprime norms:
`Nat.Coprime (N α) (N β) → cubicJacobi α β = cubicJacobi β α`. -/
theorem cubicJacobi_reciprocity_of_coprime {α β : O} (hα : IsPrimary α) (hβ : IsPrimary β)
    (hcop : Nat.Coprime (N α) (N β)) : cubicJacobi α β = cubicJacobi β α := by
  have haux : ∀ s t : Multiset O, (∀ π ∈ s, IsPrimaryPrime π) → (∀ q ∈ t, IsPrimaryPrime q) →
      (∀ π ∈ s, ∀ q ∈ t, Nat.Coprime (N π) (N q)) →
      (t.map fun q => cubicRes s.prod q).prod = (s.map fun π => cubicRes t.prod π).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro t _ ht _
      simp only [Multiset.prod_zero, Multiset.map_zero]
      exact Multiset.prod_eq_one fun z hz => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
        exact cubicRes_one (ht q hq).1 (ht q hq).2.2
    | cons π s ih =>
      intro t hs ht hcopst
      have hπ := hs π (Multiset.mem_cons_self π s)
      have hs' : ∀ p ∈ s, IsPrimaryPrime p := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
      have hsplit : (t.map fun q => cubicRes (π * s.prod) q).prod =
          (t.map fun q => cubicRes π q).prod * (t.map fun q => cubicRes s.prod q).prod := by
        rw [← Multiset.prod_map_mul]
        congr 1
        exact Multiset.map_congr rfl fun q hq => cubicRes_mul (ht q hq).1 (ht q hq).2.2 π s.prod
      have hswap : (t.map fun q => cubicRes π q).prod = cubicRes t.prod π := by
        have hrec : (t.map fun q => cubicRes π q).prod = (t.map fun q => cubicRes q π).prod := by
          congr 1
          refine Multiset.map_congr rfl fun q hq => ?_
          have : Fact (IsPrimaryPrime π) := ⟨hπ⟩
          have : Fact (IsPrimaryPrime q) := ⟨ht q hq⟩
          exact cubicRes_reciprocity_of_coprime π q
            (hcopst π (Multiset.mem_cons_self π s) q hq)
        rw [hrec]
        clear hrec hsplit ih hcopst hs hs'
        induction t using Multiset.induction_on with
        | empty => simp [cubicRes_one hπ.1 hπ.2.2]
        | cons q t' iht =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            cubicRes_mul hπ.1 hπ.2.2, iht (fun r hr => ht r (Multiset.mem_cons_of_mem hr))]
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, hsplit, hswap,
        ih t hs' ht (fun p hp q hq => hcopst p (Multiset.mem_cons_of_mem hp) q hq)]
  set s := (UniqueFactorizationMonoid.factors α).map primPart
  set t := (UniqueFactorizationMonoid.factors β).map primPart
  have hs_prod : s.prod = α := prod_primPart_factors_eq hα
  have ht_prod : t.prod = β := prod_primPart_factors_eq hβ
  have hαc : α ≠ 0 ∧ ¬ (1 - ω) ∣ α :=
    ⟨ne_zero_of_isPrimary hα, not_dvd_one_sub_ω_of_isPrimary hα⟩
  have hβc : β ≠ 0 ∧ ¬ (1 - ω) ∣ β :=
    ⟨ne_zero_of_isPrimary hβ, not_dvd_one_sub_ω_of_isPrimary hβ⟩
  have hs_pp : ∀ π ∈ s, IsPrimaryPrime π := fun π hπ => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hπ
    exact primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
      (not_associated_one_sub_ω_of_mem_factors hαc.1 hαc.2 hρ)
  have ht_pp : ∀ q ∈ t, IsPrimaryPrime q := fun q hq => by
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hq
    exact primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor σ hσ)
      (not_associated_one_sub_ω_of_mem_factors hβc.1 hβc.2 hσ)
  have hcopst : ∀ π ∈ s, ∀ q ∈ t, Nat.Coprime (N π) (N q) := fun π hπ q hq => by
    have hπdvd : N π ∣ N α := by
      rw [← hs_prod]
      exact N_dvd_of_dvd (Multiset.dvd_prod hπ)
    have hqdvd : N q ∣ N β := by
      rw [← ht_prod]
      exact N_dvd_of_dvd (Multiset.dvd_prod hq)
    exact hcop.coprime_dvd_left hπdvd |>.coprime_dvd_right hqdvd
  have hmain := haux s t hs_pp ht_pp hcopst
  rw [hs_prod, ht_prod] at hmain
  have hL : cubicJacobi α β = (t.map fun q => cubicRes α q).prod := by
    rw [cubicJacobi, dite_eq_left hβc]
    simp only [t, Multiset.map_map]; rfl
  have hR : cubicJacobi β α = (s.map fun π => cubicRes β π).prod := by
    rw [cubicJacobi, dite_eq_left hαc]
    simp only [s, Multiset.map_map]; rfl
  rw [hL, hR, hmain]

/-- Rational integers have trivial cubic Jacobi symbol modulo any rational integer
coprime to `3`. -/
theorem cubicJacobi_intCast_natCast (k : ℤ) :
    ∀ n : ℕ, Nat.Coprime n 3 → Nat.Coprime k.natAbs n → cubicJacobi (k : O) (n : O) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3 hkn
    by_cases hn0 : n = 0
    · subst hn0; simp at hn3
    by_cases hn1 : n = 1
    · subst hn1; simpa using cubicJacobi_one_right (k : O)
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · exact hpos
    have hm_lt : m < n := by nlinarith [hp.two_le]
    have hp3 : p ≠ 3 := by
      intro h3
      have : 3 ∣ n := by rw [← h3]; exact ⟨m, hm⟩
      exact absurd (Nat.dvd_gcd this dvd_rfl) (by rw [hn3.gcd_eq_one]; norm_num)
    have hm3 : Nat.Coprime m 3 := hn3.coprime_dvd_left ⟨p, by rw [mul_comm]; exact hm⟩
    have hkm : Nat.Coprime k.natAbs m := hkn.coprime_dvd_right ⟨p, by rw [mul_comm]; exact hm⟩
    have hkp : ¬ (p : ℤ) ∣ k := by
      intro hdvd
      have h1 : p ∣ k.natAbs := Int.natCast_dvd.mp hdvd
      have h2 : p ∣ n := ⟨m, hm⟩
      exact hp.ne_one (Nat.dvd_one.mp (by rw [← hkn.gcd_eq_one]; exact Nat.dvd_gcd h1 h2))
    have hp_nz : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hm_nz : (m : O) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hpω : ¬ (1 - ω) ∣ (p : O) := by
      rw [show (p : O) = ((p : ℤ) : O) by norm_num, one_sub_ω_dvd_intCast_iff]
      intro h3
      have h3' : 3 ∣ p := Int.natCast_dvd_natCast.mp h3
      exact hp3 ((Nat.dvd_prime hp).mp h3' |>.resolve_left (by norm_num)).symm
    have hmω : ¬ (1 - ω) ∣ (m : O) := by
      rw [show (m : O) = ((m : ℤ) : O) by norm_num, one_sub_ω_dvd_intCast_iff]
      intro h3
      have h3' : 3 ∣ m := Int.natCast_dvd_natCast.mp h3
      exact absurd (Nat.dvd_gcd h3' dvd_rfl) (by rw [hm3.gcd_eq_one]; norm_num)
    rw [hm, Nat.cast_mul, cubicJacobi_mul_right _ hp_nz hm_nz hpω hmω, ih m hm_lt hm3 hkm, mul_one]
    have hpm3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h => hp3 ((Nat.dvd_prime hp).mp
        (Nat.dvd_of_mod_eq_zero h) |>.resolve_left (by norm_num)).symm
      omega
    rcases hpm3 with hp1 | hp2
    · obtain ⟨π, hπ, hNπ, hmul⟩ := exists_primary_prime_of_mod_three_eq_one hp hp1
      have hcπ : IsPrimaryPrime (conjO π) := conjO_isPrimaryPrime hπ
      rw [← hmul, cubicJacobi_mul_right _ hπ.1.ne_zero hcπ.1.ne_zero
        (not_dvd_one_sub_ω_of_isPrimary hπ.2.1) (not_dvd_one_sub_ω_of_isPrimary hcπ.2.1),
        cubicJacobi_primPrime hπ, cubicJacobi_primPrime hcπ]
      have hnd : ¬ π ∣ (k : O) := by
        intro hdvd
        have hN := N_dvd_of_dvd hdvd
        rw [hNπ, N_intCast] at hN
        exact hkp (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hN))
      exact cubicRes_intCast_mul_conjO hπ.1 hπ.2.2 hnd
    · have hlO := prime_natCast_of_mod_three_eq_two hp hp2
      have hneg := isPrimaryPrime_neg_natCast_of_mod_three_eq_two hp hp2
      have hass : Associated (p : O) (-(p : O)) := ⟨-1, by simp⟩
      rw [cubicJacobi_of_associated hass, cubicJacobi_primPrime hneg]
      exact cubicRes_intCast_inert hp hp2 hlO hkp

lemma cubicJacobi_intCast_intCast (k a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (hka : Nat.Coprime k.natAbs a.natAbs) : cubicJacobi (k : O) (a : O) = 1 := by
  have hass : Associated (a : O) (a.natAbs : O) := by
    rcases Int.natAbs_eq a with h | h
    · have heq : (a : O) = (a.natAbs : O) :=
        (congrArg (Int.cast (R := O)) h).trans (Int.cast_natCast _)
      rw [heq]
    · have heq : (a : O) = -(a.natAbs : O) :=
        (congrArg (Int.cast (R := O)) h).trans (by rw [Int.cast_neg, Int.cast_natCast])
      rw [heq]; exact ⟨-1, by simp⟩
  rw [cubicJacobi_of_associated hass]
  have ha3' : Nat.Coprime a.natAbs 3 := by
    rw [Nat.coprime_comm]
    refine Nat.prime_three.coprime_iff_not_dvd.mpr fun h => ha3 (Int.natCast_dvd.mpr h)
  exact cubicJacobi_intCast_natCast k a.natAbs ha3' hka

/-! ### Section 4: Full `(1 - ω)` supplementary law (split, inert, and composite) -/

private lemma one_sub_ω_sq_eq : (1 - ω) ^ 2 = -3 * ω := by
  linear_combination ω_sq_add_ω_add_one

private lemma coprime_N_intCast_of_coprime {a b : ℤ} (hcop : Nat.Coprime a.natAbs b.natAbs) :
    Nat.Coprime (N (coordinateElement a b)) (N (a : O)) := by
  rw [N_intCast]
  refine Nat.Coprime.pow_right 2 ?_
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set d := (N (coordinateElement a b)).gcd a.natAbs
  have hd_gt : 1 < d := by
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos a.natAbs with ha0 | hapos
      · dsimp only [d]
        rw [ha0] at hcop ⊢
        have hb1 : b.natAbs = 1 := by simpa using hcop
        have hN : N (coordinateElement a b) = 1 := by
          have ha : a = 0 := Int.natAbs_eq_zero.mp ha0
          rw [ha, N_coordinateElement]; simp [sq, Int.natAbs_mul, hb1]
        rw [hN]; norm_num
      · exact Nat.gcd_pos_of_pos_right _ hapos
    omega
  set p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N (coordinateElement a b) := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_left _ _)
  have hpa : p ∣ a.natAbs := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_right _ _)
  have hpaZ : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
  have hpNZ : (p : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
    rw [← N_coordinateElement_cast]
    exact Int.natCast_dvd_natCast.mpr hpN
  have hpb2 : (p : ℤ) ∣ b ^ 2 := by
    have hsub : (p : ℤ) ∣ (a ^ 2 - a * b + b ^ 2) - a * (a - b) :=
      dvd_sub hpNZ (dvd_mul_of_dvd_left hpaZ _)
    simpa [show a ^ 2 - a * b + b ^ 2 - a * (a - b) = b ^ 2 by ring] using hsub
  have hpb : p ∣ b.natAbs := hp.dvd_of_dvd_pow (by
    rw [← Int.natAbs_pow]; exact Int.natCast_dvd.mp hpb2)
  exact hp.ne_one (Nat.dvd_one.mp (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb))

private lemma cubicJacobi_one_sub_ω_of_not_dvd_three {m n : ℤ}
    (hcop : Nat.Coprime (3 * m + 1).natAbs (3 * n).natAbs) (hn3 : ¬ (3 : ℤ) ∣ n) :
    cubicJacobi (1 - ω) (coordinateElement (3 * m + 1) (3 * n)) = ζ₃ ^ (m % 3).toNat := by
  set a : ℤ := 3 * m + 1
  set b : ℤ := 3 * n
  set α : O := coordinateElement a b
  have hα : IsPrimary α := (isPrimary_coordinateElement_iff a b).mpr
    ⟨⟨m, by omega⟩, ⟨n, rfl⟩⟩
  have hαnz := ne_zero_of_isPrimary hα
  have hαω := not_dvd_one_sub_ω_of_isPrimary hα
  have ha_prim : IsPrimary (a : O) := (isPrimary_intCast_iff a).mpr ⟨m, by omega⟩
  have ha3 : ¬ (3 : ℤ) ∣ a := by omega
  have hcop_a : Nat.Coprime (N α) (N (a : O)) := coprime_N_intCast_of_coprime hcop
  -- Step 1: `cubicJacobi (a : O) α = ζ₃ ^ ((2 * m) % 3).toNat`
  have hJa : cubicJacobi (a : O) α = ζ₃ ^ ((2 * m) % 3).toNat := by
    rw [cubicJacobi_reciprocity_of_coprime ha_prim hα hcop_a.symm]
    have hcongr : (a : O) ∣ α - (b : O) * ω := by
      refine ⟨1, ?_⟩
      simp only [α, coordinateElement, omega_eq_ω]
      ring
    rw [cubicJacobi_congr hcongr,
      cubicJacobi_mul_left _ _ (ne_zero_of_isPrimary ha_prim)
        (not_dvd_one_sub_ω_of_isPrimary ha_prim),
      cubicJacobi_intCast_intCast b a ha3 hcop.symm, one_mul, cubicJacobi_ω ha_prim, N_intCast]
    refine ζ₃_pow_natCast_eq_int_emod _ _ ?_
    have ha2 : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
    have ha_pos : 1 ≤ a.natAbs ^ 2 := by
      have ha_ne : a ≠ 0 := by omega
      have : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha_ne
      nlinarith
    have h3dvd : 3 ∣ a.natAbs ^ 2 - 1 := by
      have h3Z : (3 : ℤ) ∣ ((a.natAbs ^ 2 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub ha_pos, Nat.cast_one, Nat.cast_pow, Int.natAbs_sq]
        exact ⟨3 * m ^ 2 + 2 * m, by simp [a]; ring⟩
      exact Int.natCast_dvd_natCast.mp h3Z
    have hq : (((a.natAbs ^ 2 - 1) / 3 : ℕ) : ℤ) = 3 * m ^ 2 + 2 * m := by
      have hmul : 3 * ((a.natAbs ^ 2 - 1) / 3) = a.natAbs ^ 2 - 1 := Nat.mul_div_cancel' h3dvd
      have hmulZ : (3 : ℤ) * (((a.natAbs ^ 2 - 1) / 3 : ℕ) : ℤ) = (a.natAbs : ℤ) ^ 2 - 1 := by
        have h1 : ((3 * ((a.natAbs ^ 2 - 1) / 3) : ℕ) : ℤ) = ((a.natAbs ^ 2 - 1 : ℕ) : ℤ) :=
          congrArg Nat.cast hmul
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha_pos, Nat.cast_pow, Nat.cast_one] at h1
        exact h1
      rw [ha2] at hmulZ
      have : (3 : ℤ) * (3 * m ^ 2 + 2 * m) = a ^ 2 - 1 := by simp [a]; ring
      linarith
    rw [hq]
    have hmod : (3 * m ^ 2 + 2 * m) % 3 = (2 * m) % 3 := by
      have : 3 * m ^ 2 + 2 * m - 2 * m = 3 * m ^ 2 := by ring
      omega
    exact hmod
  -- Step 2: `b₀ = ±n ≡ 1 (mod 3)`, `cubicJacobi (b₀ : O) α = 1`
  set b₀ : ℤ := if n % 3 = 1 then n else -n
  have hb₀_prim : IsPrimary (b₀ : O) := by
    rw [isPrimary_intCast_iff]
    have : n % 3 = 1 ∨ n % 3 = 2 := by
      have : n % 3 ≠ 0 := fun h => hn3 (Int.dvd_of_emod_eq_zero h)
      omega
    by_cases h1 : n % 3 = 1
    · simp only [b₀, ite_eq_left h1]; omega
    · simp only [b₀, ite_eq_right h1]; omega
  have hb₀_abs : b₀.natAbs = n.natAbs := by
    by_cases h1 : n % 3 = 1 <;> simp [b₀, h1]
  have hb₀_cop_a : Nat.Coprime a.natAbs b₀.natAbs := by
    rw [hb₀_abs]
    have hndvd : n.natAbs ∣ (3 * n).natAbs := ⟨3, by rw [Int.natAbs_mul]; norm_num; ring⟩
    exact hcop.coprime_dvd_right hndvd
  have hcop_b₀ : Nat.Coprime (N α) (N (b₀ : O)) := by
    have hcop_ba : Nat.Coprime b.natAbs a.natAbs := hcop.symm
    have h1 := coprime_N_intCast_of_coprime (a := b) (b := a) hcop_ba
    have hNba : N (coordinateElement b a) = N α := by
      rw [N_coordinateElement, N_coordinateElement]; congr 1; ring
    rw [hNba] at h1
    have hNb₀ : N (b₀ : O) ∣ N (b : O) := by
      rw [N_intCast, N_intCast, hb₀_abs, show b.natAbs = 3 * n.natAbs by
        rw [show b = 3 * n by rfl, Int.natAbs_mul]; norm_num]
      exact ⟨9, by ring⟩
    exact h1.coprime_dvd_right hNb₀
  have hb₀_dvd_b : b₀ ∣ b := by
    by_cases h1 : n % 3 = 1
    · simp only [b₀, ite_eq_left h1]; exact ⟨3, by simp [b]; ring⟩
    · simp only [b₀, ite_eq_right h1]; exact ⟨-3, by simp [b]; ring⟩
  have hJb₀ : cubicJacobi (b₀ : O) α = 1 := by
    rw [cubicJacobi_reciprocity_of_coprime hb₀_prim hα hcop_b₀.symm]
    have hcongr : (b₀ : O) ∣ α - (a : O) := by
      obtain ⟨k, hk⟩ := hb₀_dvd_b
      refine ⟨(k : O) * ω, ?_⟩
      simp only [α, coordinateElement, omega_eq_ω, hk, Int.cast_mul]
      ring
    rw [cubicJacobi_congr hcongr]
    have hb₀3 : ¬ (3 : ℤ) ∣ b₀ := by
      have := (isPrimary_intCast_iff b₀).mp hb₀_prim; omega
    exact cubicJacobi_intCast_intCast a b₀ hb₀3 hb₀_cop_a
  -- Step 3: `a ≡ n * (1 - ω)^2 (mod α)`, deduce `(cubicJacobi (1 - ω) α)^2 = ζ₃^(2m mod 3)`
  have ha_congr : α ∣ (a : O) - (n : O) * (1 - ω) ^ 2 := by
    refine ⟨1, ?_⟩
    rw [one_sub_ω_sq_eq]
    simp only [α, b, coordinateElement, Int.cast_mul, Int.cast_ofNat, omega_eq_ω]
    ring
  have hJn : cubicJacobi (n : O) α = 1 := by
    by_cases h1 : n % 3 = 1
    · simpa [b₀, h1] using hJb₀
    · have : (n : O) = -(b₀ : O) := by simp [b₀, h1]
      rw [this, cubicJacobi_neg_left _ hαnz hαω, hJb₀]
  have hsq : cubicJacobi (1 - ω) α ^ 2 = ζ₃ ^ ((2 * m) % 3).toNat := by
    rw [← hJa, cubicJacobi_congr ha_congr,
      cubicJacobi_mul_left _ _ hαnz hαω, hJn, one_mul, cubicJacobi_pow_left _ _ hαnz hαω]
  -- Step 4: cube = 1 ⇒ squaring both sides yields `cubicJacobi (1 - ω) α = ζ₃^(m mod 3)`
  have hcube : cubicJacobi (1 - ω) α ^ 3 = 1 :=
    cubicJacobi_pow_three hαnz hαω fun ρ hρ hdvd =>
      not_dvd_one_sub_ω_of_mem_factors hαnz hαω hρ
        (associated_of_dvd_prime_O prime_one_sub_ω
          (UniqueFactorizationMonoid.prime_of_factor ρ hρ) hdvd).symm.dvd
  have hsq2 : (cubicJacobi (1 - ω) α ^ 2) ^ 2 = cubicJacobi (1 - ω) α := by
    calc
      (cubicJacobi (1 - ω) α ^ 2) ^ 2 = cubicJacobi (1 - ω) α ^ 3 * cubicJacobi (1 - ω) α := by
        ring
      _ = cubicJacobi (1 - ω) α := by rw [hcube, one_mul]
  rw [← hsq2, hsq, ← pow_mul, ζ₃_pow_mod]
  congr 1
  omega

private def primeSeven : O := coordinateElement 1 3

private lemma N_primeSeven : N primeSeven = 7 := by
  rw [primeSeven, N_coordinateElement]; norm_num

private lemma isPrimaryPrime_primeSeven : IsPrimaryPrime primeSeven := by
  rw [isPrimaryPrime_iff]
  refine ⟨?_, (isPrimary_coordinateElement_iff 1 3).mpr ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩⟩
  rw [prime_iff_irreducible_O]
  refine ⟨by rw [isUnit_iff_N_eq_one, N_primeSeven]; norm_num, fun u v huv => ?_⟩
  have hN : 7 = N u * N v := by rw [← N_primeSeven, huv, N_mul]
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp ⟨N v, hN⟩ with h1 | h7
  · exact Or.inl ((isUnit_iff_N_eq_one u).mpr h1)
  · right; rw [isUnit_iff_N_eq_one]; rw [h7] at hN; omega

private lemma cubicRes_one_sub_ω_primeSeven : cubicRes (1 - ω) primeSeven = 1 := by
  have h7 := isPrimaryPrime_primeSeven
  have hdvd : primeSeven ∣ (1 - ω) ^ 2 - 1 := by
    refine ⟨-1, ?_⟩
    rw [one_sub_ω_sq_eq, primeSeven]
    simp only [coordinateElement, Int.cast_one, Int.cast_ofNat, omega_eq_ω]
    ring
  have hsq : cubicRes (1 - ω) primeSeven ^ 2 = 1 := by
    rw [← cubicRes_pow h7.1 h7.2.2, cubicRes_congr hdvd, cubicRes_one h7.1 h7.2.2]
  have hnd : ¬ primeSeven ∣ 1 - ω := fun h =>
    h7.2.2 (associated_of_dvd_prime_O prime_one_sub_ω h7.1 h)
  have hcube : cubicRes (1 - ω) primeSeven ^ 3 = 1 :=
    cubicRes_pow_three h7.1 h7.2.2 hnd
  have hstep : cubicRes (1 - ω) primeSeven ^ 3 * cubicRes (1 - ω) primeSeven =
      (cubicRes (1 - ω) primeSeven ^ 2) ^ 2 := by ring
  rw [hcube, one_mul, hsq] at hstep
  simpa using hstep

private lemma coprime_coords_of_squarefree_N {a b : ℤ}
    (hsf : ∀ d : ℕ, d ^ 2 ∣ N (coordinateElement a b) → d = 1) :
    Nat.Coprime a.natAbs b.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := a.natAbs.gcd b.natAbs
  refine hsf d ?_
  have hda : (d : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdb : (d : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdO : (d : O) ∣ coordinateElement a b := by
    rw [show (d : O) = ((d : ℤ) : O) by norm_num, intCast_dvd_coordinateElement_iff]
    exact ⟨hda, hdb⟩
  have hN := N_dvd_of_dvd hdO
  rwa [N_natCast] at hN

/-- **Full `(1 - ω)` supplementary law for every primary prime `π = (3m + 1) + 3n ω`**
(both split and inert): `cubicRes (1 - ω) π = ζ₃ ^ (m % 3).toNat`. -/
theorem cubicRes_one_sub_ω {m n : ℤ}
    (hπ : IsPrimaryPrime (coordinateElement (3 * m + 1) (3 * n))) :
    cubicRes (1 - ω) (coordinateElement (3 * m + 1) (3 * n)) = ζ₃ ^ (m % 3).toNat := by
  set π : O := coordinateElement (3 * m + 1) (3 * n)
  rcases isPrimaryPrime_cases hπ with hp | ⟨l, hl, hl3, hπeq⟩
  · -- Split prime: `N π = p` is prime
    by_cases hn3 : (3 : ℤ) ∣ n
    · -- `3 ∣ n`: multiply by `primeSeven = 1 + 3ω` (`N = 7`, `cubicRes (1 - ω) primeSeven = 1`)
      have hp_ne7 : N π ≠ 7 := by
        intro h7
        have hZ : (7 : ℤ) = (3 * m + 1) ^ 2 - (3 * m + 1) * (3 * n) + (3 * n) ^ 2 := by
          have hcast := N_coordinateElement_cast (3 * m + 1) (3 * n)
          rw [show N (coordinateElement (3 * m + 1) (3 * n)) = 7 from h7] at hcast
          exact_mod_cast hcast
        have h4 : (28 : ℤ) = (2 * (3 * m + 1) - 3 * n) ^ 2 + 3 * (3 * n) ^ 2 := by linarith
        obtain ⟨k, rfl⟩ := hn3
        have hk0 : k = 0 := by nlinarith [sq_nonneg (2 * (3 * m + 1) - 3 * (3 * k))]
        subst hk0
        simp only [mul_zero, sub_zero] at hZ
        have hm_bnd : -2 ≤ m ∧ m ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        rcases hm_bnd with ⟨hm1, hm2⟩
        interval_cases m <;> norm_num at hZ
      have h7 := isPrimaryPrime_primeSeven
      have hprod_coords : π * primeSeven =
          coordinateElement (3 * (m - 3 * n) + 1) (3 * (3 * m - 2 * n + 1)) := by
        simp only [π, primeSeven, coordinateElement_mul]
        congr 1 <;> ring
      have hsf : ∀ d : ℕ, d ^ 2 ∣ N (π * primeSeven) → d = 1 := by
        intro d hd
        rw [N_mul, N_primeSeven] at hd
        by_contra hd1
        set q := d.minFac
        have hq : q.Prime := Nat.minFac_prime hd1
        have hq2 : q ^ 2 ∣ N π * 7 := dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd d) 2) hd
        have hq1 : q ∣ N π * 7 := dvd_trans (dvd_pow_self q (by norm_num)) hq2
        rcases hq.dvd_mul.mp hq1 with hqp | hq7
        · have hqe : q = N π := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
          rw [hqe] at hq2
          have : N π ∣ 7 := by
            obtain ⟨r, hr⟩ := hq2
            have : N π * r = 7 := by nlinarith [hp.pos]
            exact ⟨r, this.symm⟩
          exact hp_ne7 ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp this |>.resolve_left
            hp.ne_one)
        · have hqe : q = 7 := (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hq7
            |>.resolve_left hq.ne_one
          rw [hqe] at hq2
          have : 7 ∣ N π := by
            obtain ⟨r, hr⟩ := hq2
            have : 7 * r = N π := by nlinarith
            exact ⟨r, this.symm⟩
          exact hp_ne7 ((Nat.dvd_prime hp).mp this |>.resolve_left (by norm_num)).symm
      have hcop : Nat.Coprime (3 * (m - 3 * n) + 1).natAbs (3 * (3 * m - 2 * n + 1)).natAbs :=
        coprime_coords_of_squarefree_N (by rwa [← hprod_coords])
      have hn'3 : ¬ (3 : ℤ) ∣ 3 * m - 2 * n + 1 := by
        obtain ⟨k, rfl⟩ := hn3; omega
      have hJ := cubicJacobi_one_sub_ω_of_not_dvd_three hcop hn'3
      rw [← hprod_coords, cubicJacobi_mul_right _ hπ.1.ne_zero h7.1.ne_zero
        (not_dvd_one_sub_ω_of_isPrimary hπ.2.1) (not_dvd_one_sub_ω_of_isPrimary h7.2.1),
        cubicJacobi_primPrime hπ, cubicJacobi_primPrime h7,
        cubicRes_one_sub_ω_primeSeven, mul_one] at hJ
      rw [hJ]
      congr 1
      omega
    · -- `¬ 3 ∣ n`: direct from `cubicJacobi_one_sub_ω_of_not_dvd_three`
      have hsf : ∀ d : ℕ, d ^ 2 ∣ N π → d = 1 := by
        intro d hd
        by_contra hd1
        set q := d.minFac
        have hq : q.Prime := Nat.minFac_prime hd1
        have hq2 : q ^ 2 ∣ N π := dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd d) 2) hd
        have hle := Nat.le_of_dvd hp.pos hq2
        have hq1 : q ∣ N π := dvd_trans (dvd_pow_self q (by norm_num)) hq2
        have hqe : q = N π := (Nat.dvd_prime hp).mp hq1 |>.resolve_left hq.ne_one
        nlinarith [hq.two_le]
      have hcop := coprime_coords_of_squarefree_N hsf
      rw [← cubicJacobi_primPrime hπ]
      exact cubicJacobi_one_sub_ω_of_not_dvd_three hcop hn3
  · -- Inert prime `π = -(l : O)` with `l ≡ 2 (mod 3)`
    have hcoords : -(l : O) = coordinateElement (-(l : ℤ)) 0 := by
      simp [coordinateElement]
    have hπeq' : coordinateElement (3 * m + 1) (3 * n) = coordinateElement (-(l : ℤ)) 0 := by
      rw [← hcoords]; exact hπeq
    obtain ⟨hm, _⟩ := coordinateElement_inj hπeq'
    rw [hπeq, cubicRes_one_sub_ω_inert hl hl3 (prime_natCast_of_mod_three_eq_two hl hl3)]
    refine ζ₃_pow_natCast_eq_int_emod _ _ ?_
    omega

/-- Composite `(1 - ω)` supplementary law: for EVERY primary `α = (3m + 1) + 3n ω`,
`cubicJacobi (1 - ω) α = ζ₃ ^ (m % 3).toNat`. -/
theorem cubicJacobi_one_sub_ω {m n : ℤ} :
    cubicJacobi (1 - ω) (coordinateElement (3 * m + 1) (3 * n)) = ζ₃ ^ (m % 3).toNat := by
  have haux : ∀ s : Multiset O, (∀ π ∈ s, IsPrimaryPrime π) →
      ∀ m n : ℤ, s.prod = coordinateElement (3 * m + 1) (3 * n) →
      (s.map fun π => cubicRes (1 - ω) π).prod = ζ₃ ^ (m % 3).toNat := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _ m n h
      have h1 : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
      rw [Multiset.prod_zero, h1] at h
      obtain ⟨hm, _⟩ := coordinateElement_inj h
      have hm0 : m = 0 := by omega
      simp [hm0]
    | cons π s ih =>
      intro hs m n hprod
      have hπ := hs π (Multiset.mem_cons_self π s)
      have hs' : ∀ q ∈ s, IsPrimaryPrime q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      have hspr : IsPrimary s.prod := by
        clear ih hprod hs hπ
        induction s using Multiset.induction_on with
        | empty => exact isPrimary_one
        | cons a t iht =>
          rw [Multiset.prod_cons]
          exact isPrimary_mul (hs' a (Multiset.mem_cons_self a t)).2.1
            (iht fun q hq => hs' q (Multiset.mem_cons_of_mem hq))
      obtain ⟨m₁, n₁, hπc⟩ := isPrimary_exists_coords hπ.2.1
      obtain ⟨m₂, n₂, hsc⟩ := isPrimary_exists_coords hspr
      have hmul : π * s.prod =
          coordinateElement (3 * (3 * m₁ * m₂ - 3 * n₁ * n₂ + m₁ + m₂) + 1)
            (3 * (3 * m₁ * n₂ + 3 * n₁ * m₂ - 3 * n₁ * n₂ + n₁ + n₂)) := by
        rw [hπc, hsc, coordinateElement_mul]
        congr 1 <;> ring
      rw [Multiset.prod_cons, hmul] at hprod
      obtain ⟨hm, _⟩ := coordinateElement_inj hprod
      rw [Multiset.map_cons, Multiset.prod_cons, ih hs' m₂ n₂ hsc]
      have hπ' : IsPrimaryPrime (coordinateElement (3 * m₁ + 1) (3 * n₁)) := by rwa [← hπc]
      rw [hπc, cubicRes_one_sub_ω hπ', ζ₃_pow_int_emod_add]
      have hmod : (m₁ + m₂) % 3 = m % 3 := by
        have hdiff : m - (m₁ + m₂) = 3 * (m₁ * m₂ - n₁ * n₂) := by linarith
        omega
      rw [hmod]
  set α : O := coordinateElement (3 * m + 1) (3 * n)
  have hα : IsPrimary α := (isPrimary_coordinateElement_iff _ _).mpr ⟨⟨m, by omega⟩, ⟨n, rfl⟩⟩
  have hcond : α ≠ 0 ∧ ¬ (1 - ω) ∣ α :=
    ⟨ne_zero_of_isPrimary hα, not_dvd_one_sub_ω_of_isPrimary hα⟩
  have h1 := haux ((UniqueFactorizationMonoid.factors α).map primPart) (fun x hx => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
    exact primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
      (not_associated_one_sub_ω_of_mem_factors hcond.1 hcond.2 hρ)) m n
    (prod_primPart_factors_eq hα)
  rw [Multiset.map_map] at h1
  rw [cubicJacobi, dite_eq_left hcond]
  simpa only [Function.comp_def] using h1

/-- `(1 - ω / α)₃` depends only on `α mod 9` for all primary `α`. -/
theorem cubicJacobi_one_sub_ω_eq_of_modEq_nine {α₁ α₂ : O} (h₁ : IsPrimary α₁) (h₂ : IsPrimary α₂)
    (h : (9 : O) ∣ α₁ - α₂) : cubicJacobi (1 - ω) α₁ = cubicJacobi (1 - ω) α₂ := by
  obtain ⟨m₁, n₁, rfl⟩ := isPrimary_exists_coords h₁
  obtain ⟨m₂, n₂, rfl⟩ := isPrimary_exists_coords h₂
  rw [coordinateElement_sub, show (9 : O) = ((9 : ℤ) : O) by norm_num,
    intCast_dvd_coordinateElement_iff] at h
  obtain ⟨⟨u, hu⟩, _⟩ := h
  rw [cubicJacobi_one_sub_ω, cubicJacobi_one_sub_ω]
  congr 1
  omega

/-- Unified mod-9 stability of `(1 - ω / π)₃` for ALL primary primes (split or inert). -/
theorem cubicRes_one_sub_ω_mod_nine {π₁ π₂ : O} (h₁ : IsPrimaryPrime π₁) (h₂ : IsPrimaryPrime π₂)
    (h : (9 : O) ∣ π₁ - π₂) : cubicRes (1 - ω) π₁ = cubicRes (1 - ω) π₂ := by
  rw [← cubicJacobi_primPrime h₁, ← cubicJacobi_primPrime h₂]
  exact cubicJacobi_one_sub_ω_eq_of_modEq_nine h₁.2.1 h₂.2.1 h

/-! ### Section 5: Conjugate self-reciprocity `(conjO π / π)₃ = 1` & full reciprocity -/

/-- For every split primary prime `π`, `(conjO π / π)₃ = 1`. -/
theorem cubicRes_conjO_self {π : O} (hπ : IsPrimaryPrime π) (hp : Nat.Prime (N π)) :
    cubicRes (conjO π) π = 1 := by
  obtain ⟨m, n, hπc⟩ := isPrimary_exists_coords hπ.2.1
  set a : ℤ := 3 * m + 1
  set b : ℤ := 3 * n
  set t : ℤ := 2 * a - b
  have hadd : π + conjO π = (t : O) := by
    rw [hπc, conjO_coordinateElement, coordinateElement_add, ← coordinateElement_intCast]
    congr 1 <;> ring
  have hcongr_t : π ∣ conjO π - (t : O) := ⟨-1, by linear_combination hadd⟩
  have hneg_t_prim : IsPrimary ((-t : ℤ) : O) := by
    rw [isPrimary_intCast_iff]; simp only [t, a, b]; omega
  have hp3 : N π % 3 = 1 := by
    have h1 := three_dvd_N_sub_one hπ.1 hπ.2.2
    have h2 := N_pos hπ.1.ne_zero
    omega
  have hp_ge7 : 7 ≤ N π := by
    have h2 := hp.two_le
    have hne4 : N π ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
    omega
  have h4p : (4 : ℤ) * (N π : ℤ) = t ^ 2 + 3 * b ^ 2 := by
    have hN : (N π : ℤ) = a ^ 2 - a * b + b ^ 2 := by rw [hπc, N_coordinateElement_cast]
    simp only [t]; linarith
  have ht_cop_p : Nat.Coprime t.natAbs (N π) := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpt => ?_
    have hptZ : (N π : ℤ) ∣ t := Int.natCast_dvd.mpr hpt
    have h3b2 : (N π : ℤ) ∣ 3 * b ^ 2 := by
      have : 3 * b ^ 2 = 4 * (N π : ℤ) - t ^ 2 := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_left _ _) (dvd_pow hptZ (by norm_num))
    have hpb_nat : N π ∣ b.natAbs := by
      have h1 : N π ∣ 3 * b.natAbs ^ 2 := by
        have := Int.natCast_dvd.mp h3b2
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hnot3 : ¬ N π ∣ 3 := fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
      exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h1).resolve_left hnot3)
    have hpb : (N π : ℤ) ∣ b := Int.natCast_dvd.mpr hpb_nat
    have hp2a : (N π : ℤ) ∣ 2 * a := by
      have : 2 * a = t + b := by dsimp [t]; ring
      rw [this]; exact dvd_add hptZ hpb
    have hpa_nat : N π ∣ a.natAbs := by
      have h1 : N π ∣ 2 * a.natAbs := by
        have := Int.natCast_dvd.mp hp2a
        simpa [Int.natAbs_mul] using this
      have hnot2 : ¬ N π ∣ 2 := fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
      exact (hp.dvd_mul.mp h1).resolve_left hnot2
    have hpa : (N π : ℤ) ∣ a := Int.natCast_dvd.mpr hpa_nat
    have hpO : ((N π : ℕ) : O) ∣ π := by
      have h1 : ((N π : ℤ) : O) ∣ coordinateElement a b :=
        (intCast_dvd_coordinateElement_iff (N π : ℤ) a b).mpr ⟨hpa, hpb⟩
      simpa [← hπc] using h1
    have hN2 := N_dvd_of_dvd hpO
    rw [N_natCast] at hN2
    have hle := Nat.le_of_dvd hp.pos hN2
    nlinarith
  have hcop_Nt : Nat.Coprime (N ((-t : ℤ) : O)) (N π) := by
    rw [N_intCast, Int.natAbs_neg]
    exact ht_cop_p.pow_left 2
  have hstep1 : cubicRes (conjO π) π = cubicJacobi π (t.natAbs : O) := by
    rw [cubicRes_congr hcongr_t, ← cubicJacobi_primPrime hπ,
      show (t : O) = -((-t : ℤ) : O) by push_cast; ring,
      cubicJacobi_neg_left _ hπ.1.ne_zero (not_dvd_one_sub_ω_of_isPrimary hπ.2.1),
      cubicJacobi_reciprocity_of_coprime hneg_t_prim hπ.2.1 hcop_Nt]
    have hass : Associated ((-t : ℤ) : O) (t.natAbs : O) := by
      rcases Int.natAbs_eq (-t) with h | h
      · rw [Int.natAbs_neg] at h
        have heq : ((-t : ℤ) : O) = (t.natAbs : O) :=
          (congrArg (Int.cast (R := O)) h).trans (Int.cast_natCast _)
        rw [heq]
      · rw [Int.natAbs_neg] at h
        have heq : ((-t : ℤ) : O) = -(t.natAbs : O) :=
          (congrArg (Int.cast (R := O)) h).trans (by rw [Int.cast_neg, Int.cast_natCast])
        rw [heq]; exact ⟨-1, by simp⟩
    exact cubicJacobi_of_associated hass π
  rw [hstep1]
  have ht3 : Nat.Coprime t.natAbs 3 := by
    rw [Nat.coprime_comm]
    refine Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 => ?_
    have : (3 : ℤ) ∣ t := Int.natCast_dvd.mpr h3
    simp only [t, a, b] at this; omega
  have ht_pos : 0 < t.natAbs := by
    have : t ≠ 0 := by intro h0; simp only [t, a, b] at h0; omega
    exact Int.natAbs_pos.mpr this
  -- Prove `cubicJacobi π (r : O) = 1` for every prime `r ∣ t.natAbs`
  have hprime_fac : ∀ r : ℕ, r.Prime → r ∣ t.natAbs → cubicJacobi π (r : O) = 1 := by
    intro r hr hrt
    have hr3 : r ≠ 3 := by
      rintro rfl
      exact absurd (Nat.dvd_gcd hrt dvd_rfl) (by rw [ht3.gcd_eq_one]; norm_num)
    have hrtZ : (r : ℤ) ∣ t := Int.natCast_dvd.mpr hrt
    by_cases hr2 : r = 2
    · subst hr2
      have h2b : (2 : ℤ) ∣ b := by
        have : b = 2 * a - t := by dsimp [t]; ring
        rw [this]; exact dvd_sub (dvd_mul_right 2 a) hrtZ
      have h2na : ¬ (2 : ℤ) ∣ a := by
        intro h2a
        have h2O : ((2 : ℕ) : O) ∣ π := by
          have h1 : ((2 : ℤ) : O) ∣ coordinateElement a b :=
            (intCast_dvd_coordinateElement_iff 2 a b).mpr ⟨h2a, h2b⟩
          simpa [← hπc] using h1
        have h4 := N_dvd_of_dvd h2O
        rw [N_natCast] at h4
        have : 2 ∣ N π := dvd_trans ⟨2, by norm_num⟩ h4
        have := (Nat.dvd_prime hp).mp this |>.resolve_left (by norm_num)
        omega
      have hcongr2 : ((2 : ℕ) : O) ∣ π - (a : O) := by
        obtain ⟨k, hk⟩ := h2b
        refine ⟨(k : O) * ω, ?_⟩
        simp only [hπc, coordinateElement, hk, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat,
          omega_eq_ω]
        ring
      have h2neg := isPrimaryPrime_neg_natCast_of_mod_three_eq_two Nat.prime_two (by norm_num)
      have hass2 : Associated ((2 : ℕ) : O) (-((2 : ℕ) : O)) := ⟨-1, by simp⟩
      rw [cubicJacobi_congr hcongr2, cubicJacobi_of_associated hass2,
        cubicJacobi_primPrime h2neg]
      exact cubicRes_intCast_inert Nat.prime_two (by norm_num)
        (prime_natCast_of_mod_three_eq_two Nat.prime_two (by norm_num)) h2na
    · -- Odd prime `r ∣ t` (`r ≠ 2`, `r ≠ 3`)
      have hrnb : ¬ (r : ℤ) ∣ b := by
        intro hrb
        have hr2a : (r : ℤ) ∣ 2 * a := by
          have : 2 * a = t + b := by dsimp [t]; ring
          rw [this]; exact dvd_add hrtZ hrb
        have hra_nat : r ∣ a.natAbs := by
          have h1 : r ∣ 2 * a.natAbs := by
            have := Int.natCast_dvd.mp hr2a
            simpa [Int.natAbs_mul] using this
          have hnot2 : ¬ r ∣ 2 := fun h => hr2
            ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hr.ne_one)
          exact (hr.dvd_mul.mp h1).resolve_left hnot2
        have hra : (r : ℤ) ∣ a := Int.natCast_dvd.mpr hra_nat
        have hrO : ((r : ℕ) : O) ∣ π := by
          have h1 : ((r : ℤ) : O) ∣ coordinateElement a b :=
            (intCast_dvd_coordinateElement_iff (r : ℤ) a b).mpr ⟨hra, hrb⟩
          simpa [← hπc] using h1
        have hr2N := N_dvd_of_dvd hrO
        rw [N_natCast] at hr2N
        have hrN : r ∣ N π := dvd_trans (dvd_pow_self r (by norm_num)) hr2N
        have hre : r = N π := (Nat.dvd_prime hp).mp hrN |>.resolve_left hr.ne_one
        have hle := Nat.le_of_dvd hp.pos hr2N
        nlinarith [hr.two_le]
      have h2π : (r : O) ∣ (2 : O) * π - (b : O) * (ω * (1 - ω)) := by
        obtain ⟨k, hk⟩ := hrtZ
        refine ⟨(k : O), ?_⟩
        have hωid : ω * (1 - ω) = coordinateElement 1 2 := by
          simp only [coordinateElement, Int.cast_one, Int.cast_ofNat, omega_eq_ω]
          linear_combination -ω_sq_add_ω_add_one
        have h2πeq : (2 : O) * π - (b : O) * (ω * (1 - ω)) = (t : O) := by
          rw [hωid, hπc]
          simp only [t, coordinateElement, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, omega_eq_ω]
          ring
        rw [h2πeq, hk, Int.cast_mul, Int.cast_natCast]
      have hr_nz : (r : O) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
      have hrω : ¬ (1 - ω) ∣ (r : O) := by
        rw [show (r : O) = ((r : ℤ) : O) by norm_num, one_sub_ω_dvd_intCast_iff]
        intro h3
        exact hr3 ((Nat.dvd_prime hr).mp (Int.natCast_dvd_natCast.mp h3)
          |>.resolve_left (by norm_num)).symm
      have hr3_cop : Nat.Coprime r 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hr3
          ((Nat.dvd_prime hr).mp h |>.resolve_left (by norm_num)).symm).symm
      have h2r_cop : Nat.Coprime (2 : ℤ).natAbs r :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hr2
          ((Nat.dvd_prime hr).mp h |>.resolve_left (by norm_num)).symm
      have hbr_cop : Nat.Coprime b.natAbs r :=
        (hr.coprime_iff_not_dvd.mpr fun h => hrnb (Int.natCast_dvd.mpr h)).symm
      have hJeq := cubicJacobi_congr h2π
      rw [cubicJacobi_mul_left _ _ hr_nz hrω, cubicJacobi_mul_left _ _ hr_nz hrω,
        show (2 : O) = ((2 : ℤ) : O) by norm_num,
        cubicJacobi_intCast_natCast 2 r hr3_cop h2r_cop, one_mul,
        cubicJacobi_intCast_natCast b r hr3_cop hbr_cop, one_mul] at hJeq
      rw [hJeq]
      have hrm3 : r % 3 = 1 ∨ r % 3 = 2 := by
        have : r % 3 ≠ 0 := fun h => hr3 ((Nat.dvd_prime hr).mp
          (Nat.dvd_of_mod_eq_zero h) |>.resolve_left (by norm_num)).symm
        omega
      rcases hrm3 with hr1 | hr2'
      · obtain ⟨ρ, hρ, hNρ, hmul⟩ := exists_primary_prime_of_mod_three_eq_one hr hr1
        have hcρ := conjO_isPrimaryPrime hρ
        rw [← hmul, cubicJacobi_mul_right _ hρ.1.ne_zero hcρ.1.ne_zero
          (not_dvd_one_sub_ω_of_isPrimary hρ.2.1) (not_dvd_one_sub_ω_of_isPrimary hcρ.2.1),
          cubicJacobi_primPrime hρ, cubicJacobi_primPrime hcρ]
        have hconj_neg : conjO (ω * (1 - ω)) = -(ω * (1 - ω)) := by
          have hωid : ω * (1 - ω) = coordinateElement 1 2 := by
            simp only [coordinateElement, Int.cast_one, Int.cast_ofNat, omega_eq_ω]
            linear_combination -ω_sq_add_ω_add_one
          rw [hωid, conjO_coordinateElement, coordinateElement_neg]
          norm_num
        have hnd : ¬ ρ ∣ ω * (1 - ω) := by
          intro hdvd
          have hN := N_dvd_of_dvd hdvd
          have hNω : N ω = 1 :=
            (isUnit_iff_N_eq_one ω).mp
              ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩
          rw [hNρ, N_mul, hNω, one_mul, N_one_sub_ω] at hN
          have := (Nat.dvd_prime Nat.prime_three).mp hN |>.resolve_left hr.ne_one
          exact hr3 this
        exact cubicRes_mul_conjO_of_conjO_eq_neg hρ.1 hρ.2.2 hconj_neg hnd
      · have hrO := prime_natCast_of_mod_three_eq_two hr hr2'
        have hrneg := isPrimaryPrime_neg_natCast_of_mod_three_eq_two hr hr2'
        have hassr : Associated (r : O) (-(r : O)) := ⟨-1, by simp⟩
        rw [cubicJacobi_of_associated hassr, cubicJacobi_primPrime hrneg,
          cubicRes_mul hrneg.1 hrneg.2.2, cubicRes_ω hrneg.1 hrneg.2.2,
          cubicRes_one_sub_ω_inert hr hr2' hrO, expo, N_neg, N_natCast, ← pow_add, ζ₃_pow_mod]
        have hdiv : ((r ^ 2 - 1) / 3 + 2 * ((r + 1) / 3)) % 3 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, r + 1 = 3 * k := ⟨(r + 1) / 3, by omega⟩
          have hk1 : 1 ≤ k := by have := hr.two_le; omega
          have h1 : (r ^ 2 - 1) / 3 = 3 * k ^ 2 - 2 * k := by
            have : r ^ 2 - 1 = 3 * (3 * k ^ 2 - 2 * k) := by
              zify [show 1 ≤ r ^ 2 by nlinarith [hr.two_le],
                show 2 * k ≤ 3 * k ^ 2 by nlinarith]
              have hrZ : (r : ℤ) = 3 * (k : ℤ) - 1 := by omega
              rw [hrZ]; ring
            omega
          have h2 : (r + 1) / 3 = k := by omega
          rw [h1, h2, Nat.sub_add_cancel (by nlinarith : 2 * k ≤ 3 * k ^ 2), Nat.mul_mod_right]
        rw [hdiv, pow_zero]
  -- Multiply over all prime factors of `t.natAbs`
  have hprod_one : ∀ u : ℕ, 0 < u → u ∣ t.natAbs → cubicJacobi π (u : O) = 1 := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu hudvd
      by_cases hu1 : u = 1
      · subst hu1; simpa using cubicJacobi_one_right π
      set r := u.minFac
      have hr : r.Prime := Nat.minFac_prime hu1
      obtain ⟨v, hv⟩ := Nat.minFac_dvd u
      have hv_pos : 0 < v := by
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · simp at hv; omega
        · exact hpos
      have hv_lt : v < u := by nlinarith [hr.two_le]
      have hrt : r ∣ t.natAbs := dvd_trans ⟨v, hv⟩ hudvd
      have hvt : v ∣ t.natAbs := dvd_trans ⟨r, by rw [mul_comm]; exact hv⟩ hudvd
      have hr_nz : (r : O) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
      have hv_nz : (v : O) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
      have hrω : ¬ (1 - ω) ∣ (r : O) := by
        rw [show (r : O) = ((r : ℤ) : O) by norm_num, one_sub_ω_dvd_intCast_iff]
        intro h3
        have : 3 ∣ t.natAbs := dvd_trans (Int.natCast_dvd_natCast.mp h3) hrt
        exact absurd (Nat.dvd_gcd this dvd_rfl) (by rw [ht3.gcd_eq_one]; norm_num)
      have hvω : ¬ (1 - ω) ∣ (v : O) := by
        rw [show (v : O) = ((v : ℤ) : O) by norm_num, one_sub_ω_dvd_intCast_iff]
        intro h3
        have : 3 ∣ t.natAbs := dvd_trans (Int.natCast_dvd_natCast.mp h3) hvt
        exact absurd (Nat.dvd_gcd this dvd_rfl) (by rw [ht3.gcd_eq_one]; norm_num)
      rw [hv, Nat.cast_mul, cubicJacobi_mul_right _ hr_nz hv_nz hrω hvω,
        hprime_fac r hr hrt, ih v hv_lt hv_pos hvt, one_mul]
  exact hprod_one t.natAbs ht_pos dvd_rfl

/-- **Full cubic reciprocity for ALL distinct primary primes `π ≠ q`** (including conjugate split
pairs `q = conjO π`, removing the `N π ≠ N q` hypothesis). -/
theorem cubicRes_reciprocity_of_ne {π q : O} (hπ : IsPrimaryPrime π) (hq : IsPrimaryPrime q)
    (hne : π ≠ q) : cubicRes π q = cubicRes q π := by
  have : Fact (IsPrimaryPrime π) := ⟨hπ⟩
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  by_cases hcop : Nat.Coprime (N π) (N q)
  · exact cubicRes_reciprocity_of_coprime π q hcop
  · have hNeq : N π = N q := N_eq_of_not_coprime π q hcop
    rcases isPrimaryPrime_cases hπ with hp | ⟨l, hl, hl3, hπeq⟩
    · have hqdvd : q ∣ π * conjO π := by
        rw [mul_conjO, hNeq]; exact dvd_N q
      rcases hq.1.dvd_or_dvd hqdvd with hqπ | hqcπ
      · exfalso
        have hass : Associated q π := associated_of_dvd_prime_O hπ.1 hq.1 hqπ
        have hqeq : q = π := by
          rw [eq_primPart_of_associated_of_isPrimary hass hq.2.1, primPart_eq_self hπ.2.1]
        exact hne hqeq.symm
      · have hass : Associated q (conjO π) :=
          associated_of_dvd_prime_O (conjO_prime hπ.1) hq.1 hqcπ
        have hqeq : q = conjO π := by
          rw [eq_primPart_of_associated_of_isPrimary hass hq.2.1,
            primPart_eq_self (conjO_isPrimary hπ.2.1)]
        rw [hqeq, cubicRes_conjO_self hπ hp]
        have h1 : cubicRes π (conjO π) = starRingEnd ℂ (cubicRes (conjO π) π) := by
          rw [← cubicRes_conjO hπ.1 hπ.2.2 (conjO π), conjO_conjO]
        rw [h1, cubicRes_conjO_self hπ hp, map_one]
    · exfalso
      rcases isPrimaryPrime_cases hq with hqp | ⟨l', hl', hl'3, hqeq⟩
      · rw [hπeq, N_neg, N_natCast] at hNeq
        rw [← hNeq] at hqp
        have hl2 : l ∣ l ^ 2 := ⟨l, sq l⟩
        rcases (Nat.dvd_prime hqp).mp hl2 with h1 | h2
        · exact hl.ne_one h1
        · nlinarith [hl.two_le]
      · rw [hπeq, hqeq, N_neg, N_neg, N_natCast, N_natCast] at hNeq
        have hll : l = l' := by nlinarith
        exact hne (by rw [hπeq, hqeq, hll])

/-- **Full cubic Jacobi reciprocity** for primary `α, β` with no common prime factor (even if
`N α` and `N β` share conjugate split primes). -/
theorem cubicJacobi_reciprocity_of_not_associated {α β : O} (hα : IsPrimary α) (hβ : IsPrimary β)
    (hdisj : ∀ ρ ∈ UniqueFactorizationMonoid.factors α,
      ∀ σ ∈ UniqueFactorizationMonoid.factors β, ¬ Associated ρ σ) :
    cubicJacobi α β = cubicJacobi β α := by
  have haux : ∀ s t : Multiset O, (∀ π ∈ s, IsPrimaryPrime π) → (∀ q ∈ t, IsPrimaryPrime q) →
      (∀ π ∈ s, ∀ q ∈ t, π ≠ q) →
      (t.map fun q => cubicRes s.prod q).prod = (s.map fun π => cubicRes t.prod π).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro t _ ht _
      simp only [Multiset.prod_zero, Multiset.map_zero]
      exact Multiset.prod_eq_one fun z hz => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
        exact cubicRes_one (ht q hq).1 (ht q hq).2.2
    | cons π s ih =>
      intro t hs ht hne_st
      have hπ := hs π (Multiset.mem_cons_self π s)
      have hs' : ∀ p ∈ s, IsPrimaryPrime p := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
      have hsplit : (t.map fun q => cubicRes (π * s.prod) q).prod =
          (t.map fun q => cubicRes π q).prod * (t.map fun q => cubicRes s.prod q).prod := by
        rw [← Multiset.prod_map_mul]
        congr 1
        exact Multiset.map_congr rfl fun q hq => cubicRes_mul (ht q hq).1 (ht q hq).2.2 π s.prod
      have hswap : (t.map fun q => cubicRes π q).prod = cubicRes t.prod π := by
        have hrec : (t.map fun q => cubicRes π q).prod = (t.map fun q => cubicRes q π).prod := by
          congr 1
          exact Multiset.map_congr rfl fun q hq =>
            cubicRes_reciprocity_of_ne hπ (ht q hq) (hne_st π (Multiset.mem_cons_self π s) q hq)
        rw [hrec]
        clear hrec hsplit ih hne_st hs hs'
        induction t using Multiset.induction_on with
        | empty => simp [cubicRes_one hπ.1 hπ.2.2]
        | cons q t' iht =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            cubicRes_mul hπ.1 hπ.2.2, iht (fun r hr => ht r (Multiset.mem_cons_of_mem hr))]
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, hsplit, hswap,
        ih t hs' ht (fun p hp q hq => hne_st p (Multiset.mem_cons_of_mem hp) q hq)]
  set s := (UniqueFactorizationMonoid.factors α).map primPart
  set t := (UniqueFactorizationMonoid.factors β).map primPart
  have hs_prod : s.prod = α := prod_primPart_factors_eq hα
  have ht_prod : t.prod = β := prod_primPart_factors_eq hβ
  have hαc : α ≠ 0 ∧ ¬ (1 - ω) ∣ α :=
    ⟨ne_zero_of_isPrimary hα, not_dvd_one_sub_ω_of_isPrimary hα⟩
  have hβc : β ≠ 0 ∧ ¬ (1 - ω) ∣ β :=
    ⟨ne_zero_of_isPrimary hβ, not_dvd_one_sub_ω_of_isPrimary hβ⟩
  have hs_pp : ∀ π ∈ s, IsPrimaryPrime π := fun π hπ => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hπ
    exact primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor ρ hρ)
      (not_associated_one_sub_ω_of_mem_factors hαc.1 hαc.2 hρ)
  have ht_pp : ∀ q ∈ t, IsPrimaryPrime q := fun q hq => by
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hq
    exact primPart_isPrimaryPrime (UniqueFactorizationMonoid.prime_of_factor σ hσ)
      (not_associated_one_sub_ω_of_mem_factors hβc.1 hβc.2 hσ)
  have hne_st : ∀ π ∈ s, ∀ q ∈ t, π ≠ q := fun π hπ q hq heq => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hπ
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hq
    exact hdisj ρ hρ σ hσ
      ((primPart_associated ρ).symm.trans (heq ▸ primPart_associated σ))
  have hmain := haux s t hs_pp ht_pp hne_st
  rw [hs_prod, ht_prod] at hmain
  have hL : cubicJacobi α β = (t.map fun q => cubicRes α q).prod := by
    rw [cubicJacobi, dite_eq_left hβc]
    simp only [t, Multiset.map_map]; rfl
  have hR : cubicJacobi β α = (s.map fun π => cubicRes β π).prod := by
    rw [cubicJacobi, dite_eq_left hαc]
    simp only [s, Multiset.map_map]; rfl
  rw [hL, hR, hmain]

/-! ### Section 6: Modulus `9 * c` theorem and arbitrary-conductor cubic Hecke character -/

/-- Every nonzero `c : O` factors as `u * (1 - ω)^e * c₀` with `u : Oˣ` and `IsPrimary c₀`. -/
theorem exists_primary_factorization :
    ∀ c : O, c ≠ 0 → ∃ (u : Oˣ) (e : ℕ) (c₀ : O),
      IsPrimary c₀ ∧ c = (u : O) * (1 - ω) ^ e * c₀ := by
  have haux : ∀ n : ℕ, ∀ c : O, c ≠ 0 → N c = n →
      ∃ (u : Oˣ) (e : ℕ) (c₀ : O), IsPrimary c₀ ∧ c = (u : O) * (1 - ω) ^ e * c₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc hNc
      by_cases hdvd : (1 - ω) ∣ c
      · obtain ⟨c', hc'⟩ := hdvd
        have hc'_nz : c' ≠ 0 := fun h0 => hc (by rw [hc', h0, mul_zero])
        have hNc'_lt : N c' < n := by
          rw [← hNc, hc', N_mul, N_one_sub_ω]
          have := N_pos hc'_nz
          omega
        obtain ⟨u, e, c₀, hc₀, heq⟩ := ih (N c') hNc'_lt c' hc'_nz rfl
        refine ⟨u, e + 1, c₀, hc₀, ?_⟩
        rw [hc', heq, pow_succ]
        ring
      · obtain ⟨v, hv, _⟩ := exists_unique_primary_unit hdvd
        refine ⟨v⁻¹, 0, (v : O) * c, hv, ?_⟩
        rw [pow_zero, mul_one, ← mul_assoc]
        have : ((v⁻¹ : Oˣ) : O) * (v : O) = 1 := by exact_mod_cast v.inv_mul
        rw [this, one_mul]
  intro c hc
  exact haux (N c) c hc rfl

private lemma cubicJacobi_eq_zero_of_prime_dvd {c α σ : O} (hα : IsPrimary α)
    (hσ : Prime σ) (hσc : σ ∣ c) (hσα : σ ∣ α) : cubicJacobi c α = 0 := by
  have hαc : α ≠ 0 ∧ ¬ (1 - ω) ∣ α :=
    ⟨ne_zero_of_isPrimary hα, not_dvd_one_sub_ω_of_isPrimary hα⟩
  have hprod := UniqueFactorizationMonoid.factors_prod hαc.1
  have hσp : σ ∣ (UniqueFactorizationMonoid.factors α).prod := dvd_trans hσα hprod.symm.dvd
  obtain ⟨ρ, hρ, hσρ⟩ := hσ.exists_mem_multiset_dvd hσp
  have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
  have hass : Associated σ ρ := associated_of_dvd_prime_O hρp hσ hσρ
  have hprim_dvd : primPart ρ ∣ c :=
    dvd_trans ((primPart_associated ρ).trans hass.symm).dvd hσc
  rw [cubicJacobi, dite_eq_left hαc]
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨ρ, hρ, ?_⟩)
  exact (cubicRes_eq_zero_iff c (primPart ρ)).mpr hprim_dvd

/-- **Modulus `9 * c` theorem (composite)**: for EVERY `c ≠ 0` and ALL primary `α₁, α₂` with
`(9 * c : O) ∣ α₁ - α₂`, `cubicJacobi c α₁ = cubicJacobi c α₂`. -/
theorem cubicJacobi_eq_of_modEq_nine_mul {c α₁ α₂ : O} (hc : c ≠ 0)
    (h₁ : IsPrimary α₁) (h₂ : IsPrimary α₂) (h : (9 * c : O) ∣ α₁ - α₂) :
    cubicJacobi c α₁ = cubicJacobi c α₂ := by
  obtain ⟨u, e, c₀, hc₀, hcfac⟩ := exists_primary_factorization c hc
  have h9 : (9 : O) ∣ α₁ - α₂ := dvd_trans (dvd_mul_right 9 c) h
  have hc_dvd : c ∣ α₁ - α₂ := dvd_trans (dvd_mul_left c 9) h
  have hc₀_dvd : c₀ ∣ α₁ - α₂ := dvd_trans ⟨(u : O) * (1 - ω) ^ e, by rw [hcfac]; ring⟩ hc_dvd
  have h₁nz := ne_zero_of_isPrimary h₁
  have h₁ω := not_dvd_one_sub_ω_of_isPrimary h₁
  have h₂nz := ne_zero_of_isPrimary h₂
  have h₂ω := not_dvd_one_sub_ω_of_isPrimary h₂
  by_cases hcom : ∃ σ ∈ UniqueFactorizationMonoid.factors c₀, σ ∣ α₁
  · obtain ⟨σ, hσ, hσα₁⟩ := hcom
    have hσp := UniqueFactorizationMonoid.prime_of_factor σ hσ
    have hσc₀ : σ ∣ c₀ := dvd_trans (Multiset.dvd_prod hσ)
      (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isPrimary hc₀)).dvd
    have hσc : σ ∣ c := dvd_trans hσc₀ ⟨(u : O) * (1 - ω) ^ e, by rw [hcfac]; ring⟩
    have hσα₂ : σ ∣ α₂ := by
      have hsub : σ ∣ α₁ - α₂ := dvd_trans hσc₀ hc₀_dvd
      have := dvd_sub hσα₁ hsub
      simpa using this
    rw [cubicJacobi_eq_zero_of_prime_dvd h₁ hσp hσc hσα₁,
      cubicJacobi_eq_zero_of_prime_dvd h₂ hσp hσc hσα₂]
  · push Not at hcom
    have hdisj₁ : ∀ σ ∈ UniqueFactorizationMonoid.factors c₀,
        ∀ ρ ∈ UniqueFactorizationMonoid.factors α₁, ¬ Associated σ ρ := by
      intro σ hσ ρ hρ hass
      have hρα₁ : ρ ∣ α₁ := dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod h₁nz).dvd
      exact hcom σ hσ (dvd_trans hass.dvd hρα₁)
    have hdisj₂ : ∀ σ ∈ UniqueFactorizationMonoid.factors c₀,
        ∀ ρ ∈ UniqueFactorizationMonoid.factors α₂, ¬ Associated σ ρ := by
      intro σ hσ ρ hρ hass
      have hρα₂ : ρ ∣ α₂ := dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod h₂nz).dvd
      have hσα₂ : σ ∣ α₂ := dvd_trans hass.dvd hρα₂
      have hσc₀ : σ ∣ c₀ := dvd_trans (Multiset.dvd_prod hσ)
        (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isPrimary hc₀)).dvd
      have hσα₁ : σ ∣ α₁ := by
        have := dvd_add (dvd_trans hσc₀ hc₀_dvd) hσα₂
        simpa using this
      exact hcom σ hσ hσα₁
    -- Split `c = u * (1 - ω)^e * c₀`
    rw [hcfac,
      cubicJacobi_mul_left _ _ h₁nz h₁ω, cubicJacobi_mul_left _ _ h₁nz h₁ω,
      cubicJacobi_mul_left _ _ h₂nz h₂ω, cubicJacobi_mul_left _ _ h₂nz h₂ω,
      cubicJacobi_pow_left _ _ h₁nz h₁ω, cubicJacobi_pow_left _ _ h₂nz h₂ω]
    -- 1. Unit factor depends only on `α mod 9`
    have hu_eq : cubicJacobi (u : O) α₁ = cubicJacobi (u : O) α₂ := by
      obtain ⟨s, k, hs, _, hus⟩ := unit_eq_pm_ω_pow u
      rw [hus,
        cubicJacobi_mul_left _ _ h₁nz h₁ω, cubicJacobi_mul_left _ _ h₂nz h₂ω,
        cubicJacobi_pow_left _ _ h₁nz h₁ω, cubicJacobi_pow_left _ _ h₂nz h₂ω,
        cubicJacobi_ω_eq_of_modEq_nine h₁ h₂ h9]
      rcases hs with rfl | rfl
      · simp [cubicJacobi_one_left h₁nz h₁ω, cubicJacobi_one_left h₂nz h₂ω]
      · simp [cubicJacobi_neg_one h₁nz h₁ω, cubicJacobi_neg_one h₂nz h₂ω]
    -- 2. `(1 - ω)` factor depends only on `α mod 9`
    have hω_eq : cubicJacobi (1 - ω) α₁ = cubicJacobi (1 - ω) α₂ :=
      cubicJacobi_one_sub_ω_eq_of_modEq_nine h₁ h₂ h9
    -- 3. Primary factor `c₀` depends only on `α mod c₀`
    have hc₀_eq : cubicJacobi c₀ α₁ = cubicJacobi c₀ α₂ := by
      rw [cubicJacobi_reciprocity_of_not_associated hc₀ h₁ hdisj₁,
        cubicJacobi_reciprocity_of_not_associated hc₀ h₂ hdisj₂]
      exact cubicJacobi_congr hc₀_dvd
    rw [hu_eq, hω_eq, hc₀_eq]

/-- **Modulus `9 * c` theorem (primes)**: for EVERY `c ≠ 0` and primary primes `q₁, q₂` with
`(9 * c : O) ∣ q₁ - q₂`, `cubicRes c q₁ = cubicRes c q₂`. -/
theorem cubicRes_eq_of_modEq_nine_mul {c q₁ q₂ : O} (hc : c ≠ 0)
    (h₁ : IsPrimaryPrime q₁) (h₂ : IsPrimaryPrime q₂) (h : (9 * c : O) ∣ q₁ - q₂) :
    cubicRes c q₁ = cubicRes c q₂ := by
  rw [← cubicJacobi_primPrime h₁, ← cubicJacobi_primPrime h₂]
  exact cubicJacobi_eq_of_modEq_nine_mul hc h₁.2.1 h₂.2.1 h

private lemma not_dvd_one_sub_ω_of_isUnit_mk {c α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α)) :
    ¬ (1 - ω) ∣ α := by
  intro hω
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) (α * β - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hy, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
  have h1 : (1 - ω) ∣ α * β - 1 :=
    dvd_trans one_sub_ω_dvd_three (dvd_trans ⟨3 * c, by ring⟩ hsub)
  have h2 : (1 - ω) ∣ (1 : O) := by
    have := dvd_sub (dvd_mul_of_dvd_left hω β) h1
    simpa using this
  exact prime_one_sub_ω.not_isUnit (isUnit_of_dvd_one h2)

private lemma primPart_modEq_nine_mul {c α₁ α₂ : O}
    (h : (9 * c : O) ∣ α₁ - α₂) (h₁ω : ¬ (1 - ω) ∣ α₁) :
    (9 * c : O) ∣ primPart α₁ - primPart α₂ := by
  have h₂ω : ¬ (1 - ω) ∣ α₂ := by
    intro h2
    have h1 : (1 - ω) ∣ α₁ - α₂ :=
      dvd_trans one_sub_ω_dvd_three (dvd_trans ⟨3 * c, by ring⟩ h)
    have := dvd_add h1 h2
    exact h₁ω (by simpa using this)
  set u₁ : Oˣ := (exists_unique_primary_unit h₁ω).choose
  set u₂ : Oˣ := (exists_unique_primary_unit h₂ω).choose
  have hu₁ : IsPrimary ((u₁ : O) * α₁) := (exists_unique_primary_unit h₁ω).choose_spec.1
  have hu₁_α₂ : IsPrimary ((u₁ : O) * α₂) := by
    have h3 : (3 : O) ∣ (u₁ : O) * α₁ - (u₁ : O) * α₂ := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_trans ⟨3 * c, by ring⟩ h) _
    have := dvd_sub hu₁ h3
    simpa [IsPrimary] using this
  have hu_eq : u₁ = u₂ := (exists_unique_primary_unit h₂ω).choose_spec.2 u₁ hu₁_α₂
  have hp1 : primPart α₁ = (u₁ : O) * α₁ := by rw [primPart, dite_eq_left h₁ω]
  have hp2 : primPart α₂ = (u₂ : O) * α₂ := by rw [primPart, dite_eq_left h₂ω]
  rw [hp1, hp2, ← hu_eq, ← mul_sub]
  exact dvd_mul_of_dvd_right h (u₁ : O)

/-- The `MulChar` on `O ⧸ (9 * c)` induced by `α ↦ cubicJacobi c (primPart α)`. -/
noncomputable def cubicResidueMulChar (c : O) (hc : c ≠ 0) :
    MulChar (O ⧸ Ideal.span ({9 * c} : Set O)) ℂ where
  toFun x :=
    if IsUnit x then
      cubicJacobi c (primPart (Ideal.Quotient.mk_surjective x).choose)
    else 0
  map_one' := by
    have h1 : IsUnit (1 : O ⧸ Ideal.span ({9 * c} : Set O)) := isUnit_one
    rw [ite_eq_left h1]
    set α := (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({9 * c} : Set O))).choose
    have hα_mk : Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α = 1 :=
      (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({9 * c} : Set O))).choose_spec
    have hdvd : (9 * c : O) ∣ α - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hα_mk,
        map_one, sub_self]
    have hαω : ¬ (1 - ω) ∣ α := not_dvd_one_sub_ω_of_isUnit_mk (hα_mk ▸ h1)
    have hpp := primPart_modEq_nine_mul hdvd hαω
    rw [primPart_one] at hpp
    rw [cubicJacobi_eq_of_modEq_nine_mul hc (primPart_isPrimary hαω) isPrimary_one hpp,
      cubicJacobi_one_right]
  map_mul' x y := by
    by_cases hxy : IsUnit (x * y)
    · have hx : IsUnit x := isUnit_of_mul_isUnit_left hxy
      have hy : IsUnit y := isUnit_of_mul_isUnit_right hxy
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy]
      set α := (Ideal.Quotient.mk_surjective x).choose
      set β := (Ideal.Quotient.mk_surjective y).choose
      set γ := (Ideal.Quotient.mk_surjective (x * y)).choose
      have hα_mk : Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α = x :=
        (Ideal.Quotient.mk_surjective x).choose_spec
      have hβ_mk : Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) β = y :=
        (Ideal.Quotient.mk_surjective y).choose_spec
      have hγ_mk : Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) γ = x * y :=
        (Ideal.Quotient.mk_surjective (x * y)).choose_spec
      have hαω : ¬ (1 - ω) ∣ α := not_dvd_one_sub_ω_of_isUnit_mk (hα_mk ▸ hx)
      have hβω : ¬ (1 - ω) ∣ β := not_dvd_one_sub_ω_of_isUnit_mk (hβ_mk ▸ hy)
      have hγω : ¬ (1 - ω) ∣ γ := not_dvd_one_sub_ω_of_isUnit_mk (hγ_mk ▸ hxy)
      have hdvd : (9 * c : O) ∣ γ - α * β := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
          hγ_mk, hα_mk, hβ_mk, sub_self]
      have hpp := primPart_modEq_nine_mul hdvd hγω
      rw [primPart_mul hαω hβω] at hpp
      have hpα := primPart_isPrimary hαω
      have hpβ := primPart_isPrimary hβω
      rw [cubicJacobi_eq_of_modEq_nine_mul hc (primPart_isPrimary hγω) (isPrimary_mul hpα hpβ) hpp,
        cubicJacobi_mul_right c (ne_zero_of_isPrimary hpα) (ne_zero_of_isPrimary hpβ)
          (not_dvd_one_sub_ω_of_isPrimary hpα) (not_dvd_one_sub_ω_of_isPrimary hpβ)]
    · have hnot : ¬ IsUnit x ∨ ¬ IsUnit y := by
        by_contra h; push Not at h; exact hxy (h.1.mul h.2)
      rw [ite_eq_right hxy]
      rcases hnot with hnx | hny
      · rw [ite_eq_right hnx, zero_mul]
      · rw [ite_eq_right hny, mul_zero]
  map_nonunit' x hx := ite_eq_right hx

lemma cubicResidueMulChar_mk_of_isUnit {c : O} (hc : c ≠ 0) {α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α)) :
    cubicResidueMulChar c hc (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α) =
      cubicJacobi c (primPart α) := by
  change (if IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α) then
      cubicJacobi c (primPart (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α)).choose)
    else 0) = cubicJacobi c (primPart α)
  rw [ite_eq_left hu]
  set β := (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α)).choose
  have hβ_mk : Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) β =
      Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α :=
    (Ideal.Quotient.mk_surjective _).choose_spec
  have hαω : ¬ (1 - ω) ∣ α := not_dvd_one_sub_ω_of_isUnit_mk hu
  have hβω : ¬ (1 - ω) ∣ β := not_dvd_one_sub_ω_of_isUnit_mk (hβ_mk ▸ hu)
  have hdvd : (9 * c : O) ∣ β - α := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hβ_mk, sub_self]
  exact cubicJacobi_eq_of_modEq_nine_mul hc (primPart_isPrimary hβω) (primPart_isPrimary hαω)
    (primPart_modEq_nine_mul hdvd hβω)

/-- **Arbitrary-conductor cubic Hecke character** `χ_c : OAI.SevenEighths.HeckeFamily.Character`
of modulus `Ideal.span {9 * c}` and period `9 * N c`. -/
noncomputable def cubicHeckeChar (c : O) (hc : c ≠ 0) : Character where
  modulus := Ideal.span ({9 * c} : Set O)
  modulus_ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (by norm_num) hc
  residue := cubicResidueMulChar c hc
  unit_trivial u := by
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) (u : O)) :=
      u.isUnit.map (Ideal.Quotient.mk _)
    rw [cubicResidueMulChar_mk_of_isUnit hc hu]
    have h1 : primPart (u : O) = 1 := by
      have := primPart_unit_mul u (z := 1)
        (fun h => prime_one_sub_ω.not_isUnit (isUnit_of_dvd_one h))
      simpa [primPart_one] using this
    rw [h1, cubicJacobi_one_right]
  period := 9 * N c
  period_pos := Nat.mul_pos (by norm_num) (N_pos hc)
  period_mem := by
    rw [Ideal.mem_span_singleton]
    refine ⟨conjO c, ?_⟩
    push_cast
    rw [← mul_conjO c]
    ring

private lemma cubicResidueMulChar_pow_three (c : O) (hc : c ≠ 0) :
    cubicResidueMulChar c hc ^ 3 = 1 := by
  ext a
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.one_apply_coe]
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (a : O ⧸ Ideal.span ({9 * c} : Set O))
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) α) := hα ▸ a.isUnit
  rw [← hα, cubicResidueMulChar_mk_of_isUnit hc hu]
  have hαω : ¬ (1 - ω) ∣ α := not_dvd_one_sub_ω_of_isUnit_mk hu
  have hpα := primPart_isPrimary hαω
  refine cubicJacobi_pow_three (ne_zero_of_isPrimary hpα) (not_dvd_one_sub_ω_of_isPrimary hpα)
    fun ρ hρ hρc => ?_
  have hρp := UniqueFactorizationMonoid.prime_of_factor ρ hρ
  have hρα : ρ ∣ α := dvd_trans (Multiset.dvd_prod hρ)
    ((UniqueFactorizationMonoid.factors_prod (ne_zero_of_isPrimary hpα)).trans
      (primPart_associated α)).dvd
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : (9 * c : O) ∣ α * β - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
      map_one, hy, sub_self]
  have hρ1 : ρ ∣ (1 : O) := by
    have h1 := dvd_mul_of_dvd_left hρα β
    have h2 := dvd_trans (dvd_mul_of_dvd_right hρc 9) hsub
    have := dvd_sub h1 h2
    simpa using this
  exact hρp.not_isUnit (isUnit_of_dvd_one hρ1)

/-- The cubic Hecke character `cubicHeckeChar c hc` has order dividing `3`. -/
theorem cubicHeckeChar_residue_pow_three (c : O) (hc : c ≠ 0) :
    (cubicHeckeChar c hc).residue ^ 3 = 1 :=
  cubicResidueMulChar_pow_three c hc

/-- On EVERY primary prime `q`, `elementCoeff (cubicHeckeChar c hc) q = cubicRes c q`. -/
theorem elementCoeff_cubicHeckeChar_primPrime (c : O) (hc : c ≠ 0) {q : O}
    (hq : IsPrimaryPrime q) : elementCoeff (cubicHeckeChar c hc) q = cubicRes c q := by
  change cubicResidueMulChar c hc (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) q) =
    cubicRes c q
  by_cases hqc : q ∣ c
  · have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) q) := by
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : (9 * c : O) ∣ q * β - 1 := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
          map_one, hy, sub_self]
      have hq1 : q ∣ (1 : O) := by
        have := dvd_sub (dvd_mul_right q β) (dvd_trans (dvd_mul_of_dvd_right hqc 9) hsub)
        simpa using this
      exact hq.1.not_isUnit (isUnit_of_dvd_one hq1)
    rw [MulChar.map_nonunit _ hnu, (cubicRes_eq_zero_iff c q).mpr hqc]
  · have hq9 : ¬ q ∣ (9 : O) := by
      intro hdvd
      have hN := N_dvd_of_dvd hdvd
      rw [show (9 : O) = ((9 : ℕ) : O) by norm_num, N_natCast] at hN
      have h3 := three_dvd_N_sub_one hq.1 hq.2.2
      have hgt : 1 < N q := by
        have hpos := N_pos hq.1.ne_zero
        have hne1 : N q ≠ 1 := fun h => hq.1.not_isUnit ((isUnit_iff_N_eq_one q).mpr h)
        omega
      have h3dvd : 3 ∣ N q := by
        have hpow : N q ∣ 3 ^ 4 := by simpa using hN
        rw [Nat.dvd_prime_pow Nat.prime_three] at hpow
        rcases hpow with ⟨k, _, hk⟩
        have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
        rw [hk]
        exact dvd_pow_self 3 hk0
      omega
    have hq9c : ¬ q ∣ 9 * c := fun h => (hq.1.dvd_or_dvd h).elim hq9 hqc
    have hmax : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq.1
    have hnotmem : (9 * c : O) ∉ Ideal.span ({q} : Set O) := by
      rwa [Ideal.mem_span_singleton]
    have hsup : Ideal.span ({q} : Set O) ⊔ Ideal.span ({9 * c} : Set O) = ⊤ := by
      by_contra hne
      have heq := hmax.eq_of_le hne le_sup_left
      have hmem : (9 * c : O) ∈ Ideal.span ({q} : Set O) := by
        rw [heq]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
      exact hnotmem hmem
    have h1mem : (1 : O) ∈ Ideal.span ({q} : Set O) ⊔ Ideal.span ({9 * c} : Set O) := by
      rw [hsup]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨x, hx, y, hy, hxy⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) q) := by
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-v, by linear_combination hxy⟩
    rw [cubicResidueMulChar_mk_of_isUnit hc hu, primPart_eq_self hq.2.1, cubicJacobi_primPrime hq]

/-- Ideal-character form: `idealChar (cubicHeckeChar c hc) (Ideal.span {q}) = cubicRes c q`
for every primary prime `q`. -/
theorem idealChar_cubicHeckeChar_span_primPrime (c : O) (hc : c ≠ 0) {q : O}
    (hq : IsPrimaryPrime q) :
    idealChar (cubicHeckeChar c hc) (Ideal.span ({q} : Set O)) = cubicRes c q := by
  rw [idealChar_span_singleton _ hq.1.ne_zero]
  exact elementCoeff_cubicHeckeChar_primPrime c hc hq

end

end HeckeOnERH.CubicSupplements

