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
import HeckeOnERH.CubicKummerERH

/-!
# Unramified-at-3 Cubic Kummer Extensions & Complete Squarefree Cubic ERH Theorem

Closes 100% of squarefree non-cube cubic conductors `c ∈ O = ℤ[ω]` by handling the remaining
unramified-at-`3` case `IsUnramifiedCubicConductor c` (`(1 - ω)^3 ∣ c - 1 ∨ (1 - ω)^3 ∣ c + 1`):

1. **Primitive conductor-`c` cubic Hecke character `cubicHeckeCharPrim c hc`**:
   Setting `c' = ε * c ≡ 1 (mod (1 - ω)^3)` (`ε ∈ {1, -1}`), we prove `9 ∣ N c' - 1`, hence
   `cubicJacobi ω c' = 1` and `cubicJacobi u c' = 1` for all `u : Oˣ`. Thus
   `α ↦ cubicJacobi α c'` descends to a primitive Hecke character of modulus `Ideal.span {c}`
   (no factor of `9`!), inducing `cubicHeckeChar c` (differing only at `v = ⟨1 - ω⟩`) and
   evaluating at `v = ⟨1 - ω⟩` to `cubicJacobi (1 - ω) c'`, which equals `1` iff `(9 : O) ∣ c' - 1`.
2. **Artin–Schreier integral element `β = (ε α - 1) / (1 - ω)`**:
   Satisfies the monic integral equation `β^3 - ω^2 (1 - ω) β^2 - ω^2 β - d = 0` over `O`,
   where `c' = 1 + (1 - ω)^3 * d`, with explicit `O`-index conductor `c' * x ∈ O[β]` (coprime
   to `1 - ω` since `c' ≡ 1 (mod 1 - ω)`!).
3. **Exact splitting law at `v = ⟨1 - ω⟩`**:
   Modulo `(1 - ω)` (`O / (1 - ω) ≅ 𝔽_3`), `f_β(X) ≡ X^3 - X - d̄`:
   - `(1 - ω) ∣ d` (`9 ∣ c' - 1`, `χ(1 - ω) = 1`): splits into `3` distinct primes (`g = 3, f = 1`);
   - `¬ (1 - ω) ∣ d` (`¬ 9 ∣ c' - 1`, `χ(1 - ω) ∈ {ζ₃, ζ₃²}`): irreducible (`g = 1, f = 3`).
4. **Complete squarefree cubic ERH discharge**:
   Combines `CubicKummerERH` (ramified at `3`) and `CubicUnramifiedERH` (unramified at `3`) to
   cover EVERY `c : O` satisfying `IsSquarefreeNonCube c`, certified on both prime examples
   `c = 7 + 3ω` (`N = 37`, inert at `1 - ω`) and `c = -8 - 9ω` (`N = 73`, split at `1 - ω`).
-/

set_option autoImplicit false

namespace HeckeOnERH.CubicUnramifiedERH

open Algebra Complex Filter Ideal IsDedekindDomain NumberField Polynomial UniqueFactorizationMonoid
open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeOnERH.CubicSupplements HeckeOnERH.CubicKummerERH
open HeckeBridge
open OAI.SevenEighths.HeckeFamily (K Character coordinateElement omega elementCoeff LFunction)
open scoped BigOperators Topology
open Classical

noncomputable section

/-! ### Section 1: Unramified-at-3 cubic conductors and complete squarefree partition -/

/-- A squarefree non-unit Eisenstein integer `c` with `c ≡ ±1 (mod (1 - ω)^3)`: its cubic Kummer
extension `K(c^{1/3})` is unramified at `v = ⟨1 - ω⟩`. -/
def IsUnramifiedCubicConductor (c : O) : Prop :=
  c ≠ 0 ∧
  (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧
  ¬ IsUnit c ∧
  ((1 - ω) ^ 3 ∣ c - 1 ∨ (1 - ω) ^ 3 ∣ c + 1)

/-- Every nonzero squarefree non-cube Eisenstein integer `c ∈ ℤ[ω]`. -/
def IsSquarefreeNonCube (c : O) : Prop :=
  c ≠ 0 ∧
  (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧
  ¬ ∃ x : O, x ^ 3 = c

/-- Sign `ε ∈ {1, -1}` chosen so that `(1 - ω)^3 ∣ ε * c - 1`. -/
def unramSign (c : O) : O :=
  if (1 - ω) ^ 3 ∣ c - 1 then 1 else -1

/-- Normalized conductor `c' = ε * c ≡ 1 (mod (1 - ω)^3)`. -/
def unramNorm (c : O) : O :=
  unramSign c * c

lemma unramSign_eq_one_or_neg_one (c : O) : unramSign c = 1 ∨ unramSign c = -1 := by
  unfold unramSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma unramSign_sq (c : O) : unramSign c ^ 2 = 1 := by
  rcases unramSign_eq_one_or_neg_one c with h | h <;> rw [h] <;> ring

lemma unramSign_cube (c : O) : unramSign c ^ 3 = unramSign c := by
  rcases unramSign_eq_one_or_neg_one c with h | h <;> rw [h] <;> ring

lemma unramSign_isUnit (c : O) : IsUnit (unramSign c) := by
  rcases unramSign_eq_one_or_neg_one c with h | h <;> rw [h]
  · exact isUnit_one
  · exact isUnit_one.neg

lemma unramSign_ne_zero (c : O) : unramSign c ≠ 0 :=
  (unramSign_isUnit c).ne_zero

lemma unramNorm_ne_zero {c : O} (hc : c ≠ 0) : unramNorm c ≠ 0 :=
  mul_ne_zero (unramSign_ne_zero c) hc

lemma unramNorm_associated (c : O) : Associated (unramNorm c) c :=
  ⟨(unramSign_isUnit c).unit, by
    change unramSign c * c * unramSign c = c
    linear_combination c * unramSign_sq c⟩

lemma one_sub_ω_cube_eq : (1 - ω) ^ 3 = coordinateElement (-3) (-6) := by
  have h1 : (1 - ω) = coordinateElement 1 (-1) := by
    simp [coordinateElement, omega_eq_ω, sub_eq_add_neg]
  rw [h1, pow_succ, sq, coordinateElement_mul, coordinateElement_mul]
  exact congrArg₂ coordinateElement (by norm_num) (by norm_num)

lemma three_dvd_one_sub_ω_cube : (3 : O) ∣ (1 - ω) ^ 3 := by
  rw [one_sub_ω_cube_eq]
  refine ⟨coordinateElement (-1) (-2), ?_⟩
  rw [show (3 : O) = coordinateElement 3 0 by simp [coordinateElement], coordinateElement_mul]
  exact congrArg₂ coordinateElement (by norm_num) (by norm_num)

lemma one_sub_ω_cube_dvd_unramNorm_sub_one {c : O} (hc : IsUnramifiedCubicConductor c) :
    (1 - ω) ^ 3 ∣ unramNorm c - 1 := by
  unfold unramNorm unramSign
  split_ifs with h
  · simpa using h
  · have hplus : (1 - ω) ^ 3 ∣ c + 1 := hc.2.2.2.resolve_left h
    rw [show -1 * c - 1 = -(c + 1) by ring]
    exact dvd_neg.mpr hplus

/-- Explicit Artin–Schreier quotient `d : O` with `unramNorm c = 1 + (1 - ω)^3 * d`. -/
def unramQuot {c : O} (hc : IsUnramifiedCubicConductor c) : O :=
  (one_sub_ω_cube_dvd_unramNorm_sub_one hc).choose

lemma unramNorm_eq_one_add_cube_mul {c : O} (hc : IsUnramifiedCubicConductor c) :
    unramNorm c = 1 + (1 - ω) ^ 3 * unramQuot hc := by
  have h := (one_sub_ω_cube_dvd_unramNorm_sub_one hc).choose_spec
  change unramNorm c - 1 = (1 - ω) ^ 3 * unramQuot hc at h
  linear_combination h

lemma isPrimary_unramNorm {c : O} (hc : IsUnramifiedCubicConductor c) :
    IsPrimary (unramNorm c) :=
  dvd_trans three_dvd_one_sub_ω_cube (one_sub_ω_cube_dvd_unramNorm_sub_one hc)

lemma not_dvd_one_sub_ω_of_unram {c : O} (hc : IsUnramifiedCubicConductor c) :
    ¬ (1 - ω) ∣ c := by
  intro h
  have h1 : (1 - ω) ∣ unramNorm c := dvd_mul_of_dvd_right h (unramSign c)
  exact not_dvd_one_sub_ω_of_isPrimary (isPrimary_unramNorm hc) h1

lemma not_isCube_of_isUnramifiedCubicConductor {c : O} (hc : IsUnramifiedCubicConductor c) :
    ¬ ∃ x : O, x ^ 3 = c := by
  rintro ⟨x, rfl⟩
  have hne : x ^ 3 ≠ 0 := hc.1
  have hfac_ne : UniqueFactorizationMonoid.factors (x ^ 3) ≠ 0 := by
    intro h0
    have hu := UniqueFactorizationMonoid.factors_prod hne
    rw [h0, Multiset.prod_zero] at hu
    exact hc.2.2.1 (associated_one_iff_isUnit.mp hu.symm)
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero hfac_ne
  have hπp : Prime π := UniqueFactorizationMonoid.prime_of_factor π hπ
  have hπc : π ∣ x ^ 3 :=
    dvd_trans (Multiset.dvd_prod hπ) (UniqueFactorizationMonoid.factors_prod hne).dvd
  have hπx : π ∣ x := hπp.dvd_of_dvd_pow hπc
  have hπ2 : π ^ 2 ∣ x ^ 3 :=
    dvd_trans (pow_dvd_pow π (by norm_num : 2 ≤ 3)) (pow_dvd_pow_of_dvd hπx 3)
  exact hc.2.1 π hπp hπc hπ2

/-- Complete partition of ALL squarefree non-cube Eisenstein integers into ramified-at-3 and
unramified-at-3 conductors. -/
theorem isSquarefreeNonCube_iff_ramified_or_unramified (c : O) :
    IsSquarefreeNonCube c ↔ IsRamifiedCubicConductor c ∨ IsUnramifiedCubicConductor c := by
  constructor
  · rintro ⟨hc0, hsf, hnc⟩
    by_cases hram : (1 - ω) ∣ c ∨ (¬ (1 - ω) ^ 3 ∣ c - 1 ∧ ¬ (1 - ω) ^ 3 ∣ c + 1)
    · exact Or.inl ⟨hc0, hsf, hram⟩
    · right
      push Not at hram
      have hdiv3 : (1 - ω) ^ 3 ∣ c - 1 ∨ (1 - ω) ^ 3 ∣ c + 1 := by
        by_cases h1 : (1 - ω) ^ 3 ∣ c - 1
        · exact Or.inl h1
        · exact Or.inr (hram.2 h1)
      have hnu : ¬ IsUnit c := by
        intro hu
        obtain ⟨s, k, hs, hk, hcu⟩ := unit_eq_pm_ω_pow hu.unit
        change c = (s : O) * ω ^ k at hcu
        have hk0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk0 with rfl | rfl | rfl
        · apply hnc
          rcases hs with rfl | rfl
          · exact ⟨1, by rw [hcu]; simp⟩
          · exact ⟨-1, by rw [hcu]; simp; ring⟩
        · have hN27 : ∀ t : O, (1 - ω) ^ 3 ∣ t → 27 ∣ N t := fun t ht => by
            have hN := N_dvd_of_dvd ht
            rw [pow_succ, sq, N_mul, N_mul, N_one_sub_ω] at hN
            simpa using hN
          have hωc : ω = coordinateElement 0 1 := by simp [coordinateElement, omega_eq_ω]
          have h1c : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
          rcases hs with rfl | rfl <;> rcases hdiv3 with h | h <;>
            have h27 := hN27 _ h
          · rw [hcu, Int.cast_one, one_mul, pow_one, hωc, h1c, coordinateElement_sub] at h27
            norm_num [N_coordinateElement] at h27
          · rw [hcu, Int.cast_one, one_mul, pow_one, hωc, h1c, coordinateElement_add] at h27
            norm_num [N_coordinateElement] at h27
          · rw [hcu, Int.cast_neg, Int.cast_one, neg_one_mul, pow_one,
              show -ω - 1 = -(ω + 1) by ring, N_neg, hωc, h1c, coordinateElement_add] at h27
            norm_num [N_coordinateElement] at h27
          · rw [hcu, Int.cast_neg, Int.cast_one, neg_one_mul, pow_one,
              show -ω + 1 = -(ω - 1) by ring, N_neg, hωc, h1c, coordinateElement_sub] at h27
            norm_num [N_coordinateElement] at h27
        · have hN27 : ∀ t : O, (1 - ω) ^ 3 ∣ t → 27 ∣ N t := fun t ht => by
            have hN := N_dvd_of_dvd ht
            rw [pow_succ, sq, N_mul, N_mul, N_one_sub_ω] at hN
            simpa using hN
          have hω2c : ω ^ 2 = coordinateElement (-1) (-1) := by
            have hsq : ω ^ 2 = -ω - 1 := by linear_combination ω_sq_add_ω_add_one
            rw [hsq]
            simp [coordinateElement, omega_eq_ω, sub_eq_add_neg, add_comm]
          have h1c : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
          rcases hs with rfl | rfl <;> rcases hdiv3 with h | h <;>
            have h27 := hN27 _ h
          · rw [hcu, Int.cast_one, one_mul, hω2c, h1c, coordinateElement_sub] at h27
            norm_num [N_coordinateElement] at h27
          · rw [hcu, Int.cast_one, one_mul, hω2c, h1c, coordinateElement_add] at h27
            norm_num [N_coordinateElement] at h27
          · rw [hcu, Int.cast_neg, Int.cast_one, neg_one_mul,
              show -ω ^ 2 - 1 = -(ω ^ 2 + 1) by ring, N_neg, hω2c, h1c,
              coordinateElement_add] at h27
            norm_num [N_coordinateElement] at h27
          · rw [hcu, Int.cast_neg, Int.cast_one, neg_one_mul,
              show -ω ^ 2 + 1 = -(ω ^ 2 - 1) by ring, N_neg, hω2c, h1c,
              coordinateElement_sub] at h27
            norm_num [N_coordinateElement] at h27
      exact ⟨hc0, hsf, hnu, hdiv3⟩
  · rintro (hram | hunram)
    · exact ⟨hram.1, hram.2.1, not_isCube_of_isRamifiedCubicConductor hram⟩
    · exact ⟨hunram.1, hunram.2.1, not_isCube_of_isUnramifiedCubicConductor hunram⟩

/-! ### Section 2: Primitive modulus-`c` cubic Hecke character `cubicHeckeCharPrim` -/

lemma unramNorm_coords {c : O} (hc : IsUnramifiedCubicConductor c) :
    ∃ x y : ℤ,
      unramQuot hc = coordinateElement x y ∧
      unramNorm c = coordinateElement (3 * (-x + 2 * y) + 1) (3 * (-2 * x + y)) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := coordEquiv.surjective (unramQuot hc)
  rw [coordEquiv_apply] at hxy
  refine ⟨x, y, hxy.symm, ?_⟩
  rw [unramNorm_eq_one_add_cube_mul hc, ← hxy, one_sub_ω_cube_eq,
    show (1 : O) = coordinateElement 1 0 by simp [coordinateElement],
    coordinateElement_mul, coordinateElement_add]
  exact congrArg₂ coordinateElement (by ring) (by ring)

lemma nine_dvd_N_unramNorm_sub_one {c : O} (hc : IsUnramifiedCubicConductor c) :
    9 ∣ N (unramNorm c) - 1 := by
  obtain ⟨x, y, -, hnc⟩ := unramNorm_coords hc
  have hpos : 1 ≤ N (unramNorm c) := N_pos (unramNorm_ne_zero hc.1)
  have hZ : ((N (unramNorm c) : ℤ) - 1) =
      9 * (y + 3 * x ^ 2 - 3 * x * y + 3 * y ^ 2) := by
    have hcast := N_coordinateElement_cast (3 * (-x + 2 * y) + 1) (3 * (-2 * x + y))
    rw [← hnc] at hcast
    linarith [hcast]
  have hdvdZ : (9 : ℤ) ∣ ((N (unramNorm c) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hpos, Nat.cast_one, hZ]
    exact ⟨y + 3 * x ^ 2 - 3 * x * y + 3 * y ^ 2, rfl⟩
  exact Int.ofNat_dvd.mp hdvdZ

lemma cubicJacobi_ω_unramNorm {c : O} (hc : IsUnramifiedCubicConductor c) :
    cubicJacobi ω (unramNorm c) = 1 := by
  rw [cubicJacobi_ω (isPrimary_unramNorm hc)]
  obtain ⟨k, hk⟩ := nine_dvd_N_unramNorm_sub_one hc
  have hdiv : (N (unramNorm c) - 1) / 3 = 3 * k := by omega
  rw [hdiv, pow_mul, isPrimitiveRoot_ζ₃.pow_eq_one, one_pow]

lemma cubicJacobi_unit_unramNorm {c : O} (hc : IsUnramifiedCubicConductor c) (u : Oˣ) :
    cubicJacobi (u : O) (unramNorm c) = 1 := by
  obtain ⟨s, k, hs, _, hus⟩ := unit_eq_pm_ω_pow u
  have hnz := unramNorm_ne_zero hc.1
  have hω := not_dvd_one_sub_ω_of_isPrimary (isPrimary_unramNorm hc)
  rw [hus, cubicJacobi_mul_left _ _ hnz hω, cubicJacobi_pow_left _ _ hnz hω,
    cubicJacobi_ω_unramNorm hc, one_pow, mul_one]
  rcases hs with rfl | rfl
  · simpa using cubicJacobi_one_left hnz hω
  · simpa using cubicJacobi_neg_one hnz hω

lemma cubicJacobi_one_sub_ω_unramNorm_eq_one_iff {c : O} (hc : IsUnramifiedCubicConductor c) :
    cubicJacobi (1 - ω) (unramNorm c) = 1 ↔ (1 - ω) ∣ unramQuot hc := by
  obtain ⟨x, y, hd, hnc⟩ := unramNorm_coords hc
  rw [hnc, cubicJacobi_one_sub_ω, hd, one_sub_ω_dvd_coordinateElement_iff]
  have hmod_cases :
      ((-x + 2 * y) % 3 = 0) ∨ ((-x + 2 * y) % 3 = 1) ∨ ((-x + 2 * y) % 3 = 2) := by omega
  constructor
  · intro h1
    rcases hmod_cases with hm | hm | hm
    · exact Int.dvd_of_emod_eq_zero (by omega)
    · rw [hm] at h1
      simp only [Int.toNat_one, pow_one] at h1
      exact absurd h1 (isPrimitiveRoot_ζ₃.ne_one (by norm_num))
    · rw [hm] at h1
      have h2 : (2 : ℤ).toNat = 2 := rfl
      rw [h2] at h1
      have hne : ζ₃ ^ 2 ≠ 1 := by
        intro heq
        have h3 : ζ₃ ^ 3 = 1 := isPrimitiveRoot_ζ₃.pow_eq_one
        have : ζ₃ = 1 := by linear_combination h3 - ζ₃ * heq
        exact isPrimitiveRoot_ζ₃.ne_one (by norm_num) this
      exact absurd h1 hne
  · intro hdvd
    have hm : (-x + 2 * y) % 3 = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      omega
    rw [hm]
    simp

lemma cubicJacobi_one_sub_ω_unramNorm_mem {c : O} (hc : IsUnramifiedCubicConductor c) :
    cubicJacobi (1 - ω) (unramNorm c) = 1 ∨
    cubicJacobi (1 - ω) (unramNorm c) = ζ₃ ∨
    cubicJacobi (1 - ω) (unramNorm c) = ζ₃ ^ 2 := by
  obtain ⟨x, y, -, hnc⟩ := unramNorm_coords hc
  rw [hnc, cubicJacobi_one_sub_ω]
  have hm : (-x + 2 * y) % 3 = 0 ∨ (-x + 2 * y) % 3 = 1 ∨ (-x + 2 * y) % 3 = 2 := by omega
  rcases hm with h | h | h <;> rw [h]
  · left; simp
  · right; left; simp
  · right; right; rfl

/-- The primitive `MulChar` on `O ⧸ Ideal.span {c}` defined by `α ↦ cubicJacobi α (unramNorm c)`. -/
def cubicResidueMulCharPrim (c : O) (hc : IsUnramifiedCubicConductor c) :
    MulChar (O ⧸ Ideal.span ({c} : Set O)) ℂ where
  toFun x :=
    if IsUnit x then
      cubicJacobi (Ideal.Quotient.mk_surjective x).choose (unramNorm c)
    else 0
  map_one' := by
    have h1 : IsUnit (1 : O ⧸ Ideal.span ({c} : Set O)) := isUnit_one
    rw [ite_eq_left h1]
    set α := (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({c} : Set O))).choose
    have hα_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α = 1 :=
      (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({c} : Set O))).choose_spec
    have hdvd : unramNorm c ∣ α - 1 := by
      have hc_dvd : c ∣ α - 1 := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hα_mk,
          map_one, sub_self]
      exact (unramNorm_associated c).dvd.trans hc_dvd
    rw [cubicJacobi_congr hdvd,
      cubicJacobi_one_left (unramNorm_ne_zero hc.1)
        (not_dvd_one_sub_ω_of_isPrimary (isPrimary_unramNorm hc))]
  map_mul' x y := by
    by_cases hxy : IsUnit (x * y)
    · have hx : IsUnit x := isUnit_of_mul_isUnit_left hxy
      have hy : IsUnit y := isUnit_of_mul_isUnit_right hxy
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy]
      set α := (Ideal.Quotient.mk_surjective x).choose
      set β := (Ideal.Quotient.mk_surjective y).choose
      set γ := (Ideal.Quotient.mk_surjective (x * y)).choose
      have hα_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α = x :=
        (Ideal.Quotient.mk_surjective x).choose_spec
      have hβ_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) β = y :=
        (Ideal.Quotient.mk_surjective y).choose_spec
      have hγ_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) γ = x * y :=
        (Ideal.Quotient.mk_surjective (x * y)).choose_spec
      have hdvd : unramNorm c ∣ γ - α * β := by
        have hc_dvd : c ∣ γ - α * β := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
            hγ_mk, hα_mk, hβ_mk, sub_self]
        exact (unramNorm_associated c).dvd.trans hc_dvd
      rw [cubicJacobi_congr hdvd,
        cubicJacobi_mul_left α β (unramNorm_ne_zero hc.1)
          (not_dvd_one_sub_ω_of_isPrimary (isPrimary_unramNorm hc))]
    · have hnot : ¬ IsUnit x ∨ ¬ IsUnit y := by
        by_contra h; push Not at h; exact hxy (h.1.mul h.2)
      rw [ite_eq_right hxy]
      rcases hnot with hnx | hny
      · rw [ite_eq_right hnx, zero_mul]
      · rw [ite_eq_right hny, mul_zero]
  map_nonunit' x hx := ite_eq_right hx

lemma cubicResidueMulCharPrim_mk_of_isUnit {c : O} (hc : IsUnramifiedCubicConductor c) {α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)) :
    cubicResidueMulCharPrim c hc (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α) =
      cubicJacobi α (unramNorm c) := by
  change (if IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α) then
      cubicJacobi (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)).choose (unramNorm c)
    else 0) = cubicJacobi α (unramNorm c)
  rw [ite_eq_left hu]
  set β := (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)).choose
  have hβ_mk : Ideal.Quotient.mk (Ideal.span ({c} : Set O)) β =
      Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α :=
    (Ideal.Quotient.mk_surjective _).choose_spec
  have hdvd : unramNorm c ∣ β - α := by
    have hc_dvd : c ∣ β - α := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hβ_mk, sub_self]
    exact (unramNorm_associated c).dvd.trans hc_dvd
  exact cubicJacobi_congr hdvd

private lemma natCast_N_eq_mul_conjO (z : O) : ((N z : ℕ) : O) = z * conjO z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply, mul_conjO_coordinateElement]
  have hN : (N (coordinateElement x y) : ℤ) = normForm (x, y) := by
    rw [N_coordinateElement_cast]
    simp [normForm]
  rw [← hN]
  exact (Int.cast_natCast _).symm

/-- **Primitive modulus-`c` cubic Hecke character** for every unramified-at-3 conductor `c`. -/
def cubicHeckeCharPrim (c : O) (hc : IsUnramifiedCubicConductor c) : Character where
  modulus := Ideal.span ({c} : Set O)
  modulus_ne_bot := Ideal.span_singleton_eq_bot.not.mpr hc.1
  residue := cubicResidueMulCharPrim c hc
  unit_trivial u := by
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) (u : O)) :=
      u.isUnit.map (Ideal.Quotient.mk (Ideal.span ({c} : Set O)))
    rw [cubicResidueMulCharPrim_mk_of_isUnit hc hu, cubicJacobi_unit_unramNorm hc u]
  period := N c
  period_pos := N_pos hc.1
  period_mem := by
    rw [Ideal.mem_span_singleton]
    exact ⟨conjO c, natCast_N_eq_mul_conjO c⟩

/-- Squared primitive cubic Hecke character `(cubicHeckeCharPrim c hc)^2` of modulus `c`. -/
def cubicHeckeCharPrimSq (c : O) (hc : IsUnramifiedCubicConductor c) : Character where
  modulus := (cubicHeckeCharPrim c hc).modulus
  modulus_ne_bot := (cubicHeckeCharPrim c hc).modulus_ne_bot
  residue := (cubicHeckeCharPrim c hc).residue ^ 2
  unit_trivial u := by
    rw [MulChar.pow_apply' _ (by norm_num), (cubicHeckeCharPrim c hc).unit_trivial u, one_pow]
  period := (cubicHeckeCharPrim c hc).period
  period_pos := (cubicHeckeCharPrim c hc).period_pos
  period_mem := (cubicHeckeCharPrim c hc).period_mem

private lemma isUnit_mk_span_of_prime_not_dvd {c q : O} (hq : Prime q) (hqc : ¬ q ∣ c) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) q) := by
  have hmax : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  have hnotmem : c ∉ Ideal.span ({q} : Set O) := by rwa [Ideal.mem_span_singleton]
  have hsup : Ideal.span ({q} : Set O) ⊔ Ideal.span ({c} : Set O) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_left
    exact hnotmem (by rw [heq]; exact Ideal.mem_sup_right (Ideal.subset_span rfl))
  have h1mem : (1 : O) ∈ Ideal.span ({q} : Set O) ⊔ Ideal.span ({c} : Set O) := by
    rw [hsup]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at h1mem
  obtain ⟨x, hx, y, hy, hxy⟩ := h1mem
  rw [Ideal.mem_span_singleton] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨-v, by linear_combination hxy⟩

lemma idealChar_cubicHeckeCharPrim_eq_zero_of_dvd {c q : O} (hc : IsUnramifiedCubicConductor c)
    (hq : Prime q) (hqc : q ∣ c) :
    idealChar (cubicHeckeCharPrim c hc) (Ideal.span ({q} : Set O)) = 0 ∧
    idealChar (cubicHeckeCharPrimSq c hc) (Ideal.span ({q} : Set O)) = 0 := by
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
  have h1 : idealChar (cubicHeckeCharPrim c hc) (Ideal.span ({q} : Set O)) = 0 := by
    rw [idealChar_span_singleton _ hq.ne_zero]
    exact MulChar.map_nonunit _ hnu
  have h2 : idealChar (cubicHeckeCharPrimSq c hc) (Ideal.span ({q} : Set O)) = 0 := by
    rw [idealChar_span_singleton _ hq.ne_zero]
    exact MulChar.map_nonunit _ hnu
  exact ⟨h1, h2⟩

lemma idealChar_cubicHeckeCharPrim_one_sub_ω {c : O} (hc : IsUnramifiedCubicConductor c) :
    idealChar (cubicHeckeCharPrim c hc) (Ideal.span ({1 - ω} : Set O)) =
      cubicJacobi (1 - ω) (unramNorm c) := by
  have hu := isUnit_mk_span_of_prime_not_dvd prime_one_sub_ω (not_dvd_one_sub_ω_of_unram hc)
  rw [idealChar_span_singleton _ prime_one_sub_ω.ne_zero]
  exact cubicResidueMulCharPrim_mk_of_isUnit hc hu

lemma idealChar_cubicHeckeCharPrimSq_one_sub_ω {c : O} (hc : IsUnramifiedCubicConductor c) :
    idealChar (cubicHeckeCharPrimSq c hc) (Ideal.span ({1 - ω} : Set O)) =
      cubicJacobi (1 - ω) (unramNorm c) ^ 2 := by
  rw [idealChar_span_singleton _ prime_one_sub_ω.ne_zero]
  change ((cubicHeckeCharPrim c hc).residue ^ 2) (Ideal.Quotient.mk _ (1 - ω)) = _
  rw [MulChar.pow_apply' _ (by norm_num)]
  have h1 := idealChar_cubicHeckeCharPrim_one_sub_ω hc
  rw [idealChar_span_singleton _ prime_one_sub_ω.ne_zero] at h1
  change (cubicHeckeCharPrim c hc).residue (Ideal.Quotient.mk _ (1 - ω)) = _ at h1
  rw [h1]

lemma idealChar_cubicHeckeCharPrim_span_primPrime {c q : O} (hc : IsUnramifiedCubicConductor c)
    (hq : IsPrimaryPrime q) :
    idealChar (cubicHeckeCharPrim c hc) (Ideal.span ({q} : Set O)) = cubicRes c q := by
  by_cases hqc : q ∣ c
  · rw [(idealChar_cubicHeckeCharPrim_eq_zero_of_dvd hc hq.1 hqc).1,
      (cubicRes_eq_zero_iff c q).mpr hqc]
  · have hu := isUnit_mk_span_of_prime_not_dvd hq.1 hqc
    rw [idealChar_span_singleton _ hq.1.ne_zero]
    change cubicResidueMulCharPrim c hc (Ideal.Quotient.mk _ q) = cubicRes c q
    rw [cubicResidueMulCharPrim_mk_of_isUnit hc hu]
    have hdisj : ∀ ρ ∈ UniqueFactorizationMonoid.factors q,
        ∀ σ ∈ UniqueFactorizationMonoid.factors (unramNorm c), ¬ Associated ρ σ := by
      intro ρ hρ σ hσ hass
      have hρp : Prime ρ := UniqueFactorizationMonoid.prime_of_factor ρ hρ
      have hρq_dvd : ρ ∣ q := dvd_trans (Multiset.dvd_prod hρ)
        (UniqueFactorizationMonoid.factors_prod hq.1.ne_zero).dvd
      have hρq : Associated ρ q := by
        obtain ⟨u, hu'⟩ := hρq_dvd
        rcases hq.1.irreducible.isUnit_or_isUnit hu' with h1 | h2
        · exact absurd h1 hρp.not_isUnit
        · exact ⟨h2.unit, hu'.symm⟩
      have hσc' : σ ∣ unramNorm c := dvd_trans (Multiset.dvd_prod hσ)
        (UniqueFactorizationMonoid.factors_prod (unramNorm_ne_zero hc.1)).dvd
      have hqc' : q ∣ unramNorm c :=
        dvd_trans hρq.symm.dvd (dvd_trans hass.dvd hσc')
      exact hqc (hqc'.trans (unramNorm_associated c).dvd)
    rw [cubicJacobi_reciprocity_of_not_associated hq.2.1 (isPrimary_unramNorm hc) hdisj,
      cubicJacobi_primPrime hq, unramNorm, cubicRes_mul hq.1 hq.2.2]
    have hsign : cubicRes (unramSign c) q = 1 := by
      rcases unramSign_eq_one_or_neg_one c with h | h <;> rw [h]
      · exact cubicRes_one hq.1 hq.2.2
      · exact cubicRes_neg_one hq.1 hq.2.2
    rw [hsign, one_mul]

lemma idealChar_cubicHeckeCharPrimSq_span_primPrime {c q : O} (hc : IsUnramifiedCubicConductor c)
    (hq : IsPrimaryPrime q) :
    idealChar (cubicHeckeCharPrimSq c hc) (Ideal.span ({q} : Set O)) = cubicRes c q ^ 2 := by
  rw [idealChar_span_singleton _ hq.1.ne_zero]
  change ((cubicHeckeCharPrim c hc).residue ^ 2) (Ideal.Quotient.mk _ q) = _
  rw [MulChar.pow_apply' _ (by norm_num)]
  have h1 := idealChar_cubicHeckeCharPrim_span_primPrime hc hq
  rw [idealChar_span_singleton _ hq.1.ne_zero] at h1
  change (cubicHeckeCharPrim c hc).residue (Ideal.Quotient.mk _ q) = _ at h1
  rw [h1]

/-- The modulus-`9c` character `cubicHeckeChar c` is induced by the primitive modulus-`c`
character `cubicHeckeCharPrim c`, differing only at the single prime `v = ⟨1 - ω⟩`. -/
theorem isInducedBy_cubicHeckeChar_cubicHeckeCharPrim {c : O}
    (hc : IsUnramifiedCubicConductor c) :
    IsInducedBy (cubicHeckeChar c hc.1) (cubicHeckeCharPrim c hc) := by
  let vω : HeightOneSpectrum O :=
    ⟨Ideal.span ({1 - ω} : Set O),
      (Ideal.span_singleton_prime prime_one_sub_ω.ne_zero).mpr prime_one_sub_ω,
      Ideal.span_singleton_eq_bot.not.mpr prime_one_sub_ω.ne_zero⟩
  refine ⟨{vω}, fun v hv => ?_, fun v hv => ?_⟩
  · have hveq : v = vω := Finset.mem_singleton.mp hv
    subst hveq
    exact (idealChar_cubicHeckeChar_eq_zero_of_dvd hc.1 prime_one_sub_ω
      (dvd_mul_of_dvd_left one_sub_ω_dvd_three c)).1
  · set q := Submodule.IsPrincipal.generator v.asIdeal
    have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
      (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
    have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
    have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hvq ▸ v.isPrime)
    have hqω : ¬ Associated q (1 - ω) := fun hass => by
      apply hv
      rw [Finset.mem_singleton]
      ext1
      change v.asIdeal = Ideal.span ({1 - ω} : Set O)
      rw [hvq]
      exact Ideal.span_singleton_eq_span_singleton.mpr hass
    set q₀ := primPart q
    have hq₀ : IsPrimaryPrime q₀ := primPart_isPrimaryPrime hqp hqω
    have hspan : v.asIdeal = Ideal.span ({q₀} : Set O) := by
      rw [hvq]
      exact Ideal.span_singleton_eq_span_singleton.mpr (primPart_associated q).symm
    rw [hspan, idealChar_cubicHeckeChar_span_primPrime c hc.1 hq₀,
      idealChar_cubicHeckeCharPrim_span_primPrime hc hq₀]

/-! ### Section 3: Unramified cubic Kummer field `K(c^{1/3})` & Artin–Schreier element `β` -/

theorem irreducible_cubicPoly_unram {c : O} (hc : IsUnramifiedCubicConductor c) :
    Irreducible (cubicPoly c) := by
  refine irreducible_X_cube_sub_C_of_no_root fun r hr => ?_
  have hint_O : IsIntegral O r := by
    refine ⟨X ^ 3 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.mpr hr
  have hint_Z : IsIntegral ℤ r := isIntegral_trans (A := O) r hint_O
  let x : O := ⟨r, hint_Z⟩
  have hx3 : x ^ 3 = c := by
    apply Subtype.ext
    change r ^ 3 = (c : K)
    exact hr
  exact not_isCube_of_isUnramifiedCubicConductor hc ⟨x, hx3⟩

/-- The cubic Kummer number field `L = ℚ(ω, c^{1/3})` for an unramified-at-3 conductor `c`. -/
def UnramCubicField (c : O) (_hc : IsUnramifiedCubicConductor c) : Type :=
  AdjoinRoot (cubicPoly c)

section UnramFieldInstances

variable (c : O) (hc : IsUnramifiedCubicConductor c)

instance instFieldUnramCubicField : Field (UnramCubicField c hc) :=
  let : Fact (Irreducible (cubicPoly c)) := ⟨irreducible_cubicPoly_unram hc⟩
  inferInstanceAs (Field (AdjoinRoot (cubicPoly c)))

instance instAlgebraKUnramCubicField : Algebra K (UnramCubicField c hc) :=
  inferInstanceAs (Algebra K (AdjoinRoot (cubicPoly c)))

instance instCharZeroUnramCubicField : CharZero (UnramCubicField c hc) :=
  charZero_of_injective_algebraMap (algebraMap K (UnramCubicField c hc)).injective

instance instIsScalarTowerQKUnramCubicField :
    IsScalarTower ℚ K (UnramCubicField c hc) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (UnramCubicField c hc))
      ((algebraMap K (UnramCubicField c hc)).comp (algebraMap ℚ K))) q

def unramPowerBasis : PowerBasis K (UnramCubicField c hc) :=
  AdjoinRoot.powerBasis (cubicPoly_ne_zero c)

lemma unramPowerBasis_dim : (unramPowerBasis c hc).dim = 3 := by
  simp [unramPowerBasis, AdjoinRoot.powerBasis_dim, cubicPoly_natDegree]

instance instFiniteDimensionalKUnramCubicField :
    FiniteDimensional K (UnramCubicField c hc) :=
  (unramPowerBasis c hc).finite

instance instNumberFieldUnramCubicField : NumberField (UnramCubicField c hc) where
  to_charZero := instCharZeroUnramCubicField c hc
  to_finiteDimensional := Module.Finite.trans K (UnramCubicField c hc)

lemma finrank_K_unramCubicField : Module.finrank K (UnramCubicField c hc) = 3 := by
  rw [(unramPowerBasis c hc).finrank, unramPowerBasis_dim]

lemma finrank_rat_unramCubicField : Module.finrank ℚ (UnramCubicField c hc) = 6 := by
  have hK : Module.finrank ℚ K = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [hfr, Nat.totient_prime Nat.prime_three]
  rw [← Module.finrank_mul_finrank ℚ K (UnramCubicField c hc), hK,
    finrank_K_unramCubicField c hc]

lemma finrank_O_ringOfIntegers_unramCubicField :
    Module.finrank O (𝓞 (UnramCubicField c hc)) = 3 := by
  have hfin : Module.Finite O (𝓞 (UnramCubicField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (UnramCubicField c hc))
  have hfree : Module.Free O (𝓞 (UnramCubicField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  have h6 : Module.finrank ℤ (𝓞 (UnramCubicField c hc)) = 6 := by
    rw [NumberField.RingOfIntegers.rank, finrank_rat_unramCubicField c hc]
  have hmul : Module.finrank ℤ O * Module.finrank O (𝓞 (UnramCubicField c hc)) =
      Module.finrank ℤ (𝓞 (UnramCubicField c hc)) :=
    Module.finrank_mul_finrank ℤ O (𝓞 (UnramCubicField c hc))
  rw [h2, h6] at hmul
  omega

/-- The root `α = c^{1/3}` in `UnramCubicField c hc`. -/
def unramAlphaL : UnramCubicField c hc := AdjoinRoot.root (cubicPoly c)

lemma unramAlphaL_cube : unramAlphaL c hc ^ 3 = algebraMap K (UnramCubicField c hc) (c : K) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (cubicPoly c)) (AdjoinRoot.root (cubicPoly c))
      (X ^ 3 - C (c : K)) = 0 := AdjoinRoot.eval₂_root (cubicPoly c)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `α ∈ 𝓞 (UnramCubicField c hc)`. -/
def unramAlpha : 𝓞 (UnramCubicField c hc) :=
  ⟨unramAlphaL c hc, by
    have hO : IsIntegral O (unramAlphaL c hc) := by
      refine ⟨X ^ 3 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact unramAlphaL_cube c hc
    exact isIntegral_trans (A := O) (unramAlphaL c hc) hO⟩

lemma unramAlpha_coe : (unramAlpha c hc : UnramCubicField c hc) = unramAlphaL c hc := rfl

lemma unramAlpha_cube :
    unramAlpha c hc ^ 3 = algebraMap O (𝓞 (UnramCubicField c hc)) c := by
  apply Subtype.ext
  change unramAlphaL c hc ^ 3 = algebraMap K (UnramCubicField c hc) (c : K)
  exact unramAlphaL_cube c hc

/-- Normalized root `α' = ε * α` with `(α')^3 = c' = unramNorm c`. -/
def unramAlphaNormL : UnramCubicField c hc :=
  algebraMap K (UnramCubicField c hc) ((unramSign c : O) : K) * unramAlphaL c hc

lemma unramAlphaNormL_cube :
    unramAlphaNormL c hc ^ 3 = algebraMap K (UnramCubicField c hc) ((unramNorm c : O) : K) := by
  dsimp only [unramAlphaNormL]
  have hsc : ((unramSign c : O) : K) ^ 3 = ((unramSign c : O) : K) := by
    have := congrArg (algebraMap O K) (unramSign_cube c)
    simpa only [map_pow] using this
  have hmc : ((unramSign c : O) : K) * (c : K) = ((unramNorm c : O) : K) := by
    exact (map_mul (algebraMap O K) (unramSign c) c).symm
  rw [mul_pow, ← map_pow, hsc, unramAlphaL_cube, ← map_mul, hmc]

/-- Explicit Artin–Schreier element `β = (ε α - 1) / (1 - ω)` in `UnramCubicField c hc`. -/
def unramBetaL : UnramCubicField c hc :=
  (unramAlphaNormL c hc - 1) / algebraMap K (UnramCubicField c hc) (((1 - ω : O) : K))

private lemma one_sub_ω_K_ne_zero : (((1 - ω : O) : K)) ≠ 0 := by
  intro h
  exact prime_one_sub_ω.ne_zero (Subtype.ext h)

lemma one_sub_ω_mul_unramBetaL :
    algebraMap K (UnramCubicField c hc) (((1 - ω : O) : K)) * unramBetaL c hc =
      unramAlphaNormL c hc - 1 := by
  have hne : algebraMap K (UnramCubicField c hc) (((1 - ω : O) : K)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr one_sub_ω_K_ne_zero
  dsimp only [unramBetaL]
  exact mul_div_cancel₀ _ hne

lemma unramBetaL_poly_eq_zero :
    unramBetaL c hc ^ 3 -
      algebraMap K (UnramCubicField c hc) (((ω ^ 2 * (1 - ω) : O) : K)) * unramBetaL c hc ^ 2 -
      algebraMap K (UnramCubicField c hc) (((ω ^ 2 : O) : K)) * unramBetaL c hc -
      algebraMap K (UnramCubicField c hc) ((unramQuot hc : O) : K) = 0 := by
  set lam : UnramCubicField c hc := algebraMap K (UnramCubicField c hc) (((1 - ω : O) : K))
  set w : UnramCubicField c hc := algebraMap K (UnramCubicField c hc) ((ω : O) : K)
  have hlam_ne : lam ≠ 0 := (_root_.map_ne_zero _).mpr one_sub_ω_K_ne_zero
  have hlam3_ne : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam_ne
  have h3_O : (3 : O) = -(ω ^ 2 * (1 - ω) ^ 2) := by
    have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
    rw [hsq]
    linear_combination -3 * ω_cube
  have h3_L : (3 : UnramCubicField c hc) = -(w ^ 2 * lam ^ 2) := by
    have h1 := congrArg (fun z : O => algebraMap K (UnramCubicField c hc) (algebraMap O K z)) h3_O
    have h1' : (algebraMap K (UnramCubicField c hc) (algebraMap O K (3 : O))) = 3 := by
      rw [map_ofNat, map_ofNat]
    have h2' : algebraMap K (UnramCubicField c hc) (algebraMap O K (-(ω ^ 2 * (1 - ω) ^ 2))) =
        -(w ^ 2 * lam ^ 2) := by
      simp only [map_neg, map_mul, map_pow]
      rfl
    rw [h1', h2'] at h1
    exact h1
  have hαn : unramAlphaNormL c hc = 1 + lam * unramBetaL c hc := by
    linear_combination -(one_sub_ω_mul_unramBetaL c hc)
  have hcube := unramAlphaNormL_cube c hc
  rw [hαn] at hcube
  have hnorm_L : algebraMap K (UnramCubicField c hc) ((unramNorm c : O) : K) =
      1 + lam ^ 3 * algebraMap K (UnramCubicField c hc) ((unramQuot hc : O) : K) := by
    have h1 := congrArg (fun z : O => algebraMap K (UnramCubicField c hc) (algebraMap O K z))
      (unramNorm_eq_one_add_cube_mul hc)
    have h2 : algebraMap K (UnramCubicField c hc)
        (algebraMap O K (1 + (1 - ω) ^ 3 * unramQuot hc)) =
        1 + lam ^ 3 * algebraMap K (UnramCubicField c hc) ((unramQuot hc : O) : K) := by
      simp only [map_add, map_one, map_mul, map_pow]
      rfl
    rw [h2] at h1
    exact h1
  rw [hnorm_L] at hcube
  have hmul : lam ^ 3 * (unramBetaL c hc ^ 3 -
      w ^ 2 * lam * unramBetaL c hc ^ 2 -
      w ^ 2 * unramBetaL c hc -
      algebraMap K (UnramCubicField c hc) ((unramQuot hc : O) : K)) = 0 := by
    linear_combination hcube - (lam * unramBetaL c hc + lam ^ 2 * unramBetaL c hc ^ 2) * h3_L
  have hzero := (mul_eq_zero.mp hmul).resolve_left hlam3_ne
  have hA : algebraMap K (UnramCubicField c hc) (((ω ^ 2 * (1 - ω) : O) : K)) = w ^ 2 * lam := by
    change algebraMap K (UnramCubicField c hc) (algebraMap O K (ω ^ 2 * (1 - ω))) = w ^ 2 * lam
    simp only [map_mul, map_pow]
    rfl
  have hB : algebraMap K (UnramCubicField c hc) (((ω ^ 2 : O) : K)) = w ^ 2 := by
    change algebraMap K (UnramCubicField c hc) (algebraMap O K (ω ^ 2)) = w ^ 2
    simp only [map_pow]
    rfl
  rw [hA, hB]
  exact hzero

/-- `β ∈ 𝓞 (UnramCubicField c hc)`. -/
def unramBeta : 𝓞 (UnramCubicField c hc) :=
  ⟨unramBetaL c hc, by
    have hO : IsIntegral O (unramBetaL c hc) := by
      let A : O := ω ^ 2 * (1 - ω)
      let B : O := ω ^ 2
      let D : O := unramQuot hc
      let f : O[X] := X ^ 3 - C A * X ^ 2 - C B * X - C D
      refine ⟨f, ?_, ?_⟩
      · have hmon : (X ^ 3 : O[X]).Monic := monic_X_pow 3
        have hd1 : (C A * X ^ 2 : O[X]).natDegree < 3 := by
          calc (C A * X ^ 2 : O[X]).natDegree
              ≤ (C A : O[X]).natDegree + (X ^ 2 : O[X]).natDegree := natDegree_mul_le
            _ = 0 + 2 := by rw [natDegree_C, natDegree_X_pow]
            _ < 3 := by norm_num
        have hd2 : (C B * X : O[X]).natDegree < 3 := by
          calc (C B * X : O[X]).natDegree
              ≤ (C B : O[X]).natDegree + (X : O[X]).natDegree := natDegree_mul_le
            _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
            _ < 3 := by norm_num
        have hd3 : (C D : O[X]).natDegree < 3 := by rw [natDegree_C]; norm_num
        have hsum_lt : (C A * X ^ 2 + C B * X + C D : O[X]).natDegree <
            (X ^ 3 : O[X]).natDegree := by
          rw [natDegree_X_pow]
          exact (natDegree_add_le _ _).trans_lt (max_lt
            ((natDegree_add_le _ _).trans_lt (max_lt hd1 hd2)) hd3)
        have hfeq : f = X ^ 3 - (C A * X ^ 2 + C B * X + C D) := by dsimp only [f]; ring
        rw [hfeq]
        exact hmon.sub_of_left (degree_lt_degree hsum_lt)
      · simp only [f, A, B, D, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
        exact unramBetaL_poly_eq_zero c hc
    exact isIntegral_trans (A := O) (unramBetaL c hc) hO⟩

lemma unramBeta_coe : (unramBeta c hc : UnramCubicField c hc) = unramBetaL c hc := rfl

lemma unramBeta_poly_eq :
    unramBeta c hc ^ 3 -
      algebraMap O (𝓞 (UnramCubicField c hc)) (ω ^ 2 * (1 - ω)) * unramBeta c hc ^ 2 -
      algebraMap O (𝓞 (UnramCubicField c hc)) (ω ^ 2) * unramBeta c hc =
      algebraMap O (𝓞 (UnramCubicField c hc)) (unramQuot hc) := by
  apply Subtype.ext
  have h := unramBetaL_poly_eq_zero c hc
  change unramBetaL c hc ^ 3 -
      algebraMap K (UnramCubicField c hc) (((ω ^ 2 * (1 - ω) : O) : K)) * unramBetaL c hc ^ 2 -
      algebraMap K (UnramCubicField c hc) (((ω ^ 2 : O) : K)) * unramBetaL c hc =
      algebraMap K (UnramCubicField c hc) ((unramQuot hc : O) : K)
  linear_combination h

/-! ### Section 4: Trace conductors `(3 * c) * x ∈ O[α]` AND `c' * x ∈ O[β]` -/

private def unramBasis : Module.Basis (Fin 3) K (UnramCubicField c hc) :=
  (unramPowerBasis c hc).basis.reindex (finCongr (unramPowerBasis_dim c hc))

private lemma unramBasis_apply (i : Fin 3) :
    unramBasis c hc i = unramAlphaL c hc ^ (i : ℕ) := by
  rw [unramBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

private lemma trace_unramAlphaL_pow :
    Algebra.trace K (UnramCubicField c hc) 1 = 3 ∧
    Algebra.trace K (UnramCubicField c hc) (unramAlphaL c hc) = 0 ∧
    Algebra.trace K (UnramCubicField c hc) (unramAlphaL c hc ^ 2) = 0 := by
  let b := unramBasis c hc
  have hb0 : b 0 = 1 := by rw [unramBasis_apply]; simp
  have hb1 : b 1 = unramAlphaL c hc := by rw [unramBasis_apply]; simp
  have hb2 : b 2 = unramAlphaL c hc ^ 2 := by rw [unramBasis_apply]; rfl
  have h1 : Algebra.trace K (UnramCubicField c hc) 1 = 3 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have hdiag : ∀ i : Fin 3, Algebra.leftMulMatrix b 1 i i = 1 := fun i => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, b.repr_self, Finsupp.single_eq_same]
    simp only [Matrix.diag_apply, hdiag, Fin.sum_univ_three]
    norm_num
  have hα : Algebra.trace K (UnramCubicField c hc) (unramAlphaL c hc) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (unramAlphaL c hc) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self]; simp
    have h1' : Algebra.leftMulMatrix b (unramAlphaL c hc) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← sq, ← hb2, b.repr_self]; simp
    have h2 : Algebra.leftMulMatrix b (unramAlphaL c hc) 2 2 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb2, ← pow_succ', unramAlphaL_cube c hc,
        show algebraMap K (UnramCubicField c hc) (c : K) = (c : K) • b 0 by
          rw [hb0, Algebra.smul_def, mul_one], map_smul, b.repr_self]; simp
    simp only [Matrix.diag_apply, Fin.sum_univ_three, h0, h1', h2, add_zero]
  have hα2 : Algebra.trace K (UnramCubicField c hc) (unramAlphaL c hc ^ 2) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (unramAlphaL c hc ^ 2) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb2, b.repr_self]; simp
    have h1' : Algebra.leftMulMatrix b (unramAlphaL c hc ^ 2) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← pow_succ, unramAlphaL_cube c hc,
        show algebraMap K (UnramCubicField c hc) (c : K) = (c : K) • b 0 by
          rw [hb0, Algebra.smul_def, mul_one], map_smul, b.repr_self]; simp
    have h2 : Algebra.leftMulMatrix b (unramAlphaL c hc ^ 2) 2 2 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb2,
        show unramAlphaL c hc ^ 2 * unramAlphaL c hc ^ 2 =
          unramAlphaL c hc ^ 3 * unramAlphaL c hc by ring,
        unramAlphaL_cube c hc,
        show algebraMap K (UnramCubicField c hc) (c : K) * unramAlphaL c hc = (c : K) • b 1 by
          rw [hb1, Algebra.smul_def], map_smul, b.repr_self]; simp
    simp only [Matrix.diag_apply, Fin.sum_univ_three, h0, h1', h2, add_zero]
  exact ⟨h1, hα, hα2⟩

private lemma trace_mem_O (y : 𝓞 (UnramCubicField c hc)) :
    ∃ t : O, Algebra.trace K (UnramCubicField c hc) (y : UnramCubicField c hc) = (t : K) := by
  have hint_O : IsIntegral O (y : UnramCubicField c hc) :=
    IsIntegral.tower_top (R := ℤ) y.2
  have htr_O : IsIntegral O (Algebra.trace K (UnramCubicField c hc) (y : UnramCubicField c hc)) :=
    Algebra.isIntegral_trace hint_O
  have htr_Z : IsIntegral ℤ (Algebra.trace K (UnramCubicField c hc) (y : UnramCubicField c hc)) :=
    isIntegral_trans (A := O) _ htr_O
  exact ⟨⟨Algebra.trace K (UnramCubicField c hc) (y : UnramCubicField c hc), htr_Z⟩, rfl⟩

/-- Trace conductor for primes `q ∤ 3 * c`: `(3 * c) * x ∈ O[α]`. -/
theorem three_mul_c_mul_mem_adjoin_unram (x : 𝓞 (UnramCubicField c hc)) :
    ∃ b₀ b₁ b₂ : O,
      algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) * x =
        algebraMap O (𝓞 (UnramCubicField c hc)) b₀ +
        algebraMap O (𝓞 (UnramCubicField c hc)) b₁ * unramAlpha c hc +
        algebraMap O (𝓞 (UnramCubicField c hc)) b₂ * unramAlpha c hc ^ 2 := by
  let b := unramBasis c hc
  set a₀ : K := b.repr (x : UnramCubicField c hc) 0
  set a₁ : K := b.repr (x : UnramCubicField c hc) 1
  set a₂ : K := b.repr (x : UnramCubicField c hc) 2
  have hx_eq : (x : UnramCubicField c hc) =
      algebraMap K (UnramCubicField c hc) a₀ +
      algebraMap K (UnramCubicField c hc) a₁ * unramAlphaL c hc +
      algebraMap K (UnramCubicField c hc) a₂ * unramAlphaL c hc ^ 2 := by
    have hsum := (b.sum_repr (x : UnramCubicField c hc)).symm
    rw [Fin.sum_univ_three, unramBasis_apply, unramBasis_apply, unramBasis_apply] at hsum
    simpa [a₀, a₁, a₂, Algebra.smul_def, mul_one, add_assoc] using hsum
  obtain ⟨htr1, htrα, htrα2⟩ := trace_unramAlphaL_pow c hc
  have htr_x : Algebra.trace K (UnramCubicField c hc) (x : UnramCubicField c hc) = 3 * a₀ := by
    rw [hx_eq, map_add, map_add]
    have h0 : Algebra.trace K (UnramCubicField c hc) (algebraMap K _ a₀) = 3 * a₀ := by
      rw [← mul_one (algebraMap K _ a₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ a₁ * unramAlphaL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h2 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ a₂ * unramAlphaL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  have htr_αx : Algebra.trace K (UnramCubicField c hc)
      ((unramAlpha c hc * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
      3 * (c : K) * a₂ := by
    have hmul : ((unramAlpha c hc * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
        algebraMap K (UnramCubicField c hc) ((c : K) * a₂) +
        algebraMap K (UnramCubicField c hc) a₀ * unramAlphaL c hc +
        algebraMap K (UnramCubicField c hc) a₁ * unramAlphaL c hc ^ 2 := by
      change unramAlphaL c hc * (x : UnramCubicField c hc) = _
      rw [hx_eq, map_mul]
      linear_combination algebraMap K (UnramCubicField c hc) a₂ * unramAlphaL_cube c hc
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (UnramCubicField c hc) (algebraMap K _ ((c : K) * a₂)) =
        3 * (c : K) * a₂ := by
      rw [← mul_one (algebraMap K _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ a₀ * unramAlphaL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h2 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ a₁ * unramAlphaL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  have htr_α2x : Algebra.trace K (UnramCubicField c hc)
      ((unramAlpha c hc ^ 2 * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
      3 * (c : K) * a₁ := by
    have hmul : ((unramAlpha c hc ^ 2 * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
        algebraMap K (UnramCubicField c hc) ((c : K) * a₁) +
        algebraMap K (UnramCubicField c hc) ((c : K) * a₂) * unramAlphaL c hc +
        algebraMap K (UnramCubicField c hc) a₀ * unramAlphaL c hc ^ 2 := by
      change unramAlphaL c hc ^ 2 * (x : UnramCubicField c hc) = _
      rw [hx_eq, map_mul, map_mul]
      linear_combination
        (algebraMap K (UnramCubicField c hc) a₁ +
          algebraMap K (UnramCubicField c hc) a₂ * unramAlphaL c hc) * unramAlphaL_cube c hc
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (UnramCubicField c hc) (algebraMap K _ ((c : K) * a₁)) =
        3 * (c : K) * a₁ := by
      rw [← mul_one (algebraMap K _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ ((c : K) * a₂) * unramAlphaL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h2 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ a₀ * unramAlphaL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  obtain ⟨t₀, ht₀⟩ := trace_mem_O c hc x
  obtain ⟨t₂, ht₂⟩ := trace_mem_O c hc (unramAlpha c hc * x)
  obtain ⟨t₁, ht₁⟩ := trace_mem_O c hc (unramAlpha c hc ^ 2 * x)
  refine ⟨c * t₀, t₁, t₂, ?_⟩
  apply Subtype.ext
  change algebraMap K (UnramCubicField c hc) (algebraMap O K (3 * c)) * (x : UnramCubicField c hc) =
    algebraMap K (UnramCubicField c hc) (algebraMap O K (c * t₀)) +
    algebraMap K (UnramCubicField c hc) (t₁ : K) * unramAlphaL c hc +
    algebraMap K (UnramCubicField c hc) (t₂ : K) * unramAlphaL c hc ^ 2
  have hct0 : algebraMap O K (c * t₀) = (3 * (c : K)) * a₀ := by
    rw [map_mul]
    change (c : K) * (t₀ : K) = _
    rw [← ht₀, htr_x]; ring
  have h3cK : algebraMap O K (3 * c) = 3 * (c : K) := by rw [map_mul, map_ofNat]
  have ht1' : (t₁ : K) = (3 * (c : K)) * a₁ := by rw [← ht₁, htr_α2x]
  have ht2' : (t₂ : K) = (3 * (c : K)) * a₂ := by rw [← ht₂, htr_αx]
  rw [hx_eq, h3cK, hct0, ht1', ht2']
  simp only [map_mul, map_ofNat]
  ring

/-- **Prime-to-3 trace conductor**: for EVERY `x ∈ 𝓞 (UnramCubicField c hc)`,
`unramNorm c * x ∈ O[β]` (denominator `c' ≡ 1 (mod 1 - ω)` is coprime to `1 - ω`!). -/
theorem unramNorm_mul_mem_adjoin_beta (x : 𝓞 (UnramCubicField c hc)) :
    ∃ r₀ r₁ r₂ : O,
      algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) * x =
        algebraMap O (𝓞 (UnramCubicField c hc)) r₀ +
        algebraMap O (𝓞 (UnramCubicField c hc)) r₁ * unramBeta c hc +
        algebraMap O (𝓞 (UnramCubicField c hc)) r₂ * unramBeta c hc ^ 2 := by
  let b := unramBasis c hc
  set εK : K := algebraMap O K (unramSign c)
  set c'K : K := algebraMap O K (unramNorm c)
  set lamK : K := algebraMap O K (1 - ω)
  set wK : K := algebraMap O K ω
  have hε2 : εK ^ 2 = 1 := by
    have := congrArg (algebraMap O K) (unramSign_sq c)
    simpa only [map_pow, map_one] using this
  -- Express `x = u₀ + u₁ α' + u₂ (α')^2` where `α' = ε α`
  set u₀ : K := b.repr (x : UnramCubicField c hc) 0
  set u₁ : K := εK * b.repr (x : UnramCubicField c hc) 1
  set u₂ : K := b.repr (x : UnramCubicField c hc) 2
  have hx_eq : (x : UnramCubicField c hc) =
      algebraMap K (UnramCubicField c hc) u₀ +
      algebraMap K (UnramCubicField c hc) u₁ * unramAlphaNormL c hc +
      algebraMap K (UnramCubicField c hc) u₂ * unramAlphaNormL c hc ^ 2 := by
    have hsum := (b.sum_repr (x : UnramCubicField c hc)).symm
    rw [Fin.sum_univ_three, unramBasis_apply, unramBasis_apply, unramBasis_apply] at hsum
    have hε2L : algebraMap K (UnramCubicField c hc) εK ^ 2 = 1 := by rw [← map_pow, hε2, map_one]
    have h1 : algebraMap K (UnramCubicField c hc) u₁ * unramAlphaNormL c hc =
        algebraMap K (UnramCubicField c hc) (b.repr (x : UnramCubicField c hc) 1) *
          unramAlphaL c hc := by
      dsimp only [u₁, unramAlphaNormL]
      rw [map_mul]
      linear_combination algebraMap K (UnramCubicField c hc)
        (b.repr (x : UnramCubicField c hc) 1) * unramAlphaL c hc * hε2L
    have h2 : algebraMap K (UnramCubicField c hc) u₂ * unramAlphaNormL c hc ^ 2 =
        algebraMap K (UnramCubicField c hc) (b.repr (x : UnramCubicField c hc) 2) *
          unramAlphaL c hc ^ 2 := by
      dsimp only [u₂, unramAlphaNormL]
      rw [mul_pow]
      linear_combination algebraMap K (UnramCubicField c hc)
        (b.repr (x : UnramCubicField c hc) 2) * unramAlphaL c hc ^ 2 * hε2L
    rw [h1, h2]
    simpa [u₀, Algebra.smul_def, mul_one, add_assoc] using hsum
  obtain ⟨htr1, htrα, htrα2⟩ := trace_unramAlphaL_pow c hc
  have htr_αn : Algebra.trace K (UnramCubicField c hc) (unramAlphaNormL c hc) = 0 := by
    dsimp only [unramAlphaNormL]
    rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
  have htr_αn2 : Algebra.trace K (UnramCubicField c hc) (unramAlphaNormL c hc ^ 2) = 0 := by
    dsimp only [unramAlphaNormL]
    rw [mul_pow, ← map_pow, ← Algebra.smul_def, map_smul, htrα2, smul_zero]
  have hαn3 : unramAlphaNormL c hc ^ 3 = algebraMap K (UnramCubicField c hc) c'K :=
    unramAlphaNormL_cube c hc
  have htr_x : Algebra.trace K (UnramCubicField c hc) (x : UnramCubicField c hc) = 3 * u₀ := by
    rw [hx_eq, map_add, map_add]
    have h0 : Algebra.trace K (UnramCubicField c hc) (algebraMap K _ u₀) = 3 * u₀ := by
      rw [← mul_one (algebraMap K _ u₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ u₁ * unramAlphaNormL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    have h2 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ u₂ * unramAlphaNormL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  have htr_αnx : Algebra.trace K (UnramCubicField c hc)
      (unramAlphaNormL c hc * (x : UnramCubicField c hc)) = 3 * c'K * u₂ := by
    have hmul : unramAlphaNormL c hc * (x : UnramCubicField c hc) =
        algebraMap K (UnramCubicField c hc) (c'K * u₂) +
        algebraMap K (UnramCubicField c hc) u₀ * unramAlphaNormL c hc +
        algebraMap K (UnramCubicField c hc) u₁ * unramAlphaNormL c hc ^ 2 := by
      rw [hx_eq, map_mul (algebraMap K (UnramCubicField c hc)) c'K u₂]
      linear_combination algebraMap K (UnramCubicField c hc) u₂ * hαn3
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (UnramCubicField c hc) (algebraMap K _ (c'K * u₂)) =
        3 * c'K * u₂ := by
      rw [← mul_one (algebraMap K _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ u₀ * unramAlphaNormL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    have h2 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ u₁ * unramAlphaNormL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  have htr_αn2x : Algebra.trace K (UnramCubicField c hc)
      (unramAlphaNormL c hc ^ 2 * (x : UnramCubicField c hc)) = 3 * c'K * u₁ := by
    have hmul : unramAlphaNormL c hc ^ 2 * (x : UnramCubicField c hc) =
        algebraMap K (UnramCubicField c hc) (c'K * u₁) +
        algebraMap K (UnramCubicField c hc) (c'K * u₂) * unramAlphaNormL c hc +
        algebraMap K (UnramCubicField c hc) u₀ * unramAlphaNormL c hc ^ 2 := by
      rw [hx_eq, map_mul (algebraMap K (UnramCubicField c hc)) c'K u₁,
        map_mul (algebraMap K (UnramCubicField c hc)) c'K u₂]
      linear_combination
        (algebraMap K (UnramCubicField c hc) u₁ +
          algebraMap K (UnramCubicField c hc) u₂ * unramAlphaNormL c hc) * hαn3
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (UnramCubicField c hc) (algebraMap K _ (c'K * u₁)) =
        3 * c'K * u₁ := by
      rw [← mul_one (algebraMap K _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ (c'K * u₂) * unramAlphaNormL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    have h2 : Algebra.trace K (UnramCubicField c hc)
        (algebraMap K _ u₀ * unramAlphaNormL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  obtain ⟨T₀, hT₀⟩ := trace_mem_O c hc x
  obtain ⟨T₁, hT₁⟩ := trace_mem_O c hc (unramBeta c hc * x)
  obtain ⟨T₂, hT₂⟩ := trace_mem_O c hc (unramBeta c hc ^ 2 * x)
  obtain ⟨S₂, hS₂⟩ := trace_mem_O c hc
    (algebraMap O (𝓞 (UnramCubicField c hc)) (unramSign c) * unramAlpha c hc * x)
  have hS₂_eq : (S₂ : K) = 3 * c'K * u₂ := by
    rw [← hS₂]
    have hcoe : ((algebraMap O (𝓞 (UnramCubicField c hc)) (unramSign c) *
        unramAlpha c hc * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
        unramAlphaNormL c hc * (x : UnramCubicField c hc) := rfl
    rw [hcoe, htr_αnx]
  have hT₀_eq : (T₀ : K) = 3 * u₀ := by rw [← hT₀, htr_x]
  have hlamK_ne : lamK ≠ 0 := one_sub_ω_K_ne_zero
  have hlam2K : lamK ^ 2 = -3 * wK := by
    have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
    have h1 := congrArg (algebraMap O K) hsq
    have hL : algebraMap O K ((1 - ω) ^ 2) = lamK ^ 2 := by rw [map_pow]
    have hR : algebraMap O K (-3 * ω) = -3 * wK := by rw [map_mul, map_neg, map_ofNat]
    rw [hL, hR] at h1
    exact h1
  have hT₁_eq : lamK * (T₁ : K) = 3 * c'K * u₂ - 3 * u₀ := by
    have hmul : algebraMap K (UnramCubicField c hc) lamK *
        ((unramBeta c hc * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
        unramAlphaNormL c hc * (x : UnramCubicField c hc) - (x : UnramCubicField c hc) := by
      change algebraMap K (UnramCubicField c hc) lamK *
        (unramBetaL c hc * (x : UnramCubicField c hc)) = _
      rw [← mul_assoc, one_sub_ω_mul_unramBetaL c hc]
      ring
    have htr_mul := congrArg (Algebra.trace K (UnramCubicField c hc)) hmul
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_sub, hT₁, htr_αnx, htr_x] at htr_mul
    exact htr_mul
  have hT₂_eq : lamK ^ 2 * (T₂ : K) = 3 * c'K * u₁ - 6 * c'K * u₂ + 3 * u₀ := by
    have hmul : algebraMap K (UnramCubicField c hc) (lamK ^ 2) *
        ((unramBeta c hc ^ 2 * x : 𝓞 (UnramCubicField c hc)) : UnramCubicField c hc) =
        unramAlphaNormL c hc ^ 2 * (x : UnramCubicField c hc) -
        2 * (unramAlphaNormL c hc * (x : UnramCubicField c hc)) +
        (x : UnramCubicField c hc) := by
      change algebraMap K (UnramCubicField c hc) (lamK ^ 2) *
        (unramBetaL c hc ^ 2 * (x : UnramCubicField c hc)) = _
      rw [map_pow, show algebraMap K (UnramCubicField c hc) lamK ^ 2 *
          (unramBetaL c hc ^ 2 * (x : UnramCubicField c hc)) =
          (algebraMap K (UnramCubicField c hc) lamK * unramBetaL c hc) ^ 2 *
          (x : UnramCubicField c hc) by ring,
        one_sub_ω_mul_unramBetaL c hc]
      ring
    have htr_mul := congrArg (Algebra.trace K (UnramCubicField c hc)) hmul
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_add, map_sub,
      show (2 : UnramCubicField c hc) * (unramAlphaNormL c hc * (x : UnramCubicField c hc)) =
        (2 : K) • (unramAlphaNormL c hc * (x : UnramCubicField c hc)) by
        rw [Algebra.smul_def, map_ofNat],
      map_smul, smul_eq_mul, hT₂, htr_αn2x, htr_αnx, htr_x] at htr_mul
    linear_combination htr_mul
  obtain ⟨q3, hq3⟩ := isPrimary_unramNorm hc
  have hq3K : c'K - 1 = 3 * (q3 : K) := by
    have h1 := congrArg (algebraMap O K) hq3
    have hL : algebraMap O K (unramNorm c - 1) = c'K - 1 := by rw [map_sub, map_one]
    have hR : algebraMap O K (3 * q3) = 3 * (q3 : K) := by rw [map_mul, map_ofNat]
    rw [hL, hR] at h1
    exact h1
  refine ⟨q3 * T₀ - ω * T₂ + S₂, (1 - ω) * (-ω * T₂ + S₂) - ω * T₁, -ω * S₂, ?_⟩
  have hkey_T1 : lamK * (c'K * u₂ - u₀) = -wK * (T₁ : K) := by
    have h1 : lamK * (lamK * (c'K * u₂ - u₀) + wK * (T₁ : K)) = 0 := by
      linear_combination (c'K * u₂ - u₀) * hlam2K + wK * hT₁_eq
    have := (mul_eq_zero.mp h1).resolve_left hlamK_ne
    linear_combination this
  have hkey_T2 : c'K * u₁ - 2 * c'K * u₂ + u₀ = -wK * (T₂ : K) := by
    have h3ne : (3 : K) ≠ 0 := by norm_num
    have h1 : (3 : K) * (c'K * u₁ - 2 * c'K * u₂ + u₀ + wK * (T₂ : K)) = 0 := by
      linear_combination -hT₂_eq + (T₂ : K) * hlam2K
    have := (mul_eq_zero.mp h1).resolve_left h3ne
    linear_combination this
  have hr₀K : algebraMap O K (q3 * T₀ - ω * T₂ + S₂) = c'K * (u₀ + u₁ + u₂) := by
    rw [map_add, map_sub, map_mul, map_mul]
    change (q3 : K) * (T₀ : K) - wK * (T₂ : K) + (S₂ : K) = c'K * (u₀ + u₁ + u₂)
    linear_combination -u₀ * hq3K + (q3 : K) * hT₀_eq + hS₂_eq - hkey_T2
  have hr₁K : algebraMap O K ((1 - ω) * (-ω * T₂ + S₂) - ω * T₁) =
      c'K * (lamK * (u₁ + 2 * u₂)) := by
    rw [map_sub, map_mul, map_add, map_mul, map_neg, map_mul]
    change lamK * (-wK * (T₂ : K) + (S₂ : K)) - wK * (T₁ : K) = c'K * (lamK * (u₁ + 2 * u₂))
    linear_combination -lamK * hkey_T2 + lamK * hS₂_eq - hkey_T1
  have hr₂K : algebraMap O K (-ω * S₂) = c'K * (lamK ^ 2 * u₂) := by
    rw [map_mul, map_neg]
    change -wK * (S₂ : K) = c'K * (lamK ^ 2 * u₂)
    linear_combination -wK * hS₂_eq - (c'K * u₂) * hlam2K
  apply Subtype.ext
  change algebraMap K (UnramCubicField c hc) c'K * (x : UnramCubicField c hc) =
    algebraMap K (UnramCubicField c hc) (algebraMap O K (q3 * T₀ - ω * T₂ + S₂)) +
    algebraMap K (UnramCubicField c hc) (algebraMap O K ((1 - ω) * (-ω * T₂ + S₂) - ω * T₁)) *
      unramBetaL c hc +
    algebraMap K (UnramCubicField c hc) (algebraMap O K (-ω * S₂)) * unramBetaL c hc ^ 2
  rw [hr₀K, hr₁K, hr₂K, hx_eq]
  have hαn : unramAlphaNormL c hc =
      1 + algebraMap K (UnramCubicField c hc) lamK * unramBetaL c hc := by
    linear_combination -(one_sub_ω_mul_unramBetaL c hc)
  rw [hαn]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma adjoin_alpha_coords_unique {b₀ b₁ b₂ d₀ d₁ d₂ : O}
    (h : algebraMap O (𝓞 (UnramCubicField c hc)) b₀ +
        algebraMap O (𝓞 (UnramCubicField c hc)) b₁ * unramAlpha c hc +
        algebraMap O (𝓞 (UnramCubicField c hc)) b₂ * unramAlpha c hc ^ 2 =
      algebraMap O (𝓞 (UnramCubicField c hc)) d₀ +
        algebraMap O (𝓞 (UnramCubicField c hc)) d₁ * unramAlpha c hc +
        algebraMap O (𝓞 (UnramCubicField c hc)) d₂ * unramAlpha c hc ^ 2) :
    b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂ := by
  let b := unramBasis c hc
  have hb0 : b 0 = 1 := by rw [unramBasis_apply]; simp
  have hb1 : b 1 = unramAlphaL c hc := by rw [unramBasis_apply]; simp
  have hb2 : b 2 = unramAlphaL c hc ^ 2 := by rw [unramBasis_apply]; rfl
  have hL : (b₀ : K) • b 0 + (b₁ : K) • b 1 + (b₂ : K) • b 2 =
      (d₀ : K) • b 0 + (d₁ : K) • b 1 + (d₂ : K) • b 2 := by
    have hval := congrArg (Subtype.val : 𝓞 (UnramCubicField c hc) → UnramCubicField c hc) h
    rw [hb0, hb1, hb2]
    simp only [Algebra.smul_def, mul_one]
    exact hval
  have hrep : ∀ i : Fin 3, b.repr ((b₀ : K) • b 0 + (b₁ : K) • b 1 + (b₂ : K) • b 2) i =
      b.repr ((d₀ : K) • b 0 + (d₁ : K) • b 1 + (d₂ : K) • b 2) i := fun i => by rw [hL]
  have h0 : (b₀ : K) = (d₀ : K) := by
    have := hrep 0
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    simpa using this
  have h1 : (b₁ : K) = (d₁ : K) := by
    have := hrep 1
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    simpa using this
  have h2 : (b₂ : K) = (d₂ : K) := by
    have := hrep 2
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    simpa using this
  exact ⟨Subtype.ext h0, Subtype.ext h1, Subtype.ext h2⟩

private lemma adjoin_beta_coords_unique {b₀ b₁ b₂ d₀ d₁ d₂ : O}
    (h : algebraMap O (𝓞 (UnramCubicField c hc)) b₀ +
        algebraMap O (𝓞 (UnramCubicField c hc)) b₁ * unramBeta c hc +
        algebraMap O (𝓞 (UnramCubicField c hc)) b₂ * unramBeta c hc ^ 2 =
      algebraMap O (𝓞 (UnramCubicField c hc)) d₀ +
        algebraMap O (𝓞 (UnramCubicField c hc)) d₁ * unramBeta c hc +
        algebraMap O (𝓞 (UnramCubicField c hc)) d₂ * unramBeta c hc ^ 2) :
    b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂ := by
  have hval := congrArg (Subtype.val : 𝓞 (UnramCubicField c hc) → UnramCubicField c hc) h
  set lO : O := 1 - ω
  set lam : UnramCubicField c hc := algebraMap K (UnramCubicField c hc) (algebraMap O K lO)
  set εL : UnramCubicField c hc :=
    algebraMap K (UnramCubicField c hc) (algebraMap O K (unramSign c))
  have hlam : lam * unramBetaL c hc = εL * unramAlphaL c hc - 1 := one_sub_ω_mul_unramBetaL c hc
  have hε2 : εL ^ 2 = 1 := by
    have h1 := congrArg (fun z : O => algebraMap K (UnramCubicField c hc) (algebraMap O K z))
      (unramSign_sq c)
    simpa only [map_pow, map_one] using h1
  have hmul : lam ^ 2 * (algebraMap K (UnramCubicField c hc) (algebraMap O K b₀) +
      algebraMap K (UnramCubicField c hc) (algebraMap O K b₁) * unramBetaL c hc +
      algebraMap K (UnramCubicField c hc) (algebraMap O K b₂) * unramBetaL c hc ^ 2) =
    lam ^ 2 * (algebraMap K (UnramCubicField c hc) (algebraMap O K d₀) +
      algebraMap K (UnramCubicField c hc) (algebraMap O K d₁) * unramBetaL c hc +
      algebraMap K (UnramCubicField c hc) (algebraMap O K d₂) * unramBetaL c hc ^ 2) :=
    congrArg (lam ^ 2 * ·) hval
  have hα_eq : algebraMap O (𝓞 (UnramCubicField c hc)) (lO ^ 2 * b₀ - lO * b₁ + b₂) +
      algebraMap O (𝓞 (UnramCubicField c hc)) (unramSign c * (lO * b₁ - 2 * b₂)) *
        unramAlpha c hc +
      algebraMap O (𝓞 (UnramCubicField c hc)) b₂ * unramAlpha c hc ^ 2 =
    algebraMap O (𝓞 (UnramCubicField c hc)) (lO ^ 2 * d₀ - lO * d₁ + d₂) +
      algebraMap O (𝓞 (UnramCubicField c hc)) (unramSign c * (lO * d₁ - 2 * d₂)) *
        unramAlpha c hc +
      algebraMap O (𝓞 (UnramCubicField c hc)) d₂ * unramAlpha c hc ^ 2 := by
    apply Subtype.ext
    change algebraMap K (UnramCubicField c hc) (algebraMap O K (lO ^ 2 * b₀ - lO * b₁ + b₂)) +
        algebraMap K (UnramCubicField c hc) (algebraMap O K (unramSign c * (lO * b₁ - 2 * b₂))) *
          unramAlphaL c hc +
        algebraMap K (UnramCubicField c hc) (algebraMap O K b₂) * unramAlphaL c hc ^ 2 =
      algebraMap K (UnramCubicField c hc) (algebraMap O K (lO ^ 2 * d₀ - lO * d₁ + d₂)) +
        algebraMap K (UnramCubicField c hc) (algebraMap O K (unramSign c * (lO * d₁ - 2 * d₂))) *
          unramAlphaL c hc +
        algebraMap K (UnramCubicField c hc) (algebraMap O K d₂) * unramAlphaL c hc ^ 2
    have hrew : ∀ (x₀ x₁ x₂ : O),
        lam ^ 2 * (algebraMap K (UnramCubicField c hc) (algebraMap O K x₀) +
          algebraMap K (UnramCubicField c hc) (algebraMap O K x₁) * unramBetaL c hc +
          algebraMap K (UnramCubicField c hc) (algebraMap O K x₂) * unramBetaL c hc ^ 2) =
        algebraMap K (UnramCubicField c hc) (algebraMap O K (lO ^ 2 * x₀ - lO * x₁ + x₂)) +
          algebraMap K (UnramCubicField c hc) (algebraMap O K (unramSign c * (lO * x₁ - 2 * x₂))) *
            unramAlphaL c hc +
          algebraMap K (UnramCubicField c hc) (algebraMap O K x₂) * unramAlphaL c hc ^ 2 := by
      intro x₀ x₁ x₂
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      linear_combination
        (algebraMap K (UnramCubicField c hc) (algebraMap O K x₁) * lam +
          algebraMap K (UnramCubicField c hc) (algebraMap O K x₂) *
            (lam * unramBetaL c hc + εL * unramAlphaL c hc - 1)) * hlam +
        algebraMap K (UnramCubicField c hc) (algebraMap O K x₂) * unramAlphaL c hc ^ 2 * hε2
    rw [← hrew b₀ b₁ b₂, ← hrew d₀ d₁ d₂]
    exact hmul
  obtain ⟨h0, h1, h2⟩ := adjoin_alpha_coords_unique c hc hα_eq
  subst h2
  have h1' : lO * b₁ = lO * d₁ := by
    have := mul_left_cancel₀ (unramSign_ne_zero c) h1
    linear_combination this
  have h1eq : b₁ = d₁ := mul_left_cancel₀ prime_one_sub_ω.ne_zero h1'
  subst h1eq
  have h0' : lO ^ 2 * b₀ = lO ^ 2 * d₀ := by linear_combination h0
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 prime_one_sub_ω.ne_zero) h0', rfl, rfl⟩

end UnramFieldInstances

/-! ### Section 5: Local splitting at EVERY prime `v` (including `v = ⟨1 - ω⟩`) -/

section LocalSplitting

variable {c : O} (hc : IsUnramifiedCubicConductor c)

private lemma natCast_pow_cpow (m f : ℕ) (s : ℂ) :
    (((m ^ f : ℕ) : ℂ)) ^ s = ((m : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

private lemma algebraMap_O_OL_inj :
    Function.Injective (algebraMap O (𝓞 (UnramCubicField c hc))) := fun _ _ hab =>
  Subtype.ext ((algebraMap K (UnramCubicField c hc)).injective
    (congrArg (Subtype.val : 𝓞 (UnramCubicField c hc) → UnramCubicField c hc) hab))

private lemma heightOne_exists_prime_gen (v : HeightOneSpectrum O) :
    ∃ q : O, Prime q ∧ v.asIdeal = Ideal.span ({q} : Set O) := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hspan, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hspan ▸ v.isPrime)
  exact ⟨q, hqp, hspan⟩

private def valQ (Q I : Ideal (𝓞 (UnramCubicField c hc))) : ℕ :=
  (normalizedFactors I).count Q

private lemma valQ_mul {Q I J : Ideal (𝓞 (UnramCubicField c hc))} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    valQ hc Q (I * J) = valQ hc Q I + valQ hc Q J := by
  unfold valQ; rw [normalizedFactors_mul hI hJ, Multiset.count_add]

private lemma valQ_pow {Q I : Ideal (𝓞 (UnramCubicField c hc))} (n : ℕ) :
    valQ hc Q (I ^ n) = n * valQ hc Q I := by
  unfold valQ; rw [normalizedFactors_pow, Multiset.count_nsmul]

private lemma pow_dvd_iff_le_valQ {Q I : Ideal (𝓞 (UnramCubicField c hc))}
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hI : I ≠ ⊥) (k : ℕ) :
    Q ^ k ∣ I ↔ k ≤ valQ hc Q I := by
  have hQpr : Prime Q := Ideal.prime_of_isPrime hQ0 hQp
  have hQnorm : normalize Q = Q := normalize_eq Q
  rw [← hQnorm, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero k (by rwa [hQnorm])) hI]
  rw [normalizedFactors_pow, normalizedFactors_irreducible (hQnorm.symm ▸ hQpr.irreducible)]
  simp only [valQ, Multiset.le_iff_count, Multiset.count_nsmul, Multiset.count_singleton]
  constructor
  · intro h; simpa [hQnorm] using h Q
  · intro hk P
    by_cases hPQ : Q = P
    · subst hPQ; simpa [hQnorm] using hk
    · simp only [hQnorm, ite_eq_right (Ne.symm hPQ), mul_zero]; exact Nat.zero_le _

private lemma valQ_map_not_dvd {q u : O} (hq : Prime q)
    {Q : Ideal (𝓞 (UnramCubicField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) (hu : ¬ q ∣ u) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (UnramCubicField c hc)) u} : Set _)) = 0 := by
  have halg_inj := algebraMap_O_OL_inj hc
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (UnramCubicField c hc))) halg_inj] at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  have hu0 : algebraMap O (𝓞 (UnramCubicField c hc)) u ≠ 0 := fun h0 => by
    have : u = 0 := halg_inj (by rwa [map_zero])
    exact hu (by rw [this]; exact dvd_zero q)
  by_contra hne
  have hge1 : 1 ≤ valQ hc Q (Ideal.span ({algebraMap O (𝓞 (UnramCubicField c hc)) u} : Set _)) :=
    Nat.pos_of_ne_zero hne
  have hmem : algebraMap O (𝓞 (UnramCubicField c hc)) u ∈ Q := by
    have hd := (pow_dvd_iff_le_valQ hc hQp hQ0
      (Ideal.span_singleton_eq_bot.not.mpr hu0) 1).mpr hge1
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd
    exact hd
  exact hu (Ideal.mem_span_singleton.mp (by rw [hlo.over, Ideal.mem_comap]; exact hmem))

private lemma valQ_map_gen {q : O} (hq : Prime q)
    {Q : Ideal (𝓞 (UnramCubicField c hc))}
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (UnramCubicField c hc)) q} : Set _)) =
      Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_inj hc
  have hmap : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (UnramCubicField c hc))) =
      Ideal.span ({algebraMap O (𝓞 (UnramCubicField c hc)) q} : Set _) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hne : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (UnramCubicField c hc))) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact hq.ne_zero (halg_inj (by rwa [map_zero]))
  have := hlo
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span ({q} : Set O)) Q hne
  rw [hmap] at h
  exact h.symm

/-- Case 1 ramification: every prime `q ∣ c` is totally ramified (`3 ∣ e`) because `c` is
squarefree. -/
private lemma three_dvd_ramificationIdx_of_dvd_c {q : O} (hq : Prime q) (hqc : q ∣ c)
    {Q : Ideal (𝓞 (UnramCubicField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    3 ∣ Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_inj hc
  obtain ⟨u, rfl⟩ := hqc
  have hqu : ¬ q ∣ u := fun h => hc.2.1 q hq (dvd_mul_right q u)
    (by obtain ⟨w, rfl⟩ := h; exact ⟨w, by ring⟩)
  have hu0 : u ≠ 0 := fun h0 => hqu (by rw [h0]; exact dvd_zero q)
  have hα3 := unramAlpha_cube (q * u) hc
  have hval_lhs : valQ hc Q (Ideal.span ({unramAlpha (q * u) hc ^ 3} : Set _)) =
      3 * valQ hc Q (Ideal.span ({unramAlpha (q * u) hc} : Set _)) := by
    rw [← Ideal.span_singleton_pow, valQ_pow]
  have hval_rhs : valQ hc Q (Ideal.span
      ({algebraMap O (𝓞 (UnramCubicField (q * u) hc)) (q * u)} : Set _)) =
      Q.ramificationIdx O := by
    rw [map_mul, ← Ideal.span_singleton_mul_span_singleton,
      valQ_mul hc
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hq.ne_zero (halg_inj (by rwa [map_zero]))))
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
      valQ_map_gen hc hq hlo, valQ_map_not_dvd hc hq hQp hlo hqu, add_zero]
  rw [hα3, hval_rhs] at hval_lhs
  exact ⟨valQ hc Q (Ideal.span ({unramAlpha (q * u) hc} : Set _)), hval_lhs⟩

-- Helper for residue field `O ⧸ Ideal.span {1 - ω} ≅ 𝔽_3`
private abbrev ResThree : Type := O ⧸ Ideal.span ({1 - ω} : Set O)

private lemma isMaximal_one_sub_ω : (Ideal.span ({1 - ω} : Set O)).IsMaximal :=
  isMaximal_span prime_one_sub_ω

private instance instFieldResThree : Field ResThree :=
  letI : (Ideal.span ({1 - ω} : Set O)).IsMaximal := isMaximal_one_sub_ω
  Ideal.Quotient.field _

private lemma resThree_eq_zero_iff (a : O) :
    Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) a = 0 ↔ (1 - ω) ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma resThree_ω :
    Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) ω = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, resThree_eq_zero_iff]
  exact ⟨-1, by ring⟩

private lemma resThree_unramNorm (hc : IsUnramifiedCubicConductor c) :
    Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (unramNorm c) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, resThree_eq_zero_iff]
  exact dvd_trans (dvd_pow_self (1 - ω) (by norm_num)) (one_sub_ω_cube_dvd_unramNorm_sub_one hc)

private lemma resThree_three_cases (z : ResThree) : z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective x
  rw [coordEquiv_apply]
  have hsub : coordinateElement a b - 1 = coordinateElement (a - 1) b := by
    have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
    rw [this, coordinateElement_sub, sub_zero]
  have hadd : coordinateElement a b + 1 = coordinateElement (a + 1) b := by
    have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
    rw [this, coordinateElement_add, add_zero]
  have hm : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  rcases hm with h | h | h
  · left
    rw [resThree_eq_zero_iff, one_sub_ω_dvd_coordinateElement_iff]
    exact Int.dvd_of_emod_eq_zero h
  · right; left
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, resThree_eq_zero_iff,
      hsub, one_sub_ω_dvd_coordinateElement_iff]
    exact Int.dvd_of_emod_eq_zero (by omega)
  · right; right
    rw [← sub_eq_zero, sub_neg_eq_add, ← map_one (Ideal.Quotient.mk _), ← map_add,
      resThree_eq_zero_iff, hadd, one_sub_ω_dvd_coordinateElement_iff]
    exact Int.dvd_of_emod_eq_zero (by omega)

private lemma resThree_zero_ne_one : (0 : ResThree) ≠ 1 := zero_ne_one

private lemma resThree_one_ne_neg_one : (1 : ResThree) ≠ -1 := by
  intro h
  have h2 : Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (2 : O) = 0 := by
    rw [show (2 : O) = 1 + 1 by norm_num, map_add, map_one]
    linear_combination h
  rw [resThree_eq_zero_iff] at h2
  have hN := N_dvd_of_dvd h2
  rw [N_one_sub_ω, show (2 : O) = ((2 : ℕ) : O) by norm_num, N_natCast] at hN
  norm_num at hN

private lemma resThree_zero_ne_neg_one : (0 : ResThree) ≠ -1 := by
  intro h
  exact zero_ne_one (show (0 : ResThree) = 1 by linear_combination -h)

-- Explicit `betaCoords` via `unramNorm_mul_mem_adjoin_beta`
private def betaCoords (x : 𝓞 (UnramCubicField c hc)) : O × O × O :=
  let h1 := unramNorm_mul_mem_adjoin_beta c hc x
  (h1.choose, h1.choose_spec.choose, h1.choose_spec.choose_spec.choose)

private lemma betaCoords_spec (x : 𝓞 (UnramCubicField c hc)) :
    algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) * x =
      algebraMap O (𝓞 (UnramCubicField c hc)) (betaCoords hc x).1 +
      algebraMap O (𝓞 (UnramCubicField c hc)) (betaCoords hc x).2.1 * unramBeta c hc +
      algebraMap O (𝓞 (UnramCubicField c hc)) (betaCoords hc x).2.2 * unramBeta c hc ^ 2 :=
  (unramNorm_mul_mem_adjoin_beta c hc x).choose_spec.choose_spec.choose_spec

private lemma betaCoords_eq {x : 𝓞 (UnramCubicField c hc)} {b₀ b₁ b₂ : O}
    (h : algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) * x =
      algebraMap O (𝓞 (UnramCubicField c hc)) b₀ +
      algebraMap O (𝓞 (UnramCubicField c hc)) b₁ * unramBeta c hc +
      algebraMap O (𝓞 (UnramCubicField c hc)) b₂ * unramBeta c hc ^ 2) :
    betaCoords hc x = (b₀, b₁, b₂) := by
  obtain ⟨h0, h1, h2⟩ := adjoin_beta_coords_unique c hc ((betaCoords_spec hc x).symm.trans h)
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Ring homomorphism `𝓞 L →+* O ⧸ (1 - ω)` sending `β ↦ r` when `r^3 - r = d̄` (using
`unramNorm c ≡ 1 (mod 1 - ω)` so NO inverse is even needed!). -/
private def splitHomAtThree {r : ResThree}
    (hr : r ^ 3 - r = Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (unramQuot hc)) :
    𝓞 (UnramCubicField c hc) →+* ResThree :=
  let mk3 := Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O))
  let evalR : O × O × O → ResThree := fun t => mk3 t.1 + mk3 t.2.1 * r + mk3 t.2.2 * r ^ 2
  have hc'1 : mk3 (unramNorm c) = 1 := resThree_unramNorm hc
  have hω1 : mk3 ω = 1 := resThree_ω
  have hlam0 : mk3 (1 - ω) = 0 := (resThree_eq_zero_iff _).mpr dvd_rfl
  { toFun := fun x => evalR (betaCoords hc x)
    map_one' := by
      have hk1 : betaCoords hc 1 = (unramNorm c, 0, 0) := betaCoords_eq hc (by simp)
      rw [hk1]
      simp [evalR, hc'1]
    map_zero' := by
      have hk0 : betaCoords hc 0 = (0, 0, 0) := betaCoords_eq hc (by simp)
      rw [hk0]
      simp [evalR]
    map_add' := fun x y => by
      have hk : betaCoords hc (x + y) =
          ((betaCoords hc x).1 + (betaCoords hc y).1,
           (betaCoords hc x).2.1 + (betaCoords hc y).2.1,
           (betaCoords hc x).2.2 + (betaCoords hc y).2.2) :=
        betaCoords_eq hc (by
          rw [mul_add, betaCoords_spec hc x, betaCoords_spec hc y]
          simp only [map_add]
          ring)
      rw [hk]
      simp only [evalR, map_add]
      ring
    map_mul' := fun x y => by
      set a₀ := (betaCoords hc x).1
      set a₁ := (betaCoords hc x).2.1
      set a₂ := (betaCoords hc x).2.2
      set b₀ := (betaCoords hc y).1
      set b₁ := (betaCoords hc y).2.1
      set b₂ := (betaCoords hc y).2.2
      set d₀ := (betaCoords hc (x * y)).1
      set d₁ := (betaCoords hc (x * y)).2.1
      set d₂ := (betaCoords hc (x * y)).2.2
      set A : O := ω ^ 2 * (1 - ω)
      set B : O := ω ^ 2
      set D : O := unramQuot hc
      have hβ3 : unramBeta c hc ^ 3 =
          algebraMap O (𝓞 (UnramCubicField c hc)) D +
          algebraMap O (𝓞 (UnramCubicField c hc)) B * unramBeta c hc +
          algebraMap O (𝓞 (UnramCubicField c hc)) A * unramBeta c hc ^ 2 := by
        linear_combination unramBeta_poly_eq c hc
      have hβ4 : unramBeta c hc ^ 4 =
          algebraMap O (𝓞 (UnramCubicField c hc)) A * algebraMap O (𝓞 (UnramCubicField c hc)) D +
          (algebraMap O (𝓞 (UnramCubicField c hc)) D +
            algebraMap O (𝓞 (UnramCubicField c hc)) A *
            algebraMap O (𝓞 (UnramCubicField c hc)) B) * unramBeta c hc +
          (algebraMap O (𝓞 (UnramCubicField c hc)) B +
            algebraMap O (𝓞 (UnramCubicField c hc)) A ^ 2) * unramBeta c hc ^ 2 := by
        have h1 : unramBeta c hc ^ 4 = unramBeta c hc * unramBeta c hc ^ 3 := by ring
        rw [h1, hβ3]
        linear_combination algebraMap O (𝓞 (UnramCubicField c hc)) A * hβ3
      have hmul :
          algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c * d₀) +
          algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c * d₁) * unramBeta c hc +
          algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c * d₂) * unramBeta c hc ^ 2 =
          algebraMap O (𝓞 (UnramCubicField c hc))
            (a₀ * b₀ + D * (a₁ * b₂ + a₂ * b₁) + A * D * (a₂ * b₂)) +
          algebraMap O (𝓞 (UnramCubicField c hc))
            (a₀ * b₁ + a₁ * b₀ + B * (a₁ * b₂ + a₂ * b₁) + (D + A * B) * (a₂ * b₂)) *
            unramBeta c hc +
          algebraMap O (𝓞 (UnramCubicField c hc))
            (a₀ * b₂ + a₁ * b₁ + a₂ * b₀ + A * (a₁ * b₂ + a₂ * b₁) + (B + A ^ 2) * (a₂ * b₂)) *
            unramBeta c hc ^ 2 := by
        have hL : algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) *
            (algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) * (x * y)) =
            (algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) * x) *
            (algebraMap O (𝓞 (UnramCubicField c hc)) (unramNorm c) * y) := by ring
        rw [betaCoords_spec hc (x * y), betaCoords_spec hc x, betaCoords_spec hc y] at hL
        simp only [map_add, map_mul, map_pow] at hL ⊢
        linear_combination hL +
          (algebraMap O _ a₁ * algebraMap O _ b₂ + algebraMap O _ a₂ * algebraMap O _ b₁) * hβ3 +
          (algebraMap O _ a₂ * algebraMap O _ b₂) * hβ4
      obtain ⟨h0, h1, h2⟩ := adjoin_beta_coords_unique c hc hmul
      have hA0 : mk3 A = 0 := by dsimp only [A]; rw [map_mul, hlam0, mul_zero]
      have hB1 : mk3 B = 1 := by dsimp only [B]; rw [map_pow, hω1, one_pow]
      have hr0 : mk3 d₀ = mk3 a₀ * mk3 b₀ + mk3 D * (mk3 a₁ * mk3 b₂ + mk3 a₂ * mk3 b₁) := by
        have := congrArg mk3 h0
        simp only [map_add, map_mul, hc'1, one_mul, hA0, zero_mul, add_zero] at this
        exact this
      have hr1 : mk3 d₁ = mk3 a₀ * mk3 b₁ + mk3 a₁ * mk3 b₀ +
          (mk3 a₁ * mk3 b₂ + mk3 a₂ * mk3 b₁) + mk3 D * (mk3 a₂ * mk3 b₂) := by
        have := congrArg mk3 h1
        simp only [map_add, map_mul, hc'1, one_mul, hA0, hB1, zero_mul, add_zero] at this
        exact this
      have hr2 : mk3 d₂ = mk3 a₀ * mk3 b₂ + mk3 a₁ * mk3 b₁ + mk3 a₂ * mk3 b₀ +
          mk3 a₂ * mk3 b₂ := by
        have := congrArg mk3 h2
        simp only [map_add, map_mul, map_pow, hc'1, one_mul, hA0, hB1,
          zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at this
        exact this
      have hr3 : r ^ 3 = r + mk3 D := by linear_combination hr
      have hr4 : r ^ 4 = r ^ 2 + mk3 D * r := by linear_combination r * hr3
      dsimp only [evalR]
      linear_combination hr0 + r * hr1 + r ^ 2 * hr2 -
        (mk3 a₁ * mk3 b₂ + mk3 a₂ * mk3 b₁) * hr3 - (mk3 a₂ * mk3 b₂) * hr4 }

private lemma splitHomAtThree_algebraMap {r : ResThree}
    (hr : r ^ 3 - r = Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (unramQuot hc)) (a : O) :
    splitHomAtThree hc hr (algebraMap O (𝓞 (UnramCubicField c hc)) a) =
      Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) a := by
  dsimp only [splitHomAtThree, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : betaCoords hc (algebraMap O (𝓞 (UnramCubicField c hc)) a) = (unramNorm c * a, 0, 0) :=
    betaCoords_eq hc (by simp [map_mul])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero, map_mul, resThree_unramNorm hc, one_mul]

private lemma splitHomAtThree_unramBeta {r : ResThree}
    (hr : r ^ 3 - r = Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (unramQuot hc)) :
    splitHomAtThree hc hr (unramBeta c hc) = r := by
  dsimp only [splitHomAtThree, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkb : betaCoords hc (unramBeta c hc) = (0, unramNorm c, 0) :=
    betaCoords_eq hc (by simp)
  rw [hkb]
  simp only [map_zero, zero_add, zero_mul, add_zero, resThree_unramNorm hc, one_mul]

private lemma ker_splitHomAtThree_mem_primesOver {r : ResThree}
    (hr : r ^ 3 - r = Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (unramQuot hc)) :
    RingHom.ker (splitHomAtThree hc hr) ∈ (Ideal.span ({1 - ω} : Set O)).primesOver
      (𝓞 (UnramCubicField c hc)) := by
  have hpr : (RingHom.ker (splitHomAtThree hc hr)).IsPrime :=
    RingHom.ker_isPrime (splitHomAtThree hc hr)
  have hlo : (RingHom.ker (splitHomAtThree hc hr)).LiesOver (Ideal.span ({1 - ω} : Set O)) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, splitHomAtThree_algebraMap, resThree_eq_zero_iff,
      Ideal.mem_span_singleton]
  exact ⟨hpr, hlo⟩

-- Generic degree-3 irreducibility from no roots (for `X^3 - X - d̄` over `ResThree`)
private lemma irreducible_monic_cubic_of_no_root {F : Type*} [Field F] {f : F[X]}
    (hmon : f.Monic) (hdeg : f.natDegree = 3) (hno : ∀ r : F, f.eval r ≠ 0) :
    Irreducible f := by
  have hne : f ≠ 0 := hmon.ne_zero
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => hne (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hne (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 3 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp_deg : p.natDegree = 0
  · left
    rw [eq_C_of_natDegree_eq_zero hp_deg]
    refine isUnit_C.mpr (Ne.isUnit fun h0 => hp0 (by rw [eq_C_of_natDegree_eq_zero hp_deg, h0,
      map_zero]))
  by_cases hq_deg : q.natDegree = 0
  · right
    rw [eq_C_of_natDegree_eq_zero hq_deg]
    refine isUnit_C.mpr (Ne.isUnit fun h0 => hq0 (by rw [eq_C_of_natDegree_eq_zero hq_deg, h0,
      map_zero]))
  exfalso
  have hdeg1 : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
  have has_root : ∀ g : F[X], g ∣ f → g.natDegree = 1 → False := fun g hgf hg1 => by
    have hg0 : g ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hg1; omega
    have hdg : g.degree = 1 := by rw [degree_eq_natDegree hg0, hg1]; rfl
    obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hdg
    obtain ⟨h, hh⟩ := hgf
    exact hno r (by rw [hh, eval_mul, hr, zero_mul])
  rcases hdeg1 with hp1 | hq1
  · exact has_root p ⟨q, hpq⟩ hp1
  · exact has_root q ⟨p, by rw [mul_comm, ← hpq]⟩ hq1

-- Splitting homomorphisms for unramified primes `q ∤ 3 * c` (mirrors `CubicKummerERH`)
private def alphaCoords (x : 𝓞 (UnramCubicField c hc)) : O × O × O :=
  let h1 := three_mul_c_mul_mem_adjoin_unram c hc x
  (h1.choose, h1.choose_spec.choose, h1.choose_spec.choose_spec.choose)

private lemma alphaCoords_spec (x : 𝓞 (UnramCubicField c hc)) :
    algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) * x =
      algebraMap O (𝓞 (UnramCubicField c hc)) (alphaCoords hc x).1 +
      algebraMap O (𝓞 (UnramCubicField c hc)) (alphaCoords hc x).2.1 * unramAlpha c hc +
      algebraMap O (𝓞 (UnramCubicField c hc)) (alphaCoords hc x).2.2 * unramAlpha c hc ^ 2 :=
  (three_mul_c_mul_mem_adjoin_unram c hc x).choose_spec.choose_spec.choose_spec

private lemma alphaCoords_eq {x : 𝓞 (UnramCubicField c hc)} {b₀ b₁ b₂ : O}
    (h : algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) * x =
      algebraMap O (𝓞 (UnramCubicField c hc)) b₀ +
      algebraMap O (𝓞 (UnramCubicField c hc)) b₁ * unramAlpha c hc +
      algebraMap O (𝓞 (UnramCubicField c hc)) b₂ * unramAlpha c hc ^ 2) :
    alphaCoords hc x = (b₀, b₁, b₂) := by
  obtain ⟨h0, h1, h2⟩ := adjoin_alpha_coords_unique c hc ((alphaCoords_spec hc x).symm.trans h)
  exact Prod.ext h0 (Prod.ext h1 h2)

private lemma exists_cube_root_mod {q : O} (hq : IsPrimaryPrime q)
    (hqc : ¬ q ∣ c) (hres : cubicRes c q = 1) :
    ∃ r : O, red q r ^ 3 = red q c := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have hc_ne : red q c ≠ 0 := fun h => hqc (red_eq_zero_iff.mp h)
  have hpow1 : red q c ^ expo q = 1 := by
    have hiff := cubicRes_eq_pow_iff hq.1 hq.2.2 hqc 0
    rw [pow_zero, pow_zero] at hiff
    exact hiff.mp hres
  let u : (Res q)ˣ := Units.mk0 (red q c) hc_ne
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Res q)ˣ)
  have hord : orderOf g = 3 * expo q := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hcard : Fintype.card (Res q) = N q := by
      rw [← Nat.card_eq_fintype_card, N, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hcard, expo, Nat.mul_div_cancel' (three_dvd_N_sub_one hq.1 hq.2.2)]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  have hgk : g ^ (k * (expo q : ℤ)) = 1 := by
    rw [zpow_mul, hk]
    apply Units.ext
    simpa [u, zpow_natCast] using hpow1
  have hord_dvd : (orderOf g : ℤ) ∣ k * (expo q : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hgk
  rw [hord] at hord_dvd
  have hexpo_pos : 0 < expo q := by
    have := orderOf_pos g; omega
  have h3k : (3 : ℤ) ∣ k := by
    obtain ⟨t, ht⟩ := hord_dvd
    refine ⟨t, ?_⟩
    have : ((3 * expo q : ℕ) : ℤ) = 3 * (expo q : ℤ) := by push_cast; ring
    rw [this] at ht
    have hne : (expo q : ℤ) ≠ 0 := by omega
    exact mul_right_cancel₀ hne (by linarith)
  obtain ⟨m, rfl⟩ := h3k
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((g ^ m : (Res q)ˣ) : Res q)
  refine ⟨r, ?_⟩
  have hcube : ((g ^ m : (Res q)ˣ) : Res q) ^ 3 = (u : Res q) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_ofNat, hk]
  simpa [u, hr] using hcube

private lemma no_cube_root_mod {q : O} (hq : IsPrimaryPrime q)
    (hqc : ¬ q ∣ c) (hres : cubicRes c q ≠ 1) :
    ∀ r : Res q, r ^ 3 ≠ red q c := by
  intro r hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hr
    exact hqc (red_eq_zero_iff.mp hr.symm)
  have hpow : red q c ^ expo q = 1 := by
    rw [← hr, ← pow_mul, expo, Nat.mul_div_cancel' (three_dvd_N_sub_one hq.1 hq.2.2)]
    exact pow_N_sub_one hq.1 hr0
  have h1 : cubicRes c q = 1 := by
    have hiff := cubicRes_eq_pow_iff hq.1 hq.2.2 hqc 0
    rw [pow_zero, pow_zero] at hiff
    exact hiff.mpr hpow
  exact hres h1

private def splitHomPrime {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) : 𝓞 (UnramCubicField c hc) →+* Res q :=
  letI : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  let evalR : O × O × O → Res q := fun t => red q t.1 + red q t.2.1 * r + red q t.2.2 * r ^ 2
  { toFun := fun x => (red q (3 * c))⁻¹ * evalR (alphaCoords hc x)
    map_one' := by
      have hk1 : alphaCoords hc 1 = (3 * c, 0, 0) := alphaCoords_eq hc (by simp)
      rw [hk1]
      simp only [evalR, map_zero, zero_mul, add_zero, inv_mul_cancel₀ h3c_ne]
    map_zero' := by
      have hk0 : alphaCoords hc 0 = (0, 0, 0) := alphaCoords_eq hc (by simp)
      rw [hk0]
      simp [evalR]
    map_add' := fun x y => by
      have hk : alphaCoords hc (x + y) =
          ((alphaCoords hc x).1 + (alphaCoords hc y).1,
           (alphaCoords hc x).2.1 + (alphaCoords hc y).2.1,
           (alphaCoords hc x).2.2 + (alphaCoords hc y).2.2) :=
        alphaCoords_eq hc (by
          rw [mul_add, alphaCoords_spec hc x, alphaCoords_spec hc y]
          simp only [map_add]
          ring)
      rw [hk]
      simp only [evalR, map_add]
      ring
    map_mul' := fun x y => by
      set a₀ := (alphaCoords hc x).1
      set a₁ := (alphaCoords hc x).2.1
      set a₂ := (alphaCoords hc x).2.2
      set b₀ := (alphaCoords hc y).1
      set b₁ := (alphaCoords hc y).2.1
      set b₂ := (alphaCoords hc y).2.2
      set d₀ := (alphaCoords hc (x * y)).1
      set d₁ := (alphaCoords hc (x * y)).2.1
      set d₂ := (alphaCoords hc (x * y)).2.2
      have hmul :
          algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c * d₀) +
          algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c * d₁) * unramAlpha c hc +
          algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c * d₂) * unramAlpha c hc ^ 2 =
          algebraMap O (𝓞 (UnramCubicField c hc)) (a₀ * b₀ + c * (a₁ * b₂ + a₂ * b₁)) +
          algebraMap O (𝓞 (UnramCubicField c hc)) (a₀ * b₁ + a₁ * b₀ + c * (a₂ * b₂)) *
            unramAlpha c hc +
          algebraMap O (𝓞 (UnramCubicField c hc)) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) *
            unramAlpha c hc ^ 2 := by
        have hL : algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) *
            (algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) * (x * y)) =
            (algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) * x) *
            (algebraMap O (𝓞 (UnramCubicField c hc)) (3 * c) * y) := by ring
        rw [alphaCoords_spec hc (x * y), alphaCoords_spec hc x, alphaCoords_spec hc y] at hL
        have hα3 := unramAlpha_cube c hc
        simp only [map_mul, map_add] at hL ⊢
        linear_combination hL +
          (algebraMap O _ a₁ * algebraMap O _ b₂ + algebraMap O _ a₂ * algebraMap O _ b₁ +
            algebraMap O _ a₂ * algebraMap O _ b₂ * unramAlpha c hc) * hα3
      obtain ⟨h0, h1, h2⟩ := adjoin_alpha_coords_unique c hc hmul
      have hprod : red q (3 * c) * evalR (alphaCoords hc (x * y)) =
          evalR (alphaCoords hc x) * evalR (alphaCoords hc y) := by
        have hr0 : red q (3 * c) * red q d₀ = red q (a₀ * b₀ + c * (a₁ * b₂ + a₂ * b₁)) := by
          rw [← map_mul, h0]
        have hr1 : red q (3 * c) * red q d₁ = red q (a₀ * b₁ + a₁ * b₀ + c * (a₂ * b₂)) := by
          rw [← map_mul, h1]
        have hr2 : red q (3 * c) * red q d₂ = red q (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
          rw [← map_mul, h2]
        simp only [evalR, map_add, map_mul] at hr0 hr1 hr2 ⊢
        linear_combination hr0 + r * hr1 + r ^ 2 * hr2 -
          (red q a₁ * red q b₂ + red q a₂ * red q b₁ + red q a₂ * red q b₂ * r) * hr3
      have hinv : (red q (3 * c))⁻¹ * (red q (3 * c) * evalR (alphaCoords hc (x * y))) =
          evalR (alphaCoords hc (x * y)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]
      calc (red q (3 * c))⁻¹ * evalR (alphaCoords hc (x * y))
          = (red q (3 * c))⁻¹ * ((red q (3 * c))⁻¹ * (red q (3 * c) *
              evalR (alphaCoords hc (x * y)))) := by rw [hinv]
        _ = (red q (3 * c))⁻¹ * ((red q (3 * c))⁻¹ *
              (evalR (alphaCoords hc x) * evalR (alphaCoords hc y))) := by rw [hprod]
        _ = ((red q (3 * c))⁻¹ * evalR (alphaCoords hc x)) *
              ((red q (3 * c))⁻¹ * evalR (alphaCoords hc y)) := by ring }

private lemma splitHomPrime_algebraMap {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) (a : O) :
    splitHomPrime hc hq hq3c hr3 (algebraMap O (𝓞 (UnramCubicField c hc)) a) = red q a := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  dsimp only [splitHomPrime, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : alphaCoords hc (algebraMap O (𝓞 (UnramCubicField c hc)) a) = (3 * c * a, 0, 0) :=
    alphaCoords_eq hc (by simp [map_mul])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero]
  rw [map_mul (red q) (3 * c) a, ← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]

private lemma splitHomPrime_alpha {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    splitHomPrime hc hq hq3c hr3 (unramAlpha c hc) = r := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  dsimp only [splitHomPrime, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkα : alphaCoords hc (unramAlpha c hc) = (0, 3 * c, 0) := alphaCoords_eq hc (by simp)
  rw [hkα]
  simp only [map_zero, zero_add, zero_mul, add_zero]
  rw [← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]

private lemma ker_splitHomPrime_mem_primesOver {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    RingHom.ker (splitHomPrime hc hq hq3c hr3) ∈ (Ideal.span ({q} : Set O)).primesOver
      (𝓞 (UnramCubicField c hc)) := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have hpr : (RingHom.ker (splitHomPrime hc hq hq3c hr3)).IsPrime :=
    RingHom.ker_isPrime (splitHomPrime hc hq hq3c hr3)
  have hlo : (RingHom.ker (splitHomPrime hc hq hq3c hr3)).LiesOver (Ideal.span ({q} : Set O)) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, splitHomPrime_algebraMap, red_eq_zero_iff,
      Ideal.mem_span_singleton]
  exact ⟨hpr, hlo⟩

private lemma one_sub_cube_factor (T : ℂ) :
    (1 - T) * (1 - ζ₃ * T) * (1 - ζ₃ ^ 2 * T) = 1 - T ^ 3 := by
  have h3 : ζ₃ ^ 3 = 1 := isPrimitiveRoot_ζ₃.pow_eq_one
  have hsum : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    have hfac : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = 0 := by linear_combination h3
    have hne : ζ₃ - 1 ≠ 0 := sub_ne_zero.mpr (isPrimitiveRoot_ζ₃.ne_one (by norm_num))
    exact (mul_eq_zero.mp hfac).resolve_left hne
  linear_combination (T ^ 2 - T) * hsum + (T ^ 2 - T ^ 3) * h3

/-- **Exact `v`-local Euler factor identity** for EVERY prime `v : HeightOneSpectrum O` in the
unramified-at-3 cubic Kummer extension `K(c^{1/3})`! -/
theorem local_euler_factor_cubicKummer_unramified (v : HeightOneSpectrum O) (s : ℂ) :
    have : Module.Finite O (𝓞 (UnramCubicField c hc)) :=
      Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (UnramCubicField c hc))
    let : Fintype (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)))
    (∏ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
      ∏ i : Fin 3,
        (1 - idealChar (![trivCharacter, cubicHeckeCharPrim c hc, cubicHeckeCharPrimSq c hc] i)
          v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have : Module.Finite O (𝓞 (UnramCubicField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (UnramCubicField c hc))
  have : Module.Free O (𝓞 (UnramCubicField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 (UnramCubicField c hc)) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) :=
    Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)))
  have hsum_ef :
      ∑ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
        P.1.ramificationIdx O * P.1.inertiaDeg O = 3 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 (UnramCubicField c hc)),
      finrank_O_ringOfIntegers_unramCubicField c hc]
  have hpos_ef : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm_P : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hne_emp : Nonempty (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) := by
    by_contra hemp
    have h0 : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
    rw [h0, Finset.sum_empty] at hsum_ef
    omega
  obtain ⟨q, hq, hvq⟩ := heightOne_exists_prime_gen v
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, idealChar_trivCharacter, ite_eq_right v.ne_bot, one_mul]
  by_cases hqc : q ∣ c
  · -- CASE 1: Ramified prime `q ∣ c` (`e = 3, f = 1, g = 1`)
    have h3e : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
        3 ≤ P.1.ramificationIdx O := fun P => by
      have hlo : P.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P.2.2
      exact Nat.le_of_dvd (hpos_ef P).1 (three_dvd_ramificationIdx_of_dvd_c hc hq hqc P.2.1 hlo)
    obtain ⟨P₀⟩ := hne_emp
    have hcard1 : Finset.univ = ({P₀} : Finset _) := by
      ext P
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hne
      have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({P, P₀} : Finset _))
        (f := fun Q : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)) =>
          Q.1.ramificationIdx O * Q.1.inertiaDeg O)
      rw [Finset.sum_pair hne] at hle
      have h1 : 3 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by
        nlinarith [h3e P, (hpos_ef P).2]
      have h2 : 3 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
        nlinarith [h3e P₀, (hpos_ef P₀).2]
      omega
    have hf1 : P₀.1.inertiaDeg O = 1 := by
      rw [hcard1, Finset.sum_singleton] at hsum_ef
      nlinarith [h3e P₀, (hpos_ef P₀).2]
    obtain ⟨hχ0, hχ20⟩ := idealChar_cubicHeckeCharPrim_eq_zero_of_dvd hc hq hqc
    have hχ0v : idealChar (cubicHeckeCharPrim c hc) v.asIdeal = 0 := by rw [hvq]; exact hχ0
    have hχ20v : idealChar (cubicHeckeCharPrimSq c hc) v.asIdeal = 0 := by rw [hvq]; exact hχ20
    rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf1, pow_one, hχ0v, hχ20v]
    simp
  · by_cases hqω : Associated q (1 - ω)
    · -- CASE 2: Unramified prime `v = ⟨1 - ω⟩`!
      have hvω : v.asIdeal = Ideal.span ({1 - ω} : Set O) := by
        rw [hvq]
        exact Ideal.span_singleton_eq_span_singleton.mpr hqω
      have hχ1ω : idealChar (cubicHeckeCharPrim c hc) v.asIdeal =
          cubicJacobi (1 - ω) (unramNorm c) := by
        rw [hvω]; exact idealChar_cubicHeckeCharPrim_one_sub_ω hc
      have hχ2ω : idealChar (cubicHeckeCharPrimSq c hc) v.asIdeal =
          cubicJacobi (1 - ω) (unramNorm c) ^ 2 := by
        rw [hvω]; exact idealChar_cubicHeckeCharPrimSq_one_sub_ω hc
      rw [hχ1ω, hχ2ω]
      set mk3 := Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O))
      by_cases hdω : (1 - ω) ∣ unramQuot hc
      · -- SUBCASE 2A: `(1 - ω) ∣ d` (`9 ∣ c' - 1`, `χ(1 - ω) = 1`, splits completely!)
        have hχ1 : cubicJacobi (1 - ω) (unramNorm c) = 1 :=
          (cubicJacobi_one_sub_ω_unramNorm_eq_one_iff hc).mpr hdω
        have hd0 : mk3 (unramQuot hc) = 0 := (resThree_eq_zero_iff _).mpr hdω
        let roots : Fin 3 → ResThree := ![0, 1, -1]
        have hroots : ∀ j : Fin 3, roots j ^ 3 - roots j = mk3 (unramQuot hc) := fun j => by
          rw [hd0]
          fin_cases j <;> (simp [roots]; try ring)
        let toP : Fin 3 → v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)) := fun j =>
          ⟨RingHom.ker (splitHomAtThree hc (hroots j)), by
            rw [hvω]
            exact ker_splitHomAtThree_mem_primesOver hc (hroots j)⟩
        have htoP_inj : Function.Injective toP := by
          intro i j hij
          have hker : RingHom.ker (splitHomAtThree hc (hroots i)) =
              RingHom.ker (splitHomAtThree hc (hroots j)) := congrArg Subtype.val hij
          obtain ⟨rj, hrj⟩ := Ideal.Quotient.mk_surjective (roots j)
          have hmem_j : unramBeta c hc - algebraMap O (𝓞 (UnramCubicField c hc)) rj ∈
              RingHom.ker (splitHomAtThree hc (hroots j)) := by
            rw [RingHom.mem_ker, map_sub, splitHomAtThree_unramBeta, splitHomAtThree_algebraMap,
              hrj, sub_self]
          rw [← hker, RingHom.mem_ker, map_sub, splitHomAtThree_unramBeta,
            splitHomAtThree_algebraMap, hrj, sub_eq_zero] at hmem_j
          fin_cases i <;> fin_cases j <;> simp [roots] at hmem_j ⊢
          · exact absurd hmem_j resThree_one_ne_neg_one
          · exact absurd hmem_j.symm resThree_one_ne_neg_one
        have hcard_ge3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) := by
          simpa using Fintype.card_le_of_injective toP htoP_inj
        have hcard_le3 : Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) ≤ 3 := by
          calc Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)))
              = ∑ _P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)), 1 := by simp
            _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
                  P.1.ramificationIdx O * P.1.inertiaDeg O :=
                Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
            _ = 3 := hsum_ef
        have hcard3 : Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) = 3 := by
          omega
        have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
            P.1.inertiaDeg O = 1 := fun P => by
          by_contra hne1
          have hge2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
          have hgt : 3 < ∑ Q : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
              Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
            have hP2 : 2 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by
              nlinarith [(hpos_ef P).1, hge2]
            have hrest : (Finset.univ.erase P).card ≤
                ∑ Q ∈ Finset.univ.erase P, Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
              rw [Finset.card_eq_sum_ones]
              exact Finset.sum_le_sum fun Q _ => Nat.mul_pos (hpos_ef Q).1 (hpos_ef Q).2
            have herase : (Finset.univ.erase P).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ P), Finset.card_univ, hcard3]
            omega
          omega
        have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
            (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
            (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 3 := by
          have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
              (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)) = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
            fun P => by rw [hnorm_P P, hall1 P, pow_one]
          simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard3]
        rw [hprod_eq, hχ1]
        ring
      · -- SUBCASE 2B: `¬ (1 - ω) ∣ d` (`¬ 9 ∣ c' - 1`, `χ(1 - ω) ∈ {ζ₃, ζ₃²}`, inert!)
        have hχne1 : cubicJacobi (1 - ω) (unramNorm c) ≠ 1 :=
          (cubicJacobi_one_sub_ω_unramNorm_eq_one_iff hc).not.mpr hdω
        have hdne : mk3 (unramQuot hc) ≠ 0 := fun h0 => hdω ((resThree_eq_zero_iff _).mp h0)
        let f3 : ResThree[X] := X ^ 3 - X - C (mk3 (unramQuot hc))
        have hf3_mon : f3.Monic := by
          have hmon : (X ^ 3 : ResThree[X]).Monic := monic_X_pow 3
          have hlt : (X + C (mk3 (unramQuot hc)) : ResThree[X]).natDegree <
              (X ^ 3 : ResThree[X]).natDegree := by
            rw [natDegree_X_pow]
            exact (natDegree_add_le _ _).trans_lt (max_lt (by simp) (by simp))
          rw [show f3 = X ^ 3 - (X + C (mk3 (unramQuot hc))) by dsimp only [f3]; ring]
          exact hmon.sub_of_left (degree_lt_degree hlt)
        have hf3_deg : f3.natDegree = 3 := by
          have hlt : (X + C (mk3 (unramQuot hc)) : ResThree[X]).natDegree <
              (X ^ 3 : ResThree[X]).natDegree := by
            rw [natDegree_X_pow]
            exact (natDegree_add_le _ _).trans_lt (max_lt (by simp) (by simp))
          rw [show f3 = X ^ 3 - (X + C (mk3 (unramQuot hc))) by dsimp only [f3]; ring,
            natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
        have hf3_irr : Irreducible f3 := by
          refine irreducible_monic_cubic_of_no_root hf3_mon hf3_deg fun r hr => ?_
          simp only [f3, eval_sub, eval_pow, eval_X, eval_C] at hr
          rcases resThree_three_cases r with rfl | rfl | rfl <;>
            simp only [zero_pow (by norm_num : 3 ≠ 0), one_pow,
              show (-1 : ResThree) ^ 3 = -1 by ring, sub_self, zero_sub, neg_eq_zero] at hr <;>
            exact hdne hr
        obtain ⟨P₀⟩ := hne_emp
        have hP₀_max : P₀.1.IsMaximal := by
          have hne_bot : P₀.1 ≠ ⊥ := fun h0 => v.ne_bot (by
            have := P₀.2.2.over
            rw [h0, Ideal.under_def,
              Ideal.comap_bot_of_injective (algebraMap O (𝓞 (UnramCubicField c hc)))
                (algebraMap_O_OL_inj hc)] at this
            exact this)
          exact P₀.2.1.isMaximal hne_bot
        have hlo₀ : P₀.1.LiesOver (Ideal.span ({1 - ω} : Set O)) := hvω ▸ P₀.2.2
        have hω_max : (Ideal.span ({1 - ω} : Set O)).IsMaximal := isMaximal_one_sub_ω
        let : Field (𝓞 (UnramCubicField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
        have hf_eq : P₀.1.inertiaDeg O =
            Module.finrank ResThree (𝓞 (UnramCubicField c hc) ⧸ P₀.1) :=
          Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({1 - ω} : Set O)) P₀.1
        have hf_ge3 : 3 ≤ P₀.1.inertiaDeg O := by
          rw [hf_eq]
          set z : 𝓞 (UnramCubicField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (unramBeta c hc)
          have hpolyP : z ^ 3 - z - algebraMap ResThree (𝓞 (UnramCubicField c hc) ⧸ P₀.1)
              (mk3 (unramQuot hc)) = 0 := by
            have hrel := congrArg (Ideal.Quotient.mk P₀.1) (unramBeta_poly_eq c hc)
            have hA0 : Ideal.Quotient.mk P₀.1
                (algebraMap O (𝓞 (UnramCubicField c hc)) (ω ^ 2 * (1 - ω))) = 0 := by
              change algebraMap ResThree (𝓞 (UnramCubicField c hc) ⧸ P₀.1)
                (mk3 (ω ^ 2 * (1 - ω))) = 0
              rw [map_mul, (resThree_eq_zero_iff _).mpr dvd_rfl, mul_zero, map_zero]
            have hB1 : Ideal.Quotient.mk P₀.1
                (algebraMap O (𝓞 (UnramCubicField c hc)) (ω ^ 2)) = 1 := by
              change algebraMap ResThree (𝓞 (UnramCubicField c hc) ⧸ P₀.1) (mk3 (ω ^ 2)) = 1
              rw [map_pow, resThree_ω, one_pow, map_one]
            rw [map_sub, map_sub, map_pow, map_mul (Ideal.Quotient.mk P₀.1),
              map_mul (Ideal.Quotient.mk P₀.1), hA0, zero_mul, sub_zero, hB1, one_mul] at hrel
            exact sub_eq_zero.mpr hrel
          have haeval : aeval z f3 = 0 := by
            simp only [f3, map_sub, map_pow, aeval_X, aeval_C]
            exact hpolyP
          have hint_z : IsIntegral ResThree z := ⟨f3, hf3_mon, by simpa [aeval_def] using haeval⟩
          have hmin_eq : minpoly ResThree z = f3 :=
            (minpoly.eq_of_irreducible_of_monic hf3_irr haeval hf3_mon).symm
          let hpb := IntermediateField.adjoin.powerBasis hint_z
          have hdim_adjoin :
              Module.finrank ResThree (IntermediateField.adjoin ResThree {z}) = 3 := by
            rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq, hf3_deg]
          have hle : Module.finrank ResThree (IntermediateField.adjoin ResThree {z}) ≤
              Module.finrank ResThree (𝓞 (UnramCubicField c hc) ⧸ P₀.1) :=
            Submodule.finrank_le (IntermediateField.adjoin ResThree {z}).toSubalgebra.toSubmodule
          omega
        have hcard1 : Finset.univ = ({P₀} : Finset _) := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          by_contra hne
          have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({P, P₀} : Finset _))
            (f := fun Q : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)) =>
              Q.1.ramificationIdx O * Q.1.inertiaDeg O)
          rw [Finset.sum_pair hne] at hle
          have h1 : 1 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O :=
            Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
          have h2 : 3 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
            nlinarith [(hpos_ef P₀).1, hf_ge3]
          omega
        have hf3 : P₀.1.inertiaDeg O = 3 := by
          rw [hcard1, Finset.sum_singleton] at hsum_ef
          nlinarith [(hpos_ef P₀).1, hf_ge3]
        rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf3, natCast_pow_cpow]
        rcases cubicJacobi_one_sub_ω_unramNorm_mem hc with h1 | hζ | hζ2
        · exact absurd h1 hχne1
        · rw [hζ, ← one_sub_cube_factor]
        · rw [hζ2, show (ζ₃ ^ 2) ^ 2 = ζ₃ by
            calc (ζ₃ ^ 2) ^ 2 = ζ₃ ^ 3 * ζ₃ := by ring
              _ = ζ₃ := by rw [isPrimitiveRoot_ζ₃.pow_eq_one, one_mul]]
          have := one_sub_cube_factor ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
          linear_combination -this
    · -- CASE 3: Unramified prime `q ∤ 3 * c` (`q` not associated to `1 - ω`, `q ∤ c`)
      set q₀ := primPart q
      have hq₀ : IsPrimaryPrime q₀ := primPart_isPrimaryPrime hq hqω
      have hq₀_span : v.asIdeal = Ideal.span ({q₀} : Set O) := by
        rw [hvq]
        exact Ideal.span_singleton_eq_span_singleton.mpr (primPart_associated q).symm
      have hq₀c : ¬ q₀ ∣ c := fun h => hqc ((primPart_associated q).symm.dvd.trans h)
      have hq₀3c : ¬ q₀ ∣ 3 * c := fun h => by
        rcases hq₀.1.dvd_or_dvd h with h3 | hc'
        · have h3eq : (3 : O) = (1 - ω) ^ 2 * (-ω ^ 2) := by
            have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
            rw [hsq]; linear_combination -3 * ω_cube
          rw [h3eq] at h3
          rcases hq₀.1.dvd_or_dvd h3 with hω2 | hu
          · obtain ⟨u, hu⟩ := hq₀.1.dvd_of_dvd_pow hω2
            rcases prime_one_sub_ω.irreducible.isUnit_or_isUnit hu with h1 | h2
            · exact hq₀.1.not_isUnit h1
            · exact hq₀.2.2 ⟨h2.unit, hu.symm⟩
          · have hu' : IsUnit (-ω ^ 2 : O) := by
              rw [isUnit_iff_N_eq_one, N_neg, sq, N_mul]
              have hNω : N ω = 1 :=
                (isUnit_iff_N_eq_one ω).mp
                  ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩
              rw [hNω]
            exact hq₀.1.not_isUnit (isUnit_of_dvd_unit hu hu')
        · exact hq₀c hc'
      have hχ1 : idealChar (cubicHeckeCharPrim c hc) v.asIdeal = cubicRes c q₀ := by
        rw [hq₀_span]; exact idealChar_cubicHeckeCharPrim_span_primPrime hc hq₀
      have hχ2 : idealChar (cubicHeckeCharPrimSq c hc) v.asIdeal = cubicRes c q₀ ^ 2 := by
        rw [hq₀_span]; exact idealChar_cubicHeckeCharPrimSq_span_primPrime hc hq₀
      rw [hχ1, hχ2]
      by_cases hres1 : cubicRes c q₀ = 1
      · -- SUBCASE 3A: Split completely (`cubicRes c q₀ = 1`)
        have : Fact (IsPrimaryPrime q₀) := ⟨hq₀⟩
        obtain ⟨r₀, hr₀⟩ := exists_cube_root_mod hq₀ hq₀c hres1
        have hr₀_ne : red q₀ r₀ ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num)] at hr₀
          exact hq₀c (red_eq_zero_iff.mp hr₀.symm)
        let rootOf : Fin 3 → Res q₀ := fun j => red q₀ r₀ * red q₀ ω ^ (j : ℕ)
        have hroot3 : ∀ j : Fin 3, rootOf j ^ 3 = red q₀ c := fun j => by
          dsimp only [rootOf]
          rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 3, pow_mul, red_ω_cube, one_pow, mul_one, hr₀]
        let toP : Fin 3 → v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)) := fun j =>
          ⟨RingHom.ker (splitHomPrime hc hq₀ hq₀3c (hroot3 j)), by
            rw [hq₀_span]
            exact ker_splitHomPrime_mem_primesOver hc hq₀ hq₀3c (hroot3 j)⟩
        have htoP_inj : Function.Injective toP := by
          intro i j hij
          have hker : RingHom.ker (splitHomPrime hc hq₀ hq₀3c (hroot3 i)) =
              RingHom.ker (splitHomPrime hc hq₀ hq₀3c (hroot3 j)) := congrArg Subtype.val hij
          obtain ⟨rj, hrj⟩ := Ideal.Quotient.mk_surjective (rootOf j)
          have hmem_j : unramAlpha c hc - algebraMap O (𝓞 (UnramCubicField c hc)) rj ∈
              RingHom.ker (splitHomPrime hc hq₀ hq₀3c (hroot3 j)) := by
            rw [RingHom.mem_ker, map_sub, splitHomPrime_alpha, splitHomPrime_algebraMap,
              hrj, sub_self]
          rw [← hker, RingHom.mem_ker, map_sub, splitHomPrime_alpha, splitHomPrime_algebraMap,
            hrj, sub_eq_zero] at hmem_j
          have hωeq : red q₀ ω ^ (i : ℕ) = red q₀ ω ^ (j : ℕ) := mul_left_cancel₀ hr₀_ne hmem_j
          have hζeq : ζ₃ ^ (i : ℕ) = ζ₃ ^ (j : ℕ) := (red_ω_pow_eq_iff hq₀.1 hq₀.2.2).mp hωeq
          have hordζ : orderOf ζ₃ = 3 := isPrimitiveRoot_ζ₃.eq_orderOf.symm
          have hfin : IsOfFinOrder ζ₃ :=
            isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, isPrimitiveRoot_ζ₃.pow_eq_one⟩
          have hmod : (i : ℕ) ≡ (j : ℕ) [MOD orderOf ζ₃] := hfin.pow_eq_pow_iff_modEq.mp hζeq
          rw [hordζ] at hmod
          ext; rw [Nat.ModEq] at hmod; have hi := i.2; have hj := j.2; omega
        have hcard_ge3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) := by
          simpa using Fintype.card_le_of_injective toP htoP_inj
        have hcard_le3 : Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) ≤ 3 := by
          calc Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)))
              = ∑ _P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)), 1 := by simp
            _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
                  P.1.ramificationIdx O * P.1.inertiaDeg O :=
                Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
            _ = 3 := hsum_ef
        have hcard3 : Fintype.card (v.asIdeal.primesOver (𝓞 (UnramCubicField c hc))) = 3 := by
          omega
        have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
            P.1.inertiaDeg O = 1 := fun P => by
          by_contra hne1
          have hge2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
          have hgt : 3 < ∑ Q : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
              Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
            have hP2 : 2 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by
              nlinarith [(hpos_ef P).1, hge2]
            have hrest : (Finset.univ.erase P).card ≤
                ∑ Q ∈ Finset.univ.erase P, Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
              rw [Finset.card_eq_sum_ones]
              exact Finset.sum_le_sum fun Q _ => Nat.mul_pos (hpos_ef Q).1 (hpos_ef Q).2
            have herase : (Finset.univ.erase P).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ P), Finset.card_univ, hcard3]
            omega
          omega
        have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
            (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
            (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 3 := by
          have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)),
              (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)) = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
            fun P => by rw [hnorm_P P, hall1 P, pow_one]
          simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard3]
        rw [hprod_eq, hres1]
        ring
      · -- SUBCASE 3B: Inert (`cubicRes c q₀ ∈ {ζ₃, ζ₃²}`)
        have : Fact (IsPrimaryPrime q₀) := ⟨hq₀⟩
        have hno : ∀ r : Res q₀, r ^ 3 ≠ red q₀ c := no_cube_root_mod hq₀ hq₀c hres1
        have hirr : Irreducible (X ^ 3 - C (red q₀ c) : (Res q₀)[X]) :=
          irreducible_X_cube_sub_C_of_no_root hno
        obtain ⟨P₀⟩ := hne_emp
        have hP₀_max : P₀.1.IsMaximal := by
          have hne_bot : P₀.1 ≠ ⊥ := fun h0 => v.ne_bot (by
            have := P₀.2.2.over
            rw [h0, Ideal.under_def,
              Ideal.comap_bot_of_injective (algebraMap O (𝓞 (UnramCubicField c hc)))
                (algebraMap_O_OL_inj hc)] at this
            exact this)
          exact P₀.2.1.isMaximal hne_bot
        have hlo₀ : P₀.1.LiesOver (Ideal.span ({q₀} : Set O)) := hq₀_span ▸ P₀.2.2
        have hq₀_max : (Ideal.span ({q₀} : Set O)).IsMaximal := isMaximal_span hq₀.1
        let : Field (𝓞 (UnramCubicField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
        have hf_eq : P₀.1.inertiaDeg O =
            Module.finrank (Res q₀) (𝓞 (UnramCubicField c hc) ⧸ P₀.1) :=
          Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({q₀} : Set O)) P₀.1
        have hf_ge3 : 3 ≤ P₀.1.inertiaDeg O := by
          rw [hf_eq]
          set z : 𝓞 (UnramCubicField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (unramAlpha c hc)
          have hz3 : z ^ 3 = algebraMap (Res q₀) (𝓞 (UnramCubicField c hc) ⧸ P₀.1) (red q₀ c) := by
            have h1 : z ^ 3 = Ideal.Quotient.mk P₀.1 (unramAlpha c hc ^ 3) := (map_pow _ _ 3).symm
            rw [h1, unramAlpha_cube]
            rfl
          have haeval : aeval z (X ^ 3 - C (red q₀ c) : (Res q₀)[X]) = 0 := by
            simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
            exact hz3
          have hint_z : IsIntegral (Res q₀) z :=
            ⟨X ^ 3 - C (red q₀ c), monic_X_pow_sub_C _ (by norm_num), by
              simpa [aeval_def] using haeval⟩
          have hmin_eq : minpoly (Res q₀) z = X ^ 3 - C (red q₀ c) :=
            (minpoly.eq_of_irreducible_of_monic hirr haeval
              (monic_X_pow_sub_C _ (by norm_num))).symm
          let hpb := IntermediateField.adjoin.powerBasis hint_z
          have hdim_adjoin :
              Module.finrank (Res q₀) (IntermediateField.adjoin (Res q₀) {z}) = 3 := by
            rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq,
              natDegree_X_pow_sub_C]
          have hle : Module.finrank (Res q₀) (IntermediateField.adjoin (Res q₀) {z}) ≤
              Module.finrank (Res q₀) (𝓞 (UnramCubicField c hc) ⧸ P₀.1) :=
            Submodule.finrank_le (IntermediateField.adjoin (Res q₀) {z}).toSubalgebra.toSubmodule
          omega
        have hcard1 : Finset.univ = ({P₀} : Finset _) := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          by_contra hne
          have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({P, P₀} : Finset _))
            (f := fun Q : v.asIdeal.primesOver (𝓞 (UnramCubicField c hc)) =>
              Q.1.ramificationIdx O * Q.1.inertiaDeg O)
          rw [Finset.sum_pair hne] at hle
          have h1 : 1 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O :=
            Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
          have h2 : 3 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
            nlinarith [(hpos_ef P₀).1, hf_ge3]
          omega
        have hf3 : P₀.1.inertiaDeg O = 3 := by
          rw [hcard1, Finset.sum_singleton] at hsum_ef
          nlinarith [(hpos_ef P₀).1, hf_ge3]
        rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf3, natCast_pow_cpow]
        have hmem := cubicRes_mem hq₀.1 hq₀.2.2 c
        have hne0 : cubicRes c q₀ ≠ 0 := by rwa [Ne, cubicRes_eq_zero_iff]
        rcases hmem with h0 | h1 | hζ | hζ2
        · exact absurd h0 hne0
        · exact absurd h1 hres1
        · rw [hζ, ← one_sub_cube_factor]
        · rw [hζ2, show (ζ₃ ^ 2) ^ 2 = ζ₃ by
            calc (ζ₃ ^ 2) ^ 2 = ζ₃ ^ 3 * ζ₃ := by ring
              _ = ζ₃ := by rw [isPrimitiveRoot_ζ₃.pow_eq_one, one_mul]]
          have := one_sub_cube_factor ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
          linear_combination -this

end LocalSplitting

/-! ### Section 6: Master Factorization, Unified All-Squarefree Cubic Theorem & Examples -/

private lemma isInducedBy_trans {χ₁ χ₂ χ₃ : Character}
    (h12 : IsInducedBy χ₁ χ₂) (h23 : IsInducedBy χ₂ χ₃) : IsInducedBy χ₁ χ₃ := by
  rcases h12 with ⟨S₁, h10, h11⟩
  rcases h23 with ⟨S₂, h20, h21⟩
  refine ⟨S₁ ∪ S₂, fun v hv => ?_, fun v hv => ?_⟩
  · rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact h10 v hv1
    · by_cases hv1 : v ∈ S₁
      · exact h10 v hv1
      · rw [h11 v hv1, h20 v hv2]
  · have hv1 : v ∉ S₁ := fun h => hv (Finset.mem_union_left S₂ h)
    have hv2 : v ∉ S₂ := fun h => hv (Finset.mem_union_right S₁ h)
    rw [h11 v hv1, h21 v hv2]

/-- **Unramified-at-3 Dedekind zeta factorization**:
`ζ_{ℚ(ω, c^{1/3})}(s) = ζ_{ℚ(ω)}(s) · L(cubicHeckeCharPrim c, s) · L(cubicHeckeCharPrimSq c, s)`. -/
def hasDedekindFactorization_cubicHeckeCharPrim (c : O) (hc : IsUnramifiedCubicConductor c)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeCharPrim c hc)) :
    HasDedekindFactorization χ (UnramCubicField c hc) :=
  hasDedekindFactorization_of_local_euler_over_K (UnramCubicField c hc) 3
    ![trivCharacter, cubicHeckeCharPrim c hc, cubicHeckeCharPrimSq c hc]
    ⟨1, hind⟩ (fun v s _ => local_euler_factor_cubicKummer_unramified hc v s)

/-- **Unramified-at-3 ERH nonvanishing theorem** for `cubicHeckeCharPrim c` and every imprimitive
character induced by it (including `cubicHeckeChar c` of modulus `9 * c`!). -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeCharPrim
    (c : O) (hc : IsUnramifiedCubicConductor c)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeCharPrim c hc))
    (hERH : ERH.ExtendedRiemannHypothesis (UnramCubicField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_cubicHeckeCharPrim c hc hind) hERH hs hs1

/-- Direct corollary for the modulus-`9c` character `cubicHeckeChar c` when `c` is unramified at
`3`. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeChar_unram
    (c : O) (hc : IsUnramifiedCubicConductor c)
    (hERH : ERH.ExtendedRiemannHypothesis (UnramCubicField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (cubicHeckeChar c hc.1) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_cubicHeckeCharPrim c hc
    (isInducedBy_cubicHeckeChar_cubicHeckeCharPrim hc) hERH hs hs1

/-- **Complete All-Squarefree Cubic ERH Theorem** (ZERO congruence restriction at `3`!):
for EVERY squarefree non-cube Eisenstein integer `c : O`, verbatim ERH for `K(c^{1/3})` implies
`LFunction (cubicHeckeChar c hc.1) s ≠ 0` (and every character induced by it) on all of
`{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`! -/
theorem LFunction_ne_zero_of_ERH_all_squarefree_cubic
    (c : O) (hc : IsSquarefreeNonCube c)
    (hERH : ∀ (L : Type) [Field L] [NumberField L],
      ERH.ExtendedRiemannHypothesis L)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeChar c hc.1))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  rcases (isSquarefreeNonCube_iff_ramified_or_unramified c).mp hc with hram | hunram
  · exact LFunction_ne_zero_of_ERH_cubicHeckeChar c hram hind
      (hERH (CubicKummerField c hram)) hs hs1
  · have hind' : IsInducedBy χ (cubicHeckeCharPrim c hunram) :=
      isInducedBy_trans hind (isInducedBy_cubicHeckeChar_cubicHeckeCharPrim hunram)
    exact LFunction_ne_zero_of_ERH_cubicHeckeCharPrim c hunram hind'
      (hERH (UnramCubicField c hunram)) hs hs1

/-! ### Certified Prime Examples: `7 + 3ω` (`N = 37`, inert) & `-8 - 9ω` (`N = 73`, split) -/

private lemma prime_of_prime_N {z : O} (hp : Nat.Prime (N z)) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [isUnit_iff_N_eq_one]; exact hp.ne_one, fun u v huv => ?_⟩
  have hN : N z = N u * N v := by rw [huv, N_mul]
  rcases (Nat.dvd_prime hp).mp ⟨N v, hN⟩ with h1 | h2
  · exact Or.inl ((isUnit_iff_N_eq_one u).mpr h1)
  · right; rw [isUnit_iff_N_eq_one]; rw [h2] at hN; nlinarith [hp.pos]

private lemma squarefree_of_prime {z : O} (hz : Prime z) :
    ∀ π : O, Prime π → π ∣ z → ¬ π ^ 2 ∣ z := fun π hπ hdvd hsq => by
  have hN := N_dvd_of_dvd hsq
  have hNgt : 1 < N π := by
    have hpos := N_pos hπ.ne_zero
    have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
    omega
  obtain ⟨u, hu⟩ := hdvd
  rcases hz.irreducible.isUnit_or_isUnit hu with hπu | huu
  · exact hπ.not_isUnit hπu
  · have hNeq : N z = N π := by
      have := congrArg N hu
      rw [N_mul, (isUnit_iff_N_eq_one u).mp huu, mul_one] at this
      exact this
    rw [sq, N_mul, hNeq] at hN
    have hle := Nat.le_of_dvd (by omega) hN
    nlinarith

/-- Certified unramified-at-3 prime conductor `c = 7 + 3ω` (`N = 37`, inert at `1 - ω`). -/
theorem isUnramifiedCubicConductor_seven_add_three_ω :
    IsUnramifiedCubicConductor (coordinateElement 7 3) := by
  have hN37 : N (coordinateElement 7 3) = 37 := by rw [N_coordinateElement]; norm_num
  have hp : Prime (coordinateElement 7 3) := prime_of_prime_N (by rw [hN37]; norm_num)
  refine ⟨hp.ne_zero, squarefree_of_prime hp, hp.not_isUnit, Or.inl ?_⟩
  refine ⟨ω, ?_⟩
  have hsub : coordinateElement 7 3 - 1 = coordinateElement 6 3 := by
    rw [show (1 : O) = coordinateElement 1 0 by simp [coordinateElement], coordinateElement_sub]
    exact congrArg₂ coordinateElement (by norm_num) (by norm_num)
  rw [hsub, one_sub_ω_cube_eq,
    show ω = coordinateElement 0 1 by simp [coordinateElement, omega_eq_ω],
    coordinateElement_mul]
  exact congrArg₂ coordinateElement (by norm_num) (by norm_num)

/-- Certified unramified-at-3 prime conductor `c = -8 - 9ω` (`N = 73`, splits completely at
`1 - ω` since `9 ∣ c - 1`). -/
theorem isUnramifiedCubicConductor_neg_eight_sub_nine_ω :
    IsUnramifiedCubicConductor (coordinateElement (-8) (-9)) := by
  have hN73 : N (coordinateElement (-8) (-9)) = 73 := by rw [N_coordinateElement]; norm_num
  have hp : Prime (coordinateElement (-8) (-9)) := prime_of_prime_N (by rw [hN73]; norm_num)
  refine ⟨hp.ne_zero, squarefree_of_prime hp, hp.not_isUnit, Or.inl ?_⟩
  refine ⟨1 - ω, ?_⟩
  have hsub : coordinateElement (-8) (-9) - 1 = coordinateElement (-9) (-9) := by
    rw [show (1 : O) = coordinateElement 1 0 by simp [coordinateElement], coordinateElement_sub]
    exact congrArg₂ coordinateElement (by norm_num) (by norm_num)
  rw [hsub, one_sub_ω_cube_eq,
    show (1 - ω : O) = coordinateElement 1 (-1) by
      simp [coordinateElement, omega_eq_ω, sub_eq_add_neg],
    coordinateElement_mul]
  exact congrArg₂ coordinateElement (by norm_num) (by norm_num)

end

end HeckeOnERH.CubicUnramifiedERH

