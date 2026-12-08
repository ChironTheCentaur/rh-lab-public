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
import HeckeOnERH.CubicKummerERH

/-!
# Unramified-at-3 Cubic Kummer Conductors and ERH Nonvanishing for ALL Squarefree Conductors

Extends `HeckeOnERH.CubicKummerERH` (which treats `IsRamifiedCubicConductor c`) to the remaining
squarefree conductors `c : O` with `(1 - ω) ∤ c` and `c ≡ ±1 (mod (1 - ω)³)`, and combines both
families into a single theorem for **every squarefree non-cube `c : O`**.

1. **Conductors**: `IsSquarefreeCubicConductor c` (squarefree, `c ≠ 0`, `c` not a cube, i.e.
   `c ≠ ±1`) splits as `IsRamifiedCubicConductor c ∨ IsUnramifiedCubicConductor c`
   (`isRamified_or_isUnramified`). The field `SqfreeKummerField c hc` is
   `AdjoinRoot (X^3 - C (c : K))`, definitionally the field `CubicKummerField` of the ramified file.
2. **The primitive character `cubicHeckeCharUnram c` of modulus `c`**: `α ↦ (α / c)₃`.
   `cubicHeckeChar c` has modulus `9 * c`, so its value at `v = (1 - ω)` is `0`; when `(1 - ω)` is
   unramified in `L = K(c^{1/3})`, the Euler factor of `ζ_L` at `v` is NOT matched by
   `ζ_K · L(χ_c) · L(χ_c²)` with that imprimitive `χ_c`. The modulus-`c` character fixes this:
   it is trivial on units (`N (primPart c) ≡ 1 (mod 9)`), takes the value `cubicRes c q` at every
   primary prime `q ∤ 3c` (cubic reciprocity), and the value `(1 - ω / c)₃ ∈ {1, ζ₃, ζ₃²}` at
   `v = (1 - ω)` (supplementary law). `cubicHeckeChar c` is induced by it.
3. **Exact splitting law at `v = (1 - ω)`**: write `c = ± c₀` with `c₀ = primPart c`,
   `c₀ - 1 = (1 - ω)³ t`. Then `y = (±α - 1) / (1 - ω)` is integral with
   `y³ = ω²(1 - ω) y² + ω² y + t`, so `y` reduces to a root of `Y³ - Y - t̄` over `𝔽₃`.
   - `(1 - ω) ∣ t` (`c ≡ ±1 (mod 9)`): every prime above `v` contains some `y - a`, and the Kummer
     automorphism `α ↦ ω α` maps `y ↦ ω y - 1`; three distinct primes above `v` result (`g = 3`).
   - `(1 - ω) ∤ t`: `Y³ - Y - t̄` is irreducible over `𝔽₃` (Artin–Schreier), so `f = 3`.
   In both cases this matches `(1 - ω / c)₃ = 1` resp. `∈ {ζ₃, ζ₃²}`.
4. **Master theorems**:
   - `hasDedekindFactorization_cubicHeckeChar_unramified` and
     `LFunction_ne_zero_of_ERH_cubicHeckeChar_unramified` for every unramified conductor;
   - `hasDedekindFactorization_cubicHeckeChar_all_squarefree` and
     `LFunction_ne_zero_of_ERH_cubicHeckeChar_all_squarefree`: for EVERY squarefree non-cube
     `c : O` and every `χ` induced by `cubicHeckeChar c`, verbatim
     `ERH.ExtendedRiemannHypothesis (SqfreeKummerField c hc)` implies
     `LFunction χ s ≠ 0` for all `1 / 2 < s.re`, `s ≠ 1`.
   - Certified examples: `c = 10` (split at `1 - ω`) and `c = 4 - 3ω` (inert at `1 - ω`).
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

/-! ### Section 1: Squarefree and unramified cubic conductors -/

/-- A squarefree nonzero `c : O` that is not a cube (for squarefree `c` this means `c ≠ ±1`), so
that `X ^ 3 - C (c : K)` is irreducible over `K`. -/
def IsSquarefreeCubicConductor (c : O) : Prop :=
  c ≠ 0 ∧ (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧ ¬ ∃ x : O, x ^ 3 = c

/-- A squarefree non-unit `c : O` with `(1 - ω) ∤ c` and `c ≡ ±1 (mod (1 - ω)³)`: the prime
`(1 - ω)` above `3` is unramified in `K(c^{1/3})`. -/
def IsUnramifiedCubicConductor (c : O) : Prop :=
  c ≠ 0 ∧ (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧ ¬ (1 - ω) ∣ c ∧
    ((1 - ω) ^ 3 ∣ c - 1 ∨ (1 - ω) ^ 3 ∣ c + 1) ∧ ¬ IsUnit c

/-- A squarefree non-unit of `O` is not a cube. -/
theorem not_isCube_of_squarefree_of_not_isUnit {c : O} (hc0 : c ≠ 0)
    (hsq : ∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) (hu : ¬ IsUnit c) :
    ¬ ∃ x : O, x ^ 3 = c := by
  rintro ⟨x, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hc0 (by ring)
  have hxu : ¬ IsUnit x := fun h => hu (h.pow 3)
  obtain ⟨π, hπ, hπx⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
  exact hsq π hπ.prime (dvd_pow hπx (by norm_num))
    ((pow_dvd_pow_of_dvd hπx 2).trans (pow_dvd_pow x (by norm_num)))

theorem IsUnramifiedCubicConductor.toSquarefree {c : O} (hc : IsUnramifiedCubicConductor c) :
    IsSquarefreeCubicConductor c :=
  ⟨hc.1, hc.2.1, not_isCube_of_squarefree_of_not_isUnit hc.1 hc.2.1 hc.2.2.2.2⟩

theorem isSquarefreeCubicConductor_of_isRamified {c : O} (hc : IsRamifiedCubicConductor c) :
    IsSquarefreeCubicConductor c :=
  ⟨hc.1, hc.2.1, not_isCube_of_isRamifiedCubicConductor hc⟩

private lemma one_sub_ω_sq_eq_neg_three_mul : (1 - ω) ^ 2 = -3 * ω := by
  linear_combination ω_sq_add_ω_add_one

private lemma three_eq_one_sub_ω_sq_mul : (3 : O) = (1 - ω) ^ 2 * (-ω ^ 2) := by
  rw [one_sub_ω_sq_eq_neg_three_mul]
  linear_combination -3 * ω_cube

private lemma one_sub_ω_sq_dvd_three : (1 - ω) ^ 2 ∣ (3 : O) :=
  ⟨-ω ^ 2, three_eq_one_sub_ω_sq_mul⟩

private lemma isUnit_ω : IsUnit ω :=
  ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩

private lemma three_dvd_of_one_sub_ω_sq_dvd {x : O} (h : (1 - ω) ^ 2 ∣ x) : (3 : O) ∣ x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-ω * k, by rw [hk, one_sub_ω_sq_eq_neg_three_mul]; ring⟩

private lemma three_dvd_of_one_sub_ω_cube_dvd {x : O} (h : (1 - ω) ^ 3 ∣ x) : (3 : O) ∣ x :=
  three_dvd_of_one_sub_ω_sq_dvd ((pow_dvd_pow (1 - ω) (by norm_num : 2 ≤ 3)).trans h)

/-- Every squarefree non-cube conductor is ramified or unramified at `(1 - ω)`. -/
theorem isRamified_or_isUnramified {c : O} (hc : IsSquarefreeCubicConductor c) :
    IsRamifiedCubicConductor c ∨ IsUnramifiedCubicConductor c := by
  by_cases hω : (1 - ω) ∣ c
  · exact Or.inl ⟨hc.1, hc.2.1, Or.inl hω⟩
  by_cases h3 : (1 - ω) ^ 3 ∣ c - 1 ∨ (1 - ω) ^ 3 ∣ c + 1
  · refine Or.inr ⟨hc.1, hc.2.1, hω, h3, fun hu => hc.2.2 ?_⟩
    rcases h3 with h | h
    · have hd : (3 : O) ∣ ((-hu.unit : Oˣ) : O) + 1 := by
        rw [Units.val_neg, IsUnit.unit_spec, show -c + 1 = -(c - 1) by ring]
        exact dvd_neg.mpr (three_dvd_of_one_sub_ω_cube_dvd h)
      have h1 := unit_eq_neg_one_of_three_dvd _ hd
      rw [Units.val_neg, IsUnit.unit_spec, neg_inj] at h1
      exact ⟨1, by rw [h1]; ring⟩
    · have hd : (3 : O) ∣ (hu.unit : O) + 1 := by
        rw [IsUnit.unit_spec]
        exact three_dvd_of_one_sub_ω_cube_dvd h
      have h1 := unit_eq_neg_one_of_three_dvd _ hd
      rw [IsUnit.unit_spec] at h1
      exact ⟨-1, by rw [h1]; ring⟩
  · exact Or.inl ⟨hc.1, hc.2.1, Or.inr (not_or.mp h3)⟩

theorem isUnramified_of_not_isRamified {c : O} (hc : IsSquarefreeCubicConductor c)
    (hr : ¬ IsRamifiedCubicConductor c) : IsUnramifiedCubicConductor c :=
  (isRamified_or_isUnramified hc).resolve_left hr

private lemma one_sub_ω_mod_three_cases (x : O) :
    (1 - ω) ∣ x ∨ (1 - ω) ∣ x - 1 ∨ (1 - ω) ∣ x + 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective x
  rw [coordEquiv_apply]
  have h1 : coordinateElement a b - 1 = coordinateElement (a - 1) b := by
    have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
    rw [this, coordinateElement_sub, sub_zero]
  have h2 : coordinateElement a b + 1 = coordinateElement (a + 1) b := by
    have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
    rw [this, coordinateElement_add, add_zero]
  rw [h1, h2, one_sub_ω_dvd_coordinateElement_iff, one_sub_ω_dvd_coordinateElement_iff,
    one_sub_ω_dvd_coordinateElement_iff]
  have hm : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  rcases hm with h | h | h
  · exact Or.inl (Int.dvd_of_emod_eq_zero h)
  · exact Or.inr (Or.inl (Int.dvd_of_emod_eq_zero (by omega)))
  · exact Or.inr (Or.inr (Int.dvd_of_emod_eq_zero (by omega)))

/-! ### Section 2: The Kummer field `K(c^{1/3})` of a squarefree non-cube conductor -/

/-- `cubicPoly c` is irreducible over `K = ℚ(ω)` for every squarefree non-cube conductor `c`. -/
theorem irreducible_cubicPoly_of_squarefree {c : O} (hc : IsSquarefreeCubicConductor c) :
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
  exact hc.2.2 ⟨x, hx3⟩

/-- The cubic Kummer number field `L = ℚ(ω, c^{1/3}) = AdjoinRoot (X^3 - C (c : K))`. -/
def SqfreeKummerField (c : O) (_hc : IsSquarefreeCubicConductor c) : Type :=
  AdjoinRoot (cubicPoly c)

section SFFieldInstances

variable (c : O) (hc : IsSquarefreeCubicConductor c)

instance instFieldSqfreeKummerField : Field (SqfreeKummerField c hc) :=
  let : Fact (Irreducible (cubicPoly c)) := ⟨irreducible_cubicPoly_of_squarefree hc⟩
  inferInstanceAs (Field (AdjoinRoot (cubicPoly c)))

instance instAlgebraKSqfreeKummerField : Algebra K (SqfreeKummerField c hc) :=
  inferInstanceAs (Algebra K (AdjoinRoot (cubicPoly c)))

instance instCharZeroSqfreeKummerField : CharZero (SqfreeKummerField c hc) :=
  charZero_of_injective_algebraMap (algebraMap K (SqfreeKummerField c hc)).injective

instance instIsScalarTowerQKSqfreeKummerField :
    IsScalarTower ℚ K (SqfreeKummerField c hc) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (SqfreeKummerField c hc))
      ((algebraMap K (SqfreeKummerField c hc)).comp (algebraMap ℚ K))) q

/-- Power basis `1, α, α²` of `SqfreeKummerField c hc` over `K`. -/
def sfPowerBasis : PowerBasis K (SqfreeKummerField c hc) :=
  AdjoinRoot.powerBasis (cubicPoly_ne_zero c)

lemma sfPowerBasis_dim : (sfPowerBasis c hc).dim = 3 := by
  simp [sfPowerBasis, AdjoinRoot.powerBasis_dim, cubicPoly_natDegree]

instance instFiniteDimensionalKSqfreeKummerField :
    FiniteDimensional K (SqfreeKummerField c hc) :=
  (sfPowerBasis c hc).finite

instance instNumberFieldSqfreeKummerField : NumberField (SqfreeKummerField c hc) where
  to_charZero := instCharZeroSqfreeKummerField c hc
  to_finiteDimensional := Module.Finite.trans K (SqfreeKummerField c hc)

lemma finrank_K_sqfreeKummerField : Module.finrank K (SqfreeKummerField c hc) = 3 := by
  rw [(sfPowerBasis c hc).finrank, sfPowerBasis_dim]

lemma finrank_rat_sqfreeKummerField : Module.finrank ℚ (SqfreeKummerField c hc) = 6 := by
  have hK : Module.finrank ℚ K = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [hfr, Nat.totient_prime Nat.prime_three]
  rw [← Module.finrank_mul_finrank ℚ K (SqfreeKummerField c hc), hK,
    finrank_K_sqfreeKummerField c hc]

lemma finrank_O_ringOfIntegers_sqfreeKummerField :
    Module.finrank O (𝓞 (SqfreeKummerField c hc)) = 3 := by
  have hfin : Module.Finite O (𝓞 (SqfreeKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (SqfreeKummerField c hc))
  have hfree : Module.Free O (𝓞 (SqfreeKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  have h6 : Module.finrank ℤ (𝓞 (SqfreeKummerField c hc)) = 6 := by
    rw [NumberField.RingOfIntegers.rank, finrank_rat_sqfreeKummerField c hc]
  have hmul : Module.finrank ℤ O * Module.finrank O (𝓞 (SqfreeKummerField c hc)) =
      Module.finrank ℤ (𝓞 (SqfreeKummerField c hc)) :=
    Module.finrank_mul_finrank ℤ O (𝓞 (SqfreeKummerField c hc))
  rw [h2, h6] at hmul
  omega

/-- The root `α = c^{1/3}` in `SqfreeKummerField c hc`. -/
def sfRootL : SqfreeKummerField c hc := AdjoinRoot.root (cubicPoly c)

lemma sfRootL_cube : sfRootL c hc ^ 3 = algebraMap K (SqfreeKummerField c hc) (c : K) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (cubicPoly c)) (AdjoinRoot.root (cubicPoly c))
      (X ^ 3 - C (c : K)) = 0 := AdjoinRoot.eval₂_root (cubicPoly c)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `α = c^{1/3}` as an element of the ring of integers `𝓞 (SqfreeKummerField c hc)`. -/
def sfRoot : 𝓞 (SqfreeKummerField c hc) :=
  ⟨sfRootL c hc, by
    have hint_O : IsIntegral O (sfRootL c hc) := by
      refine ⟨X ^ 3 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact sfRootL_cube c hc
    exact isIntegral_trans (A := O) (sfRootL c hc) hint_O⟩

lemma sfRoot_coe : (sfRoot c hc : SqfreeKummerField c hc) = sfRootL c hc := rfl

lemma sfRoot_cube :
    sfRoot c hc ^ 3 = algebraMap O (𝓞 (SqfreeKummerField c hc)) c := by
  apply Subtype.ext
  change sfRootL c hc ^ 3 = algebraMap K (SqfreeKummerField c hc) (c : K)
  exact sfRootL_cube c hc

/-! ### Section 2: Trace conductor `(3 * c) * x ∈ O[α]` -/

private def sfBasis : Module.Basis (Fin 3) K (SqfreeKummerField c hc) :=
  (sfPowerBasis c hc).basis.reindex (finCongr (sfPowerBasis_dim c hc))

private lemma sfBasis_apply (i : Fin 3) :
    sfBasis c hc i = sfRootL c hc ^ (i : ℕ) := by
  rw [sfBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

private lemma sfBasis_zero : sfBasis c hc 0 = 1 := by
  rw [sfBasis_apply]; simp

private lemma sfBasis_one : sfBasis c hc 1 = sfRootL c hc := by
  rw [sfBasis_apply]; simp

private lemma sfBasis_two : sfBasis c hc 2 = sfRootL c hc ^ 2 := by
  rw [sfBasis_apply]; rfl

private lemma trace_sfRootL_pow :
    Algebra.trace K (SqfreeKummerField c hc) 1 = 3 ∧
    Algebra.trace K (SqfreeKummerField c hc) (sfRootL c hc) = 0 ∧
    Algebra.trace K (SqfreeKummerField c hc) (sfRootL c hc ^ 2) = 0 := by
  let b := sfBasis c hc
  have h1 : Algebra.trace K (SqfreeKummerField c hc) 1 = 3 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have hdiag : ∀ i : Fin 3, Algebra.leftMulMatrix b 1 i i = 1 := fun i => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, b.repr_self, Finsupp.single_eq_same]
    simp only [Matrix.diag_apply, hdiag, Fin.sum_univ_three]
    norm_num
  have hα : Algebra.trace K (SqfreeKummerField c hc) (sfRootL c hc) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (sfRootL c hc) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 0 = 1 from sfBasis_zero c hc, mul_one,
        show sfRootL c hc = b 1 from (sfBasis_one c hc).symm, b.repr_self]
      simp
    have h1' : Algebra.leftMulMatrix b (sfRootL c hc) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 1 = sfRootL c hc from sfBasis_one c hc,
        ← sq, show sfRootL c hc ^ 2 = b 2 from (sfBasis_two c hc).symm, b.repr_self]
      simp
    have h2 : Algebra.leftMulMatrix b (sfRootL c hc) 2 2 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul,
        show b 2 = sfRootL c hc ^ 2 from sfBasis_two c hc, ← pow_succ',
        sfRootL_cube c hc,
        show algebraMap K (SqfreeKummerField c hc) (c : K) = (c : K) • b 0 by
          rw [show b 0 = 1 from sfBasis_zero c hc, Algebra.smul_def, mul_one],
        map_smul, b.repr_self]
      simp
    simp only [Matrix.diag_apply, Fin.sum_univ_three, h0, h1', h2, add_zero]
  have hα2 : Algebra.trace K (SqfreeKummerField c hc) (sfRootL c hc ^ 2) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (sfRootL c hc ^ 2) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 0 = 1 from sfBasis_zero c hc, mul_one,
        show sfRootL c hc ^ 2 = b 2 from (sfBasis_two c hc).symm, b.repr_self]
      simp
    have h1' : Algebra.leftMulMatrix b (sfRootL c hc ^ 2) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 1 = sfRootL c hc from sfBasis_one c hc,
        ← pow_succ, sfRootL_cube c hc,
        show algebraMap K (SqfreeKummerField c hc) (c : K) = (c : K) • b 0 by
          rw [show b 0 = 1 from sfBasis_zero c hc, Algebra.smul_def, mul_one],
        map_smul, b.repr_self]
      simp
    have h2 : Algebra.leftMulMatrix b (sfRootL c hc ^ 2) 2 2 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul,
        show b 2 = sfRootL c hc ^ 2 from sfBasis_two c hc,
        show sfRootL c hc ^ 2 * sfRootL c hc ^ 2 =
          sfRootL c hc ^ 3 * sfRootL c hc by ring,
        sfRootL_cube c hc,
        show algebraMap K (SqfreeKummerField c hc) (c : K) * sfRootL c hc = (c : K) • b 1 by
          rw [show b 1 = sfRootL c hc from sfBasis_one c hc, Algebra.smul_def],
        map_smul, b.repr_self]
      simp
    simp only [Matrix.diag_apply, Fin.sum_univ_three, h0, h1', h2, add_zero]
  exact ⟨h1, hα, hα2⟩

/-- **Trace conductor**: for every `x ∈ 𝓞 (SqfreeKummerField c hc)`, `(3 * c) * x` lies in `O[α]`,
with unique coordinates `b₀, b₁, b₂ : O`. -/
theorem sf_three_mul_c_mul_mem_adjoin (x : 𝓞 (SqfreeKummerField c hc)) :
    ∃ b₀ b₁ b₂ : O,
      algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) * x =
        algebraMap O (𝓞 (SqfreeKummerField c hc)) b₀ +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) b₁ * sfRoot c hc +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) b₂ * sfRoot c hc ^ 2 := by
  let b := sfBasis c hc
  set a₀ : K := b.repr (x : SqfreeKummerField c hc) 0
  set a₁ : K := b.repr (x : SqfreeKummerField c hc) 1
  set a₂ : K := b.repr (x : SqfreeKummerField c hc) 2
  have hx_eq : (x : SqfreeKummerField c hc) =
      algebraMap K (SqfreeKummerField c hc) a₀ +
      algebraMap K (SqfreeKummerField c hc) a₁ * sfRootL c hc +
      algebraMap K (SqfreeKummerField c hc) a₂ * sfRootL c hc ^ 2 := by
    have hsum := (b.sum_repr (x : SqfreeKummerField c hc)).symm
    rw [Fin.sum_univ_three, show b 0 = 1 from sfBasis_zero c hc,
      show b 1 = sfRootL c hc from sfBasis_one c hc,
      show b 2 = sfRootL c hc ^ 2 from sfBasis_two c hc] at hsum
    simpa [a₀, a₁, a₂, Algebra.smul_def, mul_one, add_assoc] using hsum
  obtain ⟨htr1, htrα, htrα2⟩ := trace_sfRootL_pow c hc
  have htr_x : Algebra.trace K (SqfreeKummerField c hc) (x : SqfreeKummerField c hc) = 3 * a₀ := by
    rw [hx_eq, map_add, map_add]
    have h0 : Algebra.trace K (SqfreeKummerField c hc) (algebraMap K _ a₀) = 3 * a₀ := by
      rw [← mul_one (algebraMap K _ a₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace K (SqfreeKummerField c hc)
        (algebraMap K _ a₁ * sfRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h2 : Algebra.trace K (SqfreeKummerField c hc)
        (algebraMap K _ a₂ * sfRootL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  have htr_α2x : Algebra.trace K (SqfreeKummerField c hc)
      ((sfRoot c hc ^ 2 * x : 𝓞 (SqfreeKummerField c hc)) : SqfreeKummerField c hc) =
      3 * (c : K) * a₁ := by
    have hmul : ((sfRoot c hc ^ 2 * x : 𝓞 (SqfreeKummerField c hc)) : SqfreeKummerField c hc) =
        algebraMap K _ a₀ * sfRootL c hc ^ 2 +
        algebraMap K _ (a₁ * (c : K)) +
        algebraMap K _ (a₂ * (c : K)) * sfRootL c hc := by
      change sfRootL c hc ^ 2 * (x : SqfreeKummerField c hc) = _
      rw [hx_eq, map_mul, map_mul]
      have hc3 := sfRootL_cube c hc
      linear_combination algebraMap K (SqfreeKummerField c hc) a₁ * hc3 +
        algebraMap K (SqfreeKummerField c hc) a₂ * sfRootL c hc * hc3
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (SqfreeKummerField c hc)
        (algebraMap K _ a₀ * sfRootL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    have h1 : Algebra.trace K (SqfreeKummerField c hc) (algebraMap K _ (a₁ * (c : K))) =
        3 * (c : K) * a₁ := by
      rw [← mul_one (algebraMap K _ (a₁ * (c : K))), ← Algebra.smul_def, map_smul, htr1,
        smul_eq_mul]
      ring
    have h2 : Algebra.trace K (SqfreeKummerField c hc)
        (algebraMap K _ (a₂ * (c : K)) * sfRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, h2, zero_add, add_zero]
  have htr_αx : Algebra.trace K (SqfreeKummerField c hc)
      ((sfRoot c hc * x : 𝓞 (SqfreeKummerField c hc)) : SqfreeKummerField c hc) =
      3 * (c : K) * a₂ := by
    have hmul : ((sfRoot c hc * x : 𝓞 (SqfreeKummerField c hc)) : SqfreeKummerField c hc) =
        algebraMap K _ a₀ * sfRootL c hc +
        algebraMap K _ a₁ * sfRootL c hc ^ 2 +
        algebraMap K _ (a₂ * (c : K)) := by
      change sfRootL c hc * (x : SqfreeKummerField c hc) = _
      rw [hx_eq, map_mul]
      have hc3 := sfRootL_cube c hc
      linear_combination algebraMap K (SqfreeKummerField c hc) a₂ * hc3
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (SqfreeKummerField c hc)
        (algebraMap K _ a₀ * sfRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h1 : Algebra.trace K (SqfreeKummerField c hc)
        (algebraMap K _ a₁ * sfRootL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    have h2 : Algebra.trace K (SqfreeKummerField c hc) (algebraMap K _ (a₂ * (c : K))) =
        3 * (c : K) * a₂ := by
      rw [← mul_one (algebraMap K _ (a₂ * (c : K))), ← Algebra.smul_def, map_smul, htr1,
        smul_eq_mul]
      ring
    rw [h0, h1, h2, zero_add, zero_add]
  have hint0 : IsIntegral ℤ (3 * a₀) := by
    rw [← htr_x]; exact isIntegral_trace x.2
  have hint1 : IsIntegral ℤ (3 * (c : K) * a₁) := by
    rw [← htr_α2x]; exact isIntegral_trace (sfRoot c hc ^ 2 * x).2
  have hint2 : IsIntegral ℤ (3 * (c : K) * a₂) := by
    rw [← htr_αx]; exact isIntegral_trace (sfRoot c hc * x).2
  refine ⟨c * ⟨3 * a₀, hint0⟩, ⟨3 * (c : K) * a₁, hint1⟩, ⟨3 * (c : K) * a₂, hint2⟩, ?_⟩
  apply Subtype.ext
  change algebraMap K (SqfreeKummerField c hc) ((3 * c : O) : K) * (x : SqfreeKummerField c hc) =
    algebraMap K (SqfreeKummerField c hc) ((c * ⟨3 * a₀, hint0⟩ : O) : K) +
    algebraMap K (SqfreeKummerField c hc) (3 * (c : K) * a₁) * sfRootL c hc +
    algebraMap K (SqfreeKummerField c hc) (3 * (c : K) * a₂) * sfRootL c hc ^ 2
  have h3c : ((3 * c : O) : K) = 3 * (c : K) := by
    change ((3 : O) : K) * (c : K) = 3 * (c : K)
    rw [show ((3 : O) : K) = 3 from rfl]
  have hc0 : ((c * ⟨3 * a₀, hint0⟩ : O) : K) = (c : K) * (3 * a₀) := rfl
  rw [hx_eq, h3c, hc0]
  simp only [map_mul, map_ofNat]
  ring

lemma sf_adjoin_coords_unique {b₀ b₁ b₂ d₀ d₁ d₂ : O}
    (h : algebraMap O (𝓞 (SqfreeKummerField c hc)) b₀ +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) b₁ * sfRoot c hc +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) b₂ * sfRoot c hc ^ 2 =
      algebraMap O (𝓞 (SqfreeKummerField c hc)) d₀ +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) d₁ * sfRoot c hc +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) d₂ * sfRoot c hc ^ 2) :
    b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂ := by
  let b := sfBasis c hc
  have hL : (b₀ : K) • b 0 + (b₁ : K) • b 1 + (b₂ : K) • b 2 =
      (d₀ : K) • b 0 + (d₁ : K) • b 1 + (d₂ : K) • b 2 := by
    have h' := congrArg (Subtype.val : 𝓞 (SqfreeKummerField c hc) → SqfreeKummerField c hc) h
    change algebraMap K (SqfreeKummerField c hc) (b₀ : K) +
        algebraMap K (SqfreeKummerField c hc) (b₁ : K) * sfRootL c hc +
        algebraMap K (SqfreeKummerField c hc) (b₂ : K) * sfRootL c hc ^ 2 =
      algebraMap K (SqfreeKummerField c hc) (d₀ : K) +
        algebraMap K (SqfreeKummerField c hc) (d₁ : K) * sfRootL c hc +
        algebraMap K (SqfreeKummerField c hc) (d₂ : K) * sfRootL c hc ^ 2 at h'
    simp only [show b 0 = 1 from sfBasis_zero c hc,
      show b 1 = sfRootL c hc from sfBasis_one c hc,
      show b 2 = sfRootL c hc ^ 2 from sfBasis_two c hc, Algebra.smul_def, mul_one]
    exact h'
  have hcoord : ∀ (x₀ x₁ x₂ : K) (i : Fin 3),
      b.repr (x₀ • b 0 + x₁ • b 1 + x₂ • b 2) i = ![x₀, x₁, x₂] i := by
    intro x₀ x₁ x₂ i
    fin_cases i <;> simp [map_add, b.repr_self]
  have h0 : (b₀ : K) = (d₀ : K) := by
    have := congrArg (fun v => b.repr v 0) hL
    simpa only [hcoord, Matrix.cons_val_zero] using this
  have h1 : (b₁ : K) = (d₁ : K) := by
    have := congrArg (fun v => b.repr v 1) hL
    simpa only [hcoord, Matrix.cons_val_one, Matrix.cons_val_zero] using this
  have h2 : (b₂ : K) = (d₂ : K) := by
    have := congrArg (fun v => b.repr v 2) hL
    simpa only [hcoord, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using this
  exact ⟨Subtype.ext h0, Subtype.ext h1, Subtype.ext h2⟩

end SFFieldInstances

/-! ### Section 3: Arithmetic of unramified conductors at `(1 - ω)` -/

section UnramifiedArithmetic

variable {c : O} (hc : IsUnramifiedCubicConductor c)
include hc

/-- An unramified conductor is `± primPart c`, and `primPart c ≡ 1 (mod (1 - ω)³)`. -/
theorem exists_sign_primPart :
    ∃ s : O, (s = 1 ∨ s = -1) ∧ c = s * primPart c ∧ (1 - ω) ^ 3 ∣ primPart c - 1 := by
  obtain ⟨u, hu⟩ := primPart_associated c
  have hprim : IsPrimary (primPart c) := primPart_isPrimary hc.2.2.1
  obtain ⟨s, hs, h3s⟩ : ∃ s : O, (s = 1 ∨ s = -1) ∧ (1 - ω) ^ 3 ∣ c - s := by
    rcases hc.2.2.2.1 with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by rwa [sub_neg_eq_add]⟩
  have h3u : (3 : O) ∣ (u : O) - s := by
    have h1 : (3 : O) ∣ c - s := three_dvd_of_one_sub_ω_cube_dvd h3s
    have h2 : (3 : O) ∣ (primPart c - 1) * u := dvd_mul_of_dvd_left hprim u
    have h12 := dvd_sub h1 h2
    have heq : c - s - (primPart c - 1) * u = u - s := by
      linear_combination (-1 : O) * hu
    rwa [heq] at h12
  have hus : (u : O) = s := by
    rcases hs with rfl | rfl
    · have hd : (3 : O) ∣ ((-u : Oˣ) : O) + 1 := by
        rw [Units.val_neg, show -(u : O) + 1 = -((u : O) - 1) by ring]
        exact dvd_neg.mpr h3u
      have h1 := unit_eq_neg_one_of_three_dvd _ hd
      rwa [Units.val_neg, neg_inj] at h1
    · have hd : (3 : O) ∣ (u : O) + 1 := by rwa [sub_neg_eq_add] at h3u
      exact unit_eq_neg_one_of_three_dvd _ hd
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hcs : c = s * primPart c := by
    linear_combination (-1 : O) * hu + primPart c * hus
  refine ⟨s, hs, hcs, ?_⟩
  have heq : primPart c - 1 = s * (c - s) := by
    linear_combination (-s) * hcs + (1 - primPart c) * hs2
  rw [heq]
  exact dvd_mul_of_dvd_right h3s s

/-- Coordinates `primPart c = (3m + 1) + 3n ω` of an unramified conductor satisfy `3 ∣ m + n`. -/
theorem primPart_coords :
    ∃ m n : ℤ, primPart c = coordinateElement (3 * m + 1) (3 * n) ∧ (3 : ℤ) ∣ m + n := by
  obtain ⟨_, _, _, h3⟩ := exists_sign_primPart hc
  obtain ⟨m, n, hmn⟩ := isPrimary_exists_coords (primPart_isPrimary hc.2.2.1)
  refine ⟨m, n, hmn, ?_⟩
  rw [← one_sub_ω_dvd_coordinateElement_iff]
  have heq : primPart c - 1 = (1 - ω) ^ 2 * (-ω ^ 2 * coordinateElement m n) := by
    rw [hmn, ← mul_assoc, ← three_eq_one_sub_ω_sq_mul]
    simp only [coordinateElement, omega_eq_ω]
    push_cast
    ring
  rw [heq, show (1 - ω) ^ 3 = (1 - ω) ^ 2 * (1 - ω) by ring] at h3
  have h := (mul_dvd_mul_iff_left (pow_ne_zero 2 prime_one_sub_ω.ne_zero)).mp h3
  exact ((isUnit_ω.pow 2).neg.dvd_mul_left).mp h

/-- `(ω / c)₃ = 1` for an unramified conductor (`N (primPart c) ≡ 1 (mod 9)`). -/
theorem cubicJacobi_ω_of_unramified : cubicJacobi ω c = 1 := by
  obtain ⟨m, n, hmn, ⟨k, hk⟩⟩ := primPart_coords hc
  have hprim := primPart_isPrimary hc.2.2.1
  rw [← cubicJacobi_of_associated (primPart_associated c) ω, cubicJacobi_ω hprim, ζ₃_pow_mod]
  have hN : (N (primPart c) : ℤ) - 1 = 9 * (m ^ 2 - m * n + n ^ 2 + m - k) := by
    rw [hmn, N_coordinateElement_cast]
    linear_combination (-3 : ℤ) * hk
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (N (primPart c) : ℤ) - 1 = 9 * j := ⟨_, hN⟩
  have hpos := N_pos (ne_zero_of_isPrimary hprim)
  have hmod : (N (primPart c) - 1) / 3 % 3 = 0 := by omega
  rw [hmod, pow_zero]

/-- **Supplementary law at `(1 - ω)` for unramified conductors**: with
`primPart c - 1 = (1 - ω)³ * t`, `(1 - ω / c)₃ = 1` iff `(1 - ω) ∣ t`, and otherwise
`(1 - ω / c)₃ ∈ {ζ₃, ζ₃²}`. -/
theorem cubicJacobi_one_sub_ω_of_unramified {t : O} (ht : primPart c - 1 = (1 - ω) ^ 3 * t) :
    ((1 - ω) ∣ t → cubicJacobi (1 - ω) c = 1) ∧
    (¬ (1 - ω) ∣ t → cubicJacobi (1 - ω) c = ζ₃ ∨ cubicJacobi (1 - ω) c = ζ₃ ^ 2) := by
  obtain ⟨m, n, hmn, hmn3⟩ := primPart_coords hc
  rw [← cubicJacobi_of_associated (primPart_associated c) (1 - ω), hmn, cubicJacobi_one_sub_ω]
  have he : coordinateElement m n = -ω * (1 - ω) * t := by
    have h1 : primPart c - 1 = 3 * coordinateElement m n := by
      rw [hmn]
      simp only [coordinateElement, omega_eq_ω]
      push_cast
      ring
    have h3e : (3 : O) * coordinateElement m n = 3 * (-ω * (1 - ω) * t) := by
      rw [← h1, ht, pow_succ, one_sub_ω_sq_eq_neg_three_mul]
      ring
    have h30 : (3 : O) ≠ 0 := by
      rw [three_eq_one_sub_ω_sq_mul]
      exact mul_ne_zero (pow_ne_zero 2 prime_one_sub_ω.ne_zero) (isUnit_ω.pow 2).neg.ne_zero
    exact mul_left_cancel₀ h30 h3e
  have h3iff : (1 - ω) ∣ t ↔ (3 : O) ∣ coordinateElement m n := by
    rw [he]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨ω ^ 2 * w, by linear_combination (-ω * w) * one_sub_ω_sq_eq_neg_three_mul⟩
    · intro h
      have h2 : (1 - ω) ^ 2 ∣ -ω * (1 - ω) * t := one_sub_ω_sq_dvd_three.trans h
      rw [show (1 - ω) ^ 2 = (1 - ω) * (1 - ω) by ring,
        show -ω * (1 - ω) * t = (1 - ω) * (-ω * t) by ring] at h2
      have h3 := (mul_dvd_mul_iff_left prime_one_sub_ω.ne_zero).mp h2
      exact (isUnit_ω.neg.dvd_mul_left).mp h3
  have h3cast : (3 : O) ∣ coordinateElement m n ↔ (3 : ℤ) ∣ m ∧ (3 : ℤ) ∣ n := by
    rw [← intCast_dvd_coordinateElement_iff]
    norm_num
  have hm3 : (1 - ω) ∣ t ↔ (3 : ℤ) ∣ m := by
    rw [h3iff, h3cast]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, by omega⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := hm3.mp h
    have h0 : (m % 3).toNat = 0 := by omega
    rw [h0, pow_zero]
  · have hm : ¬ (3 : ℤ) ∣ m := fun h' => h (hm3.mpr h')
    have h12 : (m % 3).toNat = 1 ∨ (m % 3).toNat = 2 := by omega
    rcases h12 with h1 | h2
    · left
      rw [h1, pow_one]
    · right
      rw [h2]

end UnramifiedArithmetic

/-! ### Section 4: The primitive cubic Hecke character `χ_c` of modulus `c` -/

private lemma isUnit_mk_of_prime_not_dvd {c q : O} (hq : Prime q) (hqc : ¬ q ∣ c) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) q) := by
  have hmax : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  have hnotmem : c ∉ Ideal.span ({q} : Set O) := by
    rwa [Ideal.mem_span_singleton]
  have hsup : Ideal.span ({q} : Set O) ⊔ Ideal.span ({c} : Set O) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_left
    have hmem : c ∈ Ideal.span ({q} : Set O) := by
      rw [heq]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    exact hnotmem hmem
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

/-- The cubic residue `MulChar` on `O ⧸ (c)`: `α ↦ (α / c)₃` on units, `0` on non-units. -/
noncomputable def cubicResidueMulCharMod (c : O) (hc0 : c ≠ 0) (hcω : ¬ (1 - ω) ∣ c) :
    MulChar (O ⧸ Ideal.span ({c} : Set O)) ℂ where
  toFun x := if IsUnit x then cubicJacobi (Ideal.Quotient.mk_surjective x).choose c else 0
  map_one' := by
    have h1 : IsUnit (1 : O ⧸ Ideal.span ({c} : Set O)) := isUnit_one
    rw [ite_eq_left h1]
    have hα := (Ideal.Quotient.mk_surjective (1 : O ⧸ Ideal.span ({c} : Set O))).choose_spec
    have hdvd : c ∣ (Ideal.Quotient.mk_surjective
        (1 : O ⧸ Ideal.span ({c} : Set O))).choose - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hα, map_one,
        sub_self]
    rw [cubicJacobi_congr hdvd, cubicJacobi_one_left hc0 hcω]
  map_mul' x y := by
    by_cases hxy : IsUnit (x * y)
    · have hx : IsUnit x := isUnit_of_mul_isUnit_left hxy
      have hy : IsUnit y := isUnit_of_mul_isUnit_right hxy
      rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy, ← cubicJacobi_mul_left _ _ hc0 hcω]
      apply cubicJacobi_congr
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        (Ideal.Quotient.mk_surjective (x * y)).choose_spec,
        (Ideal.Quotient.mk_surjective x).choose_spec,
        (Ideal.Quotient.mk_surjective y).choose_spec, sub_self]
    · have hnot : ¬ IsUnit x ∨ ¬ IsUnit y :=
        not_and_or.mp fun h => hxy (h.1.mul h.2)
      rw [ite_eq_right hxy]
      rcases hnot with hnx | hny
      · rw [ite_eq_right hnx, zero_mul]
      · rw [ite_eq_right hny, mul_zero]
  map_nonunit' x hx := ite_eq_right hx

lemma cubicResidueMulCharMod_mk_of_isUnit {c : O} (hc0 : c ≠ 0) (hcω : ¬ (1 - ω) ∣ c) {α : O}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)) :
    cubicResidueMulCharMod c hc0 hcω (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α) =
      cubicJacobi α c := by
  change (if IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α) then
      cubicJacobi (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) α)).choose c
    else 0) = cubicJacobi α c
  rw [ite_eq_left hu]
  apply cubicJacobi_congr
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    (Ideal.Quotient.mk_surjective _).choose_spec, sub_self]

/-- **The primitive cubic Hecke character of an unramified conductor**: modulus
`Ideal.span {c}`, `(α) ↦ (α / c)₃`. Unlike `cubicHeckeChar c` (modulus `9 * c`), it does not
vanish at the prime `(1 - ω)` above `3`. -/
noncomputable def cubicHeckeCharUnram (c : O) (hc : IsUnramifiedCubicConductor c) : Character where
  modulus := Ideal.span ({c} : Set O)
  modulus_ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hc.1
  residue := cubicResidueMulCharMod c hc.1 hc.2.2.1
  unit_trivial u := by
    rw [cubicResidueMulCharMod_mk_of_isUnit hc.1 hc.2.2.1 (u.isUnit.map _)]
    obtain ⟨s, k, hs, _, hus⟩ := unit_eq_pm_ω_pow u
    rw [hus, cubicJacobi_mul_left _ _ hc.1 hc.2.2.1, cubicJacobi_pow_left _ _ hc.1 hc.2.2.1,
      cubicJacobi_ω_of_unramified hc, one_pow, mul_one]
    rcases hs with rfl | rfl
    · simpa using cubicJacobi_one_left hc.1 hc.2.2.1
    · simpa using cubicJacobi_neg_one hc.1 hc.2.2.1
  period := N c
  period_pos := N_pos hc.1
  period_mem := by
    rw [Ideal.mem_span_singleton]
    exact dvd_N c

/-- The squared primitive character `χ_c²` of modulus `Ideal.span {c}`. -/
noncomputable def cubicHeckeCharUnramSq (c : O) (hc : IsUnramifiedCubicConductor c) :
    Character where
  modulus := (cubicHeckeCharUnram c hc).modulus
  modulus_ne_bot := (cubicHeckeCharUnram c hc).modulus_ne_bot
  residue := (cubicHeckeCharUnram c hc).residue ^ 2
  unit_trivial u := by
    rw [MulChar.pow_apply' _ (by norm_num), (cubicHeckeCharUnram c hc).unit_trivial u, one_pow]
  period := (cubicHeckeCharUnram c hc).period
  period_pos := (cubicHeckeCharUnram c hc).period_pos
  period_mem := (cubicHeckeCharUnram c hc).period_mem

lemma idealChar_cubicHeckeCharUnramSq (c : O) (hc : IsUnramifiedCubicConductor c)
    (I : Ideal O) :
    idealChar (cubicHeckeCharUnramSq c hc) I = idealChar (cubicHeckeCharUnram c hc) I ^ 2 := by
  by_cases hI : I = ⊥
  · subst hI
    rw [idealChar_bot, idealChar_bot]
    norm_num
  · rw [idealChar, ite_eq_right hI, idealChar, ite_eq_right hI]
    exact MulChar.pow_apply' _ (by norm_num) _

/-- `χ_c((q)) = (c / q)₃` at every primary prime `q ∤ c` (cubic reciprocity). -/
lemma idealChar_cubicHeckeCharUnram_span_primPrime (c : O) (hc : IsUnramifiedCubicConductor c)
    {q : O} (hq : IsPrimaryPrime q) (hqc : ¬ q ∣ c) :
    idealChar (cubicHeckeCharUnram c hc) (Ideal.span ({q} : Set O)) = cubicRes c q := by
  rw [idealChar_span_singleton _ hq.1.ne_zero]
  change cubicResidueMulCharMod c hc.1 hc.2.2.1 (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) q) =
    cubicRes c q
  rw [cubicResidueMulCharMod_mk_of_isUnit hc.1 hc.2.2.1 (isUnit_mk_of_prime_not_dvd hq.1 hqc)]
  obtain ⟨s, hs, hcs, _⟩ := exists_sign_primPart hc
  have hc₀ := primPart_isPrimary hc.2.2.1
  have hq₀c : ¬ q ∣ primPart c := fun h => hqc (h.trans (primPart_associated c).dvd)
  have hdisj : ∀ ρ ∈ UniqueFactorizationMonoid.factors (primPart c),
      ∀ σ ∈ UniqueFactorizationMonoid.factors q, ¬ Associated ρ σ := by
    intro ρ hρ σ hσ hass
    have hσq : σ ∣ q := dvd_trans (Multiset.dvd_prod hσ)
      (UniqueFactorizationMonoid.factors_prod hq.1.ne_zero).dvd
    have hσp := UniqueFactorizationMonoid.prime_of_factor σ hσ
    have hρc : ρ ∣ primPart c := dvd_trans (Multiset.dvd_prod hρ)
      (UniqueFactorizationMonoid.factors_prod (ne_zero_of_isPrimary hc₀)).dvd
    have hσq' : Associated σ q := hσp.irreducible.associated_of_dvd hq.1.irreducible hσq
    exact hq₀c (hσq'.symm.dvd.trans (hass.symm.dvd.trans hρc))
  rw [(cubicJacobi_of_associated (primPart_associated c) q).symm,
    ← cubicJacobi_reciprocity_of_not_associated hc₀ hq.2.1 hdisj, cubicJacobi_primPrime hq]
  conv_rhs => rw [hcs]
  rw [cubicRes_mul hq.1 hq.2.2]
  rcases hs with rfl | rfl
  · rw [cubicRes_one hq.1 hq.2.2, one_mul]
  · rw [cubicRes_neg_one hq.1 hq.2.2, one_mul]

/-- `χ_c((1 - ω)) = (1 - ω / c)₃`: the primitive character does not vanish above `3`. -/
lemma idealChar_cubicHeckeCharUnram_one_sub_ω (c : O) (hc : IsUnramifiedCubicConductor c) :
    idealChar (cubicHeckeCharUnram c hc) (Ideal.span ({1 - ω} : Set O)) =
      cubicJacobi (1 - ω) c := by
  rw [idealChar_span_singleton _ prime_one_sub_ω.ne_zero]
  exact cubicResidueMulCharMod_mk_of_isUnit hc.1 hc.2.2.1
    (isUnit_mk_of_prime_not_dvd prime_one_sub_ω hc.2.2.1)

/-- `χ_c((q)) = 0` at every prime `q ∣ c`. -/
lemma idealChar_cubicHeckeCharUnram_eq_zero_of_dvd (c : O) (hc : IsUnramifiedCubicConductor c)
    {q : O} (hq : Prime q) (hqc : q ∣ c) :
    idealChar (cubicHeckeCharUnram c hc) (Ideal.span ({q} : Set O)) = 0 := by
  have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({c} : Set O)) q) := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : c ∣ q * β - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        map_one, hy, sub_self]
    have hq1 : q ∣ (1 : O) := by
      have := dvd_sub (dvd_mul_right q β) (hqc.trans hsub)
      simpa using this
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  rw [idealChar_span_singleton _ hq.ne_zero]
  exact MulChar.map_nonunit _ hnu

/-! ### Section 5: Local splitting at EVERY prime `v` of `O` for unramified conductors -/

private lemma algebraMap_O_OL_injective (L : Type*) [Field L] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap O (𝓞 L)) := by
  intro a b hab
  have h1 : algebraMap K L (a : K) = algebraMap K L (b : K) :=
    congrArg (Subtype.val : 𝓞 L → L) hab
  exact Subtype.ext ((algebraMap K L).injective h1)

section LocalSplitting

variable {c : O} (hc : IsSquarefreeCubicConductor c)

private lemma natCast_pow_cpow (m f : ℕ) (s : ℂ) :
    (((m ^ f : ℕ) : ℂ)) ^ s = ((m : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

private lemma heightOne_exists_prime_gen (v : HeightOneSpectrum O) :
    ∃ q : O, Prime q ∧ v.asIdeal = Ideal.span ({q} : Set O) := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hspan, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hspan ▸ v.isPrime)
  exact ⟨q, hqp, hspan⟩

/-- Ideal valuation `valQ Q I = (normalizedFactors I).count Q` in `𝓞 L`. -/
private def valQ (Q I : Ideal (𝓞 (SqfreeKummerField c hc))) : ℕ :=
  (normalizedFactors I).count Q

private lemma valQ_mul {Q I J : Ideal (𝓞 (SqfreeKummerField c hc))} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    valQ hc Q (I * J) = valQ hc Q I + valQ hc Q J := by
  unfold valQ
  rw [normalizedFactors_mul hI hJ, Multiset.count_add]

private lemma valQ_pow {Q I : Ideal (𝓞 (SqfreeKummerField c hc))} (n : ℕ) :
    valQ hc Q (I ^ n) = n * valQ hc Q I := by
  unfold valQ
  rw [normalizedFactors_pow, Multiset.count_nsmul]

private lemma pow_dvd_iff_le_valQ {Q I : Ideal (𝓞 (SqfreeKummerField c hc))}
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hI : I ≠ ⊥) (k : ℕ) :
    Q ^ k ∣ I ↔ k ≤ valQ hc Q I := by
  have hQpr : Prime Q := Ideal.prime_of_isPrime hQ0 hQp
  have hQnorm : normalize Q = Q := normalize_eq Q
  rw [← hQnorm, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero k (by rwa [hQnorm])) hI]
  rw [normalizedFactors_pow, normalizedFactors_irreducible (hQnorm.symm ▸ hQpr.irreducible)]
  simp only [valQ, Multiset.le_iff_count, Multiset.count_nsmul, Multiset.count_singleton]
  constructor
  · intro h
    have := h Q
    simpa [hQnorm] using this
  · intro hk P
    by_cases hPQ : Q = P
    · subst hPQ; simpa [hQnorm] using hk
    · simp only [hQnorm, ite_eq_right (Ne.symm hPQ), mul_zero]
      exact Nat.zero_le _

private lemma mem_pow_iff_le_valQ {Q : Ideal (𝓞 (SqfreeKummerField c hc))}
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) {x : 𝓞 (SqfreeKummerField c hc)} (hx : x ≠ 0) (k : ℕ) :
    x ∈ Q ^ k ↔ k ≤ valQ hc Q (Ideal.span ({x} : Set _)) := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  exact pow_dvd_iff_le_valQ hc hQp hQ0 (Ideal.span_singleton_eq_bot.not.mpr hx) k

private lemma valQ_map_not_dvd {q u : O} (hq : Prime q)
    {Q : Ideal (𝓞 (SqfreeKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) (hu : ¬ q ∣ u) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) u} : Set _)) = 0 := by
  have halg_inj := algebraMap_O_OL_injective (SqfreeKummerField c hc)
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (SqfreeKummerField c hc))) halg_inj] at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  have hu0 : algebraMap O (𝓞 (SqfreeKummerField c hc)) u ≠ 0 := by
    intro h0
    have : u = 0 := halg_inj (by rwa [map_zero])
    exact hu (by rw [this]; exact dvd_zero q)
  by_contra hne
  have hge1 : 1 ≤ valQ hc Q (Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) u} : Set _)) :=
    Nat.pos_of_ne_zero hne
  have hmem : algebraMap O (𝓞 (SqfreeKummerField c hc)) u ∈ Q := by
    simpa [pow_one] using (mem_pow_iff_le_valQ hc hQp hQ0 hu0 1).mpr hge1
  have hu_mem : u ∈ Ideal.span ({q} : Set O) := by
    rw [hlo.over, Ideal.mem_comap]; exact hmem
  exact hu (Ideal.mem_span_singleton.mp hu_mem)

private lemma valQ_map_gen {q : O} (hq : Prime q)
    {Q : Ideal (𝓞 (SqfreeKummerField c hc))}
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) q} : Set _)) =
      Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_injective (SqfreeKummerField c hc)
  have hmap : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (SqfreeKummerField c hc))) =
      Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) q} : Set _) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hne : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (SqfreeKummerField c hc))) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact hq.ne_zero (halg_inj (by rwa [map_zero]))
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span ({q} : Set O)) Q hne
  rw [hmap] at h
  exact h.symm

/-- **Ramified primes `q ∣ c`**: every prime `Q` above `(q)` has `3 ∣ e(Q/v)`. -/
private lemma three_dvd_ramificationIdx_of_dvd_c {q : O} (hq : Prime q) (hqc : q ∣ c)
    {Q : Ideal (𝓞 (SqfreeKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    3 ∣ Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_injective (SqfreeKummerField c hc)
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (SqfreeKummerField c hc))) halg_inj] at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  obtain ⟨u, hu⟩ := hqc
  have hqu : ¬ q ∣ u := fun h => hc.2.1 q hq ⟨u, hu⟩ (by
    obtain ⟨w, rfl⟩ := h; exact ⟨w, by rw [hu]; ring⟩)
  have hu0 : u ≠ 0 := fun h0 => hc.1 (by rw [hu, h0, mul_zero])
  have hα0 : sfRoot c hc ≠ 0 := fun h0 => by
    have h1 := sfRoot_cube c hc
    rw [h0, zero_pow (by norm_num)] at h1
    exact hc.1 (halg_inj (by rw [map_zero, h1]))
  have hc_span : Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) c} : Set _) =
      Ideal.span ({sfRoot c hc} : Set _) ^ 3 := by
    rw [Ideal.span_singleton_pow, sfRoot_cube]
  have hval1 : valQ hc Q (Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) c} : Set _)) =
      3 * valQ hc Q (Ideal.span ({sfRoot c hc} : Set _)) := by
    rw [hc_span, valQ_pow hc 3]
  have hval2 : valQ hc Q (Ideal.span ({algebraMap O (𝓞 (SqfreeKummerField c hc)) c} : Set _)) =
      Q.ramificationIdx O := by
    have hceq : algebraMap O (𝓞 (SqfreeKummerField c hc)) c =
        algebraMap O (𝓞 (SqfreeKummerField c hc)) q *
        algebraMap O (𝓞 (SqfreeKummerField c hc)) u := by
      rw [← map_mul]; exact congrArg _ hu
    rw [hceq, ← Ideal.span_singleton_mul_span_singleton,
      valQ_mul hc
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hq.ne_zero (halg_inj (by rwa [map_zero]))))
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
      valQ_map_gen hc hq hlo, valQ_map_not_dvd hc hq hQp hlo hqu, add_zero]
  rw [← hval2, hval1]
  exact dvd_mul_right 3 _

/-- Helper: cube root existence in the finite field `Res q` when `cubicRes c q = 1`. -/
private lemma exists_cube_root_mod_of_cubicRes_eq_one {q : O} (hq : IsPrimaryPrime q)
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

/-- Helper: when `cubicRes c q ≠ 1` and `¬ q ∣ c`, `red q c` has no cube root in `Res q`. -/
private lemma no_cube_root_mod_of_cubicRes_ne_one {q : O} (hq : IsPrimaryPrime q)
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

private def kummerCoords (x : 𝓞 (SqfreeKummerField c hc)) : O × O × O :=
  let h := sf_three_mul_c_mul_mem_adjoin c hc x
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

private lemma kummerCoords_spec (x : 𝓞 (SqfreeKummerField c hc)) :
    algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) * x =
      algebraMap O (𝓞 (SqfreeKummerField c hc)) (kummerCoords hc x).1 +
      algebraMap O (𝓞 (SqfreeKummerField c hc)) (kummerCoords hc x).2.1 * sfRoot c hc +
      algebraMap O (𝓞 (SqfreeKummerField c hc)) (kummerCoords hc x).2.2 * sfRoot c hc ^ 2 :=
  (sf_three_mul_c_mul_mem_adjoin c hc x).choose_spec.choose_spec.choose_spec

private lemma kummerCoords_eq {x : 𝓞 (SqfreeKummerField c hc)} {b₀ b₁ b₂ : O}
    (h : algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) * x =
      algebraMap O (𝓞 (SqfreeKummerField c hc)) b₀ +
      algebraMap O (𝓞 (SqfreeKummerField c hc)) b₁ * sfRoot c hc +
      algebraMap O (𝓞 (SqfreeKummerField c hc)) b₂ * sfRoot c hc ^ 2) :
    kummerCoords hc x = (b₀, b₁, b₂) := by
  obtain ⟨h0, h1, h2⟩ := sf_adjoin_coords_unique c hc ((kummerCoords_spec hc x).symm.trans h)
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Explicit ring hom `𝓞 (SqfreeKummerField c hc) →+* Res q` sending `α ↦ r` when `q ∤ 3 * c`
and `r^3 ≡ c (mod q)`. -/
private def splitHom {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    𝓞 (SqfreeKummerField c hc) →+* Res q :=
  letI : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  let evalR : O × O × O → Res q := fun b =>
    red q b.1 + red q b.2.1 * r + red q b.2.2 * r ^ 2
  { toFun := fun x => (red q (3 * c))⁻¹ * evalR (kummerCoords hc x)
    map_one' := by
      have h1 : kummerCoords hc 1 = (3 * c, 0, 0) :=
        kummerCoords_eq hc (by simp)
      rw [h1]
      simp only [evalR, map_zero, zero_mul, add_zero, inv_mul_cancel₀ h3c_ne]
    map_zero' := by
      have h0 : kummerCoords hc 0 = (0, 0, 0) :=
        kummerCoords_eq hc (by simp)
      rw [h0]
      simp [evalR]
    map_add' := fun x y => by
      have hxy : kummerCoords hc (x + y) =
          ((kummerCoords hc x).1 + (kummerCoords hc y).1,
            (kummerCoords hc x).2.1 + (kummerCoords hc y).2.1,
            (kummerCoords hc x).2.2 + (kummerCoords hc y).2.2) :=
        kummerCoords_eq hc (by
          rw [mul_add, kummerCoords_spec hc x, kummerCoords_spec hc y]
          simp only [map_add]
          ring)
      rw [hxy]
      simp only [evalR, map_add]
      ring
    map_mul' := fun x y => by
      set a₀ := (kummerCoords hc x).1
      set a₁ := (kummerCoords hc x).2.1
      set a₂ := (kummerCoords hc x).2.2
      set b₀ := (kummerCoords hc y).1
      set b₁ := (kummerCoords hc y).2.1
      set b₂ := (kummerCoords hc y).2.2
      set d₀ := (kummerCoords hc (x * y)).1
      set d₁ := (kummerCoords hc (x * y)).2.1
      set d₂ := (kummerCoords hc (x * y)).2.2
      have hmul : algebraMap O (𝓞 (SqfreeKummerField c hc)) ((3 * c) * d₀) +
          algebraMap O (𝓞 (SqfreeKummerField c hc)) ((3 * c) * d₁) * sfRoot c hc +
          algebraMap O (𝓞 (SqfreeKummerField c hc)) ((3 * c) * d₂) * sfRoot c hc ^ 2 =
          algebraMap O (𝓞 (SqfreeKummerField c hc)) (a₀ * b₀ + c * (a₁ * b₂ + a₂ * b₁)) +
          algebraMap O (𝓞 (SqfreeKummerField c hc)) (a₀ * b₁ + a₁ * b₀ + c * (a₂ * b₂)) *
            sfRoot c hc +
          algebraMap O (𝓞 (SqfreeKummerField c hc)) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) *
            sfRoot c hc ^ 2 := by
        have hL : algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) *
            (algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) * (x * y)) =
            (algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) * x) *
            (algebraMap O (𝓞 (SqfreeKummerField c hc)) (3 * c) * y) := by ring
        rw [kummerCoords_spec hc (x * y), kummerCoords_spec hc x, kummerCoords_spec hc y] at hL
        have hα3 := sfRoot_cube c hc
        simp only [map_mul, map_add] at hL ⊢
        linear_combination hL +
          (algebraMap O _ a₁ * algebraMap O _ b₂ + algebraMap O _ a₂ * algebraMap O _ b₁ +
            algebraMap O _ a₂ * algebraMap O _ b₂ * sfRoot c hc) * hα3
      obtain ⟨h0, h1, h2⟩ := sf_adjoin_coords_unique c hc hmul
      have hprod : red q (3 * c) * evalR (kummerCoords hc (x * y)) =
          evalR (kummerCoords hc x) * evalR (kummerCoords hc y) := by
        have hr0 : red q (3 * c) * red q d₀ = red q (a₀ * b₀ + c * (a₁ * b₂ + a₂ * b₁)) := by
          rw [← map_mul, h0]
        have hr1 : red q (3 * c) * red q d₁ = red q (a₀ * b₁ + a₁ * b₀ + c * (a₂ * b₂)) := by
          rw [← map_mul, h1]
        have hr2 : red q (3 * c) * red q d₂ = red q (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
          rw [← map_mul, h2]
        simp only [evalR, map_add, map_mul] at hr0 hr1 hr2 ⊢
        linear_combination hr0 + r * hr1 + r ^ 2 * hr2 -
          (red q a₁ * red q b₂ + red q a₂ * red q b₁ + red q a₂ * red q b₂ * r) * hr3
      have hinv : (red q (3 * c))⁻¹ * (red q (3 * c) * evalR (kummerCoords hc (x * y))) =
          evalR (kummerCoords hc (x * y)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]
      calc
        (red q (3 * c))⁻¹ * evalR (kummerCoords hc (x * y))
            = (red q (3 * c))⁻¹ * ((red q (3 * c))⁻¹ * (red q (3 * c) *
                evalR (kummerCoords hc (x * y)))) := by rw [hinv]
        _ = (red q (3 * c))⁻¹ * ((red q (3 * c))⁻¹ *
              (evalR (kummerCoords hc x) * evalR (kummerCoords hc y))) := by rw [hprod]
        _ = ((red q (3 * c))⁻¹ * evalR (kummerCoords hc x)) *
              ((red q (3 * c))⁻¹ * evalR (kummerCoords hc y)) := by ring }

private lemma splitHom_algebraMap {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) (a : O) :
    splitHom hc hq hq3c hr3 (algebraMap O (𝓞 (SqfreeKummerField c hc)) a) = red q a := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  dsimp only [splitHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : kummerCoords hc (algebraMap O (𝓞 (SqfreeKummerField c hc)) a) = (3 * c * a, 0, 0) :=
    kummerCoords_eq hc (by simp [map_mul])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero]
  rw [map_mul (red q) (3 * c) a, ← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]

private lemma splitHom_sfRoot {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    splitHom hc hq hq3c hr3 (sfRoot c hc) = r := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  dsimp only [splitHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkα : kummerCoords hc (sfRoot c hc) = (0, 3 * c, 0) :=
    kummerCoords_eq hc (by simp)
  rw [hkα]
  simp only [map_zero, zero_add, zero_mul, add_zero]
  rw [← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]

private lemma ker_splitHom_mem_primesOver {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    RingHom.ker (splitHom hc hq hq3c hr3) ∈ (Ideal.span ({q} : Set O)).primesOver
      (𝓞 (SqfreeKummerField c hc)) := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have hsurj : Function.Surjective (splitHom hc hq hq3c hr3) := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap O (𝓞 (SqfreeKummerField c hc)) a, splitHom_algebraMap hc hq hq3c hr3 a⟩
  have hpr : (RingHom.ker (splitHom hc hq hq3c hr3)).IsPrime :=
    RingHom.ker_isPrime (splitHom hc hq hq3c hr3)
  have hlo : (RingHom.ker (splitHom hc hq hq3c hr3)).LiesOver (Ideal.span ({q} : Set O)) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, splitHom_algebraMap, red_eq_zero_iff,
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

/-! #### The prime `(1 - ω)` above `3` -/

/-- Pure algebra behind the local generator `y = (A - 1) / l` at `(1 - ω)`. -/
private lemma local_gen_relation {R : Type*} [CommRing R] [IsDomain R] {l W A T y : R}
    (hl : l ≠ 0) (hW : W ^ 2 + W + 1 = 0) (hlW : l = 1 - W) (hA : A ^ 3 = 1 + l ^ 3 * T)
    (hly : l * y = A - 1) : y ^ 3 = W ^ 2 * l * y ^ 2 + W ^ 2 * y + T := by
  have hkey : l ^ 3 * (y ^ 3 - (W ^ 2 * l * y ^ 2 + W ^ 2 * y + T)) = 0 := by
    linear_combination ((l * y + 1) ^ 2 + (l * y + 1) * A + A ^ 2) * hly + hA -
      ((l * y) ^ 2 + l * y) * ((W ^ 2 - 3 * W + 3) * hW + W ^ 2 * (l + 1 - W) * hlW)
  have h := (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero 3 hl)
  linear_combination h

/-- **Local generator at `(1 - ω)`**: if `c = s * primPart c` (`s = ±1`) and
`primPart c - 1 = (1 - ω)³ t`, then `y = (s α - 1) / (1 - ω)` is an algebraic integer with
`y³ = ω²(1 - ω) y² + ω² y + t`. -/
private lemma exists_local_gen {s t : O} (hs : s = 1 ∨ s = -1) (hcs : c = s * primPart c)
    (ht : primPart c - 1 = (1 - ω) ^ 3 * t) :
    ∃ y : 𝓞 (SqfreeKummerField c hc),
      algebraMap O (𝓞 (SqfreeKummerField c hc)) (1 - ω) * y =
        algebraMap O (𝓞 (SqfreeKummerField c hc)) s * sfRoot c hc - 1 ∧
      y ^ 3 = algebraMap O (𝓞 (SqfreeKummerField c hc)) (ω ^ 2 * (1 - ω)) * y ^ 2 +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) (ω ^ 2) * y +
        algebraMap O (𝓞 (SqfreeKummerField c hc)) t := by
  have hOL : ∀ x : O, algebraMap O (SqfreeKummerField c hc) x =
      algebraMap K (SqfreeKummerField c hc) (x : K) := fun x => rfl
  have hinj : Function.Injective (algebraMap O (SqfreeKummerField c hc)) := by
    intro a b hab
    rw [hOL, hOL] at hab
    exact Subtype.ext ((algebraMap K (SqfreeKummerField c hc)).injective hab)
  have hl0 : algebraMap O (SqfreeKummerField c hc) (1 - ω) ≠ 0 := fun h =>
    prime_one_sub_ω.ne_zero (hinj (by rw [h, map_zero]))
  have hW : algebraMap O (SqfreeKummerField c hc) ω ^ 2 +
      algebraMap O (SqfreeKummerField c hc) ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (algebraMap O (SqfreeKummerField c hc)),
      ← map_add, ω_sq_add_ω_add_one, map_zero]
  have hlW : algebraMap O (SqfreeKummerField c hc) (1 - ω) =
      1 - algebraMap O (SqfreeKummerField c hc) ω := by
    rw [map_sub, map_one]
  have hsc : s ^ 3 * c = 1 + (1 - ω) ^ 3 * t := by
    rw [hcs]
    rcases hs with rfl | rfl <;> linear_combination ht
  have hA : (algebraMap O (SqfreeKummerField c hc) s * sfRootL c hc) ^ 3 =
      1 + algebraMap O (SqfreeKummerField c hc) (1 - ω) ^ 3 *
        algebraMap O (SqfreeKummerField c hc) t := by
    have hα : sfRootL c hc ^ 3 = algebraMap O (SqfreeKummerField c hc) c :=
      sfRootL_cube c hc
    rw [mul_pow, hα, ← map_pow, ← map_mul, hsc, map_add, map_one, map_mul, map_pow]
  set yL : SqfreeKummerField c hc :=
    (algebraMap O (SqfreeKummerField c hc) (1 - ω))⁻¹ *
      (algebraMap O (SqfreeKummerField c hc) s * sfRootL c hc - 1) with hyL
  have hly : algebraMap O (SqfreeKummerField c hc) (1 - ω) * yL =
      algebraMap O (SqfreeKummerField c hc) s * sfRootL c hc - 1 :=
    mul_inv_cancel_left₀ hl0 _
  have hrel := local_gen_relation hl0 hW hlW hA hly
  have hrel' : yL ^ 3 =
      algebraMap O (SqfreeKummerField c hc) (ω ^ 2 * (1 - ω)) * yL ^ 2 +
        algebraMap O (SqfreeKummerField c hc) (ω ^ 2) * yL +
        algebraMap O (SqfreeKummerField c hc) t := by
    rw [map_mul, map_pow]
    exact hrel
  have hint : IsIntegral O yL := by
    refine ⟨X ^ 3 - C (ω ^ 2 * (1 - ω)) * X ^ 2 - C (ω ^ 2) * X - C t, by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    linear_combination hrel'
  refine ⟨⟨yL, isIntegral_trans (A := O) yL hint⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact hly
  · apply Subtype.ext
    exact hrel'

/-- The Kummer automorphism `σ : α ↦ ω α` of `L / K`. -/
def kummerSigma : SqfreeKummerField c hc →ₐ[K] SqfreeKummerField c hc :=
  AdjoinRoot.liftAlgHom (cubicPoly c) (Algebra.ofId K (SqfreeKummerField c hc))
    (algebraMap O (SqfreeKummerField c hc) ω * sfRootL c hc) (by
      have hα := sfRootL_cube c hc
      simp only [cubicPoly, eval₂_sub, eval₂_X_pow, eval₂_C]
      rw [mul_pow, ← map_pow, ω_cube, map_one, one_mul, hα]
      simp)

private lemma kummerTau_algebraMap (a : O) :
    RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom
        (algebraMap O (𝓞 (SqfreeKummerField c hc)) a) =
      algebraMap O (𝓞 (SqfreeKummerField c hc)) a := by
  apply Subtype.ext
  exact (kummerSigma hc).commutes (a : K)

private lemma kummerTau_root :
    RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom (sfRoot c hc) =
      algebraMap O (𝓞 (SqfreeKummerField c hc)) ω * sfRoot c hc := by
  apply Subtype.ext
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- **Split case at `(1 - ω)`**: if `(1 - ω) ∣ t` there are three distinct primes above
`(1 - ω)`. -/
private lemma exists_three_primesOver_one_sub_ω {s t : O} (hs : s = 1 ∨ s = -1)
    (hcs : c = s * primPart c) (ht : primPart c - 1 = (1 - ω) ^ 3 * t) (htω : (1 - ω) ∣ t)
    (p : Ideal O) (hp : p = Ideal.span ({1 - ω} : Set O))
    (P₀ : p.primesOver (𝓞 (SqfreeKummerField c hc))) :
    ∃ f : Fin 3 → p.primesOver (𝓞 (SqfreeKummerField c hc)), Function.Injective f := by
  subst hp
  obtain ⟨y, hy1, hy3⟩ := exists_local_gen hc hs hcs ht
  have hinj := algebraMap_O_OL_injective (SqfreeKummerField c hc)
  have hmem : ∀ P : (Ideal.span ({1 - ω} : Set O)).primesOver
      (𝓞 (SqfreeKummerField c hc)), ∀ x : O, (1 - ω) ∣ x →
      algebraMap O (𝓞 (SqfreeKummerField c hc)) x ∈ P.1 := by
    intro P x hx
    have hx' : x ∈ P.1.under O := by
      rw [← P.2.2.over]
      exact Ideal.mem_span_singleton.mpr hx
    rw [Ideal.under_def, Ideal.mem_comap] at hx'
    exact hx'
  have hroot : ∀ P : (Ideal.span ({1 - ω} : Set O)).primesOver
      (𝓞 (SqfreeKummerField c hc)),
      ∃ a : O, y - algebraMap O (𝓞 (SqfreeKummerField c hc)) a ∈ P.1 := by
    intro P
    have hPp : P.1.IsPrime := P.2.1
    have hprod : y * (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) 1) *
        (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) (-1)) ∈ P.1 := by
      have heq : y * (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) 1) *
          (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) (-1)) =
          algebraMap O (𝓞 (SqfreeKummerField c hc)) (ω ^ 2 * (1 - ω)) * y ^ 2 +
            algebraMap O (𝓞 (SqfreeKummerField c hc)) (ω ^ 2 - 1) * y +
            algebraMap O (𝓞 (SqfreeKummerField c hc)) t := by
        simp only [map_neg, map_one, map_sub]
        linear_combination hy3
      rw [heq]
      refine P.1.add_mem (P.1.add_mem (P.1.mul_mem_right _ (hmem P _ (dvd_mul_left _ _)))
        (P.1.mul_mem_right _ (hmem P _ ⟨-(ω + 1), by ring⟩))) (hmem P t htω)
    rcases hPp.mem_or_mem hprod with h | h
    · rcases hPp.mem_or_mem h with h' | h'
      · exact ⟨0, by rwa [map_zero, sub_zero]⟩
      · exact ⟨1, h'⟩
    · exact ⟨-1, h⟩
  have hτA := kummerTau_algebraMap hc
  have hτy : RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom y =
      algebraMap O (𝓞 (SqfreeKummerField c hc)) ω * y - 1 := by
    have h1 := congrArg (RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom) hy1
    simp only [map_mul, map_sub, map_one, hτA, kummerTau_root] at h1
    have hlam : algebraMap O (𝓞 (SqfreeKummerField c hc)) (1 - ω) =
        1 - algebraMap O (𝓞 (SqfreeKummerField c hc)) ω := by
      rw [map_sub, map_one]
    have h2 : algebraMap O (𝓞 (SqfreeKummerField c hc)) (1 - ω) *
        RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom y =
        algebraMap O (𝓞 (SqfreeKummerField c hc)) (1 - ω) *
          (algebraMap O (𝓞 (SqfreeKummerField c hc)) ω * y - 1) := by
      linear_combination h1 - algebraMap O (𝓞 (SqfreeKummerField c hc)) ω * hy1 +
        (RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom y + 1) * hlam
    exact mul_left_cancel₀ (fun h => prime_one_sub_ω.ne_zero (hinj (by rw [h, map_zero]))) h2
  have hshift : ∀ (P : (Ideal.span ({1 - ω} : Set O)).primesOver
      (𝓞 (SqfreeKummerField c hc))) (a : O),
      y - algebraMap O (𝓞 (SqfreeKummerField c hc)) a ∈ P.1 →
      ∃ P' : (Ideal.span ({1 - ω} : Set O)).primesOver (𝓞 (SqfreeKummerField c hc)),
        y - algebraMap O (𝓞 (SqfreeKummerField c hc)) (a - 1) ∈ P'.1 := by
    intro P a ha
    have hPp : P.1.IsPrime := P.2.1
    refine ⟨⟨P.1.comap (RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom), inferInstance,
      ⟨?_⟩⟩, ?_⟩
    · refine P.2.2.over.trans ?_
      ext x
      simp only [Ideal.under_def, Ideal.mem_comap, hτA]
    · show y - algebraMap O (𝓞 (SqfreeKummerField c hc)) (a - 1) ∈
        P.1.comap (RingOfIntegers.mapRingHom (kummerSigma hc).toRingHom)
      rw [Ideal.mem_comap, map_sub, hτy, hτA]
      have heq : algebraMap O (𝓞 (SqfreeKummerField c hc)) ω * y - 1 -
          algebraMap O (𝓞 (SqfreeKummerField c hc)) (a - 1) =
          algebraMap O (𝓞 (SqfreeKummerField c hc)) ω *
            (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) a) +
          algebraMap O (𝓞 (SqfreeKummerField c hc)) ((ω - 1) * a) := by
        simp only [map_sub, map_mul, map_one]
        ring
      rw [heq]
      exact P.1.add_mem (P.1.mul_mem_left _ ha) (hmem P _ ⟨-a, by ring⟩)
  have hsep : ∀ (P : (Ideal.span ({1 - ω} : Set O)).primesOver
      (𝓞 (SqfreeKummerField c hc))) (a b : O),
      y - algebraMap O (𝓞 (SqfreeKummerField c hc)) a ∈ P.1 →
      y - algebraMap O (𝓞 (SqfreeKummerField c hc)) b ∈ P.1 → (1 - ω) ∣ a - b := by
    intro P a b ha hb
    have hab : algebraMap O (𝓞 (SqfreeKummerField c hc)) (a - b) ∈ P.1 := by
      rw [map_sub, show algebraMap O (𝓞 (SqfreeKummerField c hc)) a -
          algebraMap O (𝓞 (SqfreeKummerField c hc)) b =
          (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) b) -
            (y - algebraMap O (𝓞 (SqfreeKummerField c hc)) a) by ring]
      exact P.1.sub_mem hb ha
    have hab' : a - b ∈ P.1.under O := by
      rw [Ideal.under_def, Ideal.mem_comap]
      exact hab
    rw [← P.2.2.over] at hab'
    exact Ideal.mem_span_singleton.mp hab'
  have hn1 : ¬ (1 - ω) ∣ (1 : O) := fun h => prime_one_sub_ω.not_isUnit (isUnit_of_dvd_one h)
  have hn2 : ¬ (1 - ω) ∣ (2 : O) := fun h => hn1 (by
    have := dvd_sub one_sub_ω_dvd_three h
    rwa [show (3 : O) - 2 = 1 by norm_num] at this)
  have hne : ∀ (P Q : (Ideal.span ({1 - ω} : Set O)).primesOver
      (𝓞 (SqfreeKummerField c hc))) (a b : O),
      y - algebraMap O (𝓞 (SqfreeKummerField c hc)) a ∈ P.1 →
      y - algebraMap O (𝓞 (SqfreeKummerField c hc)) b ∈ Q.1 →
      ¬ (1 - ω) ∣ a - b → P ≠ Q := by
    intro P Q a b ha hb hab hPQ
    exact hab (hsep P a b ha (hPQ ▸ hb))
  obtain ⟨a₀, ha₀⟩ := hroot P₀
  obtain ⟨P₁, ha₁⟩ := hshift P₀ a₀ ha₀
  obtain ⟨P₂, ha₂⟩ := hshift P₁ (a₀ - 1) ha₁
  have h01 : P₀ ≠ P₁ := hne P₀ P₁ _ _ ha₀ ha₁ (by rw [show a₀ - (a₀ - 1) = 1 by ring]; exact hn1)
  have h02 : P₀ ≠ P₂ :=
    hne P₀ P₂ _ _ ha₀ ha₂ (by rw [show a₀ - (a₀ - 1 - 1) = 2 by ring]; exact hn2)
  have h12 : P₁ ≠ P₂ :=
    hne P₁ P₂ _ _ ha₁ ha₂ (by rw [show a₀ - 1 - (a₀ - 1 - 1) = 1 by ring]; exact hn1)
  refine ⟨![P₀, P₁, P₂], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h01
    | exact absurd hij.symm h01
    | exact absurd hij h02
    | exact absurd hij.symm h02
    | exact absurd hij h12
    | exact absurd hij.symm h12

/-- **Inert case at `(1 - ω)`**: if `(1 - ω) ∤ t`, every prime above `(1 - ω)` has residue
degree `≥ 3`, since `y` reduces to a root of the irreducible `Y³ - Y - t̄` over `𝔽₃`. -/
private lemma three_le_inertiaDeg_one_sub_ω {s t : O} (hs : s = 1 ∨ s = -1)
    (hcs : c = s * primPart c) (ht : primPart c - 1 = (1 - ω) ^ 3 * t) (htω : ¬ (1 - ω) ∣ t)
    (p : Ideal O) (hp : p = Ideal.span ({1 - ω} : Set O))
    (P₀ : p.primesOver (𝓞 (SqfreeKummerField c hc))) :
    3 ≤ P₀.1.inertiaDeg O := by
  subst hp
  obtain ⟨y, _, hy3⟩ := exists_local_gen hc hs hcs ht
  have : Module.Finite O (𝓞 (SqfreeKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (SqfreeKummerField c hc))
  have hP₀p : P₀.1.IsPrime := P₀.2.1
  have hlo₀ : P₀.1.LiesOver (Ideal.span ({1 - ω} : Set O)) := P₀.2.2
  have hP₀_max : P₀.1.IsMaximal := by
    have hne_bot : P₀.1 ≠ ⊥ := fun h0 => prime_one_sub_ω.ne_zero (by
      have := P₀.2.2.over
      rw [h0, Ideal.under_def,
        Ideal.comap_bot_of_injective (algebraMap O (𝓞 (SqfreeKummerField c hc)))
          (algebraMap_O_OL_injective (SqfreeKummerField c hc))] at this
      exact Ideal.span_singleton_eq_bot.mp this)
    exact hP₀p.isMaximal hne_bot
  have hlam_max : (Ideal.span ({1 - ω} : Set O)).IsMaximal := isMaximal_span prime_one_sub_ω
  let : Field (O ⧸ Ideal.span ({1 - ω} : Set O)) := Ideal.Quotient.field _
  let : Field (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
  have hf_eq : P₀.1.inertiaDeg O = Module.finrank (O ⧸ Ideal.span ({1 - ω} : Set O))
      (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) :=
    Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({1 - ω} : Set O)) P₀.1
  rw [hf_eq]
  set z : 𝓞 (SqfreeKummerField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 y with hz
  have hred : ∀ x : O, Ideal.Quotient.mk P₀.1
      (algebraMap O (𝓞 (SqfreeKummerField c hc)) x) =
      algebraMap (O ⧸ Ideal.span ({1 - ω} : Set O))
        (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1)
        (Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) x) := fun x => rfl
  have h0 : Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (ω ^ 2 * (1 - ω)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
  have h1 : Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) (ω ^ 2) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O))), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact ⟨-(ω + 1), by ring⟩
  have hz3 : z ^ 3 - z - algebraMap (O ⧸ Ideal.span ({1 - ω} : Set O))
      (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1)
      (Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) t) = 0 := by
    have h := congrArg (Ideal.Quotient.mk P₀.1) hy3
    rw [map_pow (Ideal.Quotient.mk P₀.1), map_add (Ideal.Quotient.mk P₀.1),
      map_add (Ideal.Quotient.mk P₀.1), map_mul (Ideal.Quotient.mk P₀.1),
      map_mul (Ideal.Quotient.mk P₀.1), map_pow (Ideal.Quotient.mk P₀.1), hred, hred, hred, h0,
      h1, map_zero, map_one, zero_mul, zero_add, one_mul, ← hz] at h
    rw [h]
    ring
  have hcube_id : ∀ r : O ⧸ Ideal.span ({1 - ω} : Set O), r ^ 3 = r := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      show x ^ 3 - x = x * (x - 1) * (x + 1) by ring]
    rcases one_sub_ω_mod_three_cases x with h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  have htne : Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) t ≠ 0 := fun h =>
    htω (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  set g : (O ⧸ Ideal.span ({1 - ω} : Set O))[X] :=
    X ^ 3 - X - C (Ideal.Quotient.mk (Ideal.span ({1 - ω} : Set O)) t) with hg
  have hg_deg : g.natDegree = 3 := by
    rw [hg]
    compute_degree!
  have hg_monic : g.Monic := by
    rw [hg]
    monicity!
  have hirr : Irreducible g := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hg_deg]; exact Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩) fun r hr => ?_
    rw [IsRoot.def, hg, eval_sub, eval_sub, eval_pow, eval_X, eval_C, hcube_id, sub_self,
      zero_sub, neg_eq_zero] at hr
    exact htne hr
  have haeval : aeval z g = 0 := by
    rw [hg]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact hz3
  have hint_z : IsIntegral (O ⧸ Ideal.span ({1 - ω} : Set O)) z :=
    ⟨g, hg_monic, by simpa [aeval_def] using haeval⟩
  have hmin_eq : minpoly (O ⧸ Ideal.span ({1 - ω} : Set O)) z = g :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hg_monic).symm
  let hpb := IntermediateField.adjoin.powerBasis hint_z
  have hdim_adjoin : Module.finrank (O ⧸ Ideal.span ({1 - ω} : Set O))
      (IntermediateField.adjoin (O ⧸ Ideal.span ({1 - ω} : Set O)) {z}) = 3 := by
    rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq, hg_deg]
  have hle : Module.finrank (O ⧸ Ideal.span ({1 - ω} : Set O))
      (IntermediateField.adjoin (O ⧸ Ideal.span ({1 - ω} : Set O)) {z}) ≤
      Module.finrank (O ⧸ Ideal.span ({1 - ω} : Set O))
        (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) :=
    Submodule.finrank_le
      (IntermediateField.adjoin (O ⧸ Ideal.span ({1 - ω} : Set O)) {z}).toSubalgebra.toSubmodule
  omega

/-- **Exact `v`-local Euler factor identity** at EVERY prime `v` of `O` for an unramified
conductor, with the primitive characters `χ_c, χ_c²` of modulus `c`. -/
theorem local_euler_factor_unramified (hu : IsUnramifiedCubicConductor c)
    (v : HeightOneSpectrum O) (s : ℂ) :
    have : Module.Finite O (𝓞 (SqfreeKummerField c hc)) :=
      Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (SqfreeKummerField c hc))
    let : Fintype (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)))
    (∏ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
      ∏ i : Fin 3,
        (1 - idealChar (![trivCharacter, cubicHeckeCharUnram c hu, cubicHeckeCharUnramSq c hu] i)
          v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have : Module.Finite O (𝓞 (SqfreeKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (SqfreeKummerField c hc))
  have : Module.Free O (𝓞 (SqfreeKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 (SqfreeKummerField c hc)) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) :=
    Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)))
  have hsum_ef :
      ∑ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
        P.1.ramificationIdx O * P.1.inertiaDeg O = 3 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 (SqfreeKummerField c hc)),
      finrank_O_ringOfIntegers_sqfreeKummerField c hc]
  have hpos_ef : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm_P : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hne_emp : Nonempty (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) := by
    by_contra hemp
    have h0 : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
    rw [h0, Finset.sum_empty] at hsum_ef
    omega
  obtain ⟨q, hq, hvq⟩ := heightOne_exists_prime_gen v
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, idealChar_trivCharacter, ite_eq_right v.ne_bot, one_mul]
  by_cases hq3c : q ∣ 3 * c
  · by_cases hqc : q ∣ c
    · -- CASE 1A: Ramified prime `q ∣ c` (`e = 3, f = 1, g = 1`)
      have h3e : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
          3 ≤ P.1.ramificationIdx O := fun P => by
        have hlo : P.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P.2.2
        have hdiv := three_dvd_ramificationIdx_of_dvd_c hc hq hqc P.2.1 hlo
        have hpos := (hpos_ef P).1
        exact Nat.le_of_dvd hpos hdiv
      obtain ⟨P₀⟩ := hne_emp
      have hcard1 : Finset.univ = ({P₀} : Finset _) := by
        ext P
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        by_contra hne
        have hsub : P.1.ramificationIdx O * P.1.inertiaDeg O +
            P₀.1.ramificationIdx O * P₀.1.inertiaDeg O ≤
            ∑ Q : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
              Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
          have hpair : ({P, P₀} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset hpair (f := fun Q =>
            Q.1.ramificationIdx O * Q.1.inertiaDeg O)
          rwa [Finset.sum_pair hne] at hle
        have h1 : 3 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by
          nlinarith [h3e P, (hpos_ef P).2]
        have h2 : 3 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
          nlinarith [h3e P₀, (hpos_ef P₀).2]
        omega
      have hf1 : P₀.1.inertiaDeg O = 1 := by
        rw [hcard1, Finset.sum_singleton] at hsum_ef
        nlinarith [h3e P₀, (hpos_ef P₀).2]
      have hχ0 := idealChar_cubicHeckeCharUnram_eq_zero_of_dvd c hu hq hqc
      have hχ20 : idealChar (cubicHeckeCharUnramSq c hu) (Ideal.span ({q} : Set O)) = 0 := by
        rw [idealChar_cubicHeckeCharUnramSq, hχ0]
        norm_num
      rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf1, pow_one, hvq, hχ0, hχ20]
      simp
    · -- CASE 1B: the prime `v = (1 - ω)` above `3`, unramified in `L`
      have hq3 : q ∣ (3 : O) := (hq.dvd_or_dvd hq3c).resolve_right hqc
      have hqω_dvd : q ∣ 1 - ω := hq.dvd_of_dvd_pow (hq3.trans three_dvd_one_sub_ω_sq)
      have hqω : Associated q (1 - ω) :=
        hq.irreducible.associated_of_dvd prime_one_sub_ω.irreducible hqω_dvd
      have hvω : v.asIdeal = Ideal.span ({1 - ω} : Set O) :=
        hvq.trans (Ideal.span_singleton_eq_span_singleton.mpr hqω)
      obtain ⟨σ, hσ, hcσ, h3σ⟩ := exists_sign_primPart hu
      obtain ⟨t, ht⟩ := h3σ
      obtain ⟨hsplit, hinert⟩ := cubicJacobi_one_sub_ω_of_unramified hu ht
      have hχ1 : idealChar (cubicHeckeCharUnram c hu) v.asIdeal = cubicJacobi (1 - ω) c := by
        rw [hvω]
        exact idealChar_cubicHeckeCharUnram_one_sub_ω c hu
      have hχ2 : idealChar (cubicHeckeCharUnramSq c hu) v.asIdeal =
          cubicJacobi (1 - ω) c ^ 2 := by
        rw [idealChar_cubicHeckeCharUnramSq, hχ1]
      rw [hχ1, hχ2]
      by_cases htω : (1 - ω) ∣ t
      · -- SUBCASE 1B-split: `c ≡ ±1 (mod 9)`, `g = 3, e = 1, f = 1`
        obtain ⟨P₀⟩ := hne_emp
        obtain ⟨toP, htoP_inj⟩ :=
          exists_three_primesOver_one_sub_ω hc hσ hcσ ht htω v.asIdeal hvω P₀
        have hcard_ge3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) := by
          simpa using Fintype.card_le_of_injective toP htoP_inj
        have hcard_le3 : Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) ≤ 3 := by
          calc
            Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)))
                = ∑ _P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)), 1 := by simp
            _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
                  P.1.ramificationIdx O * P.1.inertiaDeg O :=
                Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
            _ = 3 := hsum_ef
        have hcard3 : Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) = 3 := by
          omega
        have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
            P.1.inertiaDeg O = 1 := by
          intro P
          by_contra hne1
          have hge2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
          have hgt : 3 < ∑ Q : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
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
        have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
            (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
            (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 3 := by
          have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
              (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)) = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
            fun P => by rw [hnorm_P P, hall1 P, pow_one]
          simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard3]
        rw [hprod_eq, hsplit htω]
        ring
      · -- SUBCASE 1B-inert: `g = 1, e = 1, f = 3`
        obtain ⟨P₀⟩ := hne_emp
        have hf_ge3 : 3 ≤ P₀.1.inertiaDeg O :=
          three_le_inertiaDeg_one_sub_ω hc hσ hcσ ht htω v.asIdeal hvω P₀
        have hcard1 : Finset.univ = ({P₀} : Finset _) := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          by_contra hne
          have hsub : P.1.ramificationIdx O * P.1.inertiaDeg O +
              P₀.1.ramificationIdx O * P₀.1.inertiaDeg O ≤
              ∑ Q : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
                Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
            have hpair : ({P, P₀} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset hpair (f := fun Q =>
              Q.1.ramificationIdx O * Q.1.inertiaDeg O)
            rwa [Finset.sum_pair hne] at hle
          have h1 : 1 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O :=
            Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
          have h2 : 3 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
            nlinarith [(hpos_ef P₀).1, hf_ge3]
          omega
        have hf3 : P₀.1.inertiaDeg O = 3 := by
          rw [hcard1, Finset.sum_singleton] at hsum_ef
          nlinarith [(hpos_ef P₀).1, hf_ge3]
        rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf3, natCast_pow_cpow]
        rcases hinert htω with hζ | hζ2
        · rw [hζ, ← one_sub_cube_factor]
        · rw [hζ2, show (ζ₃ ^ 2) ^ 2 = ζ₃ by
            calc (ζ₃ ^ 2) ^ 2 = ζ₃ ^ 3 * ζ₃ := by ring
              _ = ζ₃ := by rw [isPrimitiveRoot_ζ₃.pow_eq_one, one_mul]]
          have := one_sub_cube_factor ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
          linear_combination -this
  · -- CASE 2: Unramified prime `¬ q ∣ 3 * c`
    have hqω : ¬ Associated q (1 - ω) := fun hass =>
      hq3c (dvd_trans hass.dvd (dvd_mul_of_dvd_left one_sub_ω_dvd_three c))
    set q₀ := primPart q
    have hq₀ : IsPrimaryPrime q₀ := primPart_isPrimaryPrime hq hqω
    have hq₀_span : v.asIdeal = Ideal.span ({q₀} : Set O) := by
      rw [hvq]
      exact Ideal.span_singleton_eq_span_singleton.mpr (primPart_associated q).symm
    have hq₀3c : ¬ q₀ ∣ 3 * c := fun h => hq3c ((primPart_associated q).symm.dvd.trans h)
    have hq₀c : ¬ q₀ ∣ c := fun h => hq₀3c (dvd_mul_of_dvd_right h 3)
    have hχ1 : idealChar (cubicHeckeCharUnram c hu) v.asIdeal = cubicRes c q₀ := by
      rw [hq₀_span]
      exact idealChar_cubicHeckeCharUnram_span_primPrime c hu hq₀ hq₀c
    have hχ2 : idealChar (cubicHeckeCharUnramSq c hu) v.asIdeal = cubicRes c q₀ ^ 2 := by
      rw [idealChar_cubicHeckeCharUnramSq, hχ1]
    rw [hχ1, hχ2]
    by_cases hres1 : cubicRes c q₀ = 1
    · -- SUBCASE 2A: Split completely (`cubicRes c q₀ = 1`, `g = 3, e = 1, f = 1`)
      have : Fact (IsPrimaryPrime q₀) := ⟨hq₀⟩
      obtain ⟨r₀, hr₀⟩ := exists_cube_root_mod_of_cubicRes_eq_one hq₀ hq₀c hres1
      have hr₀_ne : red q₀ r₀ ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hr₀
        exact hq₀c (red_eq_zero_iff.mp hr₀.symm)
      -- Construct 3 distinct primes `ker(φ_j)` lying over `v.asIdeal = Ideal.span {q₀}`
      let rootOf : Fin 3 → Res q₀ := fun j => red q₀ r₀ * red q₀ ω ^ (j : ℕ)
      have hroot3 : ∀ j : Fin 3, rootOf j ^ 3 = red q₀ c := fun j => by
        dsimp only [rootOf]
        rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 3, pow_mul, red_ω_cube, one_pow, mul_one, hr₀]
      let toP : Fin 3 → v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)) := fun j =>
        ⟨RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 j)), by
          rw [hq₀_span]
          exact ker_splitHom_mem_primesOver hc hq₀ hq₀3c (hroot3 j)⟩
      have htoP_inj : Function.Injective toP := by
        intro i j hij
        have hker : RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 i)) =
            RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 j)) := congrArg Subtype.val hij
        obtain ⟨rj, hrj⟩ := Ideal.Quotient.mk_surjective (rootOf j)
        have hmem_j : sfRoot c hc - algebraMap O (𝓞 (SqfreeKummerField c hc)) rj ∈
            RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 j)) := by
          rw [RingHom.mem_ker, map_sub, splitHom_sfRoot, splitHom_algebraMap, hrj, sub_self]
        rw [← hker, RingHom.mem_ker, map_sub, splitHom_sfRoot, splitHom_algebraMap, hrj,
          sub_eq_zero] at hmem_j
        have hωeq : red q₀ ω ^ (i : ℕ) = red q₀ ω ^ (j : ℕ) :=
          mul_left_cancel₀ hr₀_ne hmem_j
        have hζeq : ζ₃ ^ (i : ℕ) = ζ₃ ^ (j : ℕ) :=
          (red_ω_pow_eq_iff hq₀.1 hq₀.2.2).mp hωeq
        have hordζ : orderOf ζ₃ = 3 := isPrimitiveRoot_ζ₃.eq_orderOf.symm
        have hfin : IsOfFinOrder ζ₃ :=
          isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, isPrimitiveRoot_ζ₃.pow_eq_one⟩
        have hmod : (i : ℕ) ≡ (j : ℕ) [MOD orderOf ζ₃] := hfin.pow_eq_pow_iff_modEq.mp hζeq
        rw [hordζ] at hmod
        ext
        rw [Nat.ModEq] at hmod
        have hi := i.2; have hj := j.2
        omega
      have hcard_ge3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) := by
        simpa using Fintype.card_le_of_injective toP htoP_inj
      have hcard_le3 : Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) ≤ 3 := by
        calc
          Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)))
              = ∑ _P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)), 1 := by simp
          _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
                P.1.ramificationIdx O * P.1.inertiaDeg O :=
              Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
          _ = 3 := hsum_ef
      have hcard3 : Fintype.card (v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc))) = 3 := by
        omega
      have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
          P.1.inertiaDeg O = 1 := by
        intro P
        by_contra hne1
        have hge2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
        have hgt : 3 < ∑ Q : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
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
      have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
          (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 3 := by
        have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
            (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)) = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
          fun P => by rw [hnorm_P P, hall1 P, pow_one]
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard3]
      rw [hprod_eq, hres1]
      ring
    · -- SUBCASE 2B: Inert (`cubicRes c q₀ ∈ {ζ₃, ζ₃²}`, `g = 1, e = 1, f = 3`)
      have : Fact (IsPrimaryPrime q₀) := ⟨hq₀⟩
      have hno : ∀ r : Res q₀, r ^ 3 ≠ red q₀ c :=
        no_cube_root_mod_of_cubicRes_ne_one hq₀ hq₀c hres1
      have hirr : Irreducible (X ^ 3 - C (red q₀ c) : (Res q₀)[X]) :=
        irreducible_X_cube_sub_C_of_no_root hno
      obtain ⟨P₀⟩ := hne_emp
      have hP₀_max : P₀.1.IsMaximal := by
        have hne_bot : P₀.1 ≠ ⊥ := fun h0 => v.ne_bot (by
          have := P₀.2.2.over
          rw [h0, Ideal.under_def,
            Ideal.comap_bot_of_injective (algebraMap O (𝓞 (SqfreeKummerField c hc)))
              (algebraMap_O_OL_injective (SqfreeKummerField c hc))] at this
          exact this)
        exact P₀.2.1.isMaximal hne_bot
      have hlo₀ : P₀.1.LiesOver (Ideal.span ({q₀} : Set O)) := hq₀_span ▸ P₀.2.2
      have hq₀_max : (Ideal.span ({q₀} : Set O)).IsMaximal := isMaximal_span hq₀.1
      let : Field (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
      have hf_eq : P₀.1.inertiaDeg O =
          Module.finrank (Res q₀) (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) :=
        Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({q₀} : Set O)) P₀.1
      -- Show `3 ≤ Module.finrank (Res q₀) (𝓞 L ⧸ P₀)` via `minpoly` of `red_{P₀}(α)`
      have hf_ge3 : 3 ≤ P₀.1.inertiaDeg O := by
        rw [hf_eq]
        set z : 𝓞 (SqfreeKummerField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (sfRoot c hc)
        have hz3 : z ^ 3 = algebraMap (Res q₀) (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) (red q₀ c) := by
          have h1 : z ^ 3 = Ideal.Quotient.mk P₀.1 (sfRoot c hc ^ 3) := (map_pow _ _ 3).symm
          rw [h1, sfRoot_cube]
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
        have hdim_adjoin : Module.finrank (Res q₀) (IntermediateField.adjoin (Res q₀) {z}) = 3 := by
          rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq, natDegree_X_pow_sub_C]
        have hle : Module.finrank (Res q₀) (IntermediateField.adjoin (Res q₀) {z}) ≤
            Module.finrank (Res q₀) (𝓞 (SqfreeKummerField c hc) ⧸ P₀.1) :=
          Submodule.finrank_le (IntermediateField.adjoin (Res q₀) {z}).toSubalgebra.toSubmodule
        omega
      have hcard1 : Finset.univ = ({P₀} : Finset _) := by
        ext P
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        by_contra hne
        have hsub : P.1.ramificationIdx O * P.1.inertiaDeg O +
            P₀.1.ramificationIdx O * P₀.1.inertiaDeg O ≤
            ∑ Q : v.asIdeal.primesOver (𝓞 (SqfreeKummerField c hc)),
              Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
          have hpair : ({P, P₀} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset hpair (f := fun Q =>
            Q.1.ramificationIdx O * Q.1.inertiaDeg O)
          rwa [Finset.sum_pair hne] at hle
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
      have hne0 : cubicRes c q₀ ≠ 0 := by
        rwa [Ne, cubicRes_eq_zero_iff]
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

/-! ### Section 6: Master factorization & ERH nonvanishing for ALL squarefree conductors -/

/-- Transitivity of `IsInducedBy`. -/
theorem isInducedBy_trans {χ₁ χ₂ χ₃ : Character} (h₁₂ : IsInducedBy χ₁ χ₂)
    (h₂₃ : IsInducedBy χ₂ χ₃) : IsInducedBy χ₁ χ₃ := by
  obtain ⟨S, hS0, hS1⟩ := h₁₂
  obtain ⟨T, hT0, hT1⟩ := h₂₃
  refine ⟨S ∪ T, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases hvS : v ∈ S
    · exact hS0 v hvS
    · have hvT : v ∈ T := (Finset.mem_union.mp hv).resolve_left hvS
      rw [hS1 v hvS, hT0 v hvT]
  · rw [Finset.mem_union, not_or] at hv
    rw [hS1 v hv.1, hT1 v hv.2]

/-- The prime `(1 - ω)` above `3` as a point of `HeightOneSpectrum O`. -/
def primeOneSubω : HeightOneSpectrum O where
  asIdeal := Ideal.span ({1 - ω} : Set O)
  isPrime := (Ideal.span_singleton_prime prime_one_sub_ω.ne_zero).mpr prime_one_sub_ω
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact prime_one_sub_ω.ne_zero

/-- The imprimitive `cubicHeckeChar c` (modulus `9 * c`) is induced by the primitive
`cubicHeckeCharUnram c` (modulus `c`): they differ only at `v = (1 - ω)`. -/
theorem isInducedBy_cubicHeckeChar_cubicHeckeCharUnram (c : O)
    (hc : IsUnramifiedCubicConductor c) :
    IsInducedBy (cubicHeckeChar c hc.1) (cubicHeckeCharUnram c hc) := by
  refine ⟨{primeOneSubω}, fun v hv => ?_, fun v hv => ?_⟩
  · rw [Finset.mem_singleton] at hv
    subst hv
    exact (idealChar_cubicHeckeChar_eq_zero_of_dvd hc.1 prime_one_sub_ω
      (dvd_mul_of_dvd_left one_sub_ω_dvd_three c)).1
  · rw [Finset.mem_singleton] at hv
    obtain ⟨q, hq, hvq⟩ := heightOne_exists_prime_gen v
    have hqω : ¬ Associated q (1 - ω) := fun hass => hv (HeightOneSpectrum.ext (by
      rw [hvq]
      exact Ideal.span_singleton_eq_span_singleton.mpr hass))
    rw [hvq]
    by_cases hqc : q ∣ c
    · rw [(idealChar_cubicHeckeChar_eq_zero_of_dvd hc.1 hq (dvd_mul_of_dvd_right hqc 3)).1,
        idealChar_cubicHeckeCharUnram_eq_zero_of_dvd c hc hq hqc]
    · have hq₀ : IsPrimaryPrime (primPart q) := primPart_isPrimaryPrime hq hqω
      have hspan : Ideal.span ({q} : Set O) = Ideal.span ({primPart q} : Set O) :=
        Ideal.span_singleton_eq_span_singleton.mpr (primPart_associated q).symm
      have hq₀c : ¬ primPart q ∣ c := fun h => hqc ((primPart_associated q).symm.dvd.trans h)
      rw [hspan, idealChar_cubicHeckeChar_span_primPrime c hc.1 hq₀,
        idealChar_cubicHeckeCharUnram_span_primPrime c hc hq₀ hq₀c]

/-- **Dedekind factorization for unramified conductors (primitive form)**:
`ζ_{ℚ(ω, c^{1/3})}(s) = ζ_{ℚ(ω)}(s) · L(χ_c, s) · L(χ_c², s)` with `χ_c` of modulus `c`. -/
def hasDedekindFactorization_cubicHeckeCharUnram (c : O) (hc : IsUnramifiedCubicConductor c)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeCharUnram c hc)) :
    HasDedekindFactorization χ (SqfreeKummerField c hc.toSquarefree) :=
  hasDedekindFactorization_of_local_euler_over_K (SqfreeKummerField c hc.toSquarefree) 3
    ![trivCharacter, cubicHeckeCharUnram c hc, cubicHeckeCharUnramSq c hc]
    ⟨1, hind⟩ (fun v s _ => local_euler_factor_unramified hc.toSquarefree hc v s)

/-- **Dedekind factorization for unramified conductors**, for every `χ` induced by
`cubicHeckeChar c` (in particular `cubicHeckeChar c` itself). -/
def hasDedekindFactorization_cubicHeckeChar_unramified (c : O)
    (hc : IsUnramifiedCubicConductor c) {χ : Character}
    (hind : IsInducedBy χ (cubicHeckeChar c hc.1)) :
    HasDedekindFactorization χ (SqfreeKummerField c hc.toSquarefree) :=
  hasDedekindFactorization_cubicHeckeCharUnram c hc
    (isInducedBy_trans hind (isInducedBy_cubicHeckeChar_cubicHeckeCharUnram c hc))

/-- **ERH nonvanishing for unramified conductors**: verbatim
`ERH.ExtendedRiemannHypothesis (SqfreeKummerField c _)` implies `LFunction χ s ≠ 0`
on `1 / 2 < s.re`, `s ≠ 1`, for every `χ` induced by `cubicHeckeChar c`. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeChar_unramified (c : O)
    (hc : IsUnramifiedCubicConductor c) {χ : Character}
    (hind : IsInducedBy χ (cubicHeckeChar c hc.1))
    (hERH : ERH.ExtendedRiemannHypothesis (SqfreeKummerField c hc.toSquarefree))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_cubicHeckeChar_unramified c hc hind) hERH hs hs1

/-- ERH nonvanishing for every `χ` induced by the primitive character `cubicHeckeCharUnram c`. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeCharUnram (c : O)
    (hc : IsUnramifiedCubicConductor c) {χ : Character}
    (hind : IsInducedBy χ (cubicHeckeCharUnram c hc))
    (hERH : ERH.ExtendedRiemannHypothesis (SqfreeKummerField c hc.toSquarefree))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_cubicHeckeCharUnram c hc hind) hERH hs hs1

/-- ERH nonvanishing for the primitive character `cubicHeckeCharUnram c` itself. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeCharUnram_self (c : O)
    (hc : IsUnramifiedCubicConductor c)
    (hERH : ERH.ExtendedRiemannHypothesis (SqfreeKummerField c hc.toSquarefree))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (cubicHeckeCharUnram c hc) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_cubicHeckeCharUnram c hc (IsInducedBy.refl _) hERH hs hs1

/-- **Dedekind factorization for ALL squarefree non-cube conductors** `c : O`: for every `χ`
induced by `cubicHeckeChar c`, `ζ_{ℚ(ω, c^{1/3})}` factors through `χ`. Ramified conductors use
`CubicKummerERH.hasDedekindFactorization_cubicHeckeChar` (the field is definitionally the same),
unramified ones use `hasDedekindFactorization_cubicHeckeChar_unramified`. -/
def hasDedekindFactorization_cubicHeckeChar_all_squarefree (c : O)
    (hc : IsSquarefreeCubicConductor c) {χ : Character}
    (hind : IsInducedBy χ (cubicHeckeChar c hc.1)) :
    HasDedekindFactorization χ (SqfreeKummerField c hc) :=
  if hr : IsRamifiedCubicConductor c then
    hasDedekindFactorization_cubicHeckeChar c hr hind
  else
    hasDedekindFactorization_cubicHeckeChar_unramified c (isUnramified_of_not_isRamified hc hr)
      hind

/-- **ERH nonvanishing for ALL squarefree non-cube cubic conductors** `c : O`: verbatim
`ERH.ExtendedRiemannHypothesis (SqfreeKummerField c hc)` implies `LFunction χ s ≠ 0`
for all `1 / 2 < s.re`, `s ≠ 1`, and every `χ` induced by `cubicHeckeChar c`. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeChar_all_squarefree (c : O)
    (hc : IsSquarefreeCubicConductor c) {χ : Character}
    (hind : IsInducedBy χ (cubicHeckeChar c hc.1))
    (hERH : ERH.ExtendedRiemannHypothesis (SqfreeKummerField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_cubicHeckeChar_all_squarefree c hc hind) hERH hs hs1

/-! ### Certified examples: both branches at `(1 - ω)` occur -/

/-- `c = 10 = 2 · 5` (`10 ≡ 1 (mod 9)`) is an unramified conductor; `(1 - ω)` splits. -/
theorem isUnramifiedCubicConductor_ten : IsUnramifiedCubicConductor (10 : O) := by
  have h2p : Prime ((2 : ℕ) : O) := prime_natCast_of_mod_three_eq_two Nat.prime_two (by norm_num)
  have h5p : Prime ((5 : ℕ) : O) :=
    prime_natCast_of_mod_three_eq_two (by norm_num) (by norm_num)
  have h10 : (10 : O) = ((2 : ℕ) : O) * ((5 : ℕ) : O) := by norm_num
  have hN10 : N (10 : O) = 100 := by
    rw [show (10 : O) = ((10 : ℕ) : O) by norm_num, N_natCast]
    norm_num
  have hNass : ∀ π p : O, Prime π → Prime p → π ∣ p → N π = N p := by
    intro π p hπ hp hdvd
    obtain ⟨u, hu⟩ := hπ.irreducible.associated_of_dvd hp.irreducible hdvd
    rw [← hu, N_mul, (isUnit_iff_N_eq_one _).mp u.isUnit, mul_one]
  refine ⟨fun h => ?_, fun π hπ hdvd hsq => ?_, fun h => ?_, Or.inl ?_, fun h => ?_⟩
  · have h0 := (N_eq_zero_iff _).mpr h
    rw [hN10] at h0
    norm_num at h0
  · have hNsq := N_dvd_of_dvd hsq
    rw [sq, N_mul, hN10] at hNsq
    rw [h10] at hdvd
    rcases hπ.dvd_or_dvd hdvd with h2 | h5
    · rw [hNass π _ hπ h2p h2, N_natCast] at hNsq
      norm_num at hNsq
    · rw [hNass π _ hπ h5p h5, N_natCast] at hNsq
      norm_num at hNsq
  · have hN := N_dvd_of_dvd h
    rw [N_one_sub_ω, hN10] at hN
    norm_num at hN
  · refine ⟨(1 - ω) * ω, ?_⟩
    rw [show (1 - ω) ^ 3 * ((1 - ω) * ω) = ((1 - ω) ^ 2) ^ 2 * ω by ring,
      one_sub_ω_sq_eq_neg_three_mul]
    linear_combination (-9 : O) * ω_cube
  · rw [isUnit_iff_N_eq_one, hN10] at h
    norm_num at h

/-- At `c = 10` the prime `(1 - ω)` splits: `χ_c((1 - ω)) = 1`. -/
theorem idealChar_cubicHeckeCharUnram_ten_one_sub_ω :
    idealChar (cubicHeckeCharUnram _ isUnramifiedCubicConductor_ten)
      (Ideal.span ({1 - ω} : Set O)) = 1 := by
  have hprim : IsPrimary (10 : O) := ⟨3, by norm_num⟩
  have ht : primPart (10 : O) - 1 = (1 - ω) ^ 3 * ((1 - ω) * ω) := by
    rw [primPart_eq_self hprim,
      show (1 - ω) ^ 3 * ((1 - ω) * ω) = ((1 - ω) ^ 2) ^ 2 * ω by ring,
      one_sub_ω_sq_eq_neg_three_mul]
    linear_combination (-9 : O) * ω_cube
  rw [idealChar_cubicHeckeCharUnram_one_sub_ω]
  exact (cubicJacobi_one_sub_ω_of_unramified isUnramifiedCubicConductor_ten ht).1
    (dvd_mul_right _ _)

/-- `c = 4 - 3ω` (`N = 37`) is an unramified conductor. -/
theorem isUnramifiedCubicConductor_four_sub_three_ω :
    IsUnramifiedCubicConductor (coordinateElement 4 (-3)) := by
  have hN : N (coordinateElement 4 (-3)) = 37 := by rw [N_coordinateElement]; norm_num
  have hp : Prime (coordinateElement 4 (-3)) := by
    rw [UniqueFactorizationMonoid.irreducible_iff_prime.symm]
    refine ⟨by rw [isUnit_iff_N_eq_one, hN]; norm_num, fun u v huv => ?_⟩
    have hN' : 37 = N u * N v := by rw [← hN, huv, N_mul]
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp ⟨N v, hN'⟩ with h1 | h37
    · exact Or.inl ((isUnit_iff_N_eq_one u).mpr h1)
    · right
      rw [isUnit_iff_N_eq_one]
      rw [h37] at hN'
      omega
  refine ⟨hp.ne_zero, fun π hπ hdvd hsq => ?_, fun h => ?_, Or.inl ?_, fun h => ?_⟩
  · have hNsq := N_dvd_of_dvd hsq
    rw [sq, N_mul, hN] at hNsq
    have hNgt : 1 < N π := by
      have hpos := N_pos hπ.ne_zero
      have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
      omega
    have hπdvd : N π ∣ 37 := dvd_trans (dvd_mul_right _ _) hNsq
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp hπdvd with h1 | h37
    · omega
    · rw [h37] at hNsq
      have := Nat.le_of_dvd (by norm_num) hNsq
      omega
  · have hN3 := N_dvd_of_dvd h
    rw [N_one_sub_ω, hN] at hN3
    norm_num at hN3
  · refine ⟨-ω ^ 2, ?_⟩
    simp only [coordinateElement, omega_eq_ω]
    push_cast
    linear_combination (1 - ω) * three_eq_one_sub_ω_sq_mul
  · rw [isUnit_iff_N_eq_one, hN] at h
    norm_num at h

/-- At `c = 4 - 3ω` the prime `(1 - ω)` is inert: `χ_c((1 - ω)) ∈ {ζ₃, ζ₃²}`. -/
theorem idealChar_cubicHeckeCharUnram_four_sub_three_ω_one_sub_ω :
    idealChar (cubicHeckeCharUnram _ isUnramifiedCubicConductor_four_sub_three_ω)
        (Ideal.span ({1 - ω} : Set O)) = ζ₃ ∨
      idealChar (cubicHeckeCharUnram _ isUnramifiedCubicConductor_four_sub_three_ω)
        (Ideal.span ({1 - ω} : Set O)) = ζ₃ ^ 2 := by
  have hprim : IsPrimary (coordinateElement 4 (-3)) :=
    (isPrimary_coordinateElement_iff 4 (-3)).mpr ⟨by norm_num, by norm_num⟩
  have ht : primPart (coordinateElement 4 (-3)) - 1 = (1 - ω) ^ 3 * (-ω ^ 2) := by
    rw [primPart_eq_self hprim]
    simp only [coordinateElement, omega_eq_ω]
    push_cast
    linear_combination (1 - ω) * three_eq_one_sub_ω_sq_mul
  have htω : ¬ (1 - ω) ∣ -ω ^ 2 := fun h =>
    prime_one_sub_ω.not_isUnit (isUnit_of_dvd_unit h (isUnit_ω.pow 2).neg)
  rw [idealChar_cubicHeckeCharUnram_one_sub_ω]
  exact (cubicJacobi_one_sub_ω_of_unramified isUnramifiedCubicConductor_four_sub_three_ω ht).2 htω

end

end HeckeOnERH.CubicUnramifiedERH
