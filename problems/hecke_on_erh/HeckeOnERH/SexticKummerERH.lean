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
import HeckeOnERH.QuadraticKummerERH
import HeckeOnERH.CubicUnramifiedERH

/-!
# Sextic Kummer Compositum `K(√c₂, c₃^{1/3})` & Complete `d ∣ 6` Hecke ERH Package

Proves the exact 6-factor Dedekind zeta factorization and verbatim ERH nonvanishing on
`{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}` for **ALL sextic Kummer composita `L₆ = ℚ(ω, √c₂, c₃^{1/3})`**
(including **pure sextic** fields `ℚ(ω, c^{1/6})` when `c₂ = c₃ = c`) for EVERY squarefree
non-square `c₂ ∈ ℤ[ω]` and EVERY squarefree non-cube `c₃ ∈ ℤ[ω]` (ZERO congruence restrictions at
`2` or `3`!):

1. **General Hecke character product `charMul χ₁ χ₂`**:
   Modulus `χ₁.modulus * χ₂.modulus`, period `χ₁.period * χ₂.period`, with exact ideal-level
   multiplicativity `idealChar (charMul χ₁ χ₂) I = idealChar χ₁ I * idealChar χ₂ I` for ALL ideals
   `I : Ideal O`, preserving `IsInducedBy` in both arguments.
2. **Compositum field `CompositumQuad c₂ hc₂ L₃ hdeg3 := AdjoinRoot (X^2 - C (c₂ : L₃))`**:
   Over ANY cubic extension `L₃ / K` (`[L₃ : K] = 3`), `X^2 - c₂` remains irreducible (since
   `2 ∤ 3`), giving `[L₆ : L₃] = 2`, `[L₆ : K] = 6`, `[L₆ : ℚ] = 12`, `rank_O (𝓞 L₆) = 6`,
   with canonical embeddings of BOTH `QuadKummerField c₂ hc₂` and `L₃` into `L₆`.
3. **Exact 9-case local Euler factor at every prime `v : HeightOneSpectrum O`**:
   - Reads off `(e₂, f₂, g₂)` in `L₂` and `(e₃, f₃, g₃)` in `L₃` directly from their local Euler
     factor identities evaluated at `s = 2` (strict monotonicity of `(1-t)^3 < (1-t)^2 <
     (1-t)(1-t^2) < 1-t < 1-t^3` for `0 < t < 1`).
   - Tower multiplicativity (`Ideal.ramificationIdx'_algebra_tower` / `Ideal.inertiaDeg_tower`)
     and lying-over (`Ideal.exists_ideal_over_prime_of_isIntegral`) immediately fix `(e₆, f₆, g₆)`
     in 8 of the 9 splitting combinations.
   - In the 9th case (`v` completely split in both `L₂` and `L₃`), explicit quadratic splitting
     homomorphisms over each of the `3` primes `P₃ ∣ v` of `𝓞 L₃` (using `2 * c₂ * x ∈ (𝓞 L₃)[α₆]`
     for odd `v` and `quadPrimPart c₂ * x ∈ (𝓞 L₃)[β₆]` for `v = ⟨2⟩`) produce `3 × 2 = 6`
     distinct primes of `𝓞 L₆` over `v`.
   - Hence `ζ_{L₆}(s) = ζ_K(s) · L(χ₂, s) · L(χ₃, s) · L(χ₃², s) · L(χ₂ χ₃, s) · L(χ₂ χ₃², s)`.
4. **Master `d ∣ 6` ERH Nonvanishing Theorems**:
   - Simultaneous ERH nonvanishing on `1 / 2 < s.re, s ≠ 1` for ALL 6 primitive characters (orders
     `d ∈ {1, 2, 3, 6}`) and ANY character induced by them — including `charMul (quadHeckeChar c₂)
     (cubicHeckeChar c₃)` of modulus `36 * c₂ * c₃`!
   - Pure sextic specialization `K(c^{1/6})` for every squarefree `c` that is neither a square nor
     a cube, certified on EVERY prime `π` of `ℤ[ω]` (and infinite family `c = 2 * (1 - ω) * π`).
-/

set_option autoImplicit false

namespace HeckeOnERH.SexticKummerERH

open Algebra Complex Filter Ideal IsDedekindDomain NumberField Polynomial UniqueFactorizationMonoid
open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeOnERH.CubicSupplements HeckeOnERH.CubicKummerERH
open HeckeOnERH.CubicUnramifiedERH HeckeOnERH.QuadraticReciprocity HeckeOnERH.QuadraticKummerERH
open HeckeBridge
open OAI.SevenEighths.HeckeFamily (K Character coordinateElement omega elementCoeff LFunction)
open scoped BigOperators Topology
open Classical

noncomputable section

/-! ### Section 1: General Hecke Character Product `charMul` -/

private lemma mul_ideal_ne_bot {I J : Ideal O} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
  intro hbot
  have hmem : a * b ∈ I * J := Ideal.mul_mem_mul haI hbJ
  rw [hbot, Ideal.mem_bot] at hmem
  exact mul_ne_zero ha0 hb0 hmem

private lemma isUnit_mk_mul_iff {I J : Ideal O} (α : O) :
    IsUnit (Ideal.Quotient.mk (I * J) α) ↔
      IsUnit (Ideal.Quotient.mk I α) ∧ IsUnit (Ideal.Quotient.mk J α) := by
  constructor
  · intro hu
    have h1 := hu.map (Ideal.Quotient.factor (Ideal.mul_le_right (I := I) (J := J)))
    have h2 := hu.map (Ideal.Quotient.factor (Ideal.mul_le_left (I := I) (J := J)))
    exact ⟨by simpa using h2, by simpa using h1⟩
  · rintro ⟨huI, huJ⟩
    obtain ⟨y₁, hy₁⟩ := huI.exists_right_inv
    obtain ⟨y₂, hy₂⟩ := huJ.exists_right_inv
    obtain ⟨β₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
    obtain ⟨β₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
    have h1 : α * β₁ - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy₁, sub_self]
    have h2 : α * β₂ - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy₂, sub_self]
    have h12 : (α * β₁ - 1) * (α * β₂ - 1) ∈ I * J := Ideal.mul_mem_mul h1 h2
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (I * J) (β₁ + β₂ - α * β₁ * β₂), ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (I * J)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    have hid : α * (β₁ + β₂ - α * β₁ * β₂) - 1 = -((α * β₁ - 1) * (α * β₂ - 1)) := by ring
    rw [hid]
    exact (I * J).neg_mem h12

/-- Product of two Hecke characters `χ₁, χ₂` of `O = ℤ[ω]` with modulus `χ₁.modulus * χ₂.modulus`
and period `χ₁.period * χ₂.period`. -/
def charMul (χ₁ χ₂ : Character) : Character where
  modulus := χ₁.modulus * χ₂.modulus
  modulus_ne_bot := mul_ideal_ne_bot χ₁.modulus_ne_bot χ₂.modulus_ne_bot
  residue :=
    let φ₁ : O ⧸ (χ₁.modulus * χ₂.modulus) →+* O ⧸ χ₁.modulus :=
      Ideal.Quotient.factor (Ideal.mul_le_left (I := χ₁.modulus) (J := χ₂.modulus))
    let φ₂ : O ⧸ (χ₁.modulus * χ₂.modulus) →+* O ⧸ χ₂.modulus :=
      Ideal.Quotient.factor (Ideal.mul_le_right (I := χ₁.modulus) (J := χ₂.modulus))
    { toFun := fun x => χ₁.residue (φ₁ x) * χ₂.residue (φ₂ x)
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul]; ring
      map_nonunit' := fun x hx => by
        obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hnot : ¬ IsUnit (Ideal.Quotient.mk χ₁.modulus α) ∨
            ¬ IsUnit (Ideal.Quotient.mk χ₂.modulus α) := by
          by_contra h
          push Not at h
          exact hx ((isUnit_mk_mul_iff α).mpr h)
        rcases hnot with h1 | h2
        · have hφ1 : φ₁ (Ideal.Quotient.mk _ α) = Ideal.Quotient.mk χ₁.modulus α := rfl
          rw [hφ1, MulChar.map_nonunit _ h1, zero_mul]
        · have hφ2 : φ₂ (Ideal.Quotient.mk _ α) = Ideal.Quotient.mk χ₂.modulus α := rfl
          rw [hφ2, MulChar.map_nonunit _ h2, mul_zero] }
  unit_trivial u := by
    change χ₁.residue (Ideal.Quotient.mk χ₁.modulus (u : O)) *
        χ₂.residue (Ideal.Quotient.mk χ₂.modulus (u : O)) = 1
    rw [χ₁.unit_trivial u, χ₂.unit_trivial u, mul_one]
  period := χ₁.period * χ₂.period
  period_pos := Nat.mul_pos χ₁.period_pos χ₂.period_pos
  period_mem := by
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_mul χ₁.period_mem χ₂.period_mem

/-- Exact ideal-level multiplicativity of `charMul`: holds for EVERY ideal `I : Ideal O`! -/
theorem idealChar_charMul (χ₁ χ₂ : Character) (I : Ideal O) :
    idealChar (charMul χ₁ χ₂) I = idealChar χ₁ I * idealChar χ₂ I := by
  by_cases hI : I = ⊥
  · rw [hI, idealChar_bot, idealChar_bot, idealChar_bot, zero_mul]
  · set g := Submodule.IsPrincipal.generator I
    have hspan : I = Ideal.span ({g} : Set O) :=
      (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg0 : g ≠ 0 := fun h => hI (by rw [hspan, h, Ideal.span_singleton_zero])
    rw [hspan, idealChar_span_singleton _ hg0, idealChar_span_singleton _ hg0,
      idealChar_span_singleton _ hg0]
    rfl

theorem isInducedBy_trans_sextic {χ₁ χ₂ χ₃ : Character}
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

theorem isInducedBy_charMul {χ₁ χ₁' χ₂ χ₂' : Character}
    (h1 : IsInducedBy χ₁ χ₁') (h2 : IsInducedBy χ₂ χ₂') :
    IsInducedBy (charMul χ₁ χ₂) (charMul χ₁' χ₂') := by
  rcases h1 with ⟨S₁, h10, h11⟩
  rcases h2 with ⟨S₂, h20, h21⟩
  refine ⟨S₁ ∪ S₂, fun v hv => ?_, fun v hv => ?_⟩
  · rw [idealChar_charMul]
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rw [h10 v hv1, zero_mul]
    · rw [h20 v hv2, mul_zero]
  · have hv1 : v ∉ S₁ := fun h => hv (Finset.mem_union_left S₂ h)
    have hv2 : v ∉ S₂ := fun h => hv (Finset.mem_union_right S₁ h)
    rw [idealChar_charMul, idealChar_charMul, h11 v hv1, h21 v hv2]

/-! ### Section 2: Degree-2 × Degree-3 Compositum `CompositumQuad c₂ hc₂ L₃` -/

section CompositumField

variable (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
variable (L₃ : Type) [Field L₃] [Algebra K L₃]

/-- The quadratic Kummer polynomial `X^2 - C (c₂ : L₃)` over the cubic field `L₃`. -/
def quadPolyOver : L₃[X] := X ^ 2 - C (algebraMap K L₃ (c₂ : K))

lemma quadPolyOver_monic : (quadPolyOver c₂ L₃).Monic :=
  monic_X_pow_sub_C _ (by norm_num)

lemma quadPolyOver_natDegree : (quadPolyOver c₂ L₃).natDegree = 2 :=
  natDegree_X_pow_sub_C

lemma quadPolyOver_ne_zero : quadPolyOver c₂ L₃ ≠ 0 :=
  (quadPolyOver_monic c₂ L₃).ne_zero

include hc₂ in
/-- Since `[L₃ : K] = 3` is odd and `X^2 - c₂` is irreducible over `K`, `X^2 - c₂` remains
irreducible over `L₃`! -/
theorem irreducible_quadPolyOver (hdeg3 : Module.finrank K L₃ = 3) :
    Irreducible (quadPolyOver c₂ L₃) := by
  refine irreducible_monic_quad_of_no_root (quadPolyOver_monic c₂ L₃)
    (quadPolyOver_natDegree c₂ L₃) fun r hr => ?_
  simp only [quadPolyOver, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  have haeval : aeval r (quadPoly c₂) = 0 := by
    simp only [quadPoly, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hr
  have hint : IsIntegral K r := ⟨quadPoly c₂, quadPoly_monic c₂, by simpa [aeval_def] using haeval⟩
  have hmin : minpoly K r = quadPoly c₂ :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_quadPoly hc₂) haeval
      (quadPoly_monic c₂)).symm
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim2 : Module.finrank K (IntermediateField.adjoin K {r}) = 2 := by
    rw [pb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin, quadPoly_natDegree]
  have hmul := Module.finrank_mul_finrank K (IntermediateField.adjoin K {r}) L₃
  rw [hdim2, hdeg3] at hmul
  omega

/-- The degree-6 compositum field `L₆ = L₃(√c₂) = AdjoinRoot (X^2 - C (c₂ : L₃))`. -/
def CompositumQuad (c₂ : O) (_hc₂ : IsSquarefreeNonSquare c₂)
    (L₃ : Type) [Field L₃] [Algebra K L₃] (_hdeg3 : Module.finrank K L₃ = 3) : Type :=
  AdjoinRoot (quadPolyOver c₂ L₃)

variable [NumberField L₃]
variable (hdeg3 : Module.finrank K L₃ = 3)

instance instFieldCompositumQuad : Field (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  let : Fact (Irreducible (quadPolyOver c₂ L₃)) := ⟨irreducible_quadPolyOver c₂ hc₂ L₃ hdeg3⟩
  inferInstanceAs (Field (AdjoinRoot (quadPolyOver c₂ L₃)))

instance instAlgebraL3CompositumQuad : Algebra L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  inferInstanceAs (Algebra L₃ (AdjoinRoot (quadPolyOver c₂ L₃)))

instance instAlgebraKCompositumQuad : Algebra K (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  ((algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)).comp (algebraMap K L₃)).toAlgebra

instance instIsScalarTowerKL3CompositumQuad :
    IsScalarTower K L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instCharZeroCompositumQuad : CharZero (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  charZero_of_injective_algebraMap (algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)).injective

instance instIsScalarTowerQKCompositumQuad :
    IsScalarTower ℚ K (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (CompositumQuad c₂ hc₂ L₃ hdeg3))
      ((algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3)).comp (algebraMap ℚ K))) q

instance instIsScalarTowerQL3CompositumQuad :
    IsScalarTower ℚ L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (CompositumQuad c₂ hc₂ L₃ hdeg3))
      ((algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)).comp (algebraMap ℚ L₃))) q

def compPowerBasis : PowerBasis L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  AdjoinRoot.powerBasis (quadPolyOver_ne_zero c₂ L₃)

omit [NumberField L₃] in
lemma compPowerBasis_dim : (compPowerBasis c₂ hc₂ L₃ hdeg3).dim = 2 := by
  simp [compPowerBasis, AdjoinRoot.powerBasis_dim, quadPolyOver_natDegree]

instance instFiniteDimensionalL3CompositumQuad :
    FiniteDimensional L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  (compPowerBasis c₂ hc₂ L₃ hdeg3).finite

instance instFiniteDimensionalKCompositumQuad [IsScalarTower ℚ K L₃] :
    FiniteDimensional K (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  Module.Finite.trans L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)

instance instNumberFieldCompositumQuad : NumberField (CompositumQuad c₂ hc₂ L₃ hdeg3) where
  to_charZero := instCharZeroCompositumQuad c₂ hc₂ L₃ hdeg3
  to_finiteDimensional := Module.Finite.trans L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)

omit [NumberField L₃] in
lemma finrank_L3_compositumQuad :
    Module.finrank L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) = 2 := by
  rw [(compPowerBasis c₂ hc₂ L₃ hdeg3).finrank, compPowerBasis_dim]

lemma finrank_K_compositumQuad :
    Module.finrank K (CompositumQuad c₂ hc₂ L₃ hdeg3) = 6 := by
  rw [← Module.finrank_mul_finrank K L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3), hdeg3,
    finrank_L3_compositumQuad]

lemma finrank_rat_compositumQuad :
    Module.finrank ℚ (CompositumQuad c₂ hc₂ L₃ hdeg3) = 12 := by
  have hK : Module.finrank ℚ K = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [hfr, Nat.totient_prime Nat.prime_three]
  rw [← Module.finrank_mul_finrank ℚ K (CompositumQuad c₂ hc₂ L₃ hdeg3), hK,
    finrank_K_compositumQuad]

lemma finrank_O_ringOfIntegers_compositumQuad :
    Module.finrank O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) = 6 := by
  have hfin : Module.Finite O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
  have hfree : Module.Free O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    Module.free_of_finite_type_torsion_free'
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  have h12 : Module.finrank ℤ (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) = 12 := by
    rw [NumberField.RingOfIntegers.rank, finrank_rat_compositumQuad]
  have hmul : Module.finrank ℤ O * Module.finrank O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) =
      Module.finrank ℤ (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    Module.finrank_mul_finrank ℤ O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
  rw [h2, h12] at hmul
  omega

/-- The root `α₆ = √c₂` in `CompositumQuad c₂ hc₂ L₃ hdeg3`. -/
def compAlphaL : CompositumQuad c₂ hc₂ L₃ hdeg3 := AdjoinRoot.root (quadPolyOver c₂ L₃)

omit [NumberField L₃] in
lemma compAlphaL_sq :
    compAlphaL c₂ hc₂ L₃ hdeg3 ^ 2 =
      algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap K L₃ (c₂ : K)) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (quadPolyOver c₂ L₃))
      (AdjoinRoot.root (quadPolyOver c₂ L₃)) (X ^ 2 - C (algebraMap K L₃ (c₂ : K))) = 0 :=
    AdjoinRoot.eval₂_root (quadPolyOver c₂ L₃)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `α₆ ∈ 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)`. -/
def compAlpha : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  ⟨compAlphaL c₂ hc₂ L₃ hdeg3, by
    have hO : IsIntegral O (compAlphaL c₂ hc₂ L₃ hdeg3) := by
      refine ⟨X ^ 2 - C c₂, monic_X_pow_sub_C c₂ (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact compAlphaL_sq c₂ hc₂ L₃ hdeg3
    exact isIntegral_trans (A := O) (compAlphaL c₂ hc₂ L₃ hdeg3) hO⟩

omit [NumberField L₃] in
lemma compAlpha_sq :
    compAlpha c₂ hc₂ L₃ hdeg3 ^ 2 =
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) c₂ := by
  apply Subtype.ext
  exact compAlphaL_sq c₂ hc₂ L₃ hdeg3

/-- Canonical `K`-algebra embedding
`QuadKummerField c₂ hc₂ →ₐ[K] CompositumQuad c₂ hc₂ L₃ hdeg3`. -/
def quadToCompositum :
    QuadKummerField c₂ hc₂ →ₐ[K] CompositumQuad c₂ hc₂ L₃ hdeg3 where
  toRingHom := AdjoinRoot.lift (algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3))
    (compAlphaL c₂ hc₂ L₃ hdeg3) (by
      simp only [quadPoly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact compAlphaL_sq c₂ hc₂ L₃ hdeg3)
  commutes' x := AdjoinRoot.lift_of _

/-- Algebra instance `QuadKummerField c₂ hc₂ →+* CompositumQuad c₂ hc₂ L₃ hdeg3`. -/
instance instAlgebraL2CompositumQuad :
    Algebra (QuadKummerField c₂ hc₂) (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  (quadToCompositum c₂ hc₂ L₃ hdeg3).toRingHom.toAlgebra

instance instIsScalarTowerKL2CompositumQuad :
    IsScalarTower K (QuadKummerField c₂ hc₂) (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    ((quadToCompositum c₂ hc₂ L₃ hdeg3).commutes x).symm

/-- `𝓞 L₃`-algebra structure on `𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)`. -/
@[instance_reducible]
def instAlgebraOL3OL6 :
    Algebra (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
  (NumberField.RingOfIntegers.mapRingHom (algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3))).toAlgebra

omit [NumberField L₃] in
lemma isScalarTower_O_OL3_OL6 :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  apply Subtype.ext
  rfl

/-- `𝓞 (QuadKummerField c₂ hc₂)`-algebra structure on `𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)`. -/
@[instance_reducible]
def instAlgebraOL2OL6 :
    Algebra (𝓞 (QuadKummerField c₂ hc₂)) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
  (NumberField.RingOfIntegers.mapRingHom
    (algebraMap (QuadKummerField c₂ hc₂) (CompositumQuad c₂ hc₂ L₃ hdeg3))).toAlgebra

omit [NumberField L₃] in
lemma isScalarTower_O_OL2_OL6 :
    let := instAlgebraOL2OL6 c₂ hc₂ L₃ hdeg3
    IsScalarTower O (𝓞 (QuadKummerField c₂ hc₂)) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) := by
  let := instAlgebraOL2OL6 c₂ hc₂ L₃ hdeg3
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  apply Subtype.ext
  exact ((quadToCompositum c₂ hc₂ L₃ hdeg3).commutes (x : K)).symm

/-! ### Section 3: Trace Conductors over `𝓞 L₃` for Completely-Split Primes (Case 9) -/

private def compBasis : Module.Basis (Fin 2) L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  (compPowerBasis c₂ hc₂ L₃ hdeg3).basis.reindex (finCongr (compPowerBasis_dim c₂ hc₂ L₃ hdeg3))

omit [NumberField L₃] in
private lemma compBasis_apply (i : Fin 2) :
    compBasis c₂ hc₂ L₃ hdeg3 i = compAlphaL c₂ hc₂ L₃ hdeg3 ^ (i : ℕ) := by
  rw [compBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

omit [NumberField L₃] in
private lemma trace_compAlphaL_pow :
    Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) 1 = 2 ∧
    Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (compAlphaL c₂ hc₂ L₃ hdeg3) = 0 := by
  let b := compBasis c₂ hc₂ L₃ hdeg3
  have hb0 : b 0 = 1 := by rw [compBasis_apply]; simp
  have hb1 : b 1 = compAlphaL c₂ hc₂ L₃ hdeg3 := by rw [compBasis_apply]; simp
  have h1 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have hdiag : ∀ i : Fin 2, Algebra.leftMulMatrix b 1 i i = 1 := fun i => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, b.repr_self, Finsupp.single_eq_same]
    simp only [Matrix.diag_apply, hdiag, Fin.sum_univ_two]
    norm_num
  have hα : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (compAlphaL c₂ hc₂ L₃ hdeg3) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (compAlphaL c₂ hc₂ L₃ hdeg3) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self]; simp
    have h1' : Algebra.leftMulMatrix b (compAlphaL c₂ hc₂ L₃ hdeg3) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← sq, compAlphaL_sq c₂ hc₂ L₃ hdeg3,
        show algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap K L₃ (c₂ : K)) =
            algebraMap K L₃ (c₂ : K) • b 0 by rw [hb0, Algebra.smul_def, mul_one],
        map_smul, b.repr_self]
      simp
    simp only [Matrix.diag_apply, Fin.sum_univ_two, h0, h1', add_zero]
  exact ⟨h1, hα⟩

omit [NumberField L₃] in
private lemma trace_L3_mem_OL3 (y : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
    ∃ t : 𝓞 L₃,
      Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
        (y : CompositumQuad c₂ hc₂ L₃ hdeg3) = (t : L₃) := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have hint : IsIntegral (𝓞 L₃) (y : CompositumQuad c₂ hc₂ L₃ hdeg3) :=
    IsIntegral.tower_top (R := ℤ) y.2
  have htr : IsIntegral (𝓞 L₃)
      (Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (y : CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    Algebra.isIntegral_trace hint
  have htr_Z : IsIntegral ℤ
      (Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (y : CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isIntegral_trans (A := 𝓞 L₃) _ htr
  exact ⟨⟨Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
    (y : CompositumQuad c₂ hc₂ L₃ hdeg3), htr_Z⟩, rfl⟩

omit [NumberField L₃] in
/-- Trace conductor over `𝓞 L₃` for odd primes: `(2 * c₂) * x ∈ (𝓞 L₃)[α₆]`. -/
private lemma two_mul_c_mul_mem_adjoin_L3 (x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    ∃ b₀ b₁ : 𝓞 L₃,
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) * x =
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₁ *
          compAlpha c₂ hc₂ L₃ hdeg3 := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  let b := compBasis c₂ hc₂ L₃ hdeg3
  set a₀ : L₃ := b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 0
  set a₁ : L₃ := b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 1
  set cL3 : L₃ := algebraMap K L₃ (c₂ : K)
  have hx_eq : (x : CompositumQuad c₂ hc₂ L₃ hdeg3) =
      algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) a₀ +
      algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) a₁ * compAlphaL c₂ hc₂ L₃ hdeg3 := by
    have hsum := (b.sum_repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3)).symm
    rw [Fin.sum_univ_two, compBasis_apply, compBasis_apply] at hsum
    simpa [a₀, a₁, Algebra.smul_def, mul_one] using hsum
  obtain ⟨htr1, htrα⟩ := trace_compAlphaL_pow c₂ hc₂ L₃ hdeg3
  have htr_x : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      (x : CompositumQuad c₂ hc₂ L₃ hdeg3) = 2 * a₀ := by
    rw [hx_eq, map_add]
    have h0 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap L₃ _ a₀) = 2 * a₀ := by
      rw [← mul_one (algebraMap L₃ _ a₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
        (algebraMap L₃ _ a₁ * compAlphaL c₂ hc₂ L₃ hdeg3) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, add_zero]
  have htr_αx : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      ((compAlpha c₂ hc₂ L₃ hdeg3 * x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
        CompositumQuad c₂ hc₂ L₃ hdeg3) = 2 * cL3 * a₁ := by
    have hmul : ((compAlpha c₂ hc₂ L₃ hdeg3 * x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
        CompositumQuad c₂ hc₂ L₃ hdeg3) =
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (cL3 * a₁) +
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) a₀ * compAlphaL c₂ hc₂ L₃ hdeg3 := by
      change compAlphaL c₂ hc₂ L₃ hdeg3 * (x : CompositumQuad c₂ hc₂ L₃ hdeg3) = _
      rw [hx_eq, map_mul]
      linear_combination algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) a₁ *
        compAlphaL_sq c₂ hc₂ L₃ hdeg3
    rw [hmul, map_add]
    have h0 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap L₃ _ (cL3 * a₁)) =
        2 * cL3 * a₁ := by
      rw [← mul_one (algebraMap L₃ _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
        (algebraMap L₃ _ a₀ * compAlphaL c₂ hc₂ L₃ hdeg3) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, add_zero]
  obtain ⟨t₀, ht₀⟩ := trace_L3_mem_OL3 c₂ hc₂ L₃ hdeg3 x
  obtain ⟨t₁, ht₁⟩ := trace_L3_mem_OL3 c₂ hc₂ L₃ hdeg3 (compAlpha c₂ hc₂ L₃ hdeg3 * x)
  refine ⟨algebraMap O (𝓞 L₃) c₂ * t₀, t₁, ?_⟩
  apply Subtype.ext
  have h2cL3 : algebraMap K L₃ (algebraMap O K (2 * c₂)) = 2 * cL3 := by
    rw [map_mul, map_ofNat, map_mul, map_ofNat]
  have hct0 : ((algebraMap O (𝓞 L₃) c₂ * t₀ : 𝓞 L₃) : L₃) = (2 * cL3) * a₀ := by
    change cL3 * (t₀ : L₃) = _; rw [← ht₀, htr_x]; ring
  have ht1' : (t₁ : L₃) = (2 * cL3) * a₁ := by rw [← ht₁, htr_αx]
  change algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      (algebraMap K L₃ (algebraMap O K (2 * c₂))) *
      (x : CompositumQuad c₂ hc₂ L₃ hdeg3) =
    algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) ((algebraMap O (𝓞 L₃) c₂ * t₀ : 𝓞 L₃) : L₃) +
    algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (t₁ : L₃) * compAlphaL c₂ hc₂ L₃ hdeg3
  rw [hx_eq, h2cL3, hct0, ht1']
  simp only [map_mul, map_ofNat]
  ring

omit [NumberField L₃] in
private lemma adjoin_compAlpha_coords_unique {b₀ b₁ d₀ d₁ : 𝓞 L₃}
    (h : let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₁ * compAlpha c₂ hc₂ L₃ hdeg3 =
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) d₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) d₁ * compAlpha c₂ hc₂ L₃ hdeg3) :
    b₀ = d₀ ∧ b₁ = d₁ := by
  let b := compBasis c₂ hc₂ L₃ hdeg3
  have hb0 : b 0 = 1 := by rw [compBasis_apply]; simp
  have hb1 : b 1 = compAlphaL c₂ hc₂ L₃ hdeg3 := by rw [compBasis_apply]; simp
  have hL : (b₀ : L₃) • b 0 + (b₁ : L₃) • b 1 = (d₀ : L₃) • b 0 + (d₁ : L₃) • b 1 := by
    have hval := congrArg (Subtype.val : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) → _) h
    rw [hb0, hb1]
    simp only [Algebra.smul_def, mul_one]
    exact hval
  have hrep : ∀ i : Fin 2, b.repr ((b₀ : L₃) • b 0 + (b₁ : L₃) • b 1) i =
      b.repr ((d₀ : L₃) • b 0 + (d₁ : L₃) • b 1) i := fun i => by rw [hL]
  have h0 : (b₀ : L₃) = (d₀ : L₃) := by
    have := hrep 0
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    simpa using this
  have h1 : (b₁ : L₃) = (d₁ : L₃) := by
    have := hrep 1
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at this
    simpa using this
  exact ⟨Subtype.ext h0, Subtype.ext h1⟩

private def compAlphaCoords (x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) : 𝓞 L₃ × 𝓞 L₃ :=
  let h1 := two_mul_c_mul_mem_adjoin_L3 c₂ hc₂ L₃ hdeg3 x
  (h1.choose, h1.choose_spec.choose)

omit [NumberField L₃] in
private lemma compAlphaCoords_spec (x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) * x =
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
        (compAlphaCoords c₂ hc₂ L₃ hdeg3 x).1 +
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
        (compAlphaCoords c₂ hc₂ L₃ hdeg3 x).2 * compAlpha c₂ hc₂ L₃ hdeg3 :=
  (two_mul_c_mul_mem_adjoin_L3 c₂ hc₂ L₃ hdeg3 x).choose_spec.choose_spec

omit [NumberField L₃] in
private lemma compAlphaCoords_eq {x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)} {b₀ b₁ : 𝓞 L₃}
    (h : let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) * x =
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₁ * compAlpha c₂ hc₂ L₃ hdeg3) :
    compAlphaCoords c₂ hc₂ L₃ hdeg3 x = (b₀, b₁) := by
  obtain ⟨h0, h1⟩ := adjoin_compAlpha_coords_unique c₂ hc₂ L₃ hdeg3
    ((compAlphaCoords_spec c₂ hc₂ L₃ hdeg3 x).symm.trans h)
  exact Prod.ext h0 h1

/-- Quadratic splitting homomorphism `𝓞 L₆ →+* 𝓞 L₃ ⧸ P₃` for odd `v ∤ 2 * c₂`. -/
private def splitHomOdd6 {P₃ : Ideal (𝓞 L₃)} (hP₃max : P₃.IsMaximal)
    (h2c_ne : Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) (2 * c₂)) ≠ 0)
    {r : 𝓞 L₃ ⧸ P₃} (hr2 : r ^ 2 = Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) c₂)) :
    𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) →+* 𝓞 L₃ ⧸ P₃ :=
  let : P₃.IsMaximal := hP₃max
  let : Field (𝓞 L₃ ⧸ P₃) := Ideal.Quotient.field P₃
  let mkP := Ideal.Quotient.mk P₃
  let evalR : 𝓞 L₃ × 𝓞 L₃ → 𝓞 L₃ ⧸ P₃ := fun t => mkP t.1 + mkP t.2 * r
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have : IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
  { toFun := fun x => (mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
      evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 x)
    map_one' := by
      have hk1 : compAlphaCoords c₂ hc₂ L₃ hdeg3 1 = (algebraMap O (𝓞 L₃) (2 * c₂), 0) :=
        compAlphaCoords_eq c₂ hc₂ L₃ hdeg3 (by
          dsimp only
          rw [mul_one, map_zero, zero_mul, add_zero]
          exact IsScalarTower.algebraMap_apply O (𝓞 L₃)
            (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂))
      rw [hk1]
      simp only [evalR, map_zero, zero_mul, add_zero]
      exact inv_mul_cancel₀ h2c_ne
    map_zero' := by
      have hk0 : compAlphaCoords c₂ hc₂ L₃ hdeg3 0 = (0, 0) :=
        compAlphaCoords_eq c₂ hc₂ L₃ hdeg3 (by simp)
      rw [hk0]; simp [evalR]
    map_add' := fun x y => by
      have hk : compAlphaCoords c₂ hc₂ L₃ hdeg3 (x + y) =
          ((compAlphaCoords c₂ hc₂ L₃ hdeg3 x).1 + (compAlphaCoords c₂ hc₂ L₃ hdeg3 y).1,
           (compAlphaCoords c₂ hc₂ L₃ hdeg3 x).2 + (compAlphaCoords c₂ hc₂ L₃ hdeg3 y).2) :=
        compAlphaCoords_eq c₂ hc₂ L₃ hdeg3 (by
          rw [mul_add, compAlphaCoords_spec c₂ hc₂ L₃ hdeg3 x,
            compAlphaCoords_spec c₂ hc₂ L₃ hdeg3 y]
          simp only [map_add]; ring)
      rw [hk]; simp only [evalR, map_add]; ring
    map_mul' := fun x y => by
      set a₀ := (compAlphaCoords c₂ hc₂ L₃ hdeg3 x).1
      set a₁ := (compAlphaCoords c₂ hc₂ L₃ hdeg3 x).2
      set b₀ := (compAlphaCoords c₂ hc₂ L₃ hdeg3 y).1
      set b₁ := (compAlphaCoords c₂ hc₂ L₃ hdeg3 y).2
      set d₀ := (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y)).1
      set d₁ := (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y)).2
      have hmul :
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (algebraMap O (𝓞 L₃) (2 * c₂) * d₀) +
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (algebraMap O (𝓞 L₃) (2 * c₂) * d₁) * compAlpha c₂ hc₂ L₃ hdeg3 =
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (a₀ * b₀ + algebraMap O (𝓞 L₃) c₂ * (a₁ * b₁)) +
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (a₀ * b₁ + a₁ * b₀) * compAlpha c₂ hc₂ L₃ hdeg3 := by
        have hL : algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) *
            (algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) * (x * y)) =
            (algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) * x) *
            (algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * c₂) * y) := by ring
        rw [compAlphaCoords_spec c₂ hc₂ L₃ hdeg3 (x * y),
          compAlphaCoords_spec c₂ hc₂ L₃ hdeg3 x,
          compAlphaCoords_spec c₂ hc₂ L₃ hdeg3 y] at hL
        have hα2 := compAlpha_sq c₂ hc₂ L₃ hdeg3
        have htw : ∀ u : O, algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (algebraMap O (𝓞 L₃) u) =
            algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) u := fun u =>
          (IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) u).symm
        simp only [map_mul, map_add, htw] at hL ⊢
        linear_combination hL + (algebraMap (𝓞 L₃) _ a₁ * algebraMap (𝓞 L₃) _ b₁) * hα2
      obtain ⟨h0, h1⟩ := adjoin_compAlpha_coords_unique c₂ hc₂ L₃ hdeg3 hmul
      have hprod : mkP (algebraMap O (𝓞 L₃) (2 * c₂)) *
            evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y)) =
          evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 x) *
            evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 y) := by
        have hr0 : mkP (algebraMap O (𝓞 L₃) (2 * c₂)) * mkP d₀ =
            mkP (a₀ * b₀ + algebraMap O (𝓞 L₃) c₂ * (a₁ * b₁)) := by rw [← map_mul, h0]
        have hr1 : mkP (algebraMap O (𝓞 L₃) (2 * c₂)) * mkP d₁ =
            mkP (a₀ * b₁ + a₁ * b₀) := by rw [← map_mul, h1]
        simp only [evalR, map_add, map_mul] at hr0 hr1 ⊢
        linear_combination hr0 + r * hr1 - (mkP a₁ * mkP b₁) * hr2
      have hinv : (mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
          (mkP (algebraMap O (𝓞 L₃) (2 * c₂)) *
            evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y))) =
          evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]
      calc (mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
            evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y))
          = (mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
              ((mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
                (mkP (algebraMap O (𝓞 L₃) (2 * c₂)) *
                  evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 (x * y)))) := by rw [hinv]
        _ = (mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
              ((mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
                (evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 x) *
                  evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 y))) := by rw [hprod]
        _ = ((mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
              evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 x)) *
            ((mkP (algebraMap O (𝓞 L₃) (2 * c₂)))⁻¹ *
              evalR (compAlphaCoords c₂ hc₂ L₃ hdeg3 y)) := by ring }

omit [NumberField L₃] in
private lemma splitHomOdd6_algebraMap {P₃ : Ideal (𝓞 L₃)} (hP₃max : P₃.IsMaximal)
    (h2c_ne : Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) (2 * c₂)) ≠ 0)
    {r : 𝓞 L₃ ⧸ P₃} (hr2 : r ^ 2 = Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) c₂)) (a : 𝓞 L₃) :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    splitHomOdd6 c₂ hc₂ L₃ hdeg3 hP₃max h2c_ne hr2
        (algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) a) =
      Ideal.Quotient.mk P₃ a := by
  let : P₃.IsMaximal := hP₃max
  let : Field (𝓞 L₃ ⧸ P₃) := Ideal.Quotient.field P₃
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have : IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
  dsimp only [splitHomOdd6, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : compAlphaCoords c₂ hc₂ L₃ hdeg3
      (algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) a) =
      (algebraMap O (𝓞 L₃) (2 * c₂) * a, 0) :=
    compAlphaCoords_eq c₂ hc₂ L₃ hdeg3 (by
      simp [map_mul, IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero]
  rw [map_mul (Ideal.Quotient.mk P₃), ← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]

omit [NumberField L₃] in
private lemma splitHomOdd6_alpha {P₃ : Ideal (𝓞 L₃)} (hP₃max : P₃.IsMaximal)
    (h2c_ne : Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) (2 * c₂)) ≠ 0)
    {r : 𝓞 L₃ ⧸ P₃} (hr2 : r ^ 2 = Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) c₂)) :
    splitHomOdd6 c₂ hc₂ L₃ hdeg3 hP₃max h2c_ne hr2 (compAlpha c₂ hc₂ L₃ hdeg3) = r := by
  let : P₃.IsMaximal := hP₃max
  let : Field (𝓞 L₃ ⧸ P₃) := Ideal.Quotient.field P₃
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have : IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
  dsimp only [splitHomOdd6, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkα : compAlphaCoords c₂ hc₂ L₃ hdeg3 (compAlpha c₂ hc₂ L₃ hdeg3) =
      (0, algebraMap O (𝓞 L₃) (2 * c₂)) :=
    compAlphaCoords_eq c₂ hc₂ L₃ hdeg3 (by
      simp [IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))])
  rw [hkα]
  simp only [map_zero, zero_add]
  rw [← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]

-- Unramified-at-2 Artin–Schreier element `β₆ = (α₆' - 1) / 2` over `𝓞 L₃` (for Case 9 at `v = ⟨2⟩`)
private def compAlphaNorm (hc2 : ¬ (2 : O) ∣ c₂) : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
    (ω ^ (2 * ((exists_unique_quadPrimary_pow hc2).choose : ℕ))) * compAlpha c₂ hc₂ L₃ hdeg3

omit [NumberField L₃] in
private lemma compAlphaNorm_sq (hc2 : ¬ (2 : O) ∣ c₂) :
    compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 ^ 2 =
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) := by
  dsimp only [compAlphaNorm]
  set k := ((exists_unique_quadPrimary_pow hc2).choose : ℕ)
  have hω4 : (ω ^ (2 * k)) ^ 2 = ω ^ k := by
    rw [← pow_mul, show 2 * k * 2 = 3 * k + k by ring, pow_add, pow_mul, ω_cube, one_pow, one_mul]
  rw [mul_pow, ← map_pow, hω4, compAlpha_sq, ← map_mul, quadPrimPart, dite_eq_left hc2]

private def compBetaL (hc2 : ¬ (2 : O) ∣ c₂) : CompositumQuad c₂ hc₂ L₃ hdeg3 :=
  ((compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) - 1) /
    (2 : CompositumQuad c₂ hc₂ L₃ hdeg3)

private def compBeta (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1) :
    𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) :=
  ⟨compBetaL c₂ hc₂ L₃ hdeg3 hc2, by
    set d : O := hc4.choose
    have hd : quadPrimPart c₂ - 1 = 4 * d := hc4.choose_spec
    have hO : IsIntegral O (compBetaL c₂ hc₂ L₃ hdeg3 hc2) := by
      refine ⟨X ^ 2 + X - C d, ?_, ?_⟩
      · have hmon : (X ^ 2 : O[X]).Monic := monic_X_pow 2
        have hlt : (X - C d : O[X]).natDegree < (X ^ 2 : O[X]).natDegree := by
          rw [natDegree_X_pow]
          exact (natDegree_sub_le _ _).trans_lt (max_lt (by rw [natDegree_X]; norm_num)
            (by rw [natDegree_C]; norm_num))
        rw [show (X ^ 2 + X - C d : O[X]) = X ^ 2 + (X - C d) by ring]
        exact hmon.add_of_left (degree_lt_degree hlt)
      · simp only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]
        have h2ne : (2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
        have h4ne : (4 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
        have hsq : (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ^ 2 =
            algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K (quadPrimPart c₂)) :=
          congrArg (Subtype.val : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) → _)
            (compAlphaNorm_sq c₂ hc₂ L₃ hdeg3 hc2)
        have hdL :
            algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K (quadPrimPart c₂)) -
            1 = 4 * algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K d) := by
          have := congrArg (fun z : O =>
            algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K z)) hd
          simpa only [map_sub, map_one, map_mul, map_ofNat] using this
        have h2β : 2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 =
            (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) - 1 :=
          mul_div_cancel₀ _ h2ne
        have hmul : 4 * (compBetaL c₂ hc₂ L₃ hdeg3 hc2 ^ 2 + compBetaL c₂ hc₂ L₃ hdeg3 hc2 -
            algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K d)) = 0 := by
          linear_combination (2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 +
            (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) + 1) * h2β +
            hsq + hdL
        exact (mul_eq_zero.mp hmul).resolve_left h4ne
    exact isIntegral_trans (A := O) (compBetaL c₂ hc₂ L₃ hdeg3 hc2) hO⟩

private lemma compBeta_poly_eq (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1) :
    compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 ^ 2 + compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 =
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) hc4.choose := by
  apply Subtype.ext
  have h2ne : (2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
  have h4ne : (4 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
  have hsq : (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ^ 2 =
      algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K (quadPrimPart c₂)) :=
    congrArg (Subtype.val : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) → _)
      (compAlphaNorm_sq c₂ hc₂ L₃ hdeg3 hc2)
  have hdL : algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K (quadPrimPart c₂)) - 1 =
      4 * algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K hc4.choose) := by
    have := congrArg (fun z : O =>
      algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K z)) hc4.choose_spec
    simpa only [map_sub, map_one, map_mul, map_ofNat] using this
  have h2β : 2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 =
      (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) - 1 :=
    mul_div_cancel₀ _ h2ne
  have hmul : 4 * (compBetaL c₂ hc₂ L₃ hdeg3 hc2 ^ 2 + compBetaL c₂ hc₂ L₃ hdeg3 hc2 -
      algebraMap K (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap O K hc4.choose)) = 0 := by
    linear_combination (2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 +
      (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) + 1) * h2β + hsq + hdL
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4ne)

/-- Prime-to-2 trace conductor over `𝓞 L₃`: `quadPrimPart c₂ * x ∈ (𝓞 L₃)[β₆]`. -/
private lemma quadPrimPart_mul_mem_adjoin_beta_L3 (hc2 : ¬ (2 : O) ∣ c₂)
    (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1) (x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    ∃ r₀ r₁ : 𝓞 L₃,
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) * x =
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) r₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) r₁ *
          compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  let b := compBasis c₂ hc₂ L₃ hdeg3
  set k := ((exists_unique_quadPrimary_pow hc2).choose : ℕ)
  set w2kL3 : L₃ := algebraMap K L₃ (algebraMap O K (ω ^ (2 * k)))
  set wkL3 : L₃ := algebraMap K L₃ (algebraMap O K (ω ^ k))
  set c'L3 : L₃ := algebraMap K L₃ (algebraMap O K (quadPrimPart c₂))
  have hwinv : w2kL3 * wkL3 = 1 := by
    have hO : ω ^ (2 * k) * ω ^ k = 1 := by
      rw [← pow_add, show 2 * k + k = 3 * k by ring, pow_mul, ω_cube, one_pow]
    have := congrArg (fun z : O => algebraMap K L₃ (algebraMap O K z)) hO
    simpa only [map_mul, map_one] using this
  set u₀ : L₃ := b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 0
  set u₁ : L₃ := wkL3 * b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 1
  have hx_eq : (x : CompositumQuad c₂ hc₂ L₃ hdeg3) =
      algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) u₀ +
      algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) u₁ *
        (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) := by
    have hsum := (b.sum_repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3)).symm
    rw [Fin.sum_univ_two, compBasis_apply, compBasis_apply] at hsum
    have hwinvL : algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) wkL3 *
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) w2kL3 = 1 := by
      rw [← map_mul, mul_comm, hwinv, map_one]
    have h1 : algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) u₁ *
        (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) =
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
          (b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 1) * compAlphaL c₂ hc₂ L₃ hdeg3 := by
      change algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
          (wkL3 * b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 1) *
        (algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) w2kL3 * compAlphaL c₂ hc₂ L₃ hdeg3) = _
      rw [map_mul]
      linear_combination algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
        (b.repr (x : CompositumQuad c₂ hc₂ L₃ hdeg3) 1) * compAlphaL c₂ hc₂ L₃ hdeg3 * hwinvL
    rw [h1]
    simpa [u₀, Algebra.smul_def, mul_one] using hsum
  obtain ⟨htr1, htrα⟩ := trace_compAlphaL_pow c₂ hc₂ L₃ hdeg3
  have htr_αn : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) = 0 := by
    change Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      (algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) w2kL3 * compAlphaL c₂ hc₂ L₃ hdeg3) = 0
    rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
  have htr_x : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      (x : CompositumQuad c₂ hc₂ L₃ hdeg3) = 2 * u₀ := by
    rw [hx_eq, map_add]
    have h0 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap L₃ _ u₀) = 2 * u₀ := by
      rw [← mul_one (algebraMap L₃ _ u₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
        (algebraMap L₃ _ u₁ * (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _)) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    rw [h0, h1, add_zero]
  have htr_αnx : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      ((compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 * x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) : _) =
      2 * c'L3 * u₁ := by
    have hsq : (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ^ 2 =
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) c'L3 :=
      congrArg (Subtype.val : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) → _)
        (compAlphaNorm_sq c₂ hc₂ L₃ hdeg3 hc2)
    have hmul : ((compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 * x :
        𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) : _) =
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (c'L3 * u₁) +
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) u₀ *
          (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _) := by
      change (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) *
          (x : CompositumQuad c₂ hc₂ L₃ hdeg3) = _
      rw [hx_eq, map_mul (algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)) c'L3 u₁]
      linear_combination algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) u₁ * hsq
    rw [hmul, map_add]
    have h0 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (algebraMap L₃ _ (c'L3 * u₁)) =
        2 * c'L3 * u₁ := by
      rw [← mul_one (algebraMap L₃ _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
        (algebraMap L₃ _ u₀ * (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _)) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    rw [h0, h1, add_zero]
  obtain ⟨T₀, hT₀⟩ := trace_L3_mem_OL3 c₂ hc₂ L₃ hdeg3 x
  obtain ⟨T₁, hT₁⟩ := trace_L3_mem_OL3 c₂ hc₂ L₃ hdeg3 (compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 * x)
  obtain ⟨S₁, hS₁⟩ := trace_L3_mem_OL3 c₂ hc₂ L₃ hdeg3 (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 * x)
  have hT₀_eq : (T₀ : L₃) = 2 * u₀ := by rw [← hT₀, htr_x]
  have hS₁_eq : (S₁ : L₃) = 2 * c'L3 * u₁ := by rw [← hS₁, htr_αnx]
  have hT₁_eq : (T₁ : L₃) = c'L3 * u₁ - u₀ := by
    have h2ne : (2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
    have h2β : (2 : L₃) • ((compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 * x :
        𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) : CompositumQuad c₂ hc₂ L₃ hdeg3) =
        ((compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 * x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) : _) -
        (x : CompositumQuad c₂ hc₂ L₃ hdeg3) := by
      rw [Algebra.smul_def, map_ofNat]
      change 2 * (compBetaL c₂ hc₂ L₃ hdeg3 hc2 * (x : CompositumQuad c₂ hc₂ L₃ hdeg3)) =
        (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _) * (x : _) - (x : _)
      have h1 : 2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 =
          (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _) - 1 := mul_div_cancel₀ _ h2ne
      linear_combination (x : CompositumQuad c₂ hc₂ L₃ hdeg3) * h1
    have htr := congrArg (Algebra.trace L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)) h2β
    rw [map_smul, smul_eq_mul, map_sub, hT₁, htr_αnx, htr_x] at htr
    have h2L3 : (2 : L₃) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h2L3 (by linear_combination htr)
  set d : O := hc4.choose
  have hdL3 : c'L3 - 1 = 4 * algebraMap K L₃ (d : K) := by
    have := congrArg (fun z : O => algebraMap K L₃ (algebraMap O K z)) hc4.choose_spec
    simpa only [map_sub, map_one, map_mul, map_ofNat] using this
  refine ⟨2 * algebraMap O (𝓞 L₃) d * T₀ + T₁ + T₀, S₁, ?_⟩
  have hr₀L3 : ((2 * algebraMap O (𝓞 L₃) d * T₀ + T₁ + T₀ : 𝓞 L₃) : L₃) = c'L3 * (u₀ + u₁) := by
    change 2 * algebraMap K L₃ (d : K) * (T₀ : L₃) + (T₁ : L₃) + (T₀ : L₃) = c'L3 * (u₀ + u₁)
    linear_combination -u₀ * hdL3 + (2 * algebraMap K L₃ (d : K) + 1) * hT₀_eq + hT₁_eq
  apply Subtype.ext
  change algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) c'L3 *
      (x : CompositumQuad c₂ hc₂ L₃ hdeg3) =
    algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
      ((2 * algebraMap O (𝓞 L₃) d * T₀ + T₁ + T₀ : 𝓞 L₃) : L₃) +
    algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (S₁ : L₃) * compBetaL c₂ hc₂ L₃ hdeg3 hc2
  rw [hr₀L3, hS₁_eq, hx_eq]
  have h2ne : (2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
  have hαn : (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) =
      1 + 2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 := by
    have h1 : 2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 =
        (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _) - 1 := mul_div_cancel₀ _ h2ne
    linear_combination -h1
  rw [hαn]
  simp only [map_add, map_mul, map_ofNat]
  ring

private lemma adjoin_compBeta_coords_unique (hc2 : ¬ (2 : O) ∣ c₂)
    (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1) {b₀ b₁ d₀ d₁ : 𝓞 L₃}
    (h : let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₁ *
          compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 =
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) d₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) d₁ *
          compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4) :
    b₀ = d₀ ∧ b₁ = d₁ := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have hval := congrArg (Subtype.val : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) → _) h
  have h2ne : (2 : CompositumQuad c₂ hc₂ L₃ hdeg3) ≠ 0 := by norm_num
  have h2β : 2 * compBetaL c₂ hc₂ L₃ hdeg3 hc2 =
      (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : _) - 1 := mul_div_cancel₀ _ h2ne
  set k := ((exists_unique_quadPrimary_pow hc2).choose : ℕ)
  have hα_eq : algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * b₀ - b₁) +
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
        (b₁ * algebraMap O (𝓞 L₃) (ω ^ (2 * k))) * compAlpha c₂ hc₂ L₃ hdeg3 =
    algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (2 * d₀ - d₁) +
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
        (d₁ * algebraMap O (𝓞 L₃) (ω ^ (2 * k))) * compAlpha c₂ hc₂ L₃ hdeg3 := by
    apply Subtype.ext
    have hmul := congrArg ((2 : CompositumQuad c₂ hc₂ L₃ hdeg3) * ·) hval
    have hrew : ∀ (x₀ x₁ : 𝓞 L₃),
        (2 : CompositumQuad c₂ hc₂ L₃ hdeg3) *
          (algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (x₀ : L₃) +
            algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (x₁ : L₃) *
              compBetaL c₂ hc₂ L₃ hdeg3 hc2) =
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) ((2 * x₀ - x₁ : 𝓞 L₃) : L₃) +
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
          ((x₁ * algebraMap O (𝓞 L₃) (ω ^ (2 * k)) : 𝓞 L₃) : L₃) *
            compAlphaL c₂ hc₂ L₃ hdeg3 := by
      intro x₀ x₁
      change 2 * (algebraMap L₃ _ (x₀ : L₃) +
          algebraMap L₃ _ (x₁ : L₃) * compBetaL c₂ hc₂ L₃ hdeg3 hc2) =
        algebraMap L₃ _ (2 * (x₀ : L₃) - (x₁ : L₃)) +
          algebraMap L₃ _ ((x₁ : L₃) * algebraMap K L₃ (algebraMap O K (ω ^ (2 * k)))) *
            compAlphaL c₂ hc₂ L₃ hdeg3
      simp only [map_sub, map_mul, map_ofNat]
      have hnorm : (compAlphaNorm c₂ hc₂ L₃ hdeg3 hc2 : CompositumQuad c₂ hc₂ L₃ hdeg3) =
          algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
            (algebraMap K L₃ (algebraMap O K (ω ^ (2 * k)))) * compAlphaL c₂ hc₂ L₃ hdeg3 := rfl
      have h2β' := h2β
      rw [hnorm] at h2β'
      linear_combination algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) (x₁ : L₃) * h2β'
    change algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) ((2 * b₀ - b₁ : 𝓞 L₃) : L₃) +
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
          ((b₁ * algebraMap O (𝓞 L₃) (ω ^ (2 * k)) : 𝓞 L₃) : L₃) *
            compAlphaL c₂ hc₂ L₃ hdeg3 =
      algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3) ((2 * d₀ - d₁ : 𝓞 L₃) : L₃) +
        algebraMap L₃ (CompositumQuad c₂ hc₂ L₃ hdeg3)
          ((d₁ * algebraMap O (𝓞 L₃) (ω ^ (2 * k)) : 𝓞 L₃) : L₃) *
            compAlphaL c₂ hc₂ L₃ hdeg3
    rw [← hrew b₀ b₁, ← hrew d₀ d₁]
    exact hmul
  obtain ⟨h0, h1⟩ := adjoin_compAlpha_coords_unique c₂ hc₂ L₃ hdeg3 hα_eq
  have hω_ne : algebraMap O (𝓞 L₃) (ω ^ (2 * k)) ≠ 0 := by
    intro h0'
    have hK := congrArg (Subtype.val : 𝓞 L₃ → L₃) h0'
    change algebraMap K L₃ ((ω ^ (2 * k) : O) : K) = 0 at hK
    have hω0 : (ω ^ (2 * k) : O) = 0 := by
      have : ((ω ^ (2 * k) : O) : K) = 0 := (algebraMap K L₃).injective (hK.trans (map_zero _).symm)
      exact Subtype.ext this
    have hne : (ω ^ (2 * k) : O) ≠ 0 := pow_ne_zero _ (fun h => by
      have := ω_cube; rw [h, zero_pow (by norm_num)] at this; exact zero_ne_one this)
    exact hne hω0
  have h1eq : b₁ = d₁ := mul_right_cancel₀ hω_ne h1
  subst h1eq
  have h0' : (2 : 𝓞 L₃) * b₀ = (2 : 𝓞 L₃) * d₀ := by linear_combination h0
  exact ⟨mul_left_cancel₀ (by norm_num : (2 : 𝓞 L₃) ≠ 0) h0', rfl⟩

private def compBetaCoords (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1)
    (x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) : 𝓞 L₃ × 𝓞 L₃ :=
  let h1 := quadPrimPart_mul_mem_adjoin_beta_L3 c₂ hc₂ L₃ hdeg3 hc2 hc4 x
  (h1.choose, h1.choose_spec.choose)

private lemma compBetaCoords_spec (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1)
    (x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) * x =
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
        (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x).1 +
      algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
        (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x).2 * compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 :=
  (quadPrimPart_mul_mem_adjoin_beta_L3 c₂ hc₂ L₃ hdeg3 hc2 hc4 x).choose_spec.choose_spec

private lemma compBetaCoords_eq (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1)
    {x : 𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)} {b₀ b₁ : 𝓞 L₃}
    (h : let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
      algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) * x =
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₀ +
        algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) b₁ *
          compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4) :
    compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x = (b₀, b₁) := by
  obtain ⟨h0, h1⟩ := adjoin_compBeta_coords_unique c₂ hc₂ L₃ hdeg3 hc2 hc4
    ((compBetaCoords_spec c₂ hc₂ L₃ hdeg3 hc2 hc4 x).symm.trans h)
  exact Prod.ext h0 h1

/-- Quadratic splitting homomorphism `𝓞 L₆ →+* 𝓞 L₃ ⧸ P₃` at `v = ⟨2⟩`
when `4 ∣ quadPrimPart c₂ - 1`. -/
private def splitHomAtTwo6 (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1)
    {P₃ : Ideal (𝓞 L₃)} (hP₃lo : P₃.LiesOver (Ideal.span ({(2 : O)} : Set O)))
    {r : 𝓞 L₃ ⧸ P₃}
    (hr : r ^ 2 + r = Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) hc4.choose)) :
    𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3) →+* 𝓞 L₃ ⧸ P₃ :=
  let mkP := Ideal.Quotient.mk P₃
  let evalR : 𝓞 L₃ × 𝓞 L₃ → 𝓞 L₃ ⧸ P₃ := fun t => mkP t.1 + mkP t.2 * r
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have : IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
  have hc'1 : mkP (algebraMap O (𝓞 L₃) (quadPrimPart c₂)) = 1 := by
    rw [← sub_eq_zero, ← map_one mkP, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : quadPrimPart c₂ - 1 ∈ Ideal.span ({(2 : O)} : Set O) := by
      rw [Ideal.mem_span_singleton]; exact quadPrimPart_isQuadPrimary hc2
    rw [hP₃lo.over, Ideal.mem_comap, map_sub, map_one] at hmem
    exact hmem
  { toFun := fun x => evalR (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x)
    map_one' := by
      have hk1 : compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 1 =
          (algebraMap O (𝓞 L₃) (quadPrimPart c₂), 0) :=
        compBetaCoords_eq c₂ hc₂ L₃ hdeg3 hc2 hc4 (by
          simp [IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))])
      rw [hk1]; simp [evalR, hc'1]
    map_zero' := by
      have hk0 : compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 0 = (0, 0) :=
        compBetaCoords_eq c₂ hc₂ L₃ hdeg3 hc2 hc4 (by simp)
      rw [hk0]; simp [evalR]
    map_add' := fun x y => by
      have hk : compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 (x + y) =
          ((compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x).1 +
              (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 y).1,
           (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x).2 +
              (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 y).2) :=
        compBetaCoords_eq c₂ hc₂ L₃ hdeg3 hc2 hc4 (by
          rw [mul_add, compBetaCoords_spec c₂ hc₂ L₃ hdeg3 hc2 hc4 x,
            compBetaCoords_spec c₂ hc₂ L₃ hdeg3 hc2 hc4 y]
          simp only [map_add]; ring)
      rw [hk]; simp only [evalR, map_add]; ring
    map_mul' := fun x y => by
      set a₀ := (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x).1
      set a₁ := (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 x).2
      set b₀ := (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 y).1
      set b₁ := (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 y).2
      set d₀ := (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 (x * y)).1
      set d₁ := (compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 (x * y)).2
      set D : 𝓞 L₃ := algebraMap O (𝓞 L₃) hc4.choose
      have hβ2 : compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 ^ 2 =
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) D -
            compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 := by
        have := compBeta_poly_eq c₂ hc₂ L₃ hdeg3 hc2 hc4
        have htw : algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) D =
            algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) hc4.choose :=
          (IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) _).symm
        rw [htw]; linear_combination this
      have hmul :
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (algebraMap O (𝓞 L₃) (quadPrimPart c₂) * d₀) +
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (algebraMap O (𝓞 L₃) (quadPrimPart c₂) * d₁) * compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 =
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (a₀ * b₀ + D * (a₁ * b₁)) +
          algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (a₀ * b₁ + a₁ * b₀ - a₁ * b₁) * compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 := by
        have hL : algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) *
            (algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) * (x * y)) =
            (algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) * x) *
            (algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) * y) := by ring
        rw [compBetaCoords_spec c₂ hc₂ L₃ hdeg3 hc2 hc4 (x * y),
          compBetaCoords_spec c₂ hc₂ L₃ hdeg3 hc2 hc4 x,
          compBetaCoords_spec c₂ hc₂ L₃ hdeg3 hc2 hc4 y] at hL
        have htw : algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
            (algebraMap O (𝓞 L₃) (quadPrimPart c₂)) =
            algebraMap O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) (quadPrimPart c₂) :=
          (IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) _).symm
        simp only [map_add, map_sub, map_mul, htw] at hL ⊢
        linear_combination hL + (algebraMap (𝓞 L₃) _ a₁ * algebraMap (𝓞 L₃) _ b₁) * hβ2
      obtain ⟨h0, h1⟩ := adjoin_compBeta_coords_unique c₂ hc₂ L₃ hdeg3 hc2 hc4 hmul
      have hr0 : mkP d₀ = mkP a₀ * mkP b₀ + mkP D * (mkP a₁ * mkP b₁) := by
        have := congrArg mkP h0
        simp only [map_add, map_mul, hc'1, one_mul] at this; exact this
      have hr1 : mkP d₁ = mkP a₀ * mkP b₁ + mkP a₁ * mkP b₀ - mkP a₁ * mkP b₁ := by
        have := congrArg mkP h1
        simp only [map_add, map_sub, map_mul, hc'1, one_mul] at this; exact this
      have hr2 : r ^ 2 = mkP D - r := by linear_combination hr
      dsimp only [evalR]
      linear_combination hr0 + r * hr1 - (mkP a₁ * mkP b₁) * hr2 }

private lemma splitHomAtTwo6_algebraMap (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1)
    {P₃ : Ideal (𝓞 L₃)} (hP₃lo : P₃.LiesOver (Ideal.span ({(2 : O)} : Set O)))
    {r : 𝓞 L₃ ⧸ P₃}
    (hr : r ^ 2 + r = Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) hc4.choose)) (a : 𝓞 L₃) :
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    splitHomAtTwo6 c₂ hc₂ L₃ hdeg3 hc2 hc4 hP₃lo hr
        (algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) a) =
      Ideal.Quotient.mk P₃ a := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have : IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
  dsimp only [splitHomAtTwo6, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4
      (algebraMap (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) a) =
      (algebraMap O (𝓞 L₃) (quadPrimPart c₂) * a, 0) :=
    compBetaCoords_eq c₂ hc₂ L₃ hdeg3 hc2 hc4 (by
      simp [map_mul, IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))])
  rw [hka]
  have hc'1 : Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) (quadPrimPart c₂)) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P₃), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : quadPrimPart c₂ - 1 ∈ Ideal.span ({(2 : O)} : Set O) := by
      rw [Ideal.mem_span_singleton]; exact quadPrimPart_isQuadPrimary hc2
    rw [hP₃lo.over, Ideal.mem_comap, map_sub, map_one] at hmem
    exact hmem
  simp only [map_zero, zero_mul, add_zero, map_mul, hc'1, one_mul]

private lemma splitHomAtTwo6_beta (hc2 : ¬ (2 : O) ∣ c₂) (hc4 : (4 : O) ∣ quadPrimPart c₂ - 1)
    {P₃ : Ideal (𝓞 L₃)} (hP₃lo : P₃.LiesOver (Ideal.span ({(2 : O)} : Set O)))
    {r : 𝓞 L₃ ⧸ P₃}
    (hr : r ^ 2 + r = Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) hc4.choose)) :
    splitHomAtTwo6 c₂ hc₂ L₃ hdeg3 hc2 hc4 hP₃lo hr (compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4) = r := by
  let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
  have : IsScalarTower O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
    isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
  dsimp only [splitHomAtTwo6, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkb : compBetaCoords c₂ hc₂ L₃ hdeg3 hc2 hc4 (compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4) =
      (0, algebraMap O (𝓞 L₃) (quadPrimPart c₂)) :=
    compBetaCoords_eq c₂ hc₂ L₃ hdeg3 hc2 hc4 (by
      simp [IsScalarTower.algebraMap_apply O (𝓞 L₃) (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))])
  rw [hkb]
  have hc'1 : Ideal.Quotient.mk P₃ (algebraMap O (𝓞 L₃) (quadPrimPart c₂)) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P₃), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : quadPrimPart c₂ - 1 ∈ Ideal.span ({(2 : O)} : Set O) := by
      rw [Ideal.mem_span_singleton]; exact quadPrimPart_isQuadPrimary hc2
    rw [hP₃lo.over, Ideal.mem_comap, map_sub, map_one] at hmem
    exact hmem
  simp only [map_zero, zero_add, hc'1, one_mul]

end CompositumField

/-! ### Section 4: Extracting `(e, f, g)` at `s = 2` and 9-Case Local Euler Factor for `L₆` -/

section SexticLocalEuler

private lemma natCast_pow_cpow_sextic (m f : ℕ) (s : ℂ) :
    (((m ^ f : ℕ) : ℂ)) ^ s = ((m : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

private lemma cpow_neg_two_eq (m : ℕ) :
    ((m : ℂ) ^ (-(2 : ℂ))) = (((((m : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_natCast, show -(2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num,
    Complex.cpow_intCast, zpow_neg, zpow_ofNat, Complex.ofReal_inv, Complex.ofReal_pow]

private lemma one_sub_cube_factor_sextic (z : ℂ) :
    (1 - z) * (1 - ζ₃ * z) * (1 - ζ₃ ^ 2 * z) = 1 - z ^ 3 := by
  have hcube : ζ₃ ^ 3 = 1 := isPrimitiveRoot_ζ₃.pow_eq_one
  have hsum : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    have hfac : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = 0 := by linear_combination hcube
    exact (mul_eq_zero.mp hfac).resolve_left
      (sub_ne_zero.mpr (isPrimitiveRoot_ζ₃.ne_one (by norm_num)))
  linear_combination z * (z - 1) * hsum + (z ^ 2 - z ^ 3) * hcube

private lemma one_lt_absNorm_heightOne (v : HeightOneSpectrum O) :
    1 < Ideal.absNorm v.asIdeal := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hspan, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hspan ▸ v.isPrime)
  have hNpos : 0 < N q := N_pos hq0
  have hNne1 : N q ≠ 1 := fun h => hqp.not_isUnit ((isUnit_iff_N_eq_one q).mpr h)
  change 1 < Ideal.absNorm v.asIdeal
  rw [hspan]
  change 1 < N q
  omega

/-- From a degree-2 local Euler factor at `s = 2`, read off `(e, f, g)` for EVERY `v`! -/
private lemma splitting_of_deg2_euler
    {L₂ : Type} [Field L₂] [Algebra K L₂] [NumberField L₂] [IsScalarTower ℚ K L₂]
    (hfin2 : Module.finrank O (𝓞 L₂) = 2) (χ₂ : Character) (v : HeightOneSpectrum O)
    (heuler :
      have : Module.Finite O (𝓞 L₂) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₂)
      let : Fintype (v.asIdeal.primesOver (𝓞 L₂)) :=
        Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₂))
      (∏ P : v.asIdeal.primesOver (𝓞 L₂), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-(2 : ℂ)))) =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) *
          (1 - idealChar χ₂ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ)))) :
    have : Module.Finite O (𝓞 L₂) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₂)
    let : Fintype (v.asIdeal.primesOver (𝓞 L₂)) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₂))
    (idealChar χ₂ v.asIdeal = 0 → ∀ P : v.asIdeal.primesOver (𝓞 L₂), P.1.ramificationIdx O = 2) ∧
    (idealChar χ₂ v.asIdeal = -1 → ∀ P : v.asIdeal.primesOver (𝓞 L₂), P.1.inertiaDeg O = 2) ∧
    (idealChar χ₂ v.asIdeal = 1 → Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 2) := by
  have : Module.Finite O (𝓞 L₂) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₂)
  have : Module.Free O (𝓞 L₂) := Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 L₂) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 L₂)) := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₂))
  have hsum : ∑ P : v.asIdeal.primesOver (𝓞 L₂), P.1.ramificationIdx O * P.1.inertiaDeg O = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L₂), hfin2]
  have hpos : ∀ P : v.asIdeal.primesOver (𝓞 L₂),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm : ∀ P : v.asIdeal.primesOver (𝓞 L₂),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hm_gt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
  set t : ℝ := ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹
  have ht_pos : 0 < t :=
    inv_pos.mpr (pow_pos (by exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)) 2)
  have ht_lt1 : t < 1 := by
    have hge4 : (4 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hm_gt1
      nlinarith
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hcpow : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ)) = (t : ℂ) :=
    cpow_neg_two_eq (Ideal.absNorm v.asIdeal)
  have hlhs_R : (∏ P : v.asIdeal.primesOver (𝓞 L₂),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-(2 : ℂ)))) =
      ((∏ P : v.asIdeal.primesOver (𝓞 L₂), (1 - t ^ P.1.inertiaDeg O) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [hnorm P, natCast_pow_cpow_sextic, hcpow]
  have hcard_le : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) ≤ 2 := by
    calc Fintype.card (v.asIdeal.primesOver (𝓞 L₂))
        = ∑ _P : v.asIdeal.primesOver (𝓞 L₂), 1 := by simp
      _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 L₂), P.1.ramificationIdx O * P.1.inertiaDeg O :=
          Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos P).1 (hpos P).2
      _ = 2 := hsum
  have hcard_pos : 0 < Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) := by
    by_contra h0
    have hemp : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₂))) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_univ]; omega
    rw [hemp, Finset.sum_empty] at hsum; omega
  have hreal_eq : ∀ r : ℝ, idealChar χ₂ v.asIdeal = (r : ℂ) →
      (∏ P : v.asIdeal.primesOver (𝓞 L₂), (1 - t ^ P.1.inertiaDeg O)) = (1 - t) * (1 - r * t) := by
    intro r hr
    apply Complex.ofReal_injective
    rw [← hlhs_R, heuler, hcpow, hr]
    push_cast; rfl
  refine ⟨fun h0 P => ?_, fun hm1 P => ?_, fun h1 => ?_⟩
  · have hEq := hreal_eq 0 (by simpa using h0)
    have hcard1 : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 1 := by
      by_contra hne1
      have hcard2 : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 2 := by omega
      have hall1 : ∀ Q : v.asIdeal.primesOver (𝓞 L₂), Q.1.inertiaDeg O = 1 := fun Q => by
        by_contra hne
        have hge2 : 2 ≤ Q.1.inertiaDeg O := by have := (hpos Q).2; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q)] at hsum
        have hrest : 1 ≤ ∑ R ∈ Finset.univ.erase Q, R.1.ramificationIdx O * R.1.inertiaDeg O := by
          have : (Finset.univ.erase Q).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ Q), Finset.card_univ, hcard2]
          calc 1 = ∑ _R ∈ Finset.univ.erase Q, 1 := by simp [this]
            _ ≤ _ := Finset.sum_le_sum fun R _ => Nat.mul_pos (hpos R).1 (hpos R).2
        nlinarith [(hpos Q).1]
      have hprod :
          (∏ Q : v.asIdeal.primesOver (𝓞 L₂), (1 - t ^ Q.1.inertiaDeg O)) = (1 - t) ^ 2 := by
        have hconst : ∀ Q : v.asIdeal.primesOver (𝓞 L₂), 1 - t ^ Q.1.inertiaDeg O = 1 - t :=
          fun Q => by rw [hall1 Q, pow_one]
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard2]
      rw [hprod] at hEq; nlinarith
    have huniv : Finset.univ = ({P} : Finset (v.asIdeal.primesOver (𝓞 L₂))) := by
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp
        (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₂))).card = 1 by
          rw [Finset.card_univ]; exact hcard1)
      have hmem : P ∈ ({Q} : Finset _) := hQ ▸ Finset.mem_univ P
      rw [Finset.mem_singleton.mp hmem]; exact hQ
    rw [huniv, Finset.prod_singleton] at hEq
    rw [huniv, Finset.sum_singleton] at hsum
    have hf1 : P.1.inertiaDeg O = 1 := by
      have hle2 : P.1.inertiaDeg O ≤ 2 := by nlinarith [(hpos P).1]
      have hcases : P.1.inertiaDeg O = 1 ∨ P.1.inertiaDeg O = 2 := by have := (hpos P).2; omega
      rcases hcases with h | h
      · exact h
      · rw [h] at hEq; nlinarith
    rw [hf1, mul_one] at hsum; exact hsum
  · have hEq := hreal_eq (-1) (by simpa using hm1)
    have hcard1 : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 1 := by
      by_contra hne1
      have hcard2 : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 2 := by omega
      have hall1 : ∀ Q : v.asIdeal.primesOver (𝓞 L₂), Q.1.inertiaDeg O = 1 := fun Q => by
        by_contra hne
        have hge2 : 2 ≤ Q.1.inertiaDeg O := by have := (hpos Q).2; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q)] at hsum
        have hrest : 1 ≤ ∑ R ∈ Finset.univ.erase Q, R.1.ramificationIdx O * R.1.inertiaDeg O := by
          have : (Finset.univ.erase Q).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ Q), Finset.card_univ, hcard2]
          calc 1 = ∑ _R ∈ Finset.univ.erase Q, 1 := by simp [this]
            _ ≤ _ := Finset.sum_le_sum fun R _ => Nat.mul_pos (hpos R).1 (hpos R).2
        nlinarith [(hpos Q).1]
      have hprod :
          (∏ Q : v.asIdeal.primesOver (𝓞 L₂), (1 - t ^ Q.1.inertiaDeg O)) = (1 - t) ^ 2 := by
        have hconst : ∀ Q : v.asIdeal.primesOver (𝓞 L₂), 1 - t ^ Q.1.inertiaDeg O = 1 - t :=
          fun Q => by rw [hall1 Q, pow_one]
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard2]
      rw [hprod] at hEq; nlinarith
    have huniv : Finset.univ = ({P} : Finset (v.asIdeal.primesOver (𝓞 L₂))) := by
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp
        (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₂))).card = 1 by
          rw [Finset.card_univ]; exact hcard1)
      have hmem : P ∈ ({Q} : Finset _) := hQ ▸ Finset.mem_univ P
      rw [Finset.mem_singleton.mp hmem]; exact hQ
    rw [huniv, Finset.prod_singleton] at hEq
    rw [huniv, Finset.sum_singleton] at hsum
    have hle2 : P.1.inertiaDeg O ≤ 2 := by nlinarith [(hpos P).1]
    have hcases : P.1.inertiaDeg O = 1 ∨ P.1.inertiaDeg O = 2 := by have := (hpos P).2; omega
    rcases hcases with h | h
    · rw [h] at hEq; nlinarith
    · exact h
  · have hEq := hreal_eq 1 (by simpa using h1)
    by_contra hne2
    have hcard1 : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 1 := by omega
    obtain ⟨P, hP⟩ := Finset.card_eq_one.mp
      (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₂))).card = 1 by
        rw [Finset.card_univ]; exact hcard1)
    rw [hP, Finset.prod_singleton] at hEq
    rw [hP, Finset.sum_singleton] at hsum
    have hle2 : P.1.inertiaDeg O ≤ 2 := by nlinarith [(hpos P).1]
    have hcases : P.1.inertiaDeg O = 1 ∨ P.1.inertiaDeg O = 2 := by have := (hpos P).2; omega
    rcases hcases with h | h <;> (rw [h] at hEq; nlinarith)

/-- From a degree-3 local Euler factor at `s = 2`, read off `(e, f, g)` for EVERY `v`! -/
private lemma splitting_of_deg3_euler
    {L₃ : Type} [Field L₃] [Algebra K L₃] [NumberField L₃] [IsScalarTower ℚ K L₃]
    (hfin3 : Module.finrank O (𝓞 L₃) = 3) (χ₃ χ₃sq : Character) (v : HeightOneSpectrum O)
    (hsq_val : idealChar χ₃sq v.asIdeal = idealChar χ₃ v.asIdeal ^ 2)
    (heuler :
      have : Module.Finite O (𝓞 L₃) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₃)
      let : Fintype (v.asIdeal.primesOver (𝓞 L₃)) :=
        Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₃))
      (∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-(2 : ℂ)))) =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) *
        (1 - idealChar χ₃ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) *
        (1 - idealChar χ₃sq v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ)))) :
    have : Module.Finite O (𝓞 L₃) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₃)
    let : Fintype (v.asIdeal.primesOver (𝓞 L₃)) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₃))
    (idealChar χ₃ v.asIdeal = 0 → ∀ P : v.asIdeal.primesOver (𝓞 L₃), P.1.ramificationIdx O = 3) ∧
    (idealChar χ₃ v.asIdeal = ζ₃ ∨ idealChar χ₃ v.asIdeal = ζ₃ ^ 2 →
      ∀ P : v.asIdeal.primesOver (𝓞 L₃), P.1.inertiaDeg O = 3) ∧
    (idealChar χ₃ v.asIdeal = 1 → Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 3) := by
  have : Module.Finite O (𝓞 L₃) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₃)
  have : Module.Free O (𝓞 L₃) := Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 L₃) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 L₃)) := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₃))
  have hsum : ∑ P : v.asIdeal.primesOver (𝓞 L₃), P.1.ramificationIdx O * P.1.inertiaDeg O = 3 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L₃), hfin3]
  have hpos : ∀ P : v.asIdeal.primesOver (𝓞 L₃),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm : ∀ P : v.asIdeal.primesOver (𝓞 L₃),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hm_gt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
  set t : ℝ := ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹
  have ht_pos : 0 < t :=
    inv_pos.mpr (pow_pos (by exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)) 2)
  have ht_lt1 : t < 1 := by
    have hge4 : (4 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hm_gt1
      nlinarith
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hcpow : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ)) = (t : ℂ) :=
    cpow_neg_two_eq (Ideal.absNorm v.asIdeal)
  have hA : 0 < t * (1 - t) := mul_pos ht_pos (sub_pos.mpr ht_lt1)
  have hB : 0 < t ^ 2 * (1 - t) := mul_pos (sq_pos_of_pos ht_pos) (sub_pos.mpr ht_lt1)
  have hC : 0 < t * (1 - t) ^ 2 := mul_pos ht_pos (sq_pos_of_pos (sub_pos.mpr ht_lt1))
  have hlhs_R : (∏ P : v.asIdeal.primesOver (𝓞 L₃),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-(2 : ℂ)))) =
      ((∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ P.1.inertiaDeg O) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [hnorm P, natCast_pow_cpow_sextic, hcpow]
  have hcard_le : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) ≤ 3 := by
    calc Fintype.card (v.asIdeal.primesOver (𝓞 L₃))
        = ∑ _P : v.asIdeal.primesOver (𝓞 L₃), 1 := by simp
      _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 L₃), P.1.ramificationIdx O * P.1.inertiaDeg O :=
          Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos P).1 (hpos P).2
      _ = 3 := hsum
  have hcard_pos : 0 < Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) := by
    by_contra h0
    have hemp : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₃))) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_univ]; omega
    rw [hemp, Finset.sum_empty] at hsum; omega
  -- Helper: when `card = 2`, the product is `(1 - t)^2` or `(1 - t)(1 - t^2)`
  -- (strictly between `(1 - t)^3` and `1 - t`)!
  have hcard2_bounds : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 2 →
      (1 - t) ^ 3 < (∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ P.1.inertiaDeg O)) ∧
      (∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ P.1.inertiaDeg O)) < 1 - t := by
    intro hcard2
    obtain ⟨P₁, P₂, hne, huniv⟩ := Finset.card_eq_two.mp
      (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₃))).card = 2 by
        rw [Finset.card_univ]; exact hcard2)
    rw [huniv, Finset.prod_pair hne]
    rw [huniv, Finset.sum_pair hne] at hsum
    have h1 := hpos P₁; have h2 := hpos P₂
    have hle1 : P₁.1.inertiaDeg O ≤ 2 := by nlinarith
    have hle2 : P₂.1.inertiaDeg O ≤ 2 := by nlinarith
    have hf1 : P₁.1.inertiaDeg O = 1 ∨ P₁.1.inertiaDeg O = 2 := by omega
    have hf2 : P₂.1.inertiaDeg O = 1 ∨ P₂.1.inertiaDeg O = 2 := by omega
    rcases hf1 with hf1 | hf1 <;> rcases hf2 with hf2 | hf2
    · rw [hf1, hf2]; constructor <;> nlinarith
    · rw [hf1, hf2]; constructor <;> nlinarith
    · rw [hf1, hf2]; constructor <;> nlinarith
    · exfalso; nlinarith
  have hcard3_val : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 3 →
      (∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ P.1.inertiaDeg O)) = (1 - t) ^ 3 := by
    intro hcard3
    have hall1 : ∀ Q : v.asIdeal.primesOver (𝓞 L₃), Q.1.inertiaDeg O = 1 := fun Q => by
      by_contra hne
      have hge2 : 2 ≤ Q.1.inertiaDeg O := by have := (hpos Q).2; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q)] at hsum
      have hrest : 2 ≤ ∑ R ∈ Finset.univ.erase Q, R.1.ramificationIdx O * R.1.inertiaDeg O := by
        have : (Finset.univ.erase Q).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ Q), Finset.card_univ, hcard3]
        calc 2 = ∑ _R ∈ Finset.univ.erase Q, 1 := by simp [this]
          _ ≤ _ := Finset.sum_le_sum fun R _ => Nat.mul_pos (hpos R).1 (hpos R).2
      nlinarith [(hpos Q).1]
    have hconst : ∀ Q : v.asIdeal.primesOver (𝓞 L₃), 1 - t ^ Q.1.inertiaDeg O = 1 - t :=
      fun Q => by rw [hall1 Q, pow_one]
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard3]
  have hzeta_prod : (1 - (t : ℂ)) * (1 - ζ₃ * (t : ℂ)) * (1 - ζ₃ ^ 2 * (t : ℂ)) =
      (((1 - t ^ 3 : ℝ) : ℂ)) := by
    have h1 := one_sub_cube_factor_sextic (t : ℂ)
    push_cast
    exact h1
  refine ⟨fun h0 P => ?_, fun hζ P => ?_, fun h1 => ?_⟩
  · have hEq : (∏ Q : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ Q.1.inertiaDeg O)) = 1 - t := by
      apply Complex.ofReal_injective
      rw [← hlhs_R, heuler, hcpow, hsq_val, h0]
      simp
    have hcard1 : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 1 := by
      have hcases : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 1 ∨
          Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 2 ∨
          Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 3 := by omega
      rcases hcases with h | h | h
      · exact h
      · exfalso; linarith [(hcard2_bounds h).2]
      · exfalso; rw [hcard3_val h] at hEq; nlinarith
    have huniv : Finset.univ = ({P} : Finset (v.asIdeal.primesOver (𝓞 L₃))) := by
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp
        (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₃))).card = 1 by
          rw [Finset.card_univ]; exact hcard1)
      have hmem : P ∈ ({Q} : Finset _) := hQ ▸ Finset.mem_univ P
      rw [Finset.mem_singleton.mp hmem]; exact hQ
    rw [huniv, Finset.prod_singleton] at hEq
    rw [huniv, Finset.sum_singleton] at hsum
    have hf1 : P.1.inertiaDeg O = 1 := by
      have hle3 : P.1.inertiaDeg O ≤ 3 := by nlinarith [(hpos P).1]
      have hcases : P.1.inertiaDeg O = 1 ∨ P.1.inertiaDeg O = 2 ∨ P.1.inertiaDeg O = 3 := by
        have := (hpos P).2; omega
      rcases hcases with h | h | h
      · exact h
      · rw [h] at hEq; nlinarith
      · rw [h] at hEq; nlinarith
    rw [hf1, mul_one] at hsum; exact hsum
  · have hEq : (∏ Q : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ Q.1.inertiaDeg O)) = 1 - t ^ 3 := by
      apply Complex.ofReal_injective
      rw [← hlhs_R, heuler, hcpow, hsq_val]
      rcases hζ with hζ | hζ2
      · rw [hζ, hzeta_prod]
      · rw [hζ2, show (ζ₃ ^ 2) ^ 2 = ζ₃ by
            calc (ζ₃ ^ 2) ^ 2 = ζ₃ ^ 3 * ζ₃ := by ring
              _ = ζ₃ := by rw [isPrimitiveRoot_ζ₃.pow_eq_one, one_mul]]
        linear_combination hzeta_prod
    have hcard1 : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 1 := by
      have hcases : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 1 ∨
          Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 2 ∨
          Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 3 := by omega
      rcases hcases with h | h | h
      · exact h
      · exfalso; nlinarith [(hcard2_bounds h).2]
      · exfalso; rw [hcard3_val h] at hEq; nlinarith
    have huniv : Finset.univ = ({P} : Finset (v.asIdeal.primesOver (𝓞 L₃))) := by
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp
        (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₃))).card = 1 by
          rw [Finset.card_univ]; exact hcard1)
      have hmem : P ∈ ({Q} : Finset _) := hQ ▸ Finset.mem_univ P
      rw [Finset.mem_singleton.mp hmem]; exact hQ
    rw [huniv, Finset.prod_singleton] at hEq
    rw [huniv, Finset.sum_singleton] at hsum
    have hle3 : P.1.inertiaDeg O ≤ 3 := by nlinarith [(hpos P).1]
    have hcases : P.1.inertiaDeg O = 1 ∨ P.1.inertiaDeg O = 2 ∨ P.1.inertiaDeg O = 3 := by
      have := (hpos P).2; omega
    rcases hcases with h | h | h
    · rw [h] at hEq; nlinarith
    · rw [h] at hEq; nlinarith
    · exact h
  · have hEq : (∏ Q : v.asIdeal.primesOver (𝓞 L₃), (1 - t ^ Q.1.inertiaDeg O)) = (1 - t) ^ 3 := by
      apply Complex.ofReal_injective
      rw [← hlhs_R, heuler, hcpow, hsq_val, h1]
      push_cast; ring
    have hcases : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 1 ∨
        Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 2 ∨
        Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 3 := by omega
    rcases hcases with h1c | h2c | h3c
    · exfalso
      obtain ⟨P, hP⟩ := Finset.card_eq_one.mp
        (show (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₃))).card = 1 by
          rw [Finset.card_univ]; exact h1c)
      rw [hP, Finset.prod_singleton] at hEq
      rw [hP, Finset.sum_singleton] at hsum
      have hle3 : P.1.inertiaDeg O ≤ 3 := by nlinarith [(hpos P).1]
      have hf : P.1.inertiaDeg O = 1 ∨ P.1.inertiaDeg O = 2 ∨ P.1.inertiaDeg O = 3 := by
        have := (hpos P).2; omega
      rcases hf with hf | hf | hf <;> (rw [hf] at hEq; nlinarith)
    · exfalso; linarith [(hcard2_bounds h2c).1]
    · exact h3c

/-- Helper: in any tower `O → S → T` of rings of integers of number fields, every prime `W ∣ v`
of `T` lies over `P := W.under S ∈ v.primesOver S`, with `e(P/v) ∣ e(W/v)` and `f(P/v) ∣ f(W/v)`. -/
private lemma tower_dvd_ef_and_surj
    {S T : Type} [CommRing S] [CommRing T] [IsDedekindDomain S] [IsDedekindDomain T]
    [Algebra O S] [Algebra S T] [Algebra O T] [IsScalarTower O S T]
    [Module.IsTorsionFree O S] [Module.IsTorsionFree O T] [Module.IsTorsionFree S T]
    [Algebra.IsIntegral S T]
    (halg_OS : Function.Injective (algebraMap O S))
    (halg_ST : Function.Injective (algebraMap S T))
    (v : HeightOneSpectrum O) :
    (∀ W : v.asIdeal.primesOver T,
      ∃ P : v.asIdeal.primesOver S,
        P.1.ramificationIdx O ∣ W.1.ramificationIdx O ∧
        P.1.inertiaDeg O ∣ W.1.inertiaDeg O) ∧
    (∀ P : v.asIdeal.primesOver S,
      ∃ W : v.asIdeal.primesOver T, W.1.LiesOver P.1) := by
  have halg_OT : Function.Injective (algebraMap O T) := by
    have hcomp : (algebraMap O T) = (algebraMap S T).comp (algebraMap O S) := by
      ext x; exact IsScalarTower.algebraMap_apply O S T x
    rw [hcomp]; exact halg_ST.comp halg_OS
  constructor
  · intro W
    set P : Ideal S := Ideal.under S W.1
    have hPprime : P.IsPrime := W.2.1.under S
    have hWloP : W.1.LiesOver P := ⟨rfl⟩
    have hPlov : P.LiesOver v.asIdeal := by
      constructor
      rw [Ideal.under_under]
      exact W.2.2.over
    have hP_ne_bot : P ≠ ⊥ := fun h0 => v.ne_bot (by
      have := hPlov.over
      rw [h0, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap O S) halg_OS] at this
      exact this)
    have hmapP_ne_bot : Ideal.map (algebraMap S T) P ≠ ⊥ := by
      obtain ⟨a, haP, ha0⟩ := (Submodule.ne_bot_iff P).mp hP_ne_bot
      intro hbot
      have hmem : algebraMap S T a ∈ Ideal.map (algebraMap S T) P := Ideal.mem_map_of_mem _ haP
      rw [hbot, Ideal.mem_bot] at hmem
      exact ha0 (halg_ST (by rwa [map_zero]))
    have hmapv_ne_bot : Ideal.map (algebraMap O T) v.asIdeal ≠ ⊥ := by
      obtain ⟨a, hav, ha0⟩ := (Submodule.ne_bot_iff v.asIdeal).mp v.ne_bot
      intro hbot
      have hmem : algebraMap O T a ∈ Ideal.map (algebraMap O T) v.asIdeal :=
        Ideal.mem_map_of_mem _ hav
      rw [hbot, Ideal.mem_bot] at hmem
      exact ha0 (halg_OT (by rwa [map_zero]))
    have hP_le_W : Ideal.map (algebraMap S T) P ≤ W.1 := Ideal.map_comap_le
    have : W.1.IsPrime := W.2.1
    have : W.1.LiesOver v.asIdeal := W.2.2
    have he_tower : v.asIdeal.ramificationIdx' W.1 =
        v.asIdeal.ramificationIdx' P * P.ramificationIdx' W.1 :=
      Ideal.ramificationIdx'_algebra_tower hmapP_ne_bot hmapv_ne_bot hP_le_W
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal W.1 v.ne_bot,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P v.ne_bot] at he_tower
    have hf_tower : W.1.inertiaDeg O = P.inertiaDeg O * W.1.inertiaDeg S :=
      Ideal.inertiaDeg_tower P W.1
    exact ⟨⟨P, hPprime, hPlov⟩, ⟨P.ramificationIdx' W.1, he_tower⟩,
      ⟨W.1.inertiaDeg S, hf_tower⟩⟩
  · intro P
    have hPprime : P.1.IsPrime := P.2.1
    have hbot_le : Ideal.under S (⊥ : Ideal T) ≤ P.1 := by
      rw [Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap S T) halg_ST]
      exact bot_le
    obtain ⟨W, _, hWprime, hWunder⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral P.1 (⊥ : Ideal T) hbot_le
    have hWloP : W.LiesOver P.1 := ⟨hWunder.symm⟩
    have : P.1.LiesOver v.asIdeal := P.2.2
    have hWlov : W.LiesOver v.asIdeal := Ideal.LiesOver.trans W P.1 v.asIdeal
    exact ⟨⟨W, hWprime, hWlov⟩, hWloP⟩

/-- **Abstract 9-case local Euler factor for `L₆ = CompositumQuad c₂ hc₂ L₃ hdeg3`**!
Works uniformly for BOTH ramified-at-3 AND unramified-at-3 cubic Kummer fields `L₃`! -/
theorem local_euler_factor_compositum
    {c₂ : O} (hc₂ : IsSquarefreeNonSquare c₂)
    {L₃ : Type} [Field L₃] [Algebra K L₃] [NumberField L₃] [IsScalarTower ℚ K L₃]
    (hdeg3 : Module.finrank K L₃ = 3) (hfin3 : Module.finrank O (𝓞 L₃) = 3)
    (χ₃ χ₃sq : Character)
    (hχ₃_vals : ∀ v : HeightOneSpectrum O,
      idealChar χ₃ v.asIdeal = 0 ∨ idealChar χ₃ v.asIdeal = 1 ∨
      idealChar χ₃ v.asIdeal = ζ₃ ∨ idealChar χ₃ v.asIdeal = ζ₃ ^ 2)
    (hχ₃_sq : ∀ v : HeightOneSpectrum O,
      idealChar χ₃sq v.asIdeal = idealChar χ₃ v.asIdeal ^ 2)
    (heuler3 : ∀ (v : HeightOneSpectrum O) (s : ℂ),
      have : Module.Finite O (𝓞 L₃) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₃)
      let : Fintype (v.asIdeal.primesOver (𝓞 L₃)) := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₃))
      (∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
        ∏ i : Fin 3, (1 - idealChar (![trivCharacter, χ₃, χ₃sq] i) v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
    (v : HeightOneSpectrum O) (s : ℂ) :
    have : Module.Finite O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)) :=
      Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))
    let : Fintype (v.asIdeal.primesOver (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3))) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)))
    (∏ W : v.asIdeal.primesOver (𝓞 (CompositumQuad c₂ hc₂ L₃ hdeg3)),
      (1 - (Ideal.absNorm W.1 : ℂ) ^ (-s))) =
      ∏ i : Fin 6,
        (1 - idealChar (![trivCharacter, primQuadChar c₂ hc₂, χ₃, χ₃sq,
            charMul (primQuadChar c₂ hc₂) χ₃, charMul (primQuadChar c₂ hc₂) χ₃sq] i)
          v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  dsimp only
  let L₆ := CompositumQuad c₂ hc₂ L₃ hdeg3
  let L₂ := QuadKummerField c₂ hc₂
  have : Module.Finite O (𝓞 L₆) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₆)
  have : Module.Free O (𝓞 L₆) := Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 L₆) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 L₆)) := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₆))
  have : Module.Finite O (𝓞 L₂) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₂)
  let : Fintype (v.asIdeal.primesOver (𝓞 L₂)) := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₂))
  have : Module.Finite O (𝓞 L₃) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L₃)
  let : Fintype (v.asIdeal.primesOver (𝓞 L₃)) := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L₃))
  have hsum6 : ∑ W : v.asIdeal.primesOver (𝓞 L₆), W.1.ramificationIdx O * W.1.inertiaDeg O = 6 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L₆),
      finrank_O_ringOfIntegers_compositumQuad c₂ hc₂ L₃ hdeg3]
  have hpos6 : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
      1 ≤ W.1.ramificationIdx O ∧ 1 ≤ W.1.inertiaDeg O := fun W => by
    have : W.1.IsPrime := W.2.1
    exact ⟨W.1.ramificationIdx_pos O, W.1.inertiaDeg_pos O⟩
  have hnorm6 : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
      Ideal.absNorm W.1 = Ideal.absNorm v.asIdeal ^ W.1.inertiaDeg O := fun W => by
    have : W.1.IsPrime := W.2.1; have : W.1.LiesOver v.asIdeal := W.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal W.1).symm
  have hne_emp : Nonempty (v.asIdeal.primesOver (𝓞 L₆)) := by
    by_contra hemp
    have h0 : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L₆))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
    rw [h0, Finset.sum_empty] at hsum6; omega
  -- Extract degree-2 and degree-3 splitting at `v` via `s = 2`!
  have heuler2_s2 :
      (∏ P : v.asIdeal.primesOver (𝓞 L₂), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-(2 : ℂ)))) =
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) *
        (1 - idealChar (primQuadChar c₂ hc₂) v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) := by
    have h := local_euler_factor_quadKummer hc₂ v 2
    simpa [Fin.prod_univ_two, idealChar_trivCharacter, ite_eq_right v.ne_bot] using h
  have hsplit2 := splitting_of_deg2_euler (finrank_O_ringOfIntegers_quadKummerField c₂ hc₂)
    (primQuadChar c₂ hc₂) v heuler2_s2
  have heuler3_s2 :
      (∏ P : v.asIdeal.primesOver (𝓞 L₃), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-(2 : ℂ)))) =
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) *
      (1 - idealChar χ₃ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) *
      (1 - idealChar χ₃sq v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 : ℂ))) := by
    have h := heuler3 v 2
    simpa [Fin.prod_univ_three, idealChar_trivCharacter, ite_eq_right v.ne_bot, mul_assoc] using h
  have hsplit3 := splitting_of_deg3_euler hfin3 χ₃ χ₃sq v (hχ₃_sq v) heuler3_s2
  -- Tower divisibility + surjectivity from `𝓞 L₂ → 𝓞 L₆` and `𝓞 L₃ → 𝓞 L₆`!
  have htw2 : (∀ W : v.asIdeal.primesOver (𝓞 L₆),
      ∃ P : v.asIdeal.primesOver (𝓞 L₂),
        P.1.ramificationIdx O ∣ W.1.ramificationIdx O ∧ P.1.inertiaDeg O ∣ W.1.inertiaDeg O) ∧
      Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) ≤
        Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := by
    let := instAlgebraOL2OL6 c₂ hc₂ L₃ hdeg3
    have : IsScalarTower O (𝓞 L₂) (𝓞 L₆) := isScalarTower_O_OL2_OL6 c₂ hc₂ L₃ hdeg3
    have halg_O2 : Function.Injective (algebraMap O (𝓞 L₂)) := fun _ _ h =>
      Subtype.ext ((algebraMap K L₂).injective (congrArg Subtype.val h))
    have halg_26 : Function.Injective (algebraMap (𝓞 L₂) (𝓞 L₆)) := fun _ _ h =>
      Subtype.ext ((algebraMap L₂ L₆).injective (congrArg Subtype.val h))
    have : Module.IsTorsionFree (𝓞 L₂) (𝓞 L₆) :=
      ⟨fun r hr m₁ m₂ hm => by
        dsimp only at hm
        rw [Algebra.smul_def, Algebra.smul_def] at hm
        have hr0 : algebraMap (𝓞 L₂) (𝓞 L₆) r ≠ 0 := fun h0 =>
          hr.ne_zero (halg_26 (h0.trans (map_zero _).symm))
        exact mul_left_cancel₀ hr0 hm⟩
    have : Algebra.IsIntegral (𝓞 L₂) (𝓞 L₆) :=
      ⟨fun x => IsIntegral.tower_top (R := ℤ)
        ((isIntegral_algebraMap_iff (R := ℤ) (A := 𝓞 L₆) (B := L₆)).mp x.2)⟩
    obtain ⟨hdvd, hsurj⟩ := tower_dvd_ef_and_surj (S := 𝓞 L₂) (T := 𝓞 L₆) halg_O2 halg_26 v
    refine ⟨hdvd, ?_⟩
    let pick : v.asIdeal.primesOver (𝓞 L₂) → v.asIdeal.primesOver (𝓞 L₆) :=
      fun P => (hsurj P).choose
    have hinj : Function.Injective pick := fun P₁ P₂ heq => by
      have h1 : (pick P₁).1.LiesOver P₁.1 := (hsurj P₁).choose_spec
      have h2 : (pick P₂).1.LiesOver P₂.1 := (hsurj P₂).choose_spec
      ext1
      rw [h1.over, heq, ← h2.over]
    exact Fintype.card_le_of_injective pick hinj
  have htw3 : (∀ W : v.asIdeal.primesOver (𝓞 L₆),
      ∃ P : v.asIdeal.primesOver (𝓞 L₃),
        P.1.ramificationIdx O ∣ W.1.ramificationIdx O ∧ P.1.inertiaDeg O ∣ W.1.inertiaDeg O) ∧
      Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) ≤
        Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := by
    let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
    have : IsScalarTower O (𝓞 L₃) (𝓞 L₆) := isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
    have halg_O3 : Function.Injective (algebraMap O (𝓞 L₃)) := fun _ _ h =>
      Subtype.ext ((algebraMap K L₃).injective (congrArg Subtype.val h))
    have halg_36 : Function.Injective (algebraMap (𝓞 L₃) (𝓞 L₆)) := fun _ _ h =>
      Subtype.ext ((algebraMap L₃ L₆).injective (congrArg Subtype.val h))
    have : Module.IsTorsionFree (𝓞 L₃) (𝓞 L₆) :=
      ⟨fun r hr m₁ m₂ hm => by
        dsimp only at hm
        rw [Algebra.smul_def, Algebra.smul_def] at hm
        have hr0 : algebraMap (𝓞 L₃) (𝓞 L₆) r ≠ 0 := fun h0 =>
          hr.ne_zero (halg_36 (h0.trans (map_zero _).symm))
        exact mul_left_cancel₀ hr0 hm⟩
    have : Algebra.IsIntegral (𝓞 L₃) (𝓞 L₆) :=
      ⟨fun x => IsIntegral.tower_top (R := ℤ)
        ((isIntegral_algebraMap_iff (R := ℤ) (A := 𝓞 L₆) (B := L₆)).mp x.2)⟩
    obtain ⟨hdvd, hsurj⟩ := tower_dvd_ef_and_surj (S := 𝓞 L₃) (T := 𝓞 L₆) halg_O3 halg_36 v
    refine ⟨hdvd, ?_⟩
    let pick : v.asIdeal.primesOver (𝓞 L₃) → v.asIdeal.primesOver (𝓞 L₆) :=
      fun P => (hsurj P).choose
    have hinj : Function.Injective pick := fun P₁ P₂ heq => by
      have h1 : (pick P₁).1.LiesOver P₁.1 := (hsurj P₁).choose_spec
      have h2 : (pick P₂).1.LiesOver P₂.1 := (hsurj P₂).choose_spec
      ext1
      rw [h1.over, heq, ← h2.over]
    exact Fintype.card_le_of_injective pick hinj
  -- Uniform helper: if `g ≤ card` and `∀ W, e₀ ∣ e(W) ∧ f₀ ∣ f(W)` with `g * e₀ * f₀ = 6`,
  -- then `card = g` and every `W` has `f(W) = f₀`, so `LHS = (1 - t^f₀)^g`!
  have hprod_exact : ∀ (g e₀ f₀ : ℕ), 0 < g → 0 < e₀ → 0 < f₀ → g * (e₀ * f₀) = 6 →
      g ≤ Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) →
      (∀ W : v.asIdeal.primesOver (𝓞 L₆), e₀ ∣ W.1.ramificationIdx O ∧ f₀ ∣ W.1.inertiaDeg O) →
      (∏ W : v.asIdeal.primesOver (𝓞 L₆), (1 - (Ideal.absNorm W.1 : ℂ) ^ (-s))) =
        (1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ f₀) ^ g := by
    intro g e₀ f₀ hg0 he0 hf0 hprod6 hcard_ge hdvd_ef
    have hterm_ge : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
        e₀ * f₀ ≤ W.1.ramificationIdx O * W.1.inertiaDeg O := fun W =>
      Nat.mul_le_mul (Nat.le_of_dvd (hpos6 W).1 (hdvd_ef W).1)
        (Nat.le_of_dvd (hpos6 W).2 (hdvd_ef W).2)
    have hcard_le : Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) ≤ g := by
      have hsum_ge : Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) * (e₀ * f₀) ≤ 6 := by
        calc Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) * (e₀ * f₀)
            = ∑ _W : v.asIdeal.primesOver (𝓞 L₆), (e₀ * f₀) := by simp
          _ ≤ ∑ W : v.asIdeal.primesOver (𝓞 L₆), W.1.ramificationIdx O * W.1.inertiaDeg O :=
              Finset.sum_le_sum fun W _ => hterm_ge W
          _ = 6 := hsum6
      nlinarith
    have hcard_eq : Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) = g := by omega
    have hall_eq : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
        W.1.ramificationIdx O * W.1.inertiaDeg O = e₀ * f₀ := fun W => by
      by_contra hne
      have hgt : e₀ * f₀ < W.1.ramificationIdx O * W.1.inertiaDeg O :=
        lt_of_le_of_ne (hterm_ge W) (Ne.symm hne)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ W)] at hsum6
      have hrest : (g - 1) * (e₀ * f₀) ≤
          ∑ Q ∈ Finset.univ.erase W, Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
        have hcer : (Finset.univ.erase W).card = g - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ W), Finset.card_univ, hcard_eq]
        calc (g - 1) * (e₀ * f₀) = ∑ _Q ∈ Finset.univ.erase W, (e₀ * f₀) := by simp [hcer]
          _ ≤ _ := Finset.sum_le_sum fun Q _ => hterm_ge Q
      have : g * (e₀ * f₀) = e₀ * f₀ + (g - 1) * (e₀ * f₀) := by
        cases g with
        | zero => omega
        | succ g' => simp [Nat.succ_mul, add_comm]
      omega
    have hall_f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), W.1.inertiaDeg O = f₀ := fun W => by
      have he_ge := Nat.le_of_dvd (hpos6 W).1 (hdvd_ef W).1
      have hf_ge := Nat.le_of_dvd (hpos6 W).2 (hdvd_ef W).2
      have heq := hall_eq W
      nlinarith
    have hconst : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
        (1 - (Ideal.absNorm W.1 : ℂ) ^ (-s)) = 1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ f₀ :=
      fun W => by rw [hnorm6 W, hall_f W, natCast_pow_cpow_sextic]
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard_eq]
  -- Simplify RHS into the 6 factors in terms of `a = χ₂(v)`, `b = χ₃(v)`, `t = absNorm(v)^(-s)`!
  set a : ℂ := idealChar (primQuadChar c₂ hc₂) v.asIdeal
  set b : ℂ := idealChar χ₃ v.asIdeal
  set t : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have hrhs_eq :
      (∏ i : Fin 6,
        (1 - idealChar (![trivCharacter, primQuadChar c₂ hc₂, χ₃, χ₃sq,
            charMul (primQuadChar c₂ hc₂) χ₃, charMul (primQuadChar c₂ hc₂) χ₃sq] i)
          v.asIdeal * t)) =
      (1 - t) * (1 - a * t) * (1 - b * t) * (1 - b ^ 2 * t) *
        (1 - a * b * t) * (1 - a * b ^ 2 * t) := by
    rw [Fin.prod_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      idealChar_trivCharacter, ite_eq_right v.ne_bot, one_mul, idealChar_charMul, hχ₃_sq v]
    change (1 - t) * (1 - a * t) * (1 - b * t) * (1 - b ^ 2 * t) *
      (1 - a * b * t) * (1 - a * b ^ 2 * t) = _
    ring
  rw [hrhs_eq]
  -- Determine `a ∈ {0, 1, -1}`!
  have ha_vals : a = 0 ∨ a = 1 ∨ a = -1 := by
    set q := Submodule.IsPrincipal.generator v.asIdeal
    have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
      (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
    have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
    have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hvq ▸ v.isPrime)
    dsimp only [a]
    by_cases hq2 : (2 : O) ∣ q
    · have hv2 : v.asIdeal = Ideal.span ({(2 : O)} : Set O) := by
        rw [hvq]
        obtain ⟨u, hu⟩ := hq2
        rcases hqp.irreducible.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 prime_two_O.not_isUnit
        · obtain ⟨w, rfl⟩ := h2
          exact Ideal.span_singleton_eq_span_singleton.mpr ⟨w⁻¹, by
            change q * ((w⁻¹ : Oˣ) : O) = 2
            rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
      rw [hv2, primQuadChar]
      split_ifs with hun
      · rw [idealChar_quadHeckeCharPrim_two hc₂.1 hun.1 hun.2]
        have hodd : N c₂ % 2 = 1 := Nat.odd_iff.mp ((odd_N_iff_not_two_dvd c₂).mpr hun.1)
        rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega : ¬ N c₂ % 2 = 0)]
        split_ifs <;> simp
      · left; exact idealChar_quadHeckeChar_eq_zero_of_dvd hc₂.1 prime_two_O (dvd_mul_right 2 c₂)
    · have hχq : idealChar (primQuadChar c₂ hc₂) v.asIdeal = (quadRes c₂ q : ℂ) := by
        rw [hvq, primQuadChar]
        split_ifs with hun
        · exact idealChar_quadHeckeCharPrim_span_odd_prime hc₂.1 hun.1 hun.2 hqp hq2
        · exact idealChar_quadHeckeChar_span_odd_prime hc₂.1 hqp hq2
      rw [hχq]
      by_cases hqc : q ∣ c₂
      · left; rw [(quadRes_eq_zero_iff hqp hq2 c₂).mpr hqc, Int.cast_zero]
      · have hsq := quadRes_sq_of_not_dvd hqp hq2 hqc
        have h1m1 : quadRes c₂ q = 1 ∨ quadRes c₂ q = -1 := by
          have : (quadRes c₂ q - 1) * (quadRes c₂ q + 1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp this with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases h1m1 with h | h
        · right; left; rw [h, Int.cast_one]
        · right; right; rw [h, Int.cast_neg, Int.cast_one]
  -- Helper `hb_cube`: for `b ∈ {ζ₃, ζ₃²}`, `(1 - t)(1 - b t)(1 - b² t) = 1 - t³`
  -- and `(1 + t)(1 + b t)(1 + b² t) = 1 + t³`!
  have hcube_minus : ∀ z : ℂ, z = ζ₃ ∨ z = ζ₃ ^ 2 →
      (1 - t) * (1 - z * t) * (1 - z ^ 2 * t) = 1 - t ^ 3 := fun z hz => by
    have h1 := one_sub_cube_factor_sextic t
    rcases hz with rfl | rfl
    · exact h1
    · rw [show (ζ₃ ^ 2) ^ 2 = ζ₃ by
        calc (ζ₃ ^ 2) ^ 2 = ζ₃ ^ 3 * ζ₃ := by ring
          _ = ζ₃ := by rw [isPrimitiveRoot_ζ₃.pow_eq_one, one_mul]]
      linear_combination h1
  have hcube_plus : ∀ z : ℂ, z = ζ₃ ∨ z = ζ₃ ^ 2 →
      (1 + t) * (1 + z * t) * (1 + z ^ 2 * t) = 1 + t ^ 3 := fun z hz => by
    have h1 := one_sub_cube_factor_sextic (-t)
    rcases hz with rfl | rfl
    · linear_combination h1
    · rw [show (ζ₃ ^ 2) ^ 2 = ζ₃ by
        calc (ζ₃ ^ 2) ^ 2 = ζ₃ ^ 3 * ζ₃ := by ring
          _ = ζ₃ := by rw [isPrimitiveRoot_ζ₃.pow_eq_one, one_mul]]
      linear_combination h1
  have hcard_ge1 : 1 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := Fintype.card_pos
  have hb_vals : b = 0 ∨ b = 1 ∨ b = ζ₃ ∨ b = ζ₃ ^ 2 := hχ₃_vals v
  -- Case split on ALL 9 combinations of `a ∈ {0, 1, -1}` and `b ∈ {0, 1, ζ₃, ζ₃²}`!
  rcases ha_vals with ha0 | ha1 | ham1
  · -- `a = 0`: `∀ W, 2 ∣ e(W)`
    have h2e : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 2 ∣ W.1.ramificationIdx O := fun W => by
      obtain ⟨P, he, _⟩ := htw2.1 W
      rwa [hsplit2.1 ha0 P] at he
    rcases hb_vals with hb0 | hb1 | hbζ | hbζ2
    · -- Case 1: `(0, 0)` ⇒ `e = 6, f = 1, g = 1`
      have h3e : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.ramificationIdx O := fun W => by
        obtain ⟨P, he, _⟩ := htw3.1 W
        rwa [hsplit3.1 hb0 P] at he
      have h6e : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
          6 ∣ W.1.ramificationIdx O ∧ 1 ∣ W.1.inertiaDeg O := fun W =>
        ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (h2e W) (h3e W), one_dvd _⟩
      rw [hprod_exact 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcard_ge1 h6e,
        ha0, hb0]
      ring
    · -- Case 3: `(0, 1)` ⇒ `e = 2, f = 1, g = 3`
      have hg3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := by
        have h3 := hsplit3.2.2 hb1; have hle := htw3.2; omega
      rw [hprod_exact 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg3
        (fun W => ⟨h2e W, one_dvd _⟩), ha0, hb1]
      ring
    · -- Case 2a: `(0, ζ₃)` ⇒ `e = 2, f = 3, g = 1`
      have h3f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.inertiaDeg O := fun W => by
        obtain ⟨P, _, hf⟩ := htw3.1 W
        rwa [hsplit3.2.1 (Or.inl hbζ) P] at hf
      rw [hprod_exact 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcard_ge1
        (fun W => ⟨h2e W, h3f W⟩), ha0, hbζ]
      have hc := hcube_minus ζ₃ (Or.inl rfl)
      linear_combination -hc
    · -- Case 2b: `(0, ζ₃²)` ⇒ `e = 2, f = 3, g = 1`
      have h3f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.inertiaDeg O := fun W => by
        obtain ⟨P, _, hf⟩ := htw3.1 W
        rwa [hsplit3.2.1 (Or.inr hbζ2) P] at hf
      rw [hprod_exact 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcard_ge1
        (fun W => ⟨h2e W, h3f W⟩), ha0, hbζ2]
      have hc := hcube_minus (ζ₃ ^ 2) (Or.inr rfl)
      linear_combination -hc
  · -- `a = 1`: `g₂ = 2`!
    have hg2 : 2 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := by
      have h2 : Fintype.card (v.asIdeal.primesOver (𝓞 L₂)) = 2 := hsplit2.2.2 ha1
      have hle := htw2.2; omega
    rcases hb_vals with hb0 | hb1 | hbζ | hbζ2
    · -- Case 7: `(1, 0)` ⇒ `e = 3, f = 1, g = 2`
      have h3e : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.ramificationIdx O := fun W => by
        obtain ⟨P, he, _⟩ := htw3.1 W
        rwa [hsplit3.1 hb0 P] at he
      rw [hprod_exact 2 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg2
        (fun W => ⟨h3e W, one_dvd _⟩), ha1, hb0]
      ring
    · -- Case 9: `(1, 1)` ⇒ `g = 6, e = 1, f = 1` (explicit 2 × 3 splitting homs over each `P₃`!)
      have hcard3 : Fintype.card (v.asIdeal.primesOver (𝓞 L₃)) = 3 := hsplit3.2.2 hb1
      have hg6 : 6 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := by
        let := instAlgebraOL3OL6 c₂ hc₂ L₃ hdeg3
        have : IsScalarTower O (𝓞 L₃) (𝓞 L₆) := isScalarTower_O_OL3_OL6 c₂ hc₂ L₃ hdeg3
        have halg_O3 : Function.Injective (algebraMap O (𝓞 L₃)) := fun _ _ h =>
          Subtype.ext ((algebraMap K L₃).injective (congrArg Subtype.val h))
        have hP₃_max : ∀ P : v.asIdeal.primesOver (𝓞 L₃), P.1.IsMaximal := fun P => by
          have hne_bot : P.1 ≠ ⊥ := fun h0 => v.ne_bot (by
            have := P.2.2.over
            rw [h0, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap O (𝓞 L₃)) halg_O3]
              at this
            exact this)
          exact P.2.1.isMaximal hne_bot
        set q := Submodule.IsPrincipal.generator v.asIdeal
        have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
          (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
        have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
        have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hvq ▸ v.isPrime)
        -- For every `P₃`, build TWO distinct primes of `𝓞 L₆` lying over `P₃`!
        have hex2 : ∀ P : v.asIdeal.primesOver (𝓞 L₃),
            ∃ W₁ W₂ : v.asIdeal.primesOver (𝓞 L₆),
              W₁ ≠ W₂ ∧ W₁.1.LiesOver P.1 ∧ W₂.1.LiesOver P.1 := by
          intro P
          have hPm := hP₃_max P
          let : P.1.IsMaximal := hPm
          let : Field (𝓞 L₃ ⧸ P.1) := Ideal.Quotient.field P.1
          by_cases hq2 : (2 : O) ∣ q
          · -- Subcase 9B: `v = ⟨2⟩` (with `a = 1`, `c₂` is unramified at `2`, `N c₂ ≡ 1 mod 8`)!
            have hv2 : v.asIdeal = Ideal.span ({(2 : O)} : Set O) := by
              rw [hvq]
              obtain ⟨u, hu⟩ := hq2
              rcases hqp.irreducible.isUnit_or_isUnit hu with h1 | h2
              · exact absurd h1 prime_two_O.not_isUnit
              · obtain ⟨w, rfl⟩ := h2
                exact Ideal.span_singleton_eq_span_singleton.mpr ⟨w⁻¹, by
                  change q * ((w⁻¹ : Oˣ) : O) = 2
                  rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
            have hun : ¬ (2 : O) ∣ c₂ ∧ (4 : O) ∣ quadPrimPart c₂ - 1 := by
              by_contra hnot
              have h0 : a = 0 := by
                dsimp only [a]; rw [hv2, primQuadChar, dite_eq_right hnot]
                exact idealChar_quadHeckeChar_eq_zero_of_dvd hc₂.1 prime_two_O (dvd_mul_right 2 c₂)
              rw [ha1] at h0; exact one_ne_zero h0
            rcases hun with ⟨hc2, hc4⟩
            have hP_lo2 : P.1.LiesOver (Ideal.span ({(2 : O)} : Set O)) := hv2 ▸ P.2.2
            have hχ8_1 : ZMod.χ₈ (N c₂) = 1 := by
              have hEq : (ZMod.χ₈ (N c₂) : ℂ) = 1 := by
                have := ha1; dsimp only [a] at this
                rw [hv2, primQuadChar, dite_eq_left ⟨hc2, hc4⟩,
                  idealChar_quadHeckeCharPrim_two hc₂.1 hc2 hc4] at this
                exact this
              exact_mod_cast hEq
            set d : O := hc4.choose
            obtain ⟨⟨x, y⟩, hxy⟩ := coordEquiv.surjective d
            rw [coordEquiv_apply] at hxy
            have hy0 : y % 2 = 0 := by
              have hNc_eq : N c₂ = N (quadPrimPart c₂) := by
                simp only [N,
                  Ideal.span_singleton_eq_span_singleton.mpr (quadPrimPart_associated c₂).symm]
              have hc'eq : quadPrimPart c₂ = coordinateElement (4 * x + 1) (4 * y) := by
                have h1 : quadPrimPart c₂ = 1 + 4 * d := by linear_combination hc4.choose_spec
                rw [h1, ← hxy, show (1 : O) = coordinateElement 1 0 by simp [coordinateElement],
                  show (4 : O) = coordinateElement 4 0 by simp [coordinateElement],
                  coordinateElement_mul, coordinateElement_add]
                exact congrArg₂ coordinateElement (by ring) (by ring)
              have hcast := N_coordinateElement_cast (4 * x + 1) (4 * y)
              rw [← hc'eq, ← hNc_eq] at hcast
              by_contra hy1
              have hy' : y = 2 * (y / 2) + 1 := by omega
              rw [hy'] at hcast
              have h5 : N c₂ % 8 = 5 := by
                have hZ : (N c₂ : ℤ) % 8 = 5 := by rw [hcast]; ring_nf; omega
                omega
              rw [ZMod.χ₈_nat_mod_eight, h5, ZMod.χ₈_nat_eq_if_mod_eight] at hχ8_1
              norm_num at hχ8_1
            have h2zero : Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) 2) = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem]
              have hmem : (2 : O) ∈ Ideal.span ({(2 : O)} : Set O) := Ideal.subset_span rfl
              rwa [hP_lo2.over, Ideal.mem_comap] at hmem
            have h2F : (2 : 𝓞 L₃ ⧸ P.1) = 0 := by simpa only [map_ofNat] using h2zero
            have hd_mod : Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) d) =
                if x % 2 = 0 then 0 else 1 := by
              have hmod2 : ∀ n : ℤ, Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) (n : O)) =
                  if n % 2 = 0 then 0 else 1 := fun n => by
                have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
                rcases hm with h | h
                · rw [ite_eq_left h]
                  have hdiv' : n = 2 * (n / 2) := by omega
                  rw [hdiv', Int.cast_mul, Int.cast_ofNat, map_mul, map_ofNat, map_mul, map_ofNat,
                    h2F, zero_mul]
                · rw [ite_eq_right (by omega : ¬ n % 2 = 0)]
                  have hdiv' : n = 2 * (n / 2) + 1 := by omega
                  rw [hdiv', Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, map_add,
                    map_mul, map_ofNat, map_one, map_add, map_mul, map_ofNat, map_one, h2F,
                    zero_mul, zero_add]
              have hd_eq : d = (x : O) + (y : O) * ω := by
                rw [← hxy]; simp [coordinateElement, omega_eq_ω]
              rw [hd_eq, map_add, map_mul, map_add, map_mul, hmod2 x, hmod2 y, ite_eq_left hy0,
                zero_mul, add_zero]
            have hex_r : ∃ r₁ r₂ : 𝓞 L₃ ⧸ P.1, r₁ ≠ r₂ ∧
                r₁ ^ 2 + r₁ = Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) d) ∧
                r₂ ^ 2 + r₂ = Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) d) := by
              rw [hd_mod]
              by_cases hx0 : x % 2 = 0
              · rw [ite_eq_left hx0]
                exact ⟨0, 1, zero_ne_one, by simp, by rw [one_pow, one_add_one_eq_two]; exact h2F⟩
              · rw [ite_eq_right hx0]
                set w := Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) ω)
                have hw : w ^ 2 + w = 1 := by
                  have h0 := congrArg (fun z : O => Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) z))
                    ω_sq_add_ω_add_one
                  simp only [map_add, map_pow, map_one, map_zero] at h0
                  linear_combination h0 - h2F
                refine ⟨w, w + 1, fun h => zero_ne_one (by linear_combination h), hw, ?_⟩
                linear_combination hw + (w + 1) * h2F
            obtain ⟨r₁, r₂, hrne, hr₁, hr₂⟩ := hex_r
            let φ₁ := splitHomAtTwo6 c₂ hc₂ L₃ hdeg3 hc2 hc4 hP_lo2 hr₁
            let φ₂ := splitHomAtTwo6 c₂ hc₂ L₃ hdeg3 hc2 hc4 hP_lo2 hr₂
            have hlo1 : (RingHom.ker φ₁).LiesOver P.1 := by
              constructor; ext z
              simp only [Ideal.mem_comap, RingHom.mem_ker, φ₁, splitHomAtTwo6_algebraMap,
                Ideal.Quotient.eq_zero_iff_mem]
            have hlo2 : (RingHom.ker φ₂).LiesOver P.1 := by
              constructor; ext z
              simp only [Ideal.mem_comap, RingHom.mem_ker, φ₂, splitHomAtTwo6_algebraMap,
                Ideal.Quotient.eq_zero_iff_mem]
            have : P.1.LiesOver v.asIdeal := P.2.2
            refine ⟨⟨RingHom.ker φ₁, RingHom.ker_isPrime φ₁,
                Ideal.LiesOver.trans (RingHom.ker φ₁) P.1 v.asIdeal⟩,
              ⟨RingHom.ker φ₂, RingHom.ker_isPrime φ₂,
                Ideal.LiesOver.trans (RingHom.ker φ₂) P.1 v.asIdeal⟩, ?_, hlo1, hlo2⟩
            intro heq
            have hker : RingHom.ker φ₁ = RingHom.ker φ₂ := congrArg Subtype.val heq
            obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective r₂
            have hmem : compBeta c₂ hc₂ L₃ hdeg3 hc2 hc4 -
                algebraMap (𝓞 L₃) (𝓞 L₆) a₂ ∈ RingHom.ker φ₂ := by
              rw [RingHom.mem_ker, map_sub, splitHomAtTwo6_beta, splitHomAtTwo6_algebraMap,
                ha₂, sub_self]
            rw [← hker, RingHom.mem_ker, map_sub, splitHomAtTwo6_beta, splitHomAtTwo6_algebraMap,
              ha₂, sub_eq_zero] at hmem
            exact hrne hmem
          · -- Subcase 9A: odd prime `v = ⟨q⟩`, `¬ 2 ∣ q`, `quadRes c₂ q = 1`!
            have hres1 : quadRes c₂ q = 1 := by
              have hEq : (quadRes c₂ q : ℂ) = 1 := by
                have := ha1; dsimp only [a] at this
                rw [hvq, primQuadChar] at this
                split_ifs at this with hun
                · rwa [idealChar_quadHeckeCharPrim_span_odd_prime hc₂.1 hun.1 hun.2 hqp hq2] at this
                · rwa [idealChar_quadHeckeChar_span_odd_prime hc₂.1 hqp hq2] at this
              exact_mod_cast hEq
            have hqc : ¬ q ∣ c₂ := fun hd => by
              have := (quadRes_eq_zero_iff hqp hq2 c₂).mpr hd
              omega
            have hq2c : ¬ q ∣ 2 * c₂ := fun h => by
              rcases hqp.dvd_or_dvd h with h2 | h'
              · obtain ⟨u, hu⟩ := h2
                rcases prime_two_O.irreducible.isUnit_or_isUnit hu with h1 | h2'
                · exact hqp.not_isUnit h1
                · obtain ⟨w, rfl⟩ := h2'
                  exact hq2 ⟨((w⁻¹ : Oˣ) : O), by
                    rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
              · exact hqc h'
            have h2c_ne : Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) (2 * c₂)) ≠ 0 := by
              intro h0
              rw [Ideal.Quotient.eq_zero_iff_mem] at h0
              have hmem : 2 * c₂ ∈ Ideal.span ({q} : Set O) := by
                rw [← hvq, P.2.2.over, Ideal.mem_comap]; exact h0
              exact hq2c (Ideal.mem_span_singleton.mp hmem)
            obtain ⟨r₀, hr₀⟩ := (quadRes_eq_one_iff_exists_sq hqp hq2 hqc).mp hres1
            set r : 𝓞 L₃ ⧸ P.1 := Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) r₀)
            have hr2 : r ^ 2 = Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) c₂) := by
              rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub,
                Ideal.Quotient.eq_zero_iff_mem]
              have hsub : r₀ ^ 2 - c₂ ∈ Ideal.span ({q} : Set O) := by
                rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hr₀, sub_self]
              rw [← hvq, P.2.2.over, Ideal.mem_comap] at hsub
              exact hsub
            have hnr2 : (-r) ^ 2 = Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) c₂) := by
              rw [neg_sq]; exact hr2
            have hr_ne_neg : r ≠ -r := by
              intro heq
              have h2r : Ideal.Quotient.mk P.1 (algebraMap O (𝓞 L₃) (2 * r₀)) = 0 := by
                rw [map_mul, map_mul, map_ofNat, map_ofNat]
                linear_combination heq
              rw [Ideal.Quotient.eq_zero_iff_mem] at h2r
              have hmem : 2 * r₀ ∈ Ideal.span ({q} : Set O) := by
                rw [← hvq, P.2.2.over, Ideal.mem_comap]; exact h2r
              have hq2r : q ∣ 2 * r₀ := Ideal.mem_span_singleton.mp hmem
              rcases hqp.dvd_or_dvd hq2r with h2 | hqr
              · exact hq2c (dvd_mul_of_dvd_left h2 c₂)
              · have hr0 : Ideal.Quotient.mk (Ideal.span ({q} : Set O)) r₀ = 0 := by
                  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hqr
                rw [hr0, zero_pow (by norm_num)] at hr₀
                exact hqc (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr₀.symm))
            let φ₁ := splitHomOdd6 c₂ hc₂ L₃ hdeg3 hPm h2c_ne hr2
            let φ₂ := splitHomOdd6 c₂ hc₂ L₃ hdeg3 hPm h2c_ne hnr2
            have hlo1 : (RingHom.ker φ₁).LiesOver P.1 := by
              constructor; ext z
              simp only [Ideal.mem_comap, RingHom.mem_ker, φ₁, splitHomOdd6_algebraMap,
                Ideal.Quotient.eq_zero_iff_mem]
            have hlo2 : (RingHom.ker φ₂).LiesOver P.1 := by
              constructor; ext z
              simp only [Ideal.mem_comap, RingHom.mem_ker, φ₂, splitHomOdd6_algebraMap,
                Ideal.Quotient.eq_zero_iff_mem]
            have : P.1.LiesOver v.asIdeal := P.2.2
            refine ⟨⟨RingHom.ker φ₁, RingHom.ker_isPrime φ₁,
                Ideal.LiesOver.trans (RingHom.ker φ₁) P.1 v.asIdeal⟩,
              ⟨RingHom.ker φ₂, RingHom.ker_isPrime φ₂,
                Ideal.LiesOver.trans (RingHom.ker φ₂) P.1 v.asIdeal⟩, ?_, hlo1, hlo2⟩
            intro heq
            have hker : RingHom.ker φ₁ = RingHom.ker φ₂ := congrArg Subtype.val heq
            obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (-r)
            have hmem : compAlpha c₂ hc₂ L₃ hdeg3 -
                algebraMap (𝓞 L₃) (𝓞 L₆) a₂ ∈ RingHom.ker φ₂ := by
              rw [RingHom.mem_ker, map_sub, splitHomOdd6_alpha, splitHomOdd6_algebraMap,
                ha₂, sub_self]
            rw [← hker, RingHom.mem_ker, map_sub, splitHomOdd6_alpha, splitHomOdd6_algebraMap,
              ha₂, sub_eq_zero] at hmem
            exact hr_ne_neg hmem
        -- Assemble `3 × 2 = 6` distinct primes via
        -- injective `v.primesOver (𝓞 L₃) × Fin 2 → v.primesOver (𝓞 L₆)`!
        let toW : v.asIdeal.primesOver (𝓞 L₃) × Fin 2 → v.asIdeal.primesOver (𝓞 L₆) :=
          fun ⟨P, j⟩ => if j = 0 then (hex2 P).choose else (hex2 P).choose_spec.choose
        have hinj : Function.Injective toW := by
          rintro ⟨P₁, j₁⟩ ⟨P₂, j₂⟩ hij
          have hlo : ∀ (P : v.asIdeal.primesOver (𝓞 L₃)) (j : Fin 2), (toW (P, j)).1.LiesOver P.1 :=
            fun P j => by
              dsimp only [toW]
              split_ifs
              · exact (hex2 P).choose_spec.choose_spec.2.1
              · exact (hex2 P).choose_spec.choose_spec.2.2
          have hPeq : P₁ = P₂ := by
            ext1
            have h1 := (hlo P₁ j₁).over
            have h2 := (hlo P₂ j₂).over
            rw [h1, hij, ← h2]
          subst hPeq
          have hne := (hex2 P₁).choose_spec.choose_spec.1
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · change (hex2 P₁).choose = (hex2 P₁).choose_spec.choose at hij
            exact absurd hij hne
          · change (hex2 P₁).choose_spec.choose = (hex2 P₁).choose at hij
            exact absurd hij.symm hne
          · rfl
        have hle := Fintype.card_le_of_injective toW hinj
        rw [Fintype.card_prod, hcard3, Fintype.card_fin] at hle
        exact hle
      rw [hprod_exact 6 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg6
        (fun _ => ⟨one_dvd _, one_dvd _⟩), ha1, hb1]
      ring
    · -- Case 8a: `(1, ζ₃)` ⇒ `e = 1, f = 3, g = 2`
      have h3f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.inertiaDeg O := fun W => by
        obtain ⟨P, _, hf⟩ := htw3.1 W
        rwa [hsplit3.2.1 (Or.inl hbζ) P] at hf
      rw [hprod_exact 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg2
        (fun W => ⟨one_dvd _, h3f W⟩), ha1, hbζ]
      have hc := hcube_minus ζ₃ (Or.inl rfl)
      linear_combination -(1 - t ^ 3 + (1 - t) * (1 - ζ₃ * t) * (1 - ζ₃ ^ 2 * t)) * hc
    · -- Case 8b: `(1, ζ₃²)` ⇒ `e = 1, f = 3, g = 2`
      have h3f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.inertiaDeg O := fun W => by
        obtain ⟨P, _, hf⟩ := htw3.1 W
        rwa [hsplit3.2.1 (Or.inr hbζ2) P] at hf
      rw [hprod_exact 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg2
        (fun W => ⟨one_dvd _, h3f W⟩), ha1, hbζ2]
      have hc := hcube_minus (ζ₃ ^ 2) (Or.inr rfl)
      linear_combination -(1 - t ^ 3 + (1 - t) * (1 - ζ₃ ^ 2 * t) * (1 - (ζ₃ ^ 2) ^ 2 * t)) * hc
  · -- `a = -1`: `∀ W, 2 ∣ f(W)`!
    have h2f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 2 ∣ W.1.inertiaDeg O := fun W => by
      obtain ⟨P, _, hf⟩ := htw2.1 W
      rwa [hsplit2.2.1 ham1 P] at hf
    rcases hb_vals with hb0 | hb1 | hbζ | hbζ2
    · -- Case 4: `(-1, 0)` ⇒ `e = 3, f = 2, g = 1`
      have h3e : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.ramificationIdx O := fun W => by
        obtain ⟨P, he, _⟩ := htw3.1 W
        rwa [hsplit3.1 hb0 P] at he
      rw [hprod_exact 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcard_ge1
        (fun W => ⟨h3e W, h2f W⟩), ham1, hb0]
      ring
    · -- Case 6: `(-1, 1)` ⇒ `e = 1, f = 2, g = 3`
      have hg3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 L₆)) := by
        have h3 := hsplit3.2.2 hb1; have hle := htw3.2; omega
      rw [hprod_exact 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg3
        (fun W => ⟨one_dvd _, h2f W⟩), ham1, hb1]
      ring
    · -- Case 5a: `(-1, ζ₃)` ⇒ `e = 1, f = 6, g = 1`
      have h3f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.inertiaDeg O := fun W => by
        obtain ⟨P, _, hf⟩ := htw3.1 W
        rwa [hsplit3.2.1 (Or.inl hbζ) P] at hf
      have h6f : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
          1 ∣ W.1.ramificationIdx O ∧ 6 ∣ W.1.inertiaDeg O := fun W =>
        ⟨one_dvd _, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (h2f W) (h3f W)⟩
      rw [hprod_exact 1 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcard_ge1 h6f,
        ham1, hbζ]
      have hcm := hcube_minus ζ₃ (Or.inl rfl)
      have hcp := hcube_plus ζ₃ (Or.inl rfl)
      linear_combination -(1 + t ^ 3) * hcm - ((1 - t) * (1 - ζ₃ * t) * (1 - ζ₃ ^ 2 * t)) * hcp
    · -- Case 5b: `(-1, ζ₃²)` ⇒ `e = 1, f = 6, g = 1`
      have h3f : ∀ W : v.asIdeal.primesOver (𝓞 L₆), 3 ∣ W.1.inertiaDeg O := fun W => by
        obtain ⟨P, _, hf⟩ := htw3.1 W
        rwa [hsplit3.2.1 (Or.inr hbζ2) P] at hf
      have h6f : ∀ W : v.asIdeal.primesOver (𝓞 L₆),
          1 ∣ W.1.ramificationIdx O ∧ 6 ∣ W.1.inertiaDeg O := fun W =>
        ⟨one_dvd _, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (h2f W) (h3f W)⟩
      rw [hprod_exact 1 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcard_ge1 h6f,
        ham1, hbζ2]
      have hcm := hcube_minus (ζ₃ ^ 2) (Or.inr rfl)
      have hcp := hcube_plus (ζ₃ ^ 2) (Or.inr rfl)
      linear_combination -(1 + t ^ 3) * hcm -
        ((1 - t) * (1 - ζ₃ ^ 2 * t) * (1 - (ζ₃ ^ 2) ^ 2 * t)) * hcp

end SexticLocalEuler

/-! ### Section 5: Master `d ∣ 6` ERH Nonvanishing Theorems & Pure Sextic `K(c^{1/6})` -/

private lemma idealChar_cubicHeckeChar_vals {c : O} (hc : c ≠ 0) (v : HeightOneSpectrum O) :
    idealChar (cubicHeckeChar c hc) v.asIdeal = 0 ∨
    idealChar (cubicHeckeChar c hc) v.asIdeal = 1 ∨
    idealChar (cubicHeckeChar c hc) v.asIdeal = ζ₃ ∨
    idealChar (cubicHeckeChar c hc) v.asIdeal = ζ₃ ^ 2 := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hvq ▸ v.isPrime)
  by_cases h3 : (1 - ω) ∣ q
  · left
    rw [hvq]
    have hq3 : q ∣ 3 := by
      obtain ⟨u, hu⟩ := h3
      rcases hqp.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 prime_one_sub_ω.not_isUnit
      · obtain ⟨w, rfl⟩ := h2
        have h1ω3 : (1 - ω) ∣ (3 : O) := ⟨(1 - ω) * (-ω ^ 2), by
          have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
          linear_combination ω ^ 2 * hsq - 3 * ω_cube⟩
        exact dvd_trans ⟨(w⁻¹ : Oˣ), by
          change (1 - ω) = q * ((w⁻¹ : Oˣ) : O)
          rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩ h1ω3
    exact (idealChar_cubicHeckeChar_eq_zero_of_dvd hc hqp (dvd_mul_of_dvd_left hq3 c)).1
  · have hqω : ¬ Associated q (1 - ω) := fun hass => h3 hass.symm.dvd
    set q₀ := primPart q
    have hq₀ : IsPrimaryPrime q₀ := primPart_isPrimaryPrime hqp hqω
    have hvq₀ : v.asIdeal = Ideal.span ({q₀} : Set O) := by
      rw [hvq]; exact Ideal.span_singleton_eq_span_singleton.mpr (primPart_associated q).symm
    rw [hvq₀, idealChar_cubicHeckeChar_span_primPrime c hc hq₀]
    exact cubicRes_mem hq₀.1 hq₀.2.2 c

private lemma idealChar_cubicHeckeCharSq_eq {c : O} (hc : c ≠ 0) (v : HeightOneSpectrum O) :
    idealChar (cubicHeckeCharSq c hc) v.asIdeal =
      idealChar (cubicHeckeChar c hc) v.asIdeal ^ 2 := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
  rw [hvq, idealChar_span_singleton _ hq0, idealChar_span_singleton _ hq0]
  dsimp only [cubicHeckeCharSq, cubicHeckeChar, elementCoeff]
  exact MulChar.pow_apply' (cubicResidueMulChar c hc) (by norm_num) _

private lemma idealChar_cubicHeckeCharPrim_vals {c : O} (hc : IsUnramifiedCubicConductor c)
    (v : HeightOneSpectrum O) :
    idealChar (cubicHeckeCharPrim c hc) v.asIdeal = 0 ∨
    idealChar (cubicHeckeCharPrim c hc) v.asIdeal = 1 ∨
    idealChar (cubicHeckeCharPrim c hc) v.asIdeal = ζ₃ ∨
    idealChar (cubicHeckeCharPrim c hc) v.asIdeal = ζ₃ ^ 2 := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hvq ▸ v.isPrime)
  by_cases h3 : (1 - ω) ∣ q
  · have hvω : v.asIdeal = Ideal.span ({1 - ω} : Set O) := by
      rw [hvq]
      obtain ⟨u, hu⟩ := h3
      rcases hqp.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 prime_one_sub_ω.not_isUnit
      · obtain ⟨w, rfl⟩ := h2
        exact Ideal.span_singleton_eq_span_singleton.mpr ⟨w⁻¹, by
          change q * ((w⁻¹ : Oˣ) : O) = 1 - ω
          rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
    rw [hvω, idealChar_cubicHeckeCharPrim_one_sub_ω hc]
    exact Or.inr (cubicJacobi_one_sub_ω_unramNorm_mem hc)
  · have hqω : ¬ Associated q (1 - ω) := fun hass => h3 hass.symm.dvd
    set q₀ := primPart q
    have hq₀ : IsPrimaryPrime q₀ := primPart_isPrimaryPrime hqp hqω
    have hvq₀ : v.asIdeal = Ideal.span ({q₀} : Set O) := by
      rw [hvq]; exact Ideal.span_singleton_eq_span_singleton.mpr (primPart_associated q).symm
    rw [hvq₀, idealChar_cubicHeckeCharPrim_span_primPrime hc hq₀]
    exact cubicRes_mem hq₀.1 hq₀.2.2 c

private lemma idealChar_cubicHeckeCharPrimSq_eq {c : O} (hc : IsUnramifiedCubicConductor c)
    (v : HeightOneSpectrum O) :
    idealChar (cubicHeckeCharPrimSq c hc) v.asIdeal =
      idealChar (cubicHeckeCharPrim c hc) v.asIdeal ^ 2 := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hvq : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hvq, h, Ideal.span_singleton_zero])
  rw [hvq, idealChar_span_singleton _ hq0, idealChar_span_singleton _ hq0]
  dsimp only [cubicHeckeCharPrimSq, cubicHeckeCharPrim, elementCoeff]
  exact MulChar.pow_apply' _ (by norm_num) _

/-- The ramified-at-3 sextic compositum field `K(√c₂, c₃^{1/3})`. -/
abbrev SexticRamField (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
    (c₃ : O) (hc₃ : IsRamifiedCubicConductor c₃) : Type :=
  CompositumQuad c₂ hc₂ (CubicKummerField c₃ hc₃) (finrank_K_cubicKummerField c₃ hc₃)

/-- The unramified-at-3 sextic compositum field `K(√c₂, c₃^{1/3})`. -/
abbrev SexticUnramField (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
    (c₃ : O) (hc₃ : IsUnramifiedCubicConductor c₃) : Type :=
  CompositumQuad c₂ hc₂ (UnramCubicField c₃ hc₃) (finrank_K_unramCubicField c₃ hc₃)

/-- **Ramified-at-3 sextic Dedekind zeta factorization** for ALL 6 characters `d ∣ 6`! -/
def hasDedekindFactorization_sextic_ram
    (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
    (c₃ : O) (hc₃ : IsRamifiedCubicConductor c₃)
    {χ : Character}
    (hind : ∃ i : Fin 6, IsInducedBy χ
      (![trivCharacter, primQuadChar c₂ hc₂, cubicHeckeChar c₃ hc₃.1, cubicHeckeCharSq c₃ hc₃.1,
        charMul (primQuadChar c₂ hc₂) (cubicHeckeChar c₃ hc₃.1),
        charMul (primQuadChar c₂ hc₂) (cubicHeckeCharSq c₃ hc₃.1)] i)) :
    HasDedekindFactorization χ (SexticRamField c₂ hc₂ c₃ hc₃) :=
  hasDedekindFactorization_of_local_euler_over_K (SexticRamField c₂ hc₂ c₃ hc₃) 6
    ![trivCharacter, primQuadChar c₂ hc₂, cubicHeckeChar c₃ hc₃.1, cubicHeckeCharSq c₃ hc₃.1,
      charMul (primQuadChar c₂ hc₂) (cubicHeckeChar c₃ hc₃.1),
      charMul (primQuadChar c₂ hc₂) (cubicHeckeCharSq c₃ hc₃.1)]
    hind
    (fun v s _ => local_euler_factor_compositum hc₂ (finrank_K_cubicKummerField c₃ hc₃)
      (finrank_O_ringOfIntegers_cubicKummerField c₃ hc₃)
      (cubicHeckeChar c₃ hc₃.1) (cubicHeckeCharSq c₃ hc₃.1)
      (idealChar_cubicHeckeChar_vals hc₃.1) (idealChar_cubicHeckeCharSq_eq hc₃.1)
      (local_euler_factor_cubicKummer hc₃) v s)

/-- **Unramified-at-3 sextic Dedekind zeta factorization** for ALL 6 characters `d ∣ 6`! -/
def hasDedekindFactorization_sextic_unram
    (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
    (c₃ : O) (hc₃ : IsUnramifiedCubicConductor c₃)
    {χ : Character}
    (hind : ∃ i : Fin 6, IsInducedBy χ
      (![trivCharacter, primQuadChar c₂ hc₂, cubicHeckeCharPrim c₃ hc₃,
        cubicHeckeCharPrimSq c₃ hc₃,
        charMul (primQuadChar c₂ hc₂) (cubicHeckeCharPrim c₃ hc₃),
        charMul (primQuadChar c₂ hc₂) (cubicHeckeCharPrimSq c₃ hc₃)] i)) :
    HasDedekindFactorization χ (SexticUnramField c₂ hc₂ c₃ hc₃) :=
  hasDedekindFactorization_of_local_euler_over_K (SexticUnramField c₂ hc₂ c₃ hc₃) 6
    ![trivCharacter, primQuadChar c₂ hc₂, cubicHeckeCharPrim c₃ hc₃,
      cubicHeckeCharPrimSq c₃ hc₃,
      charMul (primQuadChar c₂ hc₂) (cubicHeckeCharPrim c₃ hc₃),
      charMul (primQuadChar c₂ hc₂) (cubicHeckeCharPrimSq c₃ hc₃)]
    hind
    (fun v s _ => local_euler_factor_compositum hc₂ (finrank_K_unramCubicField c₃ hc₃)
      (finrank_O_ringOfIntegers_unramCubicField c₃ hc₃)
      (cubicHeckeCharPrim c₃ hc₃) (cubicHeckeCharPrimSq c₃ hc₃)
      (idealChar_cubicHeckeCharPrim_vals hc₃) (idealChar_cubicHeckeCharPrimSq_eq hc₃)
      (local_euler_factor_cubicKummer_unramified hc₃) v s)

private lemma isInducedBy_vec6_transfer {χ a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : Character}
    (h0 : IsInducedBy a₀ b₀) (h1 : IsInducedBy a₁ b₁) (h2 : IsInducedBy a₂ b₂)
    (h3 : IsInducedBy a₃ b₃) (h4 : IsInducedBy a₄ b₄) (h5 : IsInducedBy a₅ b₅)
    (h : ∃ i : Fin 6, IsInducedBy χ (![a₀, a₁, a₂, a₃, a₄, a₅] i)) :
    ∃ j : Fin 6, IsInducedBy χ (![b₀, b₁, b₂, b₃, b₄, b₅] j) := by
  rcases h with ⟨i, hi⟩
  refine ⟨i, isInducedBy_trans_sextic hi ?_⟩
  fin_cases i <;> assumption

/-- **Master `d ∣ 6` Sextic Compositum ERH Nonvanishing Theorem** (100% of ALL squarefree
non-square `c₂` and ALL squarefree non-cube `c₃`, ZERO congruence restrictions at `2` or `3`!):
under verbatim `ERH.ExtendedRiemannHypothesis`, EVERY order-`6` Hecke character
`charMul (quadHeckeChar c₂) (cubicHeckeChar c₃)` (and its conjugate `χ₂ · χ₃²`, and ALL
imprimitive characters induced by any of the 6 characters `1, χ₂, χ₃, χ₃², χ₂ χ₃, χ₂ χ₃²`)
is nonvanishing on ALL of `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`! -/
theorem LFunction_ne_zero_of_ERH_sextic_all
    (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
    (c₃ : O) (hc₃ : IsSquarefreeNonCube c₃)
    (hERH : ∀ (L : Type) [Field L] [NumberField L], ERH.ExtendedRiemannHypothesis L)
    {χ : Character}
    (hind : ∃ i : Fin 6, IsInducedBy χ
      (![trivCharacter, quadHeckeChar c₂ hc₂.1, cubicHeckeChar c₃ hc₃.1,
        cubicHeckeCharSq c₃ hc₃.1,
        charMul (quadHeckeChar c₂ hc₂.1) (cubicHeckeChar c₃ hc₃.1),
        charMul (quadHeckeChar c₂ hc₂.1) (cubicHeckeCharSq c₃ hc₃.1)] i))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  have hind2 := isInducedBy_quadHeckeChar_primQuadChar hc₂
  rcases (isSquarefreeNonCube_iff_ramified_or_unramified c₃).mp hc₃ with hram | hunram
  · have hi' := isInducedBy_vec6_transfer (IsInducedBy.refl _) hind2 (IsInducedBy.refl _)
      (IsInducedBy.refl _) (isInducedBy_charMul hind2 (IsInducedBy.refl _))
      (isInducedBy_charMul hind2 (IsInducedBy.refl _)) hind
    exact LFunction_ne_zero_of_ERH_of_factorization
      (hasDedekindFactorization_sextic_ram c₂ hc₂ c₃ hram hi')
      (hERH (SexticRamField c₂ hc₂ c₃ hram)) hs hs1
  · have hind3 := isInducedBy_cubicHeckeChar_cubicHeckeCharPrim hunram
    have hind3sq : IsInducedBy (cubicHeckeCharSq c₃ hc₃.1) (cubicHeckeCharPrimSq c₃ hunram) := by
      rcases hind3 with ⟨S, hS0, hS1⟩
      refine ⟨S, fun v hv => ?_, fun v hv => ?_⟩
      · rw [idealChar_cubicHeckeCharSq_eq hc₃.1, hS0 v hv, zero_pow (by norm_num)]
      · rw [idealChar_cubicHeckeCharSq_eq hc₃.1, idealChar_cubicHeckeCharPrimSq_eq hunram, hS1 v hv]
    have hi' := isInducedBy_vec6_transfer (IsInducedBy.refl _) hind2 hind3 hind3sq
      (isInducedBy_charMul hind2 hind3) (isInducedBy_charMul hind2 hind3sq) hind
    exact LFunction_ne_zero_of_ERH_of_factorization
      (hasDedekindFactorization_sextic_unram c₂ hc₂ c₃ hunram hi')
      (hERH (SexticUnramField c₂ hc₂ c₃ hunram)) hs hs1

/-- **Pure Sextic Specialization (`K(c^{1/6})`, order-6 character
`χ_c^{(6)} = χ_c^{(2)} · χ_c^{(3)}`)**:
for EVERY squarefree Eisenstein integer `c` that is neither a square nor a cube (in particular,
EVERY prime `π` of `ℤ[ω]`!), `LFunction (charMul (quadHeckeChar c) (cubicHeckeChar c)) s ≠ 0`
on `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}` under verbatim `ERH.ExtendedRiemannHypothesis`! -/
theorem LFunction_ne_zero_of_ERH_pure_sextic
    (c : O) (hc2 : IsSquarefreeNonSquare c) (hc3 : IsSquarefreeNonCube c)
    (hERH : ∀ (L : Type) [Field L] [NumberField L], ERH.ExtendedRiemannHypothesis L)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (charMul (quadHeckeChar c hc2.1) (cubicHeckeChar c hc3.1)) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_sextic_all c hc2 c hc3 hERH ⟨4, IsInducedBy.refl _⟩ hs hs1

/-- Every prime `π` of `O = ℤ[ω]` satisfies BOTH `IsSquarefreeNonSquare π` AND
`IsSquarefreeNonCube π` — yielding an infinite prime-conductor pure sextic family `K(π^{1/6})`! -/
theorem isSquarefreeNonCube_of_prime {π : O} (hπ : Prime π) : IsSquarefreeNonCube π := by
  have hsq := isSquarefreeNonSquare_of_prime hπ
  refine ⟨hsq.1, hsq.2.1, fun ⟨x, hx⟩ => ?_⟩
  have hπx : π ∣ x := hπ.dvd_of_dvd_pow (by rw [hx])
  have hπ3 : π ^ 3 ∣ π := hx ▸ pow_dvd_pow_of_dvd hπx 3
  have hN := N_dvd_of_dvd hπ3
  have hNgt : 1 < N π := by
    have hpos := N_pos hπ.ne_zero
    have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
    omega
  rw [pow_succ, sq, N_mul, N_mul] at hN
  have hle := Nat.le_of_dvd (by omega) hN
  nlinarith

/-- Certified pure-sextic ERH nonvanishing for EVERY prime `π` of `ℤ[ω]`! -/
theorem LFunction_ne_zero_of_ERH_pure_sextic_prime
    {π : O} (hπ : Prime π)
    (hERH : ∀ (L : Type) [Field L] [NumberField L], ERH.ExtendedRiemannHypothesis L)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (charMul (quadHeckeChar π hπ.ne_zero) (cubicHeckeChar π hπ.ne_zero)) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_pure_sextic π
    (isSquarefreeNonSquare_of_prime hπ) (isSquarefreeNonCube_of_prime hπ) hERH hs hs1

end

end HeckeOnERH.SexticKummerERH

