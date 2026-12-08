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
import HeckeOnERH.QuadraticReciprocity
import HeckeOnERH.CubicKummerERH

/-!
# Complete Squarefree Quadratic Kummer Extensions & ERH Nonvanishing (`QuadraticKummerERH`)

Proves the exact Dedekind zeta factorization
`ζ_{ℚ(ω, √c)}(s) = ζ_{ℚ(ω)}(s) · L(primQuadChar c, s)`
and verbatim ERH nonvanishing on `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}` for **100% of ALL squarefree
non-square quadratic conductors `c ∈ O = ℤ[ω]`** (ZERO congruence restriction at `2`!):

1. **Unified quadratic Kummer field `QuadKummerField c hc := AdjoinRoot (X^2 - C (c : K))`**:
   Covers BOTH ramified-at-2 (`2 ∣ c` or `¬ 4 ∣ quadPrimPart c - 1`) AND unramified-at-2
   (`¬ 2 ∣ c ∧ 4 ∣ quadPrimPart c - 1`) conductors in one clean field type (`[L : K] = 2`,
   `[L : ℚ] = 4`, `rank_O (𝓞 L) = 2`).
2. **Exact splitting at `v = ⟨2⟩`**:
   - `2 ∣ c`: `v_2(c) = 1` ⇒ totally ramified (`e = 2, f = 1, g = 1`).
   - `¬ 2 ∣ c ∧ ¬ 4 ∣ quadPrimPart c - 1`: `γ = α' - 1` satisfies `γ^2 + 2 γ = c' - 1` with
     `v_2(c' - 1) = 1` ⇒ totally ramified (`e = 2, f = 1, g = 1`).
   - `¬ 2 ∣ c ∧ 4 ∣ quadPrimPart c - 1`: explicit Artin–Schreier element `β = (α' - 1) / 2 ∈ 𝓞 L`
     satisfies `β^2 + β - d = 0` with prime-to-2 conductor `c' * x ∈ O[β]`; over `O / (2) ≅ 𝔽_4`,
     splits completely iff `N c ≡ 1 (mod 8)` (`ZMod.χ₈ (N c) = 1`),
     and is inert iff `N c ≡ 5 (mod 8)`
     (`ZMod.χ₈ (N c) = -1`).
3. **Exact splitting at every odd prime `v = ⟨q⟩`**:
   - `q ∣ c`: totally ramified (`e = 2, f = 1, g = 1`).
   - `q ∤ c`: splits completely iff `quadRes c q = 1`, inert iff `quadRes c q = -1`.
4. **Master ERH nonvanishing & certified examples**:
   Discharges `quadHeckeChar c` (modulus `4 * c`), `primQuadChar c` (primitive modulus `c` when
   unramified at `2`), every imprimitive character induced by them, the infinite family `c = 2 * π`
   for every odd prime `π`, plus prime unramified-at-2 examples `c = -3 + 4ω` (`N = 37`, inert at
   `2`) and `c = 9 + 8ω` (`N = 73`, split at `2`).
-/

set_option autoImplicit false

namespace HeckeOnERH.QuadraticKummerERH

open Algebra Complex Filter Ideal IsDedekindDomain NumberField Polynomial UniqueFactorizationMonoid
open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeOnERH.CubicSupplements HeckeOnERH.CubicKummerERH
open HeckeOnERH.QuadraticReciprocity HeckeBridge
open OAI.SevenEighths.HeckeFamily (K Character coordinateElement omega elementCoeff LFunction)
open scoped BigOperators Topology
open Classical

noncomputable section

/-! ### Section 1: Squarefree non-square conductors and the quadratic Kummer field `K(√c)` -/

/-- Every nonzero squarefree non-square Eisenstein integer `c ∈ ℤ[ω]`. -/
def IsSquarefreeNonSquare (c : O) : Prop :=
  c ≠ 0 ∧
  (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧
  ¬ ∃ x : O, x ^ 2 = c

/-- Primitive quadratic Hecke character attached to `c`: modulus `c` if unramified at `2`,
modulus `4 * c` if ramified at `2`. -/
def primQuadChar (c : O) (hc : IsSquarefreeNonSquare c) : Character :=
  if h : ¬ (2 : O) ∣ c ∧ (4 : O) ∣ quadPrimPart c - 1 then
    quadHeckeCharPrim c hc.1 h.1 h.2
  else
    quadHeckeChar c hc.1

theorem isInducedBy_quadHeckeChar_primQuadChar {c : O} (hc : IsSquarefreeNonSquare c) :
    IsInducedBy (quadHeckeChar c hc.1) (primQuadChar c hc) := by
  unfold primQuadChar
  split_ifs with h
  · exact isInducedBy_quadHeckeChar_quadHeckeCharPrim hc.1 h.1 h.2
  · exact IsInducedBy.refl _

/-- The quadratic Kummer polynomial `X^2 - C (c : K) : K[X]`. -/
def quadPoly (c : O) : K[X] := X ^ 2 - C (c : K)

lemma quadPoly_monic (c : O) : (quadPoly c).Monic :=
  monic_X_pow_sub_C (c : K) (by norm_num)

lemma quadPoly_natDegree (c : O) : (quadPoly c).natDegree = 2 :=
  natDegree_X_pow_sub_C

lemma quadPoly_ne_zero (c : O) : quadPoly c ≠ 0 :=
  (quadPoly_monic c).ne_zero

/-- A monic quadratic `f` over a field `F` with no root in `F` is irreducible. -/
lemma irreducible_monic_quad_of_no_root {F : Type*} [Field F] {f : F[X]}
    (hmon : f.Monic) (hdeg : f.natDegree = 2) (hno : ∀ r : F, f.eval r ≠ 0) :
    Irreducible f := by
  have hne : f ≠ 0 := hmon.ne_zero
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => hne (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hne (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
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
  have hp1 : p.natDegree = 1 := by omega
  have hdp : p.degree = 1 := by rw [degree_eq_natDegree hp0, hp1]; rfl
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hdp
  exact hno r (by rw [hpq, eval_mul, hr, zero_mul])

theorem irreducible_quadPoly {c : O} (hc : IsSquarefreeNonSquare c) : Irreducible (quadPoly c) := by
  refine irreducible_monic_quad_of_no_root (quadPoly_monic c) (quadPoly_natDegree c) fun r hr => ?_
  simp only [quadPoly, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  have hint_O : IsIntegral O r := by
    refine ⟨X ^ 2 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact hr
  have hint_Z : IsIntegral ℤ r := isIntegral_trans (A := O) r hint_O
  exact hc.2.2 ⟨⟨r, hint_Z⟩, Subtype.ext hr⟩

/-- The quadratic Kummer number field `L = ℚ(ω, √c) = AdjoinRoot (X^2 - C (c : K))`. -/
def QuadKummerField (c : O) (_hc : IsSquarefreeNonSquare c) : Type :=
  AdjoinRoot (quadPoly c)

section QuadFieldInstances

variable (c : O) (hc : IsSquarefreeNonSquare c)

instance instFieldQuadKummerField : Field (QuadKummerField c hc) :=
  let : Fact (Irreducible (quadPoly c)) := ⟨irreducible_quadPoly hc⟩
  inferInstanceAs (Field (AdjoinRoot (quadPoly c)))

instance instAlgebraKQuadKummerField : Algebra K (QuadKummerField c hc) :=
  inferInstanceAs (Algebra K (AdjoinRoot (quadPoly c)))

instance instCharZeroQuadKummerField : CharZero (QuadKummerField c hc) :=
  charZero_of_injective_algebraMap (algebraMap K (QuadKummerField c hc)).injective

instance instIsScalarTowerQKQuadKummerField : IsScalarTower ℚ K (QuadKummerField c hc) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (QuadKummerField c hc))
      ((algebraMap K (QuadKummerField c hc)).comp (algebraMap ℚ K))) q

def quadPowerBasis : PowerBasis K (QuadKummerField c hc) :=
  AdjoinRoot.powerBasis (quadPoly_ne_zero c)

lemma quadPowerBasis_dim : (quadPowerBasis c hc).dim = 2 := by
  simp [quadPowerBasis, AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

instance instFiniteDimensionalKQuadKummerField : FiniteDimensional K (QuadKummerField c hc) :=
  (quadPowerBasis c hc).finite

instance instNumberFieldQuadKummerField : NumberField (QuadKummerField c hc) where
  to_charZero := instCharZeroQuadKummerField c hc
  to_finiteDimensional := Module.Finite.trans K (QuadKummerField c hc)

lemma finrank_K_quadKummerField : Module.finrank K (QuadKummerField c hc) = 2 := by
  rw [(quadPowerBasis c hc).finrank, quadPowerBasis_dim]

lemma finrank_rat_quadKummerField : Module.finrank ℚ (QuadKummerField c hc) = 4 := by
  have hK : Module.finrank ℚ K = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [hfr, Nat.totient_prime Nat.prime_three]
  rw [← Module.finrank_mul_finrank ℚ K (QuadKummerField c hc), hK, finrank_K_quadKummerField c hc]

lemma finrank_O_ringOfIntegers_quadKummerField :
    Module.finrank O (𝓞 (QuadKummerField c hc)) = 2 := by
  have hfin : Module.Finite O (𝓞 (QuadKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (QuadKummerField c hc))
  have hfree : Module.Free O (𝓞 (QuadKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  have h4 : Module.finrank ℤ (𝓞 (QuadKummerField c hc)) = 4 := by
    rw [NumberField.RingOfIntegers.rank, finrank_rat_quadKummerField c hc]
  have hmul : Module.finrank ℤ O * Module.finrank O (𝓞 (QuadKummerField c hc)) =
      Module.finrank ℤ (𝓞 (QuadKummerField c hc)) :=
    Module.finrank_mul_finrank ℤ O (𝓞 (QuadKummerField c hc))
  rw [h2, h4] at hmul
  omega

/-- The root `α = √c` in `QuadKummerField c hc`. -/
def quadAlphaL : QuadKummerField c hc := AdjoinRoot.root (quadPoly c)

lemma quadAlphaL_sq : quadAlphaL c hc ^ 2 = algebraMap K (QuadKummerField c hc) (c : K) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (quadPoly c)) (AdjoinRoot.root (quadPoly c))
      (X ^ 2 - C (c : K)) = 0 := AdjoinRoot.eval₂_root (quadPoly c)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `α ∈ 𝓞 (QuadKummerField c hc)`. -/
def quadAlpha : 𝓞 (QuadKummerField c hc) :=
  ⟨quadAlphaL c hc, by
    have hO : IsIntegral O (quadAlphaL c hc) := by
      refine ⟨X ^ 2 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact quadAlphaL_sq c hc
    exact isIntegral_trans (A := O) (quadAlphaL c hc) hO⟩

lemma quadAlpha_coe : (quadAlpha c hc : QuadKummerField c hc) = quadAlphaL c hc := rfl

lemma quadAlpha_sq : quadAlpha c hc ^ 2 = algebraMap O (𝓞 (QuadKummerField c hc)) c := by
  apply Subtype.ext
  change quadAlphaL c hc ^ 2 = algebraMap K (QuadKummerField c hc) (c : K)
  exact quadAlphaL_sq c hc

/-! ### Section 2: Trace conductors `(2 * c) * x ∈ O[α]` and `c' * x ∈ O[β]` (when `4 ∣ c' - 1`) -/

private def quadBasis : Module.Basis (Fin 2) K (QuadKummerField c hc) :=
  (quadPowerBasis c hc).basis.reindex (finCongr (quadPowerBasis_dim c hc))

private lemma quadBasis_apply (i : Fin 2) : quadBasis c hc i = quadAlphaL c hc ^ (i : ℕ) := by
  rw [quadBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

private lemma trace_quadAlphaL_pow :
    Algebra.trace K (QuadKummerField c hc) 1 = 2 ∧
    Algebra.trace K (QuadKummerField c hc) (quadAlphaL c hc) = 0 := by
  let b := quadBasis c hc
  have hb0 : b 0 = 1 := by rw [quadBasis_apply]; simp
  have hb1 : b 1 = quadAlphaL c hc := by rw [quadBasis_apply]; simp
  have h1 : Algebra.trace K (QuadKummerField c hc) 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have hdiag : ∀ i : Fin 2, Algebra.leftMulMatrix b 1 i i = 1 := fun i => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, b.repr_self, Finsupp.single_eq_same]
    simp only [Matrix.diag_apply, hdiag, Fin.sum_univ_two]
    norm_num
  have hα : Algebra.trace K (QuadKummerField c hc) (quadAlphaL c hc) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (quadAlphaL c hc) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self]; simp
    have h1' : Algebra.leftMulMatrix b (quadAlphaL c hc) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, ← sq, quadAlphaL_sq c hc,
        show algebraMap K (QuadKummerField c hc) (c : K) = (c : K) • b 0 by
          rw [hb0, Algebra.smul_def, mul_one], map_smul, b.repr_self]; simp
    simp only [Matrix.diag_apply, Fin.sum_univ_two, h0, h1', add_zero]
  exact ⟨h1, hα⟩

private lemma trace_mem_O (y : 𝓞 (QuadKummerField c hc)) :
    ∃ t : O, Algebra.trace K (QuadKummerField c hc) (y : QuadKummerField c hc) = (t : K) := by
  have hint_O : IsIntegral O (y : QuadKummerField c hc) := IsIntegral.tower_top (R := ℤ) y.2
  have htr_O : IsIntegral O (Algebra.trace K (QuadKummerField c hc) (y : QuadKummerField c hc)) :=
    Algebra.isIntegral_trace hint_O
  have htr_Z : IsIntegral ℤ (Algebra.trace K (QuadKummerField c hc) (y : QuadKummerField c hc)) :=
    isIntegral_trans (A := O) _ htr_O
  exact ⟨⟨Algebra.trace K (QuadKummerField c hc) (y : QuadKummerField c hc), htr_Z⟩, rfl⟩

/-- Trace conductor for odd primes `q ∤ 2 * c`: `(2 * c) * x ∈ O[α]`. -/
theorem two_mul_c_mul_mem_adjoin (x : 𝓞 (QuadKummerField c hc)) :
    ∃ b₀ b₁ : O,
      algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) * x =
        algebraMap O (𝓞 (QuadKummerField c hc)) b₀ +
        algebraMap O (𝓞 (QuadKummerField c hc)) b₁ * quadAlpha c hc := by
  let b := quadBasis c hc
  set a₀ : K := b.repr (x : QuadKummerField c hc) 0
  set a₁ : K := b.repr (x : QuadKummerField c hc) 1
  have hx_eq : (x : QuadKummerField c hc) =
      algebraMap K (QuadKummerField c hc) a₀ +
      algebraMap K (QuadKummerField c hc) a₁ * quadAlphaL c hc := by
    have hsum := (b.sum_repr (x : QuadKummerField c hc)).symm
    rw [Fin.sum_univ_two, quadBasis_apply, quadBasis_apply] at hsum
    simpa [a₀, a₁, Algebra.smul_def, mul_one] using hsum
  obtain ⟨htr1, htrα⟩ := trace_quadAlphaL_pow c hc
  have htr_x : Algebra.trace K (QuadKummerField c hc) (x : QuadKummerField c hc) = 2 * a₀ := by
    rw [hx_eq, map_add]
    have h0 : Algebra.trace K (QuadKummerField c hc) (algebraMap K _ a₀) = 2 * a₀ := by
      rw [← mul_one (algebraMap K _ a₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace K (QuadKummerField c hc) (algebraMap K _ a₁ * quadAlphaL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, add_zero]
  have htr_αx : Algebra.trace K (QuadKummerField c hc)
      ((quadAlpha c hc * x : 𝓞 (QuadKummerField c hc)) : QuadKummerField c hc) =
      2 * (c : K) * a₁ := by
    have hmul : ((quadAlpha c hc * x : 𝓞 (QuadKummerField c hc)) : QuadKummerField c hc) =
        algebraMap K (QuadKummerField c hc) ((c : K) * a₁) +
        algebraMap K (QuadKummerField c hc) a₀ * quadAlphaL c hc := by
      change quadAlphaL c hc * (x : QuadKummerField c hc) = _
      rw [hx_eq, map_mul]
      linear_combination algebraMap K (QuadKummerField c hc) a₁ * quadAlphaL_sq c hc
    rw [hmul, map_add]
    have h0 : Algebra.trace K (QuadKummerField c hc) (algebraMap K _ ((c : K) * a₁)) =
        2 * (c : K) * a₁ := by
      rw [← mul_one (algebraMap K _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace K (QuadKummerField c hc) (algebraMap K _ a₀ * quadAlphaL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, add_zero]
  obtain ⟨t₀, ht₀⟩ := trace_mem_O c hc x
  obtain ⟨t₁, ht₁⟩ := trace_mem_O c hc (quadAlpha c hc * x)
  refine ⟨c * t₀, t₁, ?_⟩
  apply Subtype.ext
  change algebraMap K (QuadKummerField c hc) (algebraMap O K (2 * c)) * (x : QuadKummerField c hc) =
    algebraMap K (QuadKummerField c hc) (algebraMap O K (c * t₀)) +
    algebraMap K (QuadKummerField c hc) (t₁ : K) * quadAlphaL c hc
  have h2cK : algebraMap O K (2 * c) = 2 * (c : K) := by rw [map_mul, map_ofNat]
  have hct0 : algebraMap O K (c * t₀) = (2 * (c : K)) * a₀ := by
    rw [map_mul]; change (c : K) * (t₀ : K) = _; rw [← ht₀, htr_x]; ring
  have ht1' : (t₁ : K) = (2 * (c : K)) * a₁ := by rw [← ht₁, htr_αx]
  rw [hx_eq, h2cK, hct0, ht1']
  simp only [map_mul, map_ofNat]
  ring

private lemma adjoin_quadAlpha_coords_unique {b₀ b₁ d₀ d₁ : O}
    (h : algebraMap O (𝓞 (QuadKummerField c hc)) b₀ +
        algebraMap O (𝓞 (QuadKummerField c hc)) b₁ * quadAlpha c hc =
      algebraMap O (𝓞 (QuadKummerField c hc)) d₀ +
        algebraMap O (𝓞 (QuadKummerField c hc)) d₁ * quadAlpha c hc) :
    b₀ = d₀ ∧ b₁ = d₁ := by
  let b := quadBasis c hc
  have hb0 : b 0 = 1 := by rw [quadBasis_apply]; simp
  have hb1 : b 1 = quadAlphaL c hc := by rw [quadBasis_apply]; simp
  have hL : (b₀ : K) • b 0 + (b₁ : K) • b 1 = (d₀ : K) • b 0 + (d₁ : K) • b 1 := by
    have hval := congrArg (Subtype.val : 𝓞 (QuadKummerField c hc) → QuadKummerField c hc) h
    rw [hb0, hb1]
    simp only [Algebra.smul_def, mul_one]
    exact hval
  have hrep : ∀ i : Fin 2, b.repr ((b₀ : K) • b 0 + (b₁ : K) • b 1) i =
      b.repr ((d₀ : K) • b 0 + (d₁ : K) • b 1) i := fun i => by rw [hL]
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
  exact ⟨Subtype.ext h0, Subtype.ext h1⟩

end QuadFieldInstances

/-! ### Section 3: Local splitting at EVERY prime `v` (including `v = ⟨2⟩`) -/

section LocalSplitting

variable {c : O} (hc : IsSquarefreeNonSquare c)

private lemma natCast_pow_cpow (m f : ℕ) (s : ℂ) :
    (((m ^ f : ℕ) : ℂ)) ^ s = ((m : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

private lemma algebraMap_O_OL_inj :
    Function.Injective (algebraMap O (𝓞 (QuadKummerField c hc))) := fun _ _ hab =>
  Subtype.ext ((algebraMap K (QuadKummerField c hc)).injective
    (congrArg (Subtype.val : 𝓞 (QuadKummerField c hc) → QuadKummerField c hc) hab))

private lemma heightOne_exists_prime_gen (v : HeightOneSpectrum O) :
    ∃ q : O, Prime q ∧ v.asIdeal = Ideal.span ({q} : Set O) := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hspan, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hspan ▸ v.isPrime)
  exact ⟨q, hqp, hspan⟩

private def valQ (Q I : Ideal (𝓞 (QuadKummerField c hc))) : ℕ :=
  (normalizedFactors I).count Q

private lemma valQ_mul {Q I J : Ideal (𝓞 (QuadKummerField c hc))} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    valQ hc Q (I * J) = valQ hc Q I + valQ hc Q J := by
  unfold valQ; rw [normalizedFactors_mul hI hJ, Multiset.count_add]

private lemma valQ_pow {Q I : Ideal (𝓞 (QuadKummerField c hc))} (n : ℕ) :
    valQ hc Q (I ^ n) = n * valQ hc Q I := by
  unfold valQ; rw [normalizedFactors_pow, Multiset.count_nsmul]

private lemma pow_dvd_iff_le_valQ {Q I : Ideal (𝓞 (QuadKummerField c hc))}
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

private lemma mem_pow_iff_le_valQ {Q : Ideal (𝓞 (QuadKummerField c hc))}
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) {x : 𝓞 (QuadKummerField c hc)} (hx : x ≠ 0) (k : ℕ) :
    x ∈ Q ^ k ↔ k ≤ valQ hc Q (Ideal.span ({x} : Set _)) := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  exact pow_dvd_iff_le_valQ hc hQp hQ0 (Ideal.span_singleton_eq_bot.not.mpr hx) k

private lemma valQ_map_not_dvd {q u : O} (hq : Prime q)
    {Q : Ideal (𝓞 (QuadKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) (hu : ¬ q ∣ u) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (QuadKummerField c hc)) u} : Set _)) = 0 := by
  have halg_inj := algebraMap_O_OL_inj hc
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (QuadKummerField c hc))) halg_inj] at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  have hu0 : algebraMap O (𝓞 (QuadKummerField c hc)) u ≠ 0 := fun h0 => by
    have : u = 0 := halg_inj (by rwa [map_zero])
    exact hu (by rw [this]; exact dvd_zero q)
  by_contra hne
  have hge1 : 1 ≤ valQ hc Q (Ideal.span ({algebraMap O (𝓞 (QuadKummerField c hc)) u} : Set _)) :=
    Nat.pos_of_ne_zero hne
  have hmem : algebraMap O (𝓞 (QuadKummerField c hc)) u ∈ Q := by
    simpa [pow_one] using (mem_pow_iff_le_valQ hc hQp hQ0 hu0 1).mpr hge1
  exact hu (Ideal.mem_span_singleton.mp (by rw [hlo.over, Ideal.mem_comap]; exact hmem))

private lemma valQ_map_gen {q : O} (hq : Prime q)
    {Q : Ideal (𝓞 (QuadKummerField c hc))}
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (QuadKummerField c hc)) q} : Set _)) =
      Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_inj hc
  have hmap : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (QuadKummerField c hc))) =
      Ideal.span ({algebraMap O (𝓞 (QuadKummerField c hc)) q} : Set _) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hne : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (QuadKummerField c hc))) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact hq.ne_zero (halg_inj (by rwa [map_zero]))
  have := hlo
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span ({q} : Set O)) Q hne
  rw [hmap] at h
  exact h.symm

/-- Ramification for every prime `q ∣ c` (squarefree ⇒ `2 ∣ e`). -/
private lemma two_dvd_ramificationIdx_of_dvd_c {q : O} (hq : Prime q) (hqc : q ∣ c)
    {Q : Ideal (𝓞 (QuadKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    2 ∣ Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_inj hc
  obtain ⟨u, rfl⟩ := hqc
  have hqu : ¬ q ∣ u := fun h => hc.2.1 q hq (dvd_mul_right q u)
    (by obtain ⟨w, rfl⟩ := h; exact ⟨w, by ring⟩)
  have hu0 : u ≠ 0 := fun h0 => hqu (by rw [h0]; exact dvd_zero q)
  have hα2 := quadAlpha_sq (q * u) hc
  have hval_lhs : valQ hc Q (Ideal.span ({quadAlpha (q * u) hc ^ 2} : Set _)) =
      2 * valQ hc Q (Ideal.span ({quadAlpha (q * u) hc} : Set _)) := by
    rw [← Ideal.span_singleton_pow, valQ_pow]
  have hval_rhs : valQ hc Q (Ideal.span
      ({algebraMap O (𝓞 (QuadKummerField (q * u) hc)) (q * u)} : Set _)) =
      Q.ramificationIdx O := by
    rw [map_mul, ← Ideal.span_singleton_mul_span_singleton,
      valQ_mul hc
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hq.ne_zero (halg_inj (by rwa [map_zero]))))
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
      valQ_map_gen hc hq hlo, valQ_map_not_dvd hc hq hQp hlo hqu, add_zero]
  rw [hα2, hval_rhs] at hval_lhs
  exact ⟨valQ hc Q (Ideal.span ({quadAlpha (q * u) hc} : Set _)), hval_lhs⟩

/-- Normalized root `α' = ω^(2k) α ∈ 𝓞 L` with `(α')^2 = quadPrimPart c` when `¬ (2 : O) ∣ c`. -/
private def quadAlphaNorm (hc2 : ¬ (2 : O) ∣ c) : 𝓞 (QuadKummerField c hc) :=
  algebraMap O (𝓞 (QuadKummerField c hc))
    (ω ^ (2 * ((exists_unique_quadPrimary_pow hc2).choose : ℕ))) * quadAlpha c hc

private lemma quadAlphaNorm_sq (hc2 : ¬ (2 : O) ∣ c) :
    quadAlphaNorm hc hc2 ^ 2 = algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) := by
  dsimp only [quadAlphaNorm]
  set k := ((exists_unique_quadPrimary_pow hc2).choose : ℕ)
  have hω4 : (ω ^ (2 * k)) ^ 2 = ω ^ k := by
    rw [← pow_mul, show 2 * k * 2 = 3 * k + k by ring, pow_add, pow_mul, ω_cube, one_pow, one_mul]
  rw [mul_pow, ← map_pow, hω4, quadAlpha_sq, ← map_mul, quadPrimPart, dite_eq_left hc2]

/-- Ramification at `v = ⟨2⟩` when `¬ 2 ∣ c` and `¬ 4 ∣ quadPrimPart c - 1`: `2 ≤ e(Q / 2)`. -/
private lemma two_le_ramificationIdx_at_two_ram (hc2 : ¬ (2 : O) ∣ c)
    (hnot4 : ¬ (4 : O) ∣ quadPrimPart c - 1)
    {Q : Ideal (𝓞 (QuadKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({(2 : O)} : Set O))) :
    2 ≤ Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_inj hc
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (QuadKummerField c hc))) halg_inj] at this
    exact prime_two_O.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  have h2_dvd : (2 : O) ∣ quadPrimPart c - 1 := quadPrimPart_isQuadPrimary hc2
  obtain ⟨u, hu⟩ := h2_dvd
  have hu2 : ¬ (2 : O) ∣ u := fun h => hnot4 (by
    obtain ⟨w, rfl⟩ := h; exact ⟨w, by rw [hu]; ring⟩)
  have hu0 : u ≠ 0 := fun h0 => hu2 (by rw [h0]; exact dvd_zero _)
  have hval_csub : valQ hc Q
      (Ideal.span ({algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c - 1)} : Set _)) =
      Q.ramificationIdx O := by
    rw [hu, map_mul, ← Ideal.span_singleton_mul_span_singleton,
      valQ_mul hc
        (Ideal.span_singleton_eq_bot.not.mpr
          (fun h => prime_two_O.ne_zero (halg_inj (by rwa [map_zero]))))
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
      valQ_map_gen hc prime_two_O hlo, valQ_map_not_dvd hc prime_two_O hQp hlo hu2, add_zero]
  set γ : 𝓞 (QuadKummerField c hc) := quadAlphaNorm hc hc2 - 1
  have hγ_rel : γ ^ 2 + algebraMap O (𝓞 (QuadKummerField c hc)) 2 * γ =
      algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c - 1) := by
    have hsq := quadAlphaNorm_sq hc hc2
    rw [map_sub, map_one, map_ofNat]
    dsimp only [γ]
    linear_combination hsq
  have h2_mem_Q : algebraMap O (𝓞 (QuadKummerField c hc)) 2 ∈ Q := by
    have : (2 : O) ∈ Ideal.span ({(2 : O)} : Set O) := Ideal.subset_span rfl
    rwa [hlo.over, Ideal.mem_comap] at this
  have hcsub_mem_Q : algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c - 1) ∈ Q := by
    have : quadPrimPart c - 1 ∈ Ideal.span ({(2 : O)} : Set O) := by
      rw [Ideal.mem_span_singleton]; exact ⟨u, hu⟩
    rwa [hlo.over, Ideal.mem_comap] at this
  have hγ_mem_Q : γ ∈ Q := by
    have hγ2 : γ ^ 2 ∈ Q := by
      have heq : γ ^ 2 = algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c - 1) -
          algebraMap O (𝓞 (QuadKummerField c hc)) 2 * γ := by linear_combination hγ_rel
      rw [heq]
      exact Q.sub_mem hcsub_mem_Q (Q.mul_mem_right γ h2_mem_Q)
    exact hQp.mem_of_pow_mem 2 hγ2
  -- Therefore `γ^2 ∈ Q^2` AND `2 * γ ∈ Q^2`, so `c' - 1 ∈ Q^2`, hence `2 ≤ e(Q / 2)`!
  have hγ2_Q2 : γ ^ 2 ∈ Q ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hγ_mem_Q hγ_mem_Q
  have h2γ_Q2 : algebraMap O (𝓞 (QuadKummerField c hc)) 2 * γ ∈ Q ^ 2 := by
    rw [sq]; exact Ideal.mul_mem_mul h2_mem_Q hγ_mem_Q
  have hcsub_Q2 : algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c - 1) ∈ Q ^ 2 := by
    rw [← hγ_rel]; exact (Q ^ 2).add_mem hγ2_Q2 h2γ_Q2
  have hcsub_ne : algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c - 1) ≠ 0 := fun h0 => by
    have : quadPrimPart c - 1 = 0 := halg_inj (by rwa [map_zero])
    exact hnot4 (by rw [this]; exact dvd_zero _)
  have hle := (mem_pow_iff_le_valQ hc hQp hQ0 hcsub_ne 2).mp hcsub_Q2
  omega

-- Helper for residue field `ResTwo := O ⧸ Ideal.span {2} ≅ 𝔽_4`
private abbrev ResTwo : Type := O ⧸ Ideal.span ({(2 : O)} : Set O)

private lemma isMaximal_two_O : (Ideal.span ({(2 : O)} : Set O)).IsMaximal :=
  isMaximal_span prime_two_O

private instance instFieldResTwo : Field ResTwo :=
  let : (Ideal.span ({(2 : O)} : Set O)).IsMaximal := isMaximal_two_O
  Ideal.Quotient.field _

private lemma resTwo_eq_zero_iff (a : O) :
    Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) a = 0 ↔ (2 : O) ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma resTwo_four_cases (z : ResTwo) :
    z = 0 ∨ z = 1 ∨ z = Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) ω ∨
    z = Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) ω + 1 := by
  set mk2 := Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective x
  rw [coordEquiv_apply]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hmk : ∀ u v : ℤ, mk2 (coordinateElement u v) = (u : ResTwo) + (v : ResTwo) * mk2 ω :=
    fun u v => by simp [mk2, coordinateElement, omega_eq_ω]
  have h2z : (2 : ResTwo) = 0 :=
    (map_ofNat (Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))) 2).symm.trans
      ((resTwo_eq_zero_iff 2).mpr dvd_rfl)
  have hmod2 : ∀ n : ℤ, (n : ResTwo) = if n % 2 = 0 then 0 else 1 := fun n => by
    have hdiv : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with h | h <;> ((conv_lhs => rw [hdiv, h]); simp [h2z, h])
  rw [hmk, hmod2 a, hmod2 b]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, add_comm]

private lemma resTwo_neg_eq (z : ResTwo) : -z = z := by
  have h2z : (2 : ResTwo) = 0 :=
    (map_ofNat (Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))) 2).symm.trans
      ((resTwo_eq_zero_iff 2).mpr dvd_rfl)
  linear_combination -z * h2z

private lemma resTwo_ω_sq_add_ω :
    let w := Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) ω
    w ^ 2 + w = 1 := by
  intro w
  have h := congrArg (Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))) ω_sq_add_ω_add_one
  simp only [map_add, map_pow, map_one, map_zero] at h
  have hneg := resTwo_neg_eq (1 : ResTwo)
  linear_combination h + hneg

private lemma resTwo_ω_ne_zero :
    Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) ω ≠ 0 := by
  intro h
  rw [resTwo_eq_zero_iff] at h
  exact prime_two_O.not_isUnit (isUnit_of_dvd_unit h
    ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩)

private lemma resTwo_ω_ne_one :
    Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) ω ≠ 1 := by
  intro h
  have hsub : Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) (ω - 1) = 0 := by
    rw [map_sub, map_one, h, sub_self]
  rw [resTwo_eq_zero_iff] at hsub
  have hN := N_dvd_of_dvd hsub
  rw [N_two_O, show ω - 1 = -(1 - ω) by ring, N_neg, N_one_sub_ω] at hN
  norm_num at hN

-- Explicit unramified-at-2 Artin–Schreier element `β = (α' - 1) / 2` and `c' * x ∈ O[β]`!
private def quadBetaL (hc2 : ¬ (2 : O) ∣ c) : QuadKummerField c hc :=
  ((quadAlphaNorm hc hc2 : QuadKummerField c hc) - 1) / (2 : QuadKummerField c hc)

private def quadBeta (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1) :
    𝓞 (QuadKummerField c hc) :=
  ⟨quadBetaL hc hc2, by
    set d : O := hc4.choose
    have hd : quadPrimPart c - 1 = 4 * d := hc4.choose_spec
    have hO : IsIntegral O (quadBetaL hc hc2) := by
      refine ⟨X ^ 2 + X - C d, ?_, ?_⟩
      · have hmon : (X ^ 2 : O[X]).Monic := monic_X_pow 2
        have hlt : (X - C d : O[X]).natDegree < (X ^ 2 : O[X]).natDegree := by
          rw [natDegree_X_pow]
          exact (natDegree_sub_le _ _).trans_lt (max_lt (by rw [natDegree_X]; norm_num)
            (by rw [natDegree_C]; norm_num))
        rw [show (X ^ 2 + X - C d : O[X]) = X ^ 2 + (X - C d) by ring]
        exact hmon.add_of_left (degree_lt_degree hlt)
      · simp only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]
        have h2ne : (2 : QuadKummerField c hc) ≠ 0 := by norm_num
        have h4ne : (4 : QuadKummerField c hc) ≠ 0 := by norm_num
        have hsq : (quadAlphaNorm hc hc2 : QuadKummerField c hc) ^ 2 =
            algebraMap K (QuadKummerField c hc) (algebraMap O K (quadPrimPart c)) :=
          congrArg (Subtype.val : 𝓞 (QuadKummerField c hc) → QuadKummerField c hc)
            (quadAlphaNorm_sq hc hc2)
        have hdL : algebraMap K (QuadKummerField c hc) (algebraMap O K (quadPrimPart c)) - 1 =
            4 * algebraMap K (QuadKummerField c hc) (algebraMap O K d) := by
          have := congrArg (fun z : O => algebraMap K (QuadKummerField c hc) (algebraMap O K z)) hd
          simpa only [map_sub, map_one, map_mul, map_ofNat] using this
        have hmul : 4 * (quadBetaL hc hc2 ^ 2 + quadBetaL hc hc2 -
            algebraMap K (QuadKummerField c hc) (algebraMap O K d)) = 0 := by
          have h2β : 2 * quadBetaL hc hc2 = (quadAlphaNorm hc hc2 : QuadKummerField c hc) - 1 :=
            mul_div_cancel₀ _ h2ne
          linear_combination
            (2 * quadBetaL hc hc2 + (quadAlphaNorm hc hc2 : QuadKummerField c hc) + 1) *
            h2β + hsq + hdL
        exact (mul_eq_zero.mp hmul).resolve_left h4ne
    exact isIntegral_trans (A := O) (quadBetaL hc hc2) hO⟩

private lemma quadBeta_poly_eq (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1) :
    quadBeta hc hc2 hc4 ^ 2 + quadBeta hc hc2 hc4 =
      algebraMap O (𝓞 (QuadKummerField c hc)) hc4.choose := by
  apply Subtype.ext
  have h2ne : (2 : QuadKummerField c hc) ≠ 0 := by norm_num
  have h4ne : (4 : QuadKummerField c hc) ≠ 0 := by norm_num
  have hsq : (quadAlphaNorm hc hc2 : QuadKummerField c hc) ^ 2 =
      algebraMap K (QuadKummerField c hc) (algebraMap O K (quadPrimPart c)) :=
    congrArg (Subtype.val : 𝓞 (QuadKummerField c hc) → QuadKummerField c hc)
      (quadAlphaNorm_sq hc hc2)
  have hdL : algebraMap K (QuadKummerField c hc) (algebraMap O K (quadPrimPart c)) - 1 =
      4 * algebraMap K (QuadKummerField c hc) (algebraMap O K hc4.choose) := by
    have := congrArg (fun z : O => algebraMap K (QuadKummerField c hc) (algebraMap O K z))
      hc4.choose_spec
    simpa only [map_sub, map_one, map_mul, map_ofNat] using this
  have h2β : 2 * quadBetaL hc hc2 = (quadAlphaNorm hc hc2 : QuadKummerField c hc) - 1 :=
    mul_div_cancel₀ _ h2ne
  have hmul : 4 * (quadBetaL hc hc2 ^ 2 + quadBetaL hc hc2 -
      algebraMap K (QuadKummerField c hc) (algebraMap O K hc4.choose)) = 0 := by
    linear_combination (2 * quadBetaL hc hc2 + (quadAlphaNorm hc hc2 : QuadKummerField c hc) + 1) *
      h2β + hsq + hdL
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4ne)

/-- Prime-to-2 trace conductor when `4 ∣ quadPrimPart c - 1`: `quadPrimPart c * x ∈ O[β]`. -/
private lemma quadPrimPart_mul_mem_adjoin_beta (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) (x : 𝓞 (QuadKummerField c hc)) :
    ∃ r₀ r₁ : O,
      algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) * x =
        algebraMap O (𝓞 (QuadKummerField c hc)) r₀ +
        algebraMap O (𝓞 (QuadKummerField c hc)) r₁ * quadBeta hc hc2 hc4 := by
  let b := quadBasis c hc
  set k := ((exists_unique_quadPrimary_pow hc2).choose : ℕ)
  set w2kK : K := algebraMap O K (ω ^ (2 * k))
  set wkK : K := algebraMap O K (ω ^ k)
  set c'K : K := algebraMap O K (quadPrimPart c)
  have hwinv : w2kK * wkK = 1 := by
    have hO : ω ^ (2 * k) * ω ^ k = 1 := by
      rw [← pow_add, show 2 * k + k = 3 * k by ring, pow_mul, ω_cube, one_pow]
    have := congrArg (algebraMap O K) hO
    simpa only [map_mul, map_one] using this
  set u₀ : K := b.repr (x : QuadKummerField c hc) 0
  set u₁ : K := wkK * b.repr (x : QuadKummerField c hc) 1
  have hx_eq : (x : QuadKummerField c hc) =
      algebraMap K (QuadKummerField c hc) u₀ +
      algebraMap K (QuadKummerField c hc) u₁ * (quadAlphaNorm hc hc2 : QuadKummerField c hc) := by
    have hsum := (b.sum_repr (x : QuadKummerField c hc)).symm
    rw [Fin.sum_univ_two, quadBasis_apply, quadBasis_apply] at hsum
    have hwinvL : algebraMap K (QuadKummerField c hc) wkK *
        algebraMap K (QuadKummerField c hc) w2kK = 1 := by
      rw [← map_mul, mul_comm, hwinv, map_one]
    have h1 : algebraMap K (QuadKummerField c hc) u₁ *
        (quadAlphaNorm hc hc2 : QuadKummerField c hc) =
        algebraMap K (QuadKummerField c hc) (b.repr (x : QuadKummerField c hc) 1) *
          quadAlphaL c hc := by
      change algebraMap K (QuadKummerField c hc) (wkK * b.repr (x : QuadKummerField c hc) 1) *
        (algebraMap K (QuadKummerField c hc) w2kK * quadAlphaL c hc) = _
      rw [map_mul]
      linear_combination algebraMap K (QuadKummerField c hc)
        (b.repr (x : QuadKummerField c hc) 1) * quadAlphaL c hc * hwinvL
    rw [h1]
    simpa [u₀, Algebra.smul_def, mul_one] using hsum
  obtain ⟨htr1, htrα⟩ := trace_quadAlphaL_pow c hc
  have htr_αn : Algebra.trace K (QuadKummerField c hc)
      (quadAlphaNorm hc hc2 : QuadKummerField c hc) = 0 := by
    change Algebra.trace K (QuadKummerField c hc)
      (algebraMap K (QuadKummerField c hc) w2kK * quadAlphaL c hc) = 0
    rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
  have htr_x : Algebra.trace K (QuadKummerField c hc) (x : QuadKummerField c hc) = 2 * u₀ := by
    rw [hx_eq, map_add]
    have h0 : Algebra.trace K (QuadKummerField c hc) (algebraMap K _ u₀) = 2 * u₀ := by
      rw [← mul_one (algebraMap K _ u₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace K (QuadKummerField c hc)
        (algebraMap K _ u₁ * (quadAlphaNorm hc hc2 : QuadKummerField c hc)) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    rw [h0, h1, add_zero]
  have htr_αnx : Algebra.trace K (QuadKummerField c hc)
      ((quadAlphaNorm hc hc2 * x : 𝓞 (QuadKummerField c hc)) : QuadKummerField c hc) =
      2 * c'K * u₁ := by
    have hsq : (quadAlphaNorm hc hc2 : QuadKummerField c hc) ^ 2 =
        algebraMap K (QuadKummerField c hc) c'K :=
      congrArg (Subtype.val : 𝓞 (QuadKummerField c hc) → QuadKummerField c hc)
        (quadAlphaNorm_sq hc hc2)
    have hmul : ((quadAlphaNorm hc hc2 * x : 𝓞 (QuadKummerField c hc)) : QuadKummerField c hc) =
        algebraMap K (QuadKummerField c hc) (c'K * u₁) +
        algebraMap K (QuadKummerField c hc) u₀ * (quadAlphaNorm hc hc2 : QuadKummerField c hc) := by
      change (quadAlphaNorm hc hc2 : QuadKummerField c hc) * (x : QuadKummerField c hc) = _
      rw [hx_eq, map_mul (algebraMap K (QuadKummerField c hc)) c'K u₁]
      linear_combination algebraMap K (QuadKummerField c hc) u₁ * hsq
    rw [hmul, map_add]
    have h0 : Algebra.trace K (QuadKummerField c hc) (algebraMap K _ (c'K * u₁)) =
        2 * c'K * u₁ := by
      rw [← mul_one (algebraMap K _ _), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul]; ring
    have h1 : Algebra.trace K (QuadKummerField c hc)
        (algebraMap K _ u₀ * (quadAlphaNorm hc hc2 : QuadKummerField c hc)) = 0 := by
      rw [← Algebra.smul_def, map_smul, htr_αn, smul_zero]
    rw [h0, h1, add_zero]
  obtain ⟨T₀, hT₀⟩ := trace_mem_O c hc x
  obtain ⟨T₁, hT₁⟩ := trace_mem_O c hc (quadBeta hc hc2 hc4 * x)
  obtain ⟨S₁, hS₁⟩ := trace_mem_O c hc (quadAlphaNorm hc hc2 * x)
  have hT₀_eq : (T₀ : K) = 2 * u₀ := by rw [← hT₀, htr_x]
  have hS₁_eq : (S₁ : K) = 2 * c'K * u₁ := by rw [← hS₁, htr_αnx]
  have hT₁_eq : (T₁ : K) = c'K * u₁ - u₀ := by
    have h2ne : (2 : QuadKummerField c hc) ≠ 0 := by norm_num
    have h2β : (2 : K) • ((quadBeta hc hc2 hc4 * x : 𝓞 (QuadKummerField c hc)) :
        QuadKummerField c hc) =
        ((quadAlphaNorm hc hc2 * x : 𝓞 (QuadKummerField c hc)) : QuadKummerField c hc) -
        (x : QuadKummerField c hc) := by
      rw [Algebra.smul_def, map_ofNat]
      change 2 * (quadBetaL hc hc2 * (x : QuadKummerField c hc)) =
        (quadAlphaNorm hc hc2 : QuadKummerField c hc) * (x : QuadKummerField c hc) -
          (x : QuadKummerField c hc)
      have h1 : 2 * quadBetaL hc hc2 = (quadAlphaNorm hc hc2 : QuadKummerField c hc) - 1 :=
        mul_div_cancel₀ _ h2ne
      linear_combination (x : QuadKummerField c hc) * h1
    have htr := congrArg (Algebra.trace K (QuadKummerField c hc)) h2β
    rw [map_smul, smul_eq_mul, map_sub, hT₁, htr_αnx, htr_x] at htr
    have h2K : (2 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h2K (by linear_combination htr)
  set d : O := hc4.choose
  have hdK : c'K - 1 = 4 * (d : K) := by
    have := congrArg (algebraMap O K) hc4.choose_spec
    simpa only [map_sub, map_one, map_mul, map_ofNat] using this
  refine ⟨2 * d * T₀ + T₁ + T₀, S₁, ?_⟩
  have hr₀K : algebraMap O K (2 * d * T₀ + T₁ + T₀) = c'K * (u₀ + u₁) := by
    rw [map_add, map_add, map_mul, map_mul, map_ofNat]
    change 2 * (d : K) * (T₀ : K) + (T₁ : K) + (T₀ : K) = c'K * (u₀ + u₁)
    linear_combination -u₀ * hdK + (2 * (d : K) + 1) * hT₀_eq + hT₁_eq
  apply Subtype.ext
  change algebraMap K (QuadKummerField c hc) c'K * (x : QuadKummerField c hc) =
    algebraMap K (QuadKummerField c hc) (algebraMap O K (2 * d * T₀ + T₁ + T₀)) +
    algebraMap K (QuadKummerField c hc) (S₁ : K) * quadBetaL hc hc2
  rw [hr₀K, hS₁_eq, hx_eq]
  have h2ne : (2 : QuadKummerField c hc) ≠ 0 := by norm_num
  have hαn : (quadAlphaNorm hc hc2 : QuadKummerField c hc) = 1 + 2 * quadBetaL hc hc2 := by
    have h1 : 2 * quadBetaL hc hc2 = (quadAlphaNorm hc hc2 : QuadKummerField c hc) - 1 :=
      mul_div_cancel₀ _ h2ne
    linear_combination -h1
  rw [hαn]
  simp only [map_add, map_mul, map_ofNat]
  ring

private lemma adjoin_quadBeta_coords_unique (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1) {b₀ b₁ d₀ d₁ : O}
    (h : algebraMap O (𝓞 (QuadKummerField c hc)) b₀ +
        algebraMap O (𝓞 (QuadKummerField c hc)) b₁ * quadBeta hc hc2 hc4 =
      algebraMap O (𝓞 (QuadKummerField c hc)) d₀ +
        algebraMap O (𝓞 (QuadKummerField c hc)) d₁ * quadBeta hc hc2 hc4) :
    b₀ = d₀ ∧ b₁ = d₁ := by
  have hval := congrArg (Subtype.val : 𝓞 (QuadKummerField c hc) → QuadKummerField c hc) h
  have h2ne : (2 : QuadKummerField c hc) ≠ 0 := by norm_num
  have h2β : 2 * quadBetaL hc hc2 = (quadAlphaNorm hc hc2 : QuadKummerField c hc) - 1 :=
    mul_div_cancel₀ _ h2ne
  set k := ((exists_unique_quadPrimary_pow hc2).choose : ℕ)
  have hα_eq : algebraMap O (𝓞 (QuadKummerField c hc)) (2 * b₀ - b₁) +
      algebraMap O (𝓞 (QuadKummerField c hc)) (b₁ * ω ^ (2 * k)) * quadAlpha c hc =
    algebraMap O (𝓞 (QuadKummerField c hc)) (2 * d₀ - d₁) +
      algebraMap O (𝓞 (QuadKummerField c hc)) (d₁ * ω ^ (2 * k)) * quadAlpha c hc := by
    apply Subtype.ext
    have hmul := congrArg ((2 : QuadKummerField c hc) * ·) hval
    change algebraMap K (QuadKummerField c hc) (algebraMap O K (2 * b₀ - b₁)) +
        algebraMap K (QuadKummerField c hc) (algebraMap O K (b₁ * ω ^ (2 * k))) * quadAlphaL c hc =
      algebraMap K (QuadKummerField c hc) (algebraMap O K (2 * d₀ - d₁)) +
        algebraMap K (QuadKummerField c hc) (algebraMap O K (d₁ * ω ^ (2 * k))) * quadAlphaL c hc
    have hrew : ∀ (x₀ x₁ : O),
        (2 : QuadKummerField c hc) * (algebraMap K (QuadKummerField c hc) (algebraMap O K x₀) +
          algebraMap K (QuadKummerField c hc) (algebraMap O K x₁) * quadBetaL hc hc2) =
        algebraMap K (QuadKummerField c hc) (algebraMap O K (2 * x₀ - x₁)) +
        algebraMap K (QuadKummerField c hc)
          (algebraMap O K (x₁ * ω ^ (2 * k))) * quadAlphaL c hc := by
      intro x₀ x₁
      simp only [map_sub, map_mul, map_ofNat]
      have hnorm : (quadAlphaNorm hc hc2 : QuadKummerField c hc) =
          algebraMap K (QuadKummerField c hc) (algebraMap O K (ω ^ (2 * k))) * quadAlphaL c hc :=
        rfl
      have h2β' := h2β
      rw [hnorm] at h2β'
      linear_combination algebraMap K (QuadKummerField c hc) (algebraMap O K x₁) * h2β'
    rw [← hrew b₀ b₁, ← hrew d₀ d₁]
    exact hmul
  obtain ⟨h0, h1⟩ := adjoin_quadAlpha_coords_unique c hc hα_eq
  have hω_ne : ω ^ (2 * k) ≠ 0 := pow_ne_zero _ (fun h => by
    have := ω_cube; rw [h, zero_pow (by norm_num)] at this; exact zero_ne_one this)
  have h1eq : b₁ = d₁ := mul_right_cancel₀ hω_ne h1
  subst h1eq
  have h0' : (2 : O) * b₀ = (2 : O) * d₀ := by linear_combination h0
  exact ⟨mul_left_cancel₀ prime_two_O.ne_zero h0', rfl⟩

-- Splitting homomorphisms at `v = ⟨2⟩` when `4 ∣ quadPrimPart c - 1`
private def betaCoords (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    (x : 𝓞 (QuadKummerField c hc)) : O × O :=
  let h1 := quadPrimPart_mul_mem_adjoin_beta hc hc2 hc4 x
  (h1.choose, h1.choose_spec.choose)

private lemma betaCoords_spec (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    (x : 𝓞 (QuadKummerField c hc)) :
    algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) * x =
      algebraMap O (𝓞 (QuadKummerField c hc)) (betaCoords hc hc2 hc4 x).1 +
      algebraMap O (𝓞 (QuadKummerField c hc)) (betaCoords hc hc2 hc4 x).2 * quadBeta hc hc2 hc4 :=
  (quadPrimPart_mul_mem_adjoin_beta hc hc2 hc4 x).choose_spec.choose_spec

private lemma betaCoords_eq (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    {x : 𝓞 (QuadKummerField c hc)} {b₀ b₁ : O}
    (h : algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) * x =
      algebraMap O (𝓞 (QuadKummerField c hc)) b₀ +
      algebraMap O (𝓞 (QuadKummerField c hc)) b₁ * quadBeta hc hc2 hc4) :
    betaCoords hc hc2 hc4 x = (b₀, b₁) := by
  obtain ⟨h0, h1⟩ := adjoin_quadBeta_coords_unique hc hc2 hc4
    ((betaCoords_spec hc hc2 hc4 x).symm.trans h)
  exact Prod.ext h0 h1

private def splitHomAtTwo (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    {r : ResTwo} (hr : r ^ 2 + r = Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) hc4.choose) :
    𝓞 (QuadKummerField c hc) →+* ResTwo :=
  let mk2 := Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))
  let evalR : O × O → ResTwo := fun t => mk2 t.1 + mk2 t.2 * r
  have hc'1 : mk2 (quadPrimPart c) = 1 := by
    rw [← sub_eq_zero, ← map_one mk2, ← map_sub, resTwo_eq_zero_iff]
    exact quadPrimPart_isQuadPrimary hc2
  { toFun := fun x => evalR (betaCoords hc hc2 hc4 x)
    map_one' := by
      have hk1 : betaCoords hc hc2 hc4 1 = (quadPrimPart c, 0) := betaCoords_eq hc hc2 hc4 (by simp)
      rw [hk1]; simp [evalR, hc'1]
    map_zero' := by
      have hk0 : betaCoords hc hc2 hc4 0 = (0, 0) := betaCoords_eq hc hc2 hc4 (by simp)
      rw [hk0]; simp [evalR]
    map_add' := fun x y => by
      have hk : betaCoords hc hc2 hc4 (x + y) =
          ((betaCoords hc hc2 hc4 x).1 + (betaCoords hc hc2 hc4 y).1,
           (betaCoords hc hc2 hc4 x).2 + (betaCoords hc hc2 hc4 y).2) :=
        betaCoords_eq hc hc2 hc4 (by
          rw [mul_add, betaCoords_spec hc hc2 hc4 x, betaCoords_spec hc hc2 hc4 y]
          simp only [map_add]; ring)
      rw [hk]; simp only [evalR, map_add]; ring
    map_mul' := fun x y => by
      set a₀ := (betaCoords hc hc2 hc4 x).1
      set a₁ := (betaCoords hc hc2 hc4 x).2
      set b₀ := (betaCoords hc hc2 hc4 y).1
      set b₁ := (betaCoords hc hc2 hc4 y).2
      set d₀ := (betaCoords hc hc2 hc4 (x * y)).1
      set d₁ := (betaCoords hc hc2 hc4 (x * y)).2
      set D : O := hc4.choose
      have hβ2 : quadBeta hc hc2 hc4 ^ 2 =
          algebraMap O (𝓞 (QuadKummerField c hc)) D - quadBeta hc hc2 hc4 := by
        linear_combination quadBeta_poly_eq hc hc2 hc4
      have hmul :
          algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c * d₀) +
          algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c * d₁) * quadBeta hc hc2 hc4 =
          algebraMap O (𝓞 (QuadKummerField c hc)) (a₀ * b₀ + D * (a₁ * b₁)) +
          algebraMap O (𝓞 (QuadKummerField c hc)) (a₀ * b₁ + a₁ * b₀ - a₁ * b₁) *
            quadBeta hc hc2 hc4 := by
        have hL : algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) *
            (algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) * (x * y)) =
            (algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) * x) *
            (algebraMap O (𝓞 (QuadKummerField c hc)) (quadPrimPart c) * y) := by ring
        rw [betaCoords_spec hc hc2 hc4 (x * y), betaCoords_spec hc hc2 hc4 x,
          betaCoords_spec hc hc2 hc4 y] at hL
        simp only [map_add, map_sub, map_mul] at hL ⊢
        linear_combination hL + (algebraMap O _ a₁ * algebraMap O _ b₁) * hβ2
      obtain ⟨h0, h1⟩ := adjoin_quadBeta_coords_unique hc hc2 hc4 hmul
      have hr0 : mk2 d₀ = mk2 a₀ * mk2 b₀ + mk2 D * (mk2 a₁ * mk2 b₁) := by
        have := congrArg mk2 h0
        simp only [map_add, map_mul, hc'1, one_mul] at this; exact this
      have hr1 : mk2 d₁ = mk2 a₀ * mk2 b₁ + mk2 a₁ * mk2 b₀ - mk2 a₁ * mk2 b₁ := by
        have := congrArg mk2 h1
        simp only [map_add, map_sub, map_mul, hc'1, one_mul] at this; exact this
      have hr2 : r ^ 2 = mk2 D - r := by linear_combination hr
      dsimp only [evalR]
      linear_combination hr0 + r * hr1 - (mk2 a₁ * mk2 b₁) * hr2 }

private lemma splitHomAtTwo_algebraMap (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    {r : ResTwo} (hr : r ^ 2 + r = Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) hc4.choose)
    (a : O) :
    splitHomAtTwo hc hc2 hc4 hr (algebraMap O (𝓞 (QuadKummerField c hc)) a) =
      Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) a := by
  dsimp only [splitHomAtTwo, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : betaCoords hc hc2 hc4 (algebraMap O (𝓞 (QuadKummerField c hc)) a) =
      (quadPrimPart c * a, 0) := betaCoords_eq hc hc2 hc4 (by simp [map_mul])
  rw [hka]
  have hc'1 : Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) (quadPrimPart c) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, resTwo_eq_zero_iff]
    exact quadPrimPart_isQuadPrimary hc2
  simp only [map_zero, zero_mul, add_zero, map_mul, hc'1, one_mul]

private lemma splitHomAtTwo_beta (hc2 : ¬ (2 : O) ∣ c) (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    {r : ResTwo} (hr : r ^ 2 + r = Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) hc4.choose) :
    splitHomAtTwo hc hc2 hc4 hr (quadBeta hc hc2 hc4) = r := by
  dsimp only [splitHomAtTwo, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkb : betaCoords hc hc2 hc4 (quadBeta hc hc2 hc4) = (0, quadPrimPart c) :=
    betaCoords_eq hc hc2 hc4 (by simp)
  rw [hkb]
  have hc'1 : Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) (quadPrimPart c) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, resTwo_eq_zero_iff]
    exact quadPrimPart_isQuadPrimary hc2
  simp only [map_zero, zero_add, hc'1, one_mul]

private lemma ker_splitHomAtTwo_mem_primesOver (hc2 : ¬ (2 : O) ∣ c)
    (hc4 : (4 : O) ∣ quadPrimPart c - 1)
    {r : ResTwo} (hr : r ^ 2 + r = Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O)) hc4.choose) :
    RingHom.ker (splitHomAtTwo hc hc2 hc4 hr) ∈ (Ideal.span ({(2 : O)} : Set O)).primesOver
      (𝓞 (QuadKummerField c hc)) := by
  have hpr : (RingHom.ker (splitHomAtTwo hc hc2 hc4 hr)).IsPrime :=
    RingHom.ker_isPrime (splitHomAtTwo hc hc2 hc4 hr)
  have hlo : (RingHom.ker (splitHomAtTwo hc hc2 hc4 hr)).LiesOver
      (Ideal.span ({(2 : O)} : Set O)) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, splitHomAtTwo_algebraMap, resTwo_eq_zero_iff,
      Ideal.mem_span_singleton]
  exact ⟨hpr, hlo⟩

-- Splitting homomorphisms at odd primes `q ∤ 2 * c`
private def alphaCoords (x : 𝓞 (QuadKummerField c hc)) : O × O :=
  let h1 := two_mul_c_mul_mem_adjoin c hc x
  (h1.choose, h1.choose_spec.choose)

private lemma alphaCoords_spec (x : 𝓞 (QuadKummerField c hc)) :
    algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) * x =
      algebraMap O (𝓞 (QuadKummerField c hc)) (alphaCoords hc x).1 +
      algebraMap O (𝓞 (QuadKummerField c hc)) (alphaCoords hc x).2 * quadAlpha c hc :=
  (two_mul_c_mul_mem_adjoin c hc x).choose_spec.choose_spec

private lemma alphaCoords_eq {x : 𝓞 (QuadKummerField c hc)} {b₀ b₁ : O}
    (h : algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) * x =
      algebraMap O (𝓞 (QuadKummerField c hc)) b₀ +
      algebraMap O (𝓞 (QuadKummerField c hc)) b₁ * quadAlpha c hc) :
    alphaCoords hc x = (b₀, b₁) := by
  obtain ⟨h0, h1⟩ := adjoin_quadAlpha_coords_unique c hc ((alphaCoords_spec hc x).symm.trans h)
  exact Prod.ext h0 h1

private def splitHomOdd {q : O} (hq : Prime q) (hq2c : ¬ q ∣ 2 * c)
    {r : O ⧸ Ideal.span ({q} : Set O)}
    (hr2 : r ^ 2 = Ideal.Quotient.mk (Ideal.span ({q} : Set O)) c) :
    𝓞 (QuadKummerField c hc) →+* O ⧸ Ideal.span ({q} : Set O) :=
  let : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  let : Field (O ⧸ Ideal.span ({q} : Set O)) := Ideal.Quotient.field _
  let mkq := Ideal.Quotient.mk (Ideal.span ({q} : Set O))
  have h2c_ne : mkq (2 * c) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let evalR : O × O → O ⧸ Ideal.span ({q} : Set O) := fun t => mkq t.1 + mkq t.2 * r
  { toFun := fun x => (mkq (2 * c))⁻¹ * evalR (alphaCoords hc x)
    map_one' := by
      have hk1 : alphaCoords hc 1 = (2 * c, 0) := alphaCoords_eq hc (by simp)
      rw [hk1]
      simp only [evalR, map_zero, zero_mul, add_zero, inv_mul_cancel₀ h2c_ne]
    map_zero' := by
      have hk0 : alphaCoords hc 0 = (0, 0) := alphaCoords_eq hc (by simp)
      rw [hk0]; simp [evalR]
    map_add' := fun x y => by
      have hk : alphaCoords hc (x + y) =
          ((alphaCoords hc x).1 + (alphaCoords hc y).1,
           (alphaCoords hc x).2 + (alphaCoords hc y).2) :=
        alphaCoords_eq hc (by
          rw [mul_add, alphaCoords_spec hc x, alphaCoords_spec hc y]
          simp only [map_add]; ring)
      rw [hk]; simp only [evalR, map_add]; ring
    map_mul' := fun x y => by
      set a₀ := (alphaCoords hc x).1
      set a₁ := (alphaCoords hc x).2
      set b₀ := (alphaCoords hc y).1
      set b₁ := (alphaCoords hc y).2
      set d₀ := (alphaCoords hc (x * y)).1
      set d₁ := (alphaCoords hc (x * y)).2
      have hmul :
          algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c * d₀) +
          algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c * d₁) * quadAlpha c hc =
          algebraMap O (𝓞 (QuadKummerField c hc)) (a₀ * b₀ + c * (a₁ * b₁)) +
          algebraMap O (𝓞 (QuadKummerField c hc)) (a₀ * b₁ + a₁ * b₀) * quadAlpha c hc := by
        have hL : algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) *
            (algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) * (x * y)) =
            (algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) * x) *
            (algebraMap O (𝓞 (QuadKummerField c hc)) (2 * c) * y) := by ring
        rw [alphaCoords_spec hc (x * y), alphaCoords_spec hc x, alphaCoords_spec hc y] at hL
        have hα2 := quadAlpha_sq c hc
        simp only [map_mul, map_add] at hL ⊢
        linear_combination hL + (algebraMap O _ a₁ * algebraMap O _ b₁) * hα2
      obtain ⟨h0, h1⟩ := adjoin_quadAlpha_coords_unique c hc hmul
      have hprod : mkq (2 * c) * evalR (alphaCoords hc (x * y)) =
          evalR (alphaCoords hc x) * evalR (alphaCoords hc y) := by
        have hr0 : mkq (2 * c) * mkq d₀ = mkq (a₀ * b₀ + c * (a₁ * b₁)) := by rw [← map_mul, h0]
        have hr1 : mkq (2 * c) * mkq d₁ = mkq (a₀ * b₁ + a₁ * b₀) := by rw [← map_mul, h1]
        simp only [evalR, map_add, map_mul] at hr0 hr1 ⊢
        linear_combination hr0 + r * hr1 - (mkq a₁ * mkq b₁) * hr2
      have hinv : (mkq (2 * c))⁻¹ * (mkq (2 * c) * evalR (alphaCoords hc (x * y))) =
          evalR (alphaCoords hc (x * y)) := by rw [← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]
      calc (mkq (2 * c))⁻¹ * evalR (alphaCoords hc (x * y))
          = (mkq (2 * c))⁻¹ * ((mkq (2 * c))⁻¹ * (mkq (2 * c) *
              evalR (alphaCoords hc (x * y)))) := by rw [hinv]
        _ = (mkq (2 * c))⁻¹ * ((mkq (2 * c))⁻¹ *
              (evalR (alphaCoords hc x) * evalR (alphaCoords hc y))) := by rw [hprod]
        _ = ((mkq (2 * c))⁻¹ * evalR (alphaCoords hc x)) *
              ((mkq (2 * c))⁻¹ * evalR (alphaCoords hc y)) := by ring }

private lemma splitHomOdd_algebraMap {q : O} (hq : Prime q) (hq2c : ¬ q ∣ 2 * c)
    {r : O ⧸ Ideal.span ({q} : Set O)}
    (hr2 : r ^ 2 = Ideal.Quotient.mk (Ideal.span ({q} : Set O)) c) (a : O) :
    splitHomOdd hc hq hq2c hr2 (algebraMap O (𝓞 (QuadKummerField c hc)) a) =
      Ideal.Quotient.mk (Ideal.span ({q} : Set O)) a := by
  let : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  let : Field (O ⧸ Ideal.span ({q} : Set O)) := Ideal.Quotient.field _
  have h2c_ne : Ideal.Quotient.mk (Ideal.span ({q} : Set O)) (2 * c) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  dsimp only [splitHomOdd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : alphaCoords hc (algebraMap O (𝓞 (QuadKummerField c hc)) a) = (2 * c * a, 0) :=
    alphaCoords_eq hc (by simp [map_mul])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero]
  rw [map_mul (Ideal.Quotient.mk _) (2 * c) a, ← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]

private lemma splitHomOdd_alpha {q : O} (hq : Prime q) (hq2c : ¬ q ∣ 2 * c)
    {r : O ⧸ Ideal.span ({q} : Set O)}
    (hr2 : r ^ 2 = Ideal.Quotient.mk (Ideal.span ({q} : Set O)) c) :
    splitHomOdd hc hq hq2c hr2 (quadAlpha c hc) = r := by
  let : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  let : Field (O ⧸ Ideal.span ({q} : Set O)) := Ideal.Quotient.field _
  have h2c_ne : Ideal.Quotient.mk (Ideal.span ({q} : Set O)) (2 * c) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  dsimp only [splitHomOdd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkα : alphaCoords hc (quadAlpha c hc) = (0, 2 * c) := alphaCoords_eq hc (by simp)
  rw [hkα]
  simp only [map_zero, zero_add]
  rw [← mul_assoc, inv_mul_cancel₀ h2c_ne, one_mul]

private lemma ker_splitHomOdd_mem_primesOver {q : O} (hq : Prime q) (hq2c : ¬ q ∣ 2 * c)
    {r : O ⧸ Ideal.span ({q} : Set O)}
    (hr2 : r ^ 2 = Ideal.Quotient.mk (Ideal.span ({q} : Set O)) c) :
    RingHom.ker (splitHomOdd hc hq hq2c hr2) ∈ (Ideal.span ({q} : Set O)).primesOver
      (𝓞 (QuadKummerField c hc)) := by
  let : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  let : Field (O ⧸ Ideal.span ({q} : Set O)) := Ideal.Quotient.field _
  have hpr : (RingHom.ker (splitHomOdd hc hq hq2c hr2)).IsPrime :=
    RingHom.ker_isPrime (splitHomOdd hc hq hq2c hr2)
  have hlo : (RingHom.ker (splitHomOdd hc hq hq2c hr2)).LiesOver (Ideal.span ({q} : Set O)) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, splitHomOdd_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨hpr, hlo⟩

/-- **Exact `v`-local Euler factor identity** for EVERY prime `v : HeightOneSpectrum O` and EVERY
squarefree non-square conductor `c ∈ O = ℤ[ω]`! -/
theorem local_euler_factor_quadKummer (v : HeightOneSpectrum O) (s : ℂ) :
    have : Module.Finite O (𝓞 (QuadKummerField c hc)) :=
      Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (QuadKummerField c hc))
    let : Fintype (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc))) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)))
    (∏ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
      ∏ i : Fin 2,
        (1 - idealChar (![trivCharacter, primQuadChar c hc] i)
          v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have : Module.Finite O (𝓞 (QuadKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (QuadKummerField c hc))
  have : Module.Free O (𝓞 (QuadKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 (QuadKummerField c hc)) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc))) :=
    Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)))
  have hsum_ef :
      ∑ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        P.1.ramificationIdx O * P.1.inertiaDeg O = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 (QuadKummerField c hc)),
      finrank_O_ringOfIntegers_quadKummerField c hc]
  have hpos_ef : ∀ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm_P : ∀ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hne_emp : Nonempty (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc))) := by
    by_contra hemp
    have h0 : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
    rw [h0, Finset.sum_empty] at hsum_ef
    omega
  -- Helper: totally ramified (`∀ P, 2 ≤ e(P)`) closes the goal whenever `χ(v) = 0`!
  have hram_close : (∀ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        2 ≤ P.1.ramificationIdx O) →
      idealChar (primQuadChar c hc) v.asIdeal = 0 →
      (∏ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
          (1 - idealChar (primQuadChar c hc) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    intro h2e hχ0
    obtain ⟨P₀⟩ := hne_emp
    have hcard1 : Finset.univ = ({P₀} : Finset _) := by
      ext P
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hne
      have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({P, P₀} : Finset _))
        (f := fun Q : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)) =>
          Q.1.ramificationIdx O * Q.1.inertiaDeg O)
      rw [Finset.sum_pair hne] at hle
      have h1 : 2 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by nlinarith [h2e P, (hpos_ef P).2]
      have h2 : 2 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
        nlinarith [h2e P₀, (hpos_ef P₀).2]
      omega
    have hf1 : P₀.1.inertiaDeg O = 1 := by
      rw [hcard1, Finset.sum_singleton] at hsum_ef
      nlinarith [h2e P₀, (hpos_ef P₀).2]
    rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf1, pow_one, hχ0]
    simp
  -- Helper: split completely (`2 ≤ card primesOver`) closes whenever `χ(v) = 1`!
  have hsplit_close : 2 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc))) →
      idealChar (primQuadChar c hc) v.asIdeal = 1 →
      (∏ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
          (1 - idealChar (primQuadChar c hc) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    intro hge2 hχ1
    have hle2 : Fintype.card (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc))) ≤ 2 := by
      calc Fintype.card (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)))
          = ∑ _P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)), 1 := by simp
        _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
              P.1.ramificationIdx O * P.1.inertiaDeg O :=
            Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
        _ = 2 := hsum_ef
    have hcard2 : Fintype.card (v.asIdeal.primesOver (𝓞 (QuadKummerField c hc))) = 2 := by omega
    have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)), P.1.inertiaDeg O = 1 := by
      intro P
      by_contra hne1
      have hf2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
      have hgt : 2 < ∑ Q : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
          Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
        have hP2 : 2 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by
          nlinarith [(hpos_ef P).1, hf2]
        have hrest : (Finset.univ.erase P).card ≤
            ∑ Q ∈ Finset.univ.erase P, Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun Q _ => Nat.mul_pos (hpos_ef Q).1 (hpos_ef Q).2
        have herase : (Finset.univ.erase P).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ P), Finset.card_univ, hcard2]
        omega
      omega
    have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 2 := by
      have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
          (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)) = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
        fun P => by rw [hnorm_P P, hall1 P, pow_one]
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard2]
    rw [hprod_eq, hχ1]; ring
  -- Helper: inert (`∃ P₀, 2 ≤ f(P₀)`) closes whenever `χ(v) = -1`!
  have hinert_close : (∃ P₀ : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        2 ≤ P₀.1.inertiaDeg O) →
      idealChar (primQuadChar c hc) v.asIdeal = -1 →
      (∏ P : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)),
        (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
          (1 - idealChar (primQuadChar c hc) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    rintro ⟨P₀, hf_ge2⟩ hχm1
    have hcard1 : Finset.univ = ({P₀} : Finset _) := by
      ext P
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hne
      have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({P, P₀} : Finset _))
        (f := fun Q : v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)) =>
          Q.1.ramificationIdx O * Q.1.inertiaDeg O)
      rw [Finset.sum_pair hne] at hle
      have h1 : 1 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O :=
        Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
      have h2 : 2 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O := by
        nlinarith [(hpos_ef P₀).1, hf_ge2]
      omega
    have hf2 : P₀.1.inertiaDeg O = 2 := by
      rw [hcard1, Finset.sum_singleton] at hsum_ef
      nlinarith [(hpos_ef P₀).1, hf_ge2]
    rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf2, natCast_pow_cpow, hχm1]
    ring
  obtain ⟨q, hq, hvq⟩ := heightOne_exists_prime_gen v
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    idealChar_trivCharacter, ite_eq_right v.ne_bot, one_mul]
  by_cases hq2 : (2 : O) ∣ q
  · -- CASE 1: Prime `v = ⟨2⟩`!
    have hv2 : v.asIdeal = Ideal.span ({(2 : O)} : Set O) := by
      rw [hvq]
      obtain ⟨u, hu⟩ := hq2
      rcases hq.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 prime_two_O.not_isUnit
      · obtain ⟨v, rfl⟩ := h2
        exact Ideal.span_singleton_eq_span_singleton.mpr ⟨v⁻¹, by
          change q * ((v⁻¹ : Oˣ) : O) = 2
          rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
    by_cases hunram2 : ¬ (2 : O) ∣ c ∧ (4 : O) ∣ quadPrimPart c - 1
    · -- SUBCASE 1A: Unramified at `2` (`¬ 2 ∣ c ∧ 4 ∣ c' - 1`)!
      rcases hunram2 with ⟨hc2, hc4⟩
      have hχ2 : idealChar (primQuadChar c hc) v.asIdeal = (ZMod.χ₈ (N c) : ℂ) := by
        rw [hv2, primQuadChar, dite_eq_left ⟨hc2, hc4⟩,
          idealChar_quadHeckeCharPrim_two hc.1 hc2 hc4]
      set mk2 := Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))
      set d : O := hc4.choose
      obtain ⟨⟨x, y⟩, hxy⟩ := coordEquiv.surjective d
      rw [coordEquiv_apply] at hxy
      -- Compute `N c % 8` from `c' = 1 + 4 * (x + y ω)`!
      have hNc8 : N c % 8 = if y % 2 = 0 then 1 else 5 := by
        have hNc_eq : N c = N (quadPrimPart c) := by
          simp only [N, Ideal.span_singleton_eq_span_singleton.mpr (quadPrimPart_associated c).symm]
        have hc'eq : quadPrimPart c = coordinateElement (4 * x + 1) (4 * y) := by
          have h1 : quadPrimPart c = 1 + 4 * d := by linear_combination hc4.choose_spec
          rw [h1, ← hxy, show (1 : O) = coordinateElement 1 0 by simp [coordinateElement],
            show (4 : O) = coordinateElement 4 0 by simp [coordinateElement],
            coordinateElement_mul, coordinateElement_add]
          exact congrArg₂ coordinateElement (by ring) (by ring)
        have hcast := N_coordinateElement_cast (4 * x + 1) (4 * y)
        rw [← hc'eq, ← hNc_eq] at hcast
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hy2 with hy2 | hy2
        · have hy' : y = 2 * (y / 2) := by omega
          rw [hy'] at hcast
          have hZ : (N c : ℤ) % 8 = 1 := by rw [hcast]; ring_nf; omega
          simp [hy2]; omega
        · have hy' : y = 2 * (y / 2) + 1 := by omega
          rw [hy'] at hcast
          have hZ : (N c : ℤ) % 8 = 5 := by rw [hcast]; ring_nf; omega
          simp [hy2]; omega
      have hmk_d : mk2 d = (x : ResTwo) + (y : ResTwo) * mk2 ω := by
        rw [← hxy]; simp [mk2, coordinateElement, omega_eq_ω]
      have h2z : (2 : ResTwo) = 0 :=
        (map_ofNat (Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set O))) 2).symm.trans
          ((resTwo_eq_zero_iff 2).mpr dvd_rfl)
      have hmod2 : ∀ n : ℤ, (n : ResTwo) = if n % 2 = 0 then 0 else 1 := fun n => by
        have hdiv : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
        have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hm with h | h <;> ((conv_lhs => rw [hdiv, h]); simp [h2z, h])
      by_cases hy0 : y % 2 = 0
      · -- Splits completely at `2` (`N c ≡ 1 mod 8`, `χ₈ = 1`)!
        have hχ1 : idealChar (primQuadChar c hc) v.asIdeal = 1 := by
          rw [hχ2, ZMod.χ₈_nat_mod_eight, hNc8, ite_eq_left hy0, ZMod.χ₈_nat_eq_if_mod_eight]
          norm_num
        have hex_roots : ∃ r₁ r₂ : ResTwo, r₁ ≠ r₂ ∧ r₁ ^ 2 + r₁ = mk2 d ∧ r₂ ^ 2 + r₂ = mk2 d := by
          rw [hmk_d, hmod2 x, hmod2 y, ite_eq_left hy0, zero_mul, add_zero]
          by_cases hx0 : x % 2 = 0
          · rw [ite_eq_left hx0]
            refine ⟨0, 1, zero_ne_one, by simp, ?_⟩
            rw [one_pow, one_add_one_eq_two]; exact h2z
          · rw [ite_eq_right hx0]
            refine ⟨mk2 ω, mk2 ω + 1, ?_, resTwo_ω_sq_add_ω, ?_⟩
            · intro h; exact zero_ne_one (by linear_combination h)
            · have hω := resTwo_ω_sq_add_ω
              linear_combination hω + (mk2 ω + 1) * h2z
        obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ := hex_roots
        let toP : Fin 2 → v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)) := ![
          ⟨RingHom.ker (splitHomAtTwo hc hc2 hc4 hr₁),
            by rw [hv2]; exact ker_splitHomAtTwo_mem_primesOver hc hc2 hc4 hr₁⟩,
          ⟨RingHom.ker (splitHomAtTwo hc hc2 hc4 hr₂),
            by rw [hv2]; exact ker_splitHomAtTwo_mem_primesOver hc hc2 hc4 hr₂⟩]
        have hinj : Function.Injective toP := by
          have hdiff : toP 0 ≠ toP 1 := by
            intro heq
            have hker : RingHom.ker (splitHomAtTwo hc hc2 hc4 hr₁) =
                RingHom.ker (splitHomAtTwo hc hc2 hc4 hr₂) := congrArg Subtype.val heq
            obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective r₂
            have hmem : quadBeta hc hc2 hc4 - algebraMap O (𝓞 (QuadKummerField c hc)) a₂ ∈
                RingHom.ker (splitHomAtTwo hc hc2 hc4 hr₂) := by
              rw [RingHom.mem_ker, map_sub, splitHomAtTwo_beta, splitHomAtTwo_algebraMap, ha₂,
                sub_self]
            rw [← hker, RingHom.mem_ker, map_sub, splitHomAtTwo_beta, splitHomAtTwo_algebraMap,
              ha₂, sub_eq_zero] at hmem
            exact hne hmem
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd hij hdiff
          · exact absurd hij.symm hdiff
          · rfl
        exact hsplit_close (by simpa using Fintype.card_le_of_injective toP hinj) hχ1
      · -- Inert at `2` (`N c ≡ 5 mod 8`, `χ₈ = -1`)!
        have hχm1 : idealChar (primQuadChar c hc) v.asIdeal = -1 := by
          rw [hχ2, ZMod.χ₈_nat_mod_eight, hNc8, ite_eq_right hy0, ZMod.χ₈_nat_eq_if_mod_eight]
          norm_num
        let f2 : ResTwo[X] := X ^ 2 + X - C (mk2 d)
        have hf2_mon : f2.Monic := by
          have hmon : (X ^ 2 : ResTwo[X]).Monic := monic_X_pow 2
          have hlt : (X - C (mk2 d) : ResTwo[X]).natDegree < (X ^ 2 : ResTwo[X]).natDegree := by
            rw [natDegree_X_pow]
            exact (natDegree_sub_le _ _).trans_lt (max_lt (by rw [natDegree_X]; norm_num)
              (by rw [natDegree_C]; norm_num))
          rw [show f2 = X ^ 2 + (X - C (mk2 d)) by dsimp only [f2]; ring]
          exact hmon.add_of_left (degree_lt_degree hlt)
        have hf2_deg : f2.natDegree = 2 := by
          have hlt : (X - C (mk2 d) : ResTwo[X]).natDegree < (X ^ 2 : ResTwo[X]).natDegree := by
            rw [natDegree_X_pow]
            exact (natDegree_sub_le _ _).trans_lt (max_lt (by rw [natDegree_X]; norm_num)
              (by rw [natDegree_C]; norm_num))
          rw [show f2 = X ^ 2 + (X - C (mk2 d)) by dsimp only [f2]; ring,
            natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
        have hf2_irr : Irreducible f2 := by
          refine irreducible_monic_quad_of_no_root hf2_mon hf2_deg fun r hr => ?_
          simp only [f2, eval_sub, eval_add, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
          have hr_val : r ^ 2 + r = 0 ∨ r ^ 2 + r = 1 := by
            rcases resTwo_four_cases r with rfl | rfl | rfl | rfl
            · left; simp
            · left; rw [one_pow, one_add_one_eq_two]; exact h2z
            · right; exact resTwo_ω_sq_add_ω
            · right; linear_combination resTwo_ω_sq_add_ω + (mk2 ω + 1) * h2z
          have hd_val : mk2 d = mk2 ω ∨ mk2 d = mk2 ω + 1 := by
            rw [hmk_d, hmod2 x, hmod2 y, ite_eq_right hy0, one_mul]
            by_cases hx0 : x % 2 = 0
            · left; simp [hx0]
            · right; simp [hx0, add_comm]
          rcases hr_val with hrv | hrv <;> rcases hd_val with hdv | hdv <;>
            rw [hrv, hdv] at hr
          · exact resTwo_ω_ne_zero hr.symm
          · exact resTwo_ω_ne_one (by linear_combination -hr + resTwo_neg_eq (1 : ResTwo))
          · exact resTwo_ω_ne_one hr.symm
          · exact resTwo_ω_ne_zero (by linear_combination -hr)
        obtain ⟨P₀⟩ := hne_emp
        have hP₀_max : P₀.1.IsMaximal := by
          have hne_bot : P₀.1 ≠ ⊥ := fun h0 => v.ne_bot (by
            have := P₀.2.2.over
            rw [h0, Ideal.under_def,
              Ideal.comap_bot_of_injective (algebraMap O (𝓞 (QuadKummerField c hc)))
                (algebraMap_O_OL_inj hc)] at this
            exact this)
          exact P₀.2.1.isMaximal hne_bot
        have hlo₀ : P₀.1.LiesOver (Ideal.span ({(2 : O)} : Set O)) := hv2 ▸ P₀.2.2
        have h2_max : (Ideal.span ({(2 : O)} : Set O)).IsMaximal := isMaximal_two_O
        let : Field (𝓞 (QuadKummerField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
        have hf_eq : P₀.1.inertiaDeg O =
            Module.finrank ResTwo (𝓞 (QuadKummerField c hc) ⧸ P₀.1) :=
          Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({(2 : O)} : Set O)) P₀.1
        have hf_ge2 : 2 ≤ P₀.1.inertiaDeg O := by
          rw [hf_eq]
          set z : 𝓞 (QuadKummerField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (quadBeta hc hc2 hc4)
          have haeval : aeval z f2 = 0 := by
            simp only [f2, map_sub, map_add, map_pow, aeval_X, aeval_C, sub_eq_zero]
            have hmap_d : algebraMap ResTwo (𝓞 (QuadKummerField c hc) ⧸ P₀.1) (mk2 d) =
                Ideal.Quotient.mk P₀.1 (algebraMap O (𝓞 (QuadKummerField c hc)) d) := rfl
            rw [hmap_d]
            have hrel := congrArg (Ideal.Quotient.mk P₀.1) (quadBeta_poly_eq hc hc2 hc4)
            simpa only [map_add, map_pow] using hrel
          have hint_z : IsIntegral ResTwo z := ⟨f2, hf2_mon, by simpa [aeval_def] using haeval⟩
          have hmin_eq : minpoly ResTwo z = f2 :=
            (minpoly.eq_of_irreducible_of_monic hf2_irr haeval hf2_mon).symm
          let hpb := IntermediateField.adjoin.powerBasis hint_z
          have hdim : Module.finrank ResTwo (IntermediateField.adjoin ResTwo {z}) = 2 := by
            rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq, hf2_deg]
          have hle : Module.finrank ResTwo (IntermediateField.adjoin ResTwo {z}) ≤
              Module.finrank ResTwo (𝓞 (QuadKummerField c hc) ⧸ P₀.1) :=
            Submodule.finrank_le (IntermediateField.adjoin ResTwo {z}).toSubalgebra.toSubmodule
          omega
        exact hinert_close ⟨P₀, hf_ge2⟩ hχm1
    · -- SUBCASE 1B: Ramified at `2` (`2 ∣ c` OR `¬ 4 ∣ c' - 1`)!
      have hχ0 : idealChar (primQuadChar c hc) v.asIdeal = 0 := by
        rw [hv2, primQuadChar, dite_eq_right hunram2]
        exact idealChar_quadHeckeChar_eq_zero_of_dvd hc.1 prime_two_O (dvd_mul_right 2 c)
      refine hram_close (fun P => ?_) hχ0
      have hlo : P.1.LiesOver (Ideal.span ({(2 : O)} : Set O)) := hv2 ▸ P.2.2
      by_cases hc2 : (2 : O) ∣ c
      · exact Nat.le_of_dvd (hpos_ef P).1
          (two_dvd_ramificationIdx_of_dvd_c hc prime_two_O hc2 P.2.1 hlo)
      · have hnot4 : ¬ (4 : O) ∣ quadPrimPart c - 1 := fun h4 => hunram2 ⟨hc2, h4⟩
        exact two_le_ramificationIdx_at_two_ram hc hc2 hnot4 P.2.1 hlo
  · -- CASE 2: Odd prime `v = ⟨q⟩` (`¬ 2 ∣ q`)!
    have hχq : idealChar (primQuadChar c hc) v.asIdeal = (quadRes c q : ℂ) := by
      rw [hvq, primQuadChar]
      split_ifs with hun
      · exact idealChar_quadHeckeCharPrim_span_odd_prime hc.1 hun.1 hun.2 hq hq2
      · exact idealChar_quadHeckeChar_span_odd_prime hc.1 hq hq2
    by_cases hqc : q ∣ c
    · -- SUBCASE 2A: Ramified odd prime `q ∣ c`
      refine hram_close (fun P => ?_) ?_
      · have hlo : P.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P.2.2
        exact Nat.le_of_dvd (hpos_ef P).1 (two_dvd_ramificationIdx_of_dvd_c hc hq hqc P.2.1 hlo)
      · rw [hχq, (quadRes_eq_zero_iff hq hq2 c).mpr hqc, Int.cast_zero]
    · -- SUBCASE 2B: Unramified odd prime `q ∤ 2 * c`
      have hq2c : ¬ q ∣ 2 * c := fun h => by
        rcases hq.dvd_or_dvd h with h2 | h'
        · obtain ⟨u, hu⟩ := h2
          rcases prime_two_O.irreducible.isUnit_or_isUnit hu with h1 | h2'
          · exact hq.not_isUnit h1
          · obtain ⟨v, rfl⟩ := h2'
            exact hq2 ⟨((v⁻¹ : Oˣ) : O), by
              rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
        · exact hqc h'
      let : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
      let : Field (O ⧸ Ideal.span ({q} : Set O)) := Ideal.Quotient.field _
      by_cases hres1 : quadRes c q = 1
      · -- Splits completely (`quadRes c q = 1`)
        obtain ⟨r₀, hr₀⟩ := (quadRes_eq_one_iff_exists_sq hq hq2 hqc).mp hres1
        set r := Ideal.Quotient.mk (Ideal.span ({q} : Set O)) r₀
        have hr_ne0 : r ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by norm_num)] at hr₀
          exact hqc (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr₀.symm))
        have hr_ne_neg : r ≠ -r := fun heq => by
          have h2r : (2 : O ⧸ Ideal.span ({q} : Set O)) * r = 0 := by linear_combination heq
          have h2ne : (2 : O ⧸ Ideal.span ({q} : Set O)) ≠ 0 := fun h20 => by
            have hq2' : q ∣ (2 : O) := by
              rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; exact h20
            exact hq2c (dvd_mul_of_dvd_left hq2' c)
          exact hr_ne0 ((mul_eq_zero.mp h2r).resolve_left h2ne)
        have hnr2 : (-r) ^ 2 = Ideal.Quotient.mk (Ideal.span ({q} : Set O)) c := by
          rw [neg_sq]; exact hr₀
        let toP : Fin 2 → v.asIdeal.primesOver (𝓞 (QuadKummerField c hc)) := ![
          ⟨RingHom.ker (splitHomOdd hc hq hq2c hr₀),
            by rw [hvq]; exact ker_splitHomOdd_mem_primesOver hc hq hq2c hr₀⟩,
          ⟨RingHom.ker (splitHomOdd hc hq hq2c hnr2),
            by rw [hvq]; exact ker_splitHomOdd_mem_primesOver hc hq hq2c hnr2⟩]
        have hinj : Function.Injective toP := by
          have hdiff : toP 0 ≠ toP 1 := by
            intro heq
            have hker : RingHom.ker (splitHomOdd hc hq hq2c hr₀) =
                RingHom.ker (splitHomOdd hc hq hq2c hnr2) := congrArg Subtype.val heq
            obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (-r)
            have hmem : quadAlpha c hc - algebraMap O (𝓞 (QuadKummerField c hc)) a₂ ∈
                RingHom.ker (splitHomOdd hc hq hq2c hnr2) := by
              rw [RingHom.mem_ker, map_sub, splitHomOdd_alpha, splitHomOdd_algebraMap, ha₂,
                sub_self]
            rw [← hker, RingHom.mem_ker, map_sub, splitHomOdd_alpha, splitHomOdd_algebraMap, ha₂,
              sub_eq_zero] at hmem
            exact hr_ne_neg hmem
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd hij hdiff
          · exact absurd hij.symm hdiff
          · rfl
        exact hsplit_close (by simpa using Fintype.card_le_of_injective toP hinj) (by
          rw [hχq, hres1, Int.cast_one])
      · -- Inert (`quadRes c q = -1`)
        have hresm1 : quadRes c q = -1 := by
          have hsq := quadRes_sq_of_not_dvd hq hq2 hqc
          have hcases : quadRes c q = 1 ∨ quadRes c q = -1 := by
            have : (quadRes c q - 1) * (quadRes c q + 1) = 0 := by linear_combination hsq
            rcases mul_eq_zero.mp this with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          exact hcases.resolve_left hres1
        let fq : (O ⧸ Ideal.span ({q} : Set O))[X] :=
          X ^ 2 - C (Ideal.Quotient.mk (Ideal.span ({q} : Set O)) c)
        have hfq_mon : fq.Monic := monic_X_pow_sub_C _ (by norm_num)
        have hfq_deg : fq.natDegree = 2 := natDegree_X_pow_sub_C
        have hfq_irr : Irreducible fq := by
          refine irreducible_monic_quad_of_no_root hfq_mon hfq_deg fun r hr => ?_
          simp only [fq, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
          obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact hres1 ((quadRes_eq_one_iff_exists_sq hq hq2 hqc).mpr ⟨r₀, hr⟩)
        obtain ⟨P₀⟩ := hne_emp
        have hP₀_max : P₀.1.IsMaximal := by
          have hne_bot : P₀.1 ≠ ⊥ := fun h0 => v.ne_bot (by
            have := P₀.2.2.over
            rw [h0, Ideal.under_def,
              Ideal.comap_bot_of_injective (algebraMap O (𝓞 (QuadKummerField c hc)))
                (algebraMap_O_OL_inj hc)] at this
            exact this)
          exact P₀.2.1.isMaximal hne_bot
        have hlo₀ : P₀.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P₀.2.2
        have hq_max : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
        let : Field (𝓞 (QuadKummerField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
        have hf_eq : P₀.1.inertiaDeg O =
            Module.finrank (O ⧸ Ideal.span ({q} : Set O)) (𝓞 (QuadKummerField c hc) ⧸ P₀.1) :=
          Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({q} : Set O)) P₀.1
        have hf_ge2 : 2 ≤ P₀.1.inertiaDeg O := by
          rw [hf_eq]
          set z : 𝓞 (QuadKummerField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (quadAlpha c hc)
          have haeval : aeval z fq = 0 := by
            simp only [fq, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
            have h1 : z ^ 2 = Ideal.Quotient.mk P₀.1 (quadAlpha c hc ^ 2) := (map_pow _ _ 2).symm
            rw [h1, quadAlpha_sq]
            rfl
          have hint_z : IsIntegral (O ⧸ Ideal.span ({q} : Set O)) z :=
            ⟨fq, hfq_mon, by simpa [aeval_def] using haeval⟩
          have hmin_eq : minpoly (O ⧸ Ideal.span ({q} : Set O)) z = fq :=
            (minpoly.eq_of_irreducible_of_monic hfq_irr haeval hfq_mon).symm
          let hpb := IntermediateField.adjoin.powerBasis hint_z
          have hdim : Module.finrank (O ⧸ Ideal.span ({q} : Set O))
              (IntermediateField.adjoin (O ⧸ Ideal.span ({q} : Set O)) {z}) = 2 := by
            rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq, hfq_deg]
          have hle : Module.finrank (O ⧸ Ideal.span ({q} : Set O))
              (IntermediateField.adjoin (O ⧸ Ideal.span ({q} : Set O)) {z}) ≤
              Module.finrank (O ⧸ Ideal.span ({q} : Set O)) (𝓞 (QuadKummerField c hc) ⧸ P₀.1) :=
            Submodule.finrank_le
              (IntermediateField.adjoin (O ⧸ Ideal.span ({q} : Set O)) {z}).toSubalgebra.toSubmodule
          omega
        exact hinert_close ⟨P₀, hf_ge2⟩ (by rw [hχq, hresm1, Int.cast_neg, Int.cast_one])

end LocalSplitting

/-! ### Section 4: Master Factorization, ERH Nonvanishing & Certified Infinite Family -/

/-- **All-squarefree quadratic Dedekind zeta factorization**:
`ζ_{ℚ(ω, √c)}(s) = ζ_{ℚ(ω)}(s) · L(primQuadChar c, s)` for EVERY squarefree non-square `c ∈ O`! -/
def hasDedekindFactorization_quadHeckeChar (c : O) (hc : IsSquarefreeNonSquare c)
    {χ : Character} (hind : IsInducedBy χ (primQuadChar c hc)) :
    HasDedekindFactorization χ (QuadKummerField c hc) :=
  hasDedekindFactorization_of_local_euler_over_K (QuadKummerField c hc) 2
    ![trivCharacter, primQuadChar c hc]
    ⟨1, hind⟩ (fun v s _ => local_euler_factor_quadKummer hc v s)

/-- **Complete All-Squarefree Quadratic ERH Nonvanishing Theorem**: for EVERY squarefree
non-square `c : O` (ramified OR unramified at `2`!) and EVERY Hecke character `χ` induced by
`primQuadChar c hc` (including `quadHeckeChar c hc.1` of modulus `4 * c`!), verbatim
`ERH.ExtendedRiemannHypothesis (QuadKummerField c hc)` implies `LFunction χ s ≠ 0` on ALL of
`{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`! -/
theorem LFunction_ne_zero_of_ERH_quadHeckeChar (c : O) (hc : IsSquarefreeNonSquare c)
    {χ : Character} (hind : IsInducedBy χ (primQuadChar c hc))
    (hERH : ERH.ExtendedRiemannHypothesis (QuadKummerField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_quadHeckeChar c hc hind) hERH hs hs1

/-- Direct corollary for `quadHeckeChar c hc.1` itself (for ALL squarefree non-square `c`). -/
theorem LFunction_ne_zero_of_ERH_quadHeckeChar_self (c : O) (hc : IsSquarefreeNonSquare c)
    (hERH : ERH.ExtendedRiemannHypothesis (QuadKummerField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (quadHeckeChar c hc.1) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_quadHeckeChar c hc
    (isInducedBy_quadHeckeChar_primQuadChar hc) hERH hs hs1

/-! ### Certified Infinite Non-Cyclotomic Family & Unramified-at-2 Prime Examples -/

/-- Every prime `π` of `O` is squarefree and non-square! -/
theorem isSquarefreeNonSquare_of_prime {π : O} (hπ : Prime π) : IsSquarefreeNonSquare π := by
  refine ⟨hπ.ne_zero, fun ρ hρ hdvd hsq => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have hN := N_dvd_of_dvd hsq
    have hNgt : 1 < N ρ := by
      have hpos := N_pos hρ.ne_zero
      have hne1 : N ρ ≠ 1 := fun h => hρ.not_isUnit ((isUnit_iff_N_eq_one ρ).mpr h)
      omega
    obtain ⟨u, hu⟩ := hdvd
    rcases hπ.irreducible.isUnit_or_isUnit hu with hρu | huu
    · exact hρ.not_isUnit hρu
    · have hNeq : N π = N ρ := by
        have := congrArg N hu
        rw [N_mul, (isUnit_iff_N_eq_one u).mp huu, mul_one] at this; exact this
      rw [sq, N_mul, hNeq] at hN
      have hle := Nat.le_of_dvd (by omega) hN
      nlinarith
  · have hπx : π ∣ x := hπ.dvd_of_dvd_pow (by rw [hx])
    have hπ2 : π ^ 2 ∣ π := hx ▸ pow_dvd_pow_of_dvd hπx 2
    have hN := N_dvd_of_dvd hπ2
    have hNgt : 1 < N π := by
      have hpos := N_pos hπ.ne_zero
      have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
      omega
    rw [sq, N_mul] at hN
    have hle := Nat.le_of_dvd (by omega) hN
    nlinarith

/-- **Explicit infinite non-cyclotomic quadratic family**: `c = 2 * π` for EVERY odd prime `π`
satisfies `IsSquarefreeNonSquare (2 * π)`. -/
theorem isSquarefreeNonSquare_two_mul_odd_prime {π : O} (hπ : Prime π) (hπ2 : ¬ (2 : O) ∣ π) :
    IsSquarefreeNonSquare (2 * π) := by
  refine ⟨mul_ne_zero prime_two_O.ne_zero hπ.ne_zero, fun ρ hρ hdvd hsq => ?_, fun ⟨x, hx⟩ => ?_⟩
  · rcases hρ.dvd_or_dvd hdvd with hρ2 | hρπ
    · have hass : Associated ρ 2 := by
        obtain ⟨u, hu⟩ := hρ2
        rcases prime_two_O.irreducible.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 hρ.not_isUnit
        · exact ⟨h2.unit, hu.symm⟩
      have h4 : (2 : O) ^ 2 ∣ 2 * π := (pow_dvd_pow_of_dvd hass.symm.dvd 2).trans hsq
      obtain ⟨w, hw⟩ := h4
      exact hπ2 ⟨w, mul_left_cancel₀ prime_two_O.ne_zero (by rw [hw]; ring)⟩
    · have hass : Associated ρ π := by
        obtain ⟨u, hu⟩ := hρπ
        rcases hπ.irreducible.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 hρ.not_isUnit
        · exact ⟨h2.unit, hu.symm⟩
      have hπsq : π ^ 2 ∣ 2 * π := (pow_dvd_pow_of_dvd hass.symm.dvd 2).trans hsq
      obtain ⟨w, hw⟩ := hπsq
      have hπ2' : π ∣ 2 := ⟨w, mul_right_cancel₀ hπ.ne_zero (by rw [hw]; ring)⟩
      obtain ⟨u, hu⟩ := hπ2'
      rcases prime_two_O.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact hπ.not_isUnit h1
      · obtain ⟨v, rfl⟩ := h2
        exact hπ2 ⟨((v⁻¹ : Oˣ) : O), by
          rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  · have h2x : (2 : O) ∣ x := prime_two_O.dvd_of_dvd_pow (by rw [hx]; exact dvd_mul_right 2 π)
    have h4 : (2 : O) ^ 2 ∣ 2 * π := by rw [← hx]; exact pow_dvd_pow_of_dvd h2x 2
    obtain ⟨w, hw⟩ := h4
    exact hπ2 ⟨w, mul_left_cancel₀ prime_two_O.ne_zero (by rw [hw]; ring)⟩

/-- Certified unramified-at-2 prime conductor `c = -3 + 4ω` (`N = 37 ≡ 5 mod 8`, inert at `2`). -/
theorem isSquarefreeNonSquare_neg_three_add_four_ω :
    IsSquarefreeNonSquare (coordinateElement (-3) 4) := by
  have hN37 : N (coordinateElement (-3) 4) = 37 := by rw [N_coordinateElement]; norm_num
  refine isSquarefreeNonSquare_of_prime ?_
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [isUnit_iff_N_eq_one, hN37]; norm_num, fun u v huv => ?_⟩
  have hN : 37 = N u * N v := by rw [← hN37, huv, N_mul]
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp ⟨N v, hN⟩ with h1 | h37
  · exact Or.inl ((isUnit_iff_N_eq_one u).mpr h1)
  · right; rw [isUnit_iff_N_eq_one]; rw [h37] at hN; omega

/-- Certified unramified-at-2 prime conductor `c = 9 + 8ω` (`N = 73 ≡ 1 mod 8`, splits at `2`). -/
theorem isSquarefreeNonSquare_nine_add_eight_ω :
    IsSquarefreeNonSquare (coordinateElement 9 8) := by
  have hN73 : N (coordinateElement 9 8) = 73 := by rw [N_coordinateElement]; norm_num
  refine isSquarefreeNonSquare_of_prime ?_
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [isUnit_iff_N_eq_one, hN73]; norm_num, fun u v huv => ?_⟩
  have hN : 73 = N u * N v := by rw [← hN73, huv, N_mul]
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 73)).mp ⟨N v, hN⟩ with h1 | h73
  · exact Or.inl ((isUnit_iff_N_eq_one u).mpr h1)
  · right; rw [isUnit_iff_N_eq_one]; rw [h73] at hN; omega

end

end HeckeOnERH.QuadraticKummerERH

