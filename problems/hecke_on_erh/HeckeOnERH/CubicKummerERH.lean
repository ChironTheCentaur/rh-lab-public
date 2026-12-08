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
import HeckeOnERH.Continuation
import HeckeOnERH.CubicSupplements
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Trace.Basic

/-!
# Arbitrary-Conductor Cubic Kummer Dedekind Factorization and ERH Nonvanishing

Upgrades Target 2 (`HECKE-ORDER6-ERH`) from the three fixed cyclotomic characters to an **infinite
non-cyclotomic family of arbitrary-conductor cubic Hecke L-functions** over `K = ℚ(ω)`:

For every Eisenstein integer `c : O` satisfying `IsRamifiedCubicConductor c` (squarefree `c ≠ 0`
such that either `(1 - ω) ∣ c` or `c ≢ ±1 (mod (1 - ω)³)` — including `c = 2`, `c = 1 - ω`,
`c = 1 + 3ω`, `c = ω`, and `c = (1 - ω) * π` for EVERY primary prime `π` of `ℤ[ω]`):

1. **Cubic Kummer number field `CubicKummerField c hc := AdjoinRoot (X^3 - C (c : K))`**:
   - Proves `X^3 - C (c : K)` is irreducible over `K`, equips `L = CubicKummerField c hc` with
     `[Field L]`, `[NumberField L]`, `Module.finrank K L = 3`, `Module.finrank O (𝓞 L) = 3`.
   - Proves the trace conductor identity `(3 * c : O) * x ∈ O[α]` for all `x : 𝓞 L`.
2. **Prime-of-`K` local Euler factor engine (`hasDedekindFactorization_of_local_euler_over_K`)**:
   - Groups the Euler product of `NumberField.dedekindZeta L s` by primes `v : HeightOneSpectrum O`.
3. **Exact splitting law at EVERY prime `v` of `O`**:
   - Ramified primes `q ∣ 3 * c`: `3 ∣ e(Q/v)` via ideal-factorization valuations ⇒ `e = 3, f = 1`.
   - Unramified split primes (`cubicRes c q = 1`): 3 explicit ring homs `𝓞 L →+* O ⧸ (q)` via the
     trace conductor ⇒ `g = 3, e = 1, f = 1`.
   - Unramified inert primes (`cubicRes c q ≠ 1`): irreducibility of `X^3 - c mod q` gives `f = 3`.
4. **Master Factorization & ERH Nonvanishing**:
   - `hasDedekindFactorization_cubicHeckeChar`:
     `ζ_{ℚ(ω, c^{1/3})}(s) = ζ_{ℚ(ω)}(s) · L(χ_c, s) · L(χ_c², s)`.
   - `LFunction_ne_zero_of_ERH_cubicHeckeChar`: under verbatim
     `ERH.ExtendedRiemannHypothesis (CubicKummerField c hc)`, `LFunction χ s ≠ 0` for all
     `1 / 2 < s.re`, `s ≠ 1`, and every Hecke character `χ` induced by `cubicHeckeChar c hc.1`.
-/

set_option autoImplicit false

namespace HeckeOnERH.CubicKummerERH

open Algebra Complex Filter Ideal IsDedekindDomain NumberField Polynomial UniqueFactorizationMonoid
open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeOnERH.CubicSupplements HeckeBridge
open OAI.SevenEighths.HeckeFamily (K Character coordinateElement omega elementCoeff LFunction)
open scoped BigOperators Topology
open Classical

noncomputable section

/-! ### Section 1: Ramified cubic conductors and the Kummer field `K(c^{1/3})` -/

/-- A squarefree nonzero Eisenstein integer `c` whose cubic Kummer extension `K(c^{1/3})` is
totally ramified at every prime dividing `3 * c`. Covers `c = ω`, `c = 1 - ω`, `c = 2`,
`c = 1 + 3ω`, and `c = (1 - ω) * π` for every primary prime `π`. -/
def IsRamifiedCubicConductor (c : O) : Prop :=
  c ≠ 0 ∧
  (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧
  ((1 - ω) ∣ c ∨ (¬ (1 - ω) ^ 3 ∣ c - 1 ∧ ¬ (1 - ω) ^ 3 ∣ c + 1))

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

private lemma one_sub_ω_cube_dvd_cube_sub_one {x : O} (h : (1 - ω) ∣ x - 1) :
    (1 - ω) ^ 3 ∣ x ^ 3 - 1 := by
  obtain ⟨t, ht⟩ := h
  have hx : x = 1 + (1 - ω) * t := by linear_combination ht
  have h3 : (1 - ω) ^ 2 ∣ (3 : O) := by
    refine ⟨-ω ^ 2, ?_⟩
    have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
    rw [hsq]
    linear_combination -3 * ω_cube
  obtain ⟨u, hu⟩ := h3
  refine ⟨t * (u + u * (1 - ω) * t + t ^ 2), ?_⟩
  rw [hx]
  linear_combination (1 - ω) * t * (1 + (1 - ω) * t) * hu

private lemma one_sub_ω_cube_dvd_cube_add_one {x : O} (h : (1 - ω) ∣ x + 1) :
    (1 - ω) ^ 3 ∣ x ^ 3 + 1 := by
  have hneg : (1 - ω) ∣ (-x) - 1 := by
    rw [show (-x) - 1 = -(x + 1) by ring]
    exact dvd_neg.mpr h
  have h1 := one_sub_ω_cube_dvd_cube_sub_one hneg
  rw [show (-x) ^ 3 - 1 = -(x ^ 3 + 1) by ring] at h1
  exact dvd_neg.mp h1

/-- Any `c` with `IsRamifiedCubicConductor c` is not a cube in `O`. -/
theorem not_isCube_of_isRamifiedCubicConductor {c : O} (hc : IsRamifiedCubicConductor c) :
    ¬ ∃ x : O, x ^ 3 = c := by
  rintro ⟨x, rfl⟩
  rcases hc.2.2 with hω | ⟨h1, h2⟩
  · have hωx : (1 - ω) ∣ x := prime_one_sub_ω.dvd_of_dvd_pow hω
    have hsq : (1 - ω) ^ 2 ∣ x ^ 3 := dvd_trans (pow_dvd_pow (1 - ω) (by norm_num : 2 ≤ 3))
      (pow_dvd_pow_of_dvd hωx 3)
    exact hc.2.1 (1 - ω) prime_one_sub_ω hω hsq
  · rcases one_sub_ω_mod_three_cases x with hx0 | hx1 | hx2
    · have hωc : (1 - ω) ∣ x ^ 3 := dvd_pow hx0 (by norm_num)
      have hsq : (1 - ω) ^ 2 ∣ x ^ 3 := dvd_trans (pow_dvd_pow (1 - ω) (by norm_num : 2 ≤ 3))
        (pow_dvd_pow_of_dvd hx0 3)
      exact hc.2.1 (1 - ω) prime_one_sub_ω hωc hsq
    · exact h1 (one_sub_ω_cube_dvd_cube_sub_one hx1)
    · exact h2 (one_sub_ω_cube_dvd_cube_add_one hx2)

/-- The cubic Kummer polynomial `X ^ 3 - C (c : K) : K[X]`. -/
def cubicPoly (c : O) : K[X] := X ^ 3 - C (c : K)

lemma cubicPoly_monic (c : O) : (cubicPoly c).Monic := by
  unfold cubicPoly
  exact monic_X_pow_sub_C (c : K) (by norm_num)

lemma cubicPoly_natDegree (c : O) : (cubicPoly c).natDegree = 3 := by
  unfold cubicPoly
  exact natDegree_X_pow_sub_C

lemma cubicPoly_ne_zero (c : O) : cubicPoly c ≠ 0 :=
  (cubicPoly_monic c).ne_zero

/-- A monic cubic polynomial `X^3 - C a` over a field `F` with no root in `F` is irreducible. -/
lemma irreducible_X_cube_sub_C_of_no_root {F : Type*} [Field F] {a : F}
    (hno : ∀ r : F, r ^ 3 ≠ a) : Irreducible (X ^ 3 - C a : F[X]) := by
  set f : F[X] := X ^ 3 - C a
  have hdeg : f.natDegree = 3 := natDegree_X_pow_sub_C
  have hne : f ≠ 0 := (monic_X_pow_sub_C a (by norm_num)).ne_zero
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => hne (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hne (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 3 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp_deg : p.natDegree = 0
  · left
    rw [eq_C_of_natDegree_eq_zero hp_deg]
    refine isUnit_C.mpr (Ne.isUnit fun h0 => ?_)
    exact hp0 (by rw [eq_C_of_natDegree_eq_zero hp_deg, h0, map_zero])
  by_cases hq_deg : q.natDegree = 0
  · right
    rw [eq_C_of_natDegree_eq_zero hq_deg]
    refine isUnit_C.mpr (Ne.isUnit fun h0 => ?_)
    exact hq0 (by rw [eq_C_of_natDegree_eq_zero hq_deg, h0, map_zero])
  exfalso
  have hdeg1 : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
  have has_root : ∀ g : F[X], g ∣ f → g.natDegree = 1 → False := by
    intro g hgf hg1
    have hg0 : g ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hg1; omega
    have hdg : g.degree = 1 := by rw [degree_eq_natDegree hg0, hg1]; rfl
    obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hdg
    obtain ⟨h, hh⟩ := hgf
    have hfr : f.eval r = 0 := by rw [hh, eval_mul, hr, zero_mul]
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hfr
    exact hno r hfr
  rcases hdeg1 with hp1 | hq1
  · exact has_root p ⟨q, hpq⟩ hp1
  · exact has_root q ⟨p, by rw [mul_comm, ← hpq]⟩ hq1

/-- `cubicPoly c` is irreducible over `K = ℚ(ω)` whenever `IsRamifiedCubicConductor c`. -/
theorem irreducible_cubicPoly {c : O} (hc : IsRamifiedCubicConductor c) :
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
  exact not_isCube_of_isRamifiedCubicConductor hc ⟨x, hx3⟩

/-- The cubic Kummer number field `L = ℚ(ω, c^{1/3}) = AdjoinRoot (X^3 - C (c : K))`. -/
def CubicKummerField (c : O) (_hc : IsRamifiedCubicConductor c) : Type :=
  AdjoinRoot (cubicPoly c)

section KummerFieldInstances

variable (c : O) (hc : IsRamifiedCubicConductor c)

instance instFieldCubicKummerField : Field (CubicKummerField c hc) :=
  let : Fact (Irreducible (cubicPoly c)) := ⟨irreducible_cubicPoly hc⟩
  inferInstanceAs (Field (AdjoinRoot (cubicPoly c)))

instance instAlgebraKCubicKummerField : Algebra K (CubicKummerField c hc) :=
  inferInstanceAs (Algebra K (AdjoinRoot (cubicPoly c)))

instance instCharZeroCubicKummerField : CharZero (CubicKummerField c hc) :=
  charZero_of_injective_algebraMap (algebraMap K (CubicKummerField c hc)).injective

instance instIsScalarTowerQKCubicKummerField :
    IsScalarTower ℚ K (CubicKummerField c hc) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (CubicKummerField c hc))
      ((algebraMap K (CubicKummerField c hc)).comp (algebraMap ℚ K))) q

/-- Power basis `1, α, α²` of `CubicKummerField c hc` over `K`. -/
def kummerPowerBasis : PowerBasis K (CubicKummerField c hc) :=
  AdjoinRoot.powerBasis (cubicPoly_ne_zero c)

lemma kummerPowerBasis_dim : (kummerPowerBasis c hc).dim = 3 := by
  simp [kummerPowerBasis, AdjoinRoot.powerBasis_dim, cubicPoly_natDegree]

instance instFiniteDimensionalKCubicKummerField :
    FiniteDimensional K (CubicKummerField c hc) :=
  (kummerPowerBasis c hc).finite

instance instNumberFieldCubicKummerField : NumberField (CubicKummerField c hc) where
  to_charZero := instCharZeroCubicKummerField c hc
  to_finiteDimensional := Module.Finite.trans K (CubicKummerField c hc)

lemma finrank_K_cubicKummerField : Module.finrank K (CubicKummerField c hc) = 3 := by
  rw [(kummerPowerBasis c hc).finrank, kummerPowerBasis_dim]

lemma finrank_rat_cubicKummerField : Module.finrank ℚ (CubicKummerField c hc) = 6 := by
  have hK : Module.finrank ℚ K = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [hfr, Nat.totient_prime Nat.prime_three]
  rw [← Module.finrank_mul_finrank ℚ K (CubicKummerField c hc), hK,
    finrank_K_cubicKummerField c hc]

lemma finrank_O_ringOfIntegers_cubicKummerField :
    Module.finrank O (𝓞 (CubicKummerField c hc)) = 3 := by
  have hfin : Module.Finite O (𝓞 (CubicKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (CubicKummerField c hc))
  have hfree : Module.Free O (𝓞 (CubicKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  have h6 : Module.finrank ℤ (𝓞 (CubicKummerField c hc)) = 6 := by
    rw [NumberField.RingOfIntegers.rank, finrank_rat_cubicKummerField c hc]
  have hmul : Module.finrank ℤ O * Module.finrank O (𝓞 (CubicKummerField c hc)) =
      Module.finrank ℤ (𝓞 (CubicKummerField c hc)) :=
    Module.finrank_mul_finrank ℤ O (𝓞 (CubicKummerField c hc))
  rw [h2, h6] at hmul
  omega

/-- The root `α = c^{1/3}` in `CubicKummerField c hc`. -/
def kummerRootL : CubicKummerField c hc := AdjoinRoot.root (cubicPoly c)

lemma kummerRootL_cube : kummerRootL c hc ^ 3 = algebraMap K (CubicKummerField c hc) (c : K) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (cubicPoly c)) (AdjoinRoot.root (cubicPoly c))
      (X ^ 3 - C (c : K)) = 0 := AdjoinRoot.eval₂_root (cubicPoly c)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `α = c^{1/3}` as an element of the ring of integers `𝓞 (CubicKummerField c hc)`. -/
def kummerRoot : 𝓞 (CubicKummerField c hc) :=
  ⟨kummerRootL c hc, by
    have hint_O : IsIntegral O (kummerRootL c hc) := by
      refine ⟨X ^ 3 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact kummerRootL_cube c hc
    exact isIntegral_trans (A := O) (kummerRootL c hc) hint_O⟩

lemma kummerRoot_coe : (kummerRoot c hc : CubicKummerField c hc) = kummerRootL c hc := rfl

lemma kummerRoot_cube :
    kummerRoot c hc ^ 3 = algebraMap O (𝓞 (CubicKummerField c hc)) c := by
  apply Subtype.ext
  change kummerRootL c hc ^ 3 = algebraMap K (CubicKummerField c hc) (c : K)
  exact kummerRootL_cube c hc

/-! ### Section 2: Trace conductor `(3 * c) * x ∈ O[α]` -/

private def kummerBasis : Module.Basis (Fin 3) K (CubicKummerField c hc) :=
  (kummerPowerBasis c hc).basis.reindex (finCongr (kummerPowerBasis_dim c hc))

private lemma kummerBasis_apply (i : Fin 3) :
    kummerBasis c hc i = kummerRootL c hc ^ (i : ℕ) := by
  rw [kummerBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

private lemma kummerBasis_zero : kummerBasis c hc 0 = 1 := by
  rw [kummerBasis_apply]; simp

private lemma kummerBasis_one : kummerBasis c hc 1 = kummerRootL c hc := by
  rw [kummerBasis_apply]; simp

private lemma kummerBasis_two : kummerBasis c hc 2 = kummerRootL c hc ^ 2 := by
  rw [kummerBasis_apply]; rfl

private lemma trace_kummerRootL_pow :
    Algebra.trace K (CubicKummerField c hc) 1 = 3 ∧
    Algebra.trace K (CubicKummerField c hc) (kummerRootL c hc) = 0 ∧
    Algebra.trace K (CubicKummerField c hc) (kummerRootL c hc ^ 2) = 0 := by
  let b := kummerBasis c hc
  have h1 : Algebra.trace K (CubicKummerField c hc) 1 = 3 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have hdiag : ∀ i : Fin 3, Algebra.leftMulMatrix b 1 i i = 1 := fun i => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, b.repr_self, Finsupp.single_eq_same]
    simp only [Matrix.diag_apply, hdiag, Fin.sum_univ_three]
    norm_num
  have hα : Algebra.trace K (CubicKummerField c hc) (kummerRootL c hc) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (kummerRootL c hc) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 0 = 1 from kummerBasis_zero c hc, mul_one,
        show kummerRootL c hc = b 1 from (kummerBasis_one c hc).symm, b.repr_self]
      simp
    have h1' : Algebra.leftMulMatrix b (kummerRootL c hc) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 1 = kummerRootL c hc from kummerBasis_one c hc,
        ← sq, show kummerRootL c hc ^ 2 = b 2 from (kummerBasis_two c hc).symm, b.repr_self]
      simp
    have h2 : Algebra.leftMulMatrix b (kummerRootL c hc) 2 2 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul,
        show b 2 = kummerRootL c hc ^ 2 from kummerBasis_two c hc, ← pow_succ',
        kummerRootL_cube c hc,
        show algebraMap K (CubicKummerField c hc) (c : K) = (c : K) • b 0 by
          rw [show b 0 = 1 from kummerBasis_zero c hc, Algebra.smul_def, mul_one],
        map_smul, b.repr_self]
      simp
    simp only [Matrix.diag_apply, Fin.sum_univ_three, h0, h1', h2, add_zero]
  have hα2 : Algebra.trace K (CubicKummerField c hc) (kummerRootL c hc ^ 2) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (kummerRootL c hc ^ 2) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 0 = 1 from kummerBasis_zero c hc, mul_one,
        show kummerRootL c hc ^ 2 = b 2 from (kummerBasis_two c hc).symm, b.repr_self]
      simp
    have h1' : Algebra.leftMulMatrix b (kummerRootL c hc ^ 2) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 1 = kummerRootL c hc from kummerBasis_one c hc,
        ← pow_succ, kummerRootL_cube c hc,
        show algebraMap K (CubicKummerField c hc) (c : K) = (c : K) • b 0 by
          rw [show b 0 = 1 from kummerBasis_zero c hc, Algebra.smul_def, mul_one],
        map_smul, b.repr_self]
      simp
    have h2 : Algebra.leftMulMatrix b (kummerRootL c hc ^ 2) 2 2 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul,
        show b 2 = kummerRootL c hc ^ 2 from kummerBasis_two c hc,
        show kummerRootL c hc ^ 2 * kummerRootL c hc ^ 2 =
          kummerRootL c hc ^ 3 * kummerRootL c hc by ring,
        kummerRootL_cube c hc,
        show algebraMap K (CubicKummerField c hc) (c : K) * kummerRootL c hc = (c : K) • b 1 by
          rw [show b 1 = kummerRootL c hc from kummerBasis_one c hc, Algebra.smul_def],
        map_smul, b.repr_self]
      simp
    simp only [Matrix.diag_apply, Fin.sum_univ_three, h0, h1', h2, add_zero]
  exact ⟨h1, hα, hα2⟩

/-- **Trace conductor**: for every `x ∈ 𝓞 (CubicKummerField c hc)`, `(3 * c) * x` lies in `O[α]`,
with unique coordinates `b₀, b₁, b₂ : O`. -/
theorem three_mul_c_mul_mem_adjoin (x : 𝓞 (CubicKummerField c hc)) :
    ∃ b₀ b₁ b₂ : O,
      algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) * x =
        algebraMap O (𝓞 (CubicKummerField c hc)) b₀ +
        algebraMap O (𝓞 (CubicKummerField c hc)) b₁ * kummerRoot c hc +
        algebraMap O (𝓞 (CubicKummerField c hc)) b₂ * kummerRoot c hc ^ 2 := by
  let b := kummerBasis c hc
  set a₀ : K := b.repr (x : CubicKummerField c hc) 0
  set a₁ : K := b.repr (x : CubicKummerField c hc) 1
  set a₂ : K := b.repr (x : CubicKummerField c hc) 2
  have hx_eq : (x : CubicKummerField c hc) =
      algebraMap K (CubicKummerField c hc) a₀ +
      algebraMap K (CubicKummerField c hc) a₁ * kummerRootL c hc +
      algebraMap K (CubicKummerField c hc) a₂ * kummerRootL c hc ^ 2 := by
    have hsum := (b.sum_repr (x : CubicKummerField c hc)).symm
    rw [Fin.sum_univ_three, show b 0 = 1 from kummerBasis_zero c hc,
      show b 1 = kummerRootL c hc from kummerBasis_one c hc,
      show b 2 = kummerRootL c hc ^ 2 from kummerBasis_two c hc] at hsum
    simpa [a₀, a₁, a₂, Algebra.smul_def, mul_one, add_assoc] using hsum
  obtain ⟨htr1, htrα, htrα2⟩ := trace_kummerRootL_pow c hc
  have htr_x : Algebra.trace K (CubicKummerField c hc) (x : CubicKummerField c hc) = 3 * a₀ := by
    rw [hx_eq, map_add, map_add]
    have h0 : Algebra.trace K (CubicKummerField c hc) (algebraMap K _ a₀) = 3 * a₀ := by
      rw [← mul_one (algebraMap K _ a₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul, mul_comm]
    have h1 : Algebra.trace K (CubicKummerField c hc)
        (algebraMap K _ a₁ * kummerRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h2 : Algebra.trace K (CubicKummerField c hc)
        (algebraMap K _ a₂ * kummerRootL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  have htr_α2x : Algebra.trace K (CubicKummerField c hc)
      ((kummerRoot c hc ^ 2 * x : 𝓞 (CubicKummerField c hc)) : CubicKummerField c hc) =
      3 * (c : K) * a₁ := by
    have hmul : ((kummerRoot c hc ^ 2 * x : 𝓞 (CubicKummerField c hc)) : CubicKummerField c hc) =
        algebraMap K _ a₀ * kummerRootL c hc ^ 2 +
        algebraMap K _ (a₁ * (c : K)) +
        algebraMap K _ (a₂ * (c : K)) * kummerRootL c hc := by
      change kummerRootL c hc ^ 2 * (x : CubicKummerField c hc) = _
      rw [hx_eq, map_mul, map_mul]
      have hc3 := kummerRootL_cube c hc
      linear_combination algebraMap K (CubicKummerField c hc) a₁ * hc3 +
        algebraMap K (CubicKummerField c hc) a₂ * kummerRootL c hc * hc3
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (CubicKummerField c hc)
        (algebraMap K _ a₀ * kummerRootL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    have h1 : Algebra.trace K (CubicKummerField c hc) (algebraMap K _ (a₁ * (c : K))) =
        3 * (c : K) * a₁ := by
      rw [← mul_one (algebraMap K _ (a₁ * (c : K))), ← Algebra.smul_def, map_smul, htr1,
        smul_eq_mul]
      ring
    have h2 : Algebra.trace K (CubicKummerField c hc)
        (algebraMap K _ (a₂ * (c : K)) * kummerRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, h2, zero_add, add_zero]
  have htr_αx : Algebra.trace K (CubicKummerField c hc)
      ((kummerRoot c hc * x : 𝓞 (CubicKummerField c hc)) : CubicKummerField c hc) =
      3 * (c : K) * a₂ := by
    have hmul : ((kummerRoot c hc * x : 𝓞 (CubicKummerField c hc)) : CubicKummerField c hc) =
        algebraMap K _ a₀ * kummerRootL c hc +
        algebraMap K _ a₁ * kummerRootL c hc ^ 2 +
        algebraMap K _ (a₂ * (c : K)) := by
      change kummerRootL c hc * (x : CubicKummerField c hc) = _
      rw [hx_eq, map_mul]
      have hc3 := kummerRootL_cube c hc
      linear_combination algebraMap K (CubicKummerField c hc) a₂ * hc3
    rw [hmul, map_add, map_add]
    have h0 : Algebra.trace K (CubicKummerField c hc)
        (algebraMap K _ a₀ * kummerRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h1 : Algebra.trace K (CubicKummerField c hc)
        (algebraMap K _ a₁ * kummerRootL c hc ^ 2) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα2, smul_zero]
    have h2 : Algebra.trace K (CubicKummerField c hc) (algebraMap K _ (a₂ * (c : K))) =
        3 * (c : K) * a₂ := by
      rw [← mul_one (algebraMap K _ (a₂ * (c : K))), ← Algebra.smul_def, map_smul, htr1,
        smul_eq_mul]
      ring
    rw [h0, h1, h2, zero_add, zero_add]
  have hint0 : IsIntegral ℤ (3 * a₀) := by
    rw [← htr_x]; exact isIntegral_trace x.2
  have hint1 : IsIntegral ℤ (3 * (c : K) * a₁) := by
    rw [← htr_α2x]; exact isIntegral_trace (kummerRoot c hc ^ 2 * x).2
  have hint2 : IsIntegral ℤ (3 * (c : K) * a₂) := by
    rw [← htr_αx]; exact isIntegral_trace (kummerRoot c hc * x).2
  refine ⟨c * ⟨3 * a₀, hint0⟩, ⟨3 * (c : K) * a₁, hint1⟩, ⟨3 * (c : K) * a₂, hint2⟩, ?_⟩
  apply Subtype.ext
  change algebraMap K (CubicKummerField c hc) ((3 * c : O) : K) * (x : CubicKummerField c hc) =
    algebraMap K (CubicKummerField c hc) ((c * ⟨3 * a₀, hint0⟩ : O) : K) +
    algebraMap K (CubicKummerField c hc) (3 * (c : K) * a₁) * kummerRootL c hc +
    algebraMap K (CubicKummerField c hc) (3 * (c : K) * a₂) * kummerRootL c hc ^ 2
  have h3c : ((3 * c : O) : K) = 3 * (c : K) := by
    change ((3 : O) : K) * (c : K) = 3 * (c : K)
    rw [show ((3 : O) : K) = 3 from rfl]
  have hc0 : ((c * ⟨3 * a₀, hint0⟩ : O) : K) = (c : K) * (3 * a₀) := rfl
  rw [hx_eq, h3c, hc0]
  simp only [map_mul, map_ofNat]
  ring

lemma adjoin_coords_unique {b₀ b₁ b₂ d₀ d₁ d₂ : O}
    (h : algebraMap O (𝓞 (CubicKummerField c hc)) b₀ +
        algebraMap O (𝓞 (CubicKummerField c hc)) b₁ * kummerRoot c hc +
        algebraMap O (𝓞 (CubicKummerField c hc)) b₂ * kummerRoot c hc ^ 2 =
      algebraMap O (𝓞 (CubicKummerField c hc)) d₀ +
        algebraMap O (𝓞 (CubicKummerField c hc)) d₁ * kummerRoot c hc +
        algebraMap O (𝓞 (CubicKummerField c hc)) d₂ * kummerRoot c hc ^ 2) :
    b₀ = d₀ ∧ b₁ = d₁ ∧ b₂ = d₂ := by
  let b := kummerBasis c hc
  have hL : (b₀ : K) • b 0 + (b₁ : K) • b 1 + (b₂ : K) • b 2 =
      (d₀ : K) • b 0 + (d₁ : K) • b 1 + (d₂ : K) • b 2 := by
    have h' := congrArg (Subtype.val : 𝓞 (CubicKummerField c hc) → CubicKummerField c hc) h
    change algebraMap K (CubicKummerField c hc) (b₀ : K) +
        algebraMap K (CubicKummerField c hc) (b₁ : K) * kummerRootL c hc +
        algebraMap K (CubicKummerField c hc) (b₂ : K) * kummerRootL c hc ^ 2 =
      algebraMap K (CubicKummerField c hc) (d₀ : K) +
        algebraMap K (CubicKummerField c hc) (d₁ : K) * kummerRootL c hc +
        algebraMap K (CubicKummerField c hc) (d₂ : K) * kummerRootL c hc ^ 2 at h'
    simp only [show b 0 = 1 from kummerBasis_zero c hc,
      show b 1 = kummerRootL c hc from kummerBasis_one c hc,
      show b 2 = kummerRootL c hc ^ 2 from kummerBasis_two c hc, Algebra.smul_def, mul_one]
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

end KummerFieldInstances

/-! ### Section 3: Squared cubic Hecke character `cubicHeckeCharSq` & local character values -/

/-- The squared cubic Hecke character `χ_c²` of modulus `Ideal.span {9 * c}`. -/
def cubicHeckeCharSq (c : O) (hc : c ≠ 0) : Character where
  modulus := (cubicHeckeChar c hc).modulus
  modulus_ne_bot := (cubicHeckeChar c hc).modulus_ne_bot
  residue := (cubicHeckeChar c hc).residue ^ 2
  unit_trivial u := by
    rw [MulChar.pow_apply' _ (by norm_num), (cubicHeckeChar c hc).unit_trivial u, one_pow]
  period := (cubicHeckeChar c hc).period
  period_pos := (cubicHeckeChar c hc).period_pos
  period_mem := (cubicHeckeChar c hc).period_mem

lemma idealChar_cubicHeckeCharSq_span_primPrime (c : O) (hc : c ≠ 0) {q : O}
    (hq : IsPrimaryPrime q) :
    idealChar (cubicHeckeCharSq c hc) (Ideal.span ({q} : Set O)) = cubicRes c q ^ 2 := by
  rw [idealChar_span_singleton _ hq.1.ne_zero]
  change ((cubicHeckeChar c hc).residue ^ 2) (Ideal.Quotient.mk _ q) = cubicRes c q ^ 2
  rw [MulChar.pow_apply' _ (by norm_num)]
  have h1 := elementCoeff_cubicHeckeChar_primPrime c hc hq
  change (cubicHeckeChar c hc).residue (Ideal.Quotient.mk _ q) = cubicRes c q at h1
  rw [h1]

lemma idealChar_cubicHeckeChar_eq_zero_of_dvd {c q : O} (hc : c ≠ 0)
    (hq : Prime q) (hdvd : q ∣ 3 * c) :
    idealChar (cubicHeckeChar c hc) (Ideal.span ({q} : Set O)) = 0 ∧
    idealChar (cubicHeckeCharSq c hc) (Ideal.span ({q} : Set O)) = 0 := by
  have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({9 * c} : Set O)) q) := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : (9 * c : O) ∣ q * β - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        map_one, hy, sub_self]
    have hq9c : q ∣ 9 * c := dvd_trans hdvd ⟨3, by ring⟩
    have hq1 : q ∣ (1 : O) := by
      have := dvd_sub (dvd_mul_right q β) (dvd_trans hq9c hsub)
      simpa using this
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  have h1 : idealChar (cubicHeckeChar c hc) (Ideal.span ({q} : Set O)) = 0 := by
    rw [idealChar_span_singleton _ hq.ne_zero]
    exact MulChar.map_nonunit _ hnu
  have h2 : idealChar (cubicHeckeCharSq c hc) (Ideal.span ({q} : Set O)) = 0 := by
    rw [idealChar_span_singleton _ hq.ne_zero]
    exact MulChar.map_nonunit _ hnu
  exact ⟨h1, h2⟩

/-! ### Section 4: Prime-of-`K` fiber Euler-product factorization engine -/

section PrimeOfKFibers

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

private lemma algebraMap_O_OL_injective (L : Type*) [Field L] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap O (𝓞 L)) := by
  intro a b hab
  have h1 : algebraMap K L (a : K) = algebraMap K L (b : K) :=
    congrArg (Subtype.val : 𝓞 L → L) hab
  exact Subtype.ext ((algebraMap K L).injective h1)

/-- The unique nonzero prime ideal of `O = 𝓞 K` lying under `w : HeightOneSpectrum (𝓞 L)`. -/
def primeUnderK (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum O where
  asIdeal := w.asIdeal.under O
  isPrime := Ideal.IsPrime.under O w.asIdeal
  ne_bot := by
    intro hbot
    have hbotL : w.asIdeal = ⊥ :=
      Ideal.eq_bot_of_under_eq_bot (R := O) hbot
    exact w.ne_bot hbotL

omit [NumberField L] in
lemma primeUnderK_liesOver (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.LiesOver (primeUnderK L w).asIdeal :=
  ⟨rfl⟩

omit [NumberField L] in
lemma primeUnderK_eq_iff_liesOver (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum O) :
    primeUnderK L w = v ↔ w.asIdeal.LiesOver v.asIdeal := by
  constructor
  · rintro rfl; exact primeUnderK_liesOver L w
  · intro hlo; exact HeightOneSpectrum.ext hlo.over.symm

lemma finite_fiber_primeUnderK (v : HeightOneSpectrum O) :
    Finite {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v} := by
  have hfin_mod : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
  have hfin : (v.asIdeal.primesOver (𝓞 L)).Finite :=
    QuasiFinite.finite_primesOver v.asIdeal
  let : Finite (v.asIdeal.primesOver (𝓞 L)) := hfin.to_subtype
  refine Finite.of_injective
    (fun w : {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v} =>
      (⟨w.1.asIdeal, ⟨w.1.isPrime, (primeUnderK_eq_iff_liesOver L w.1 v).mp w.2⟩⟩ :
        v.asIdeal.primesOver (𝓞 L))) ?_
  intro a b hab
  apply Subtype.ext
  exact HeightOneSpectrum.ext (congrArg Subtype.val hab)

/-- Equiv between `{w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v}` and
`v.asIdeal.primesOver (𝓞 L)`. -/
def fiberEquivPrimesOver (v : HeightOneSpectrum O) :
    {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v} ≃ v.asIdeal.primesOver (𝓞 L) where
  toFun w := ⟨w.1.asIdeal, ⟨w.1.isPrime, (primeUnderK_eq_iff_liesOver L w.1 v).mp w.2⟩⟩
  invFun P :=
    have hne : P.1 ≠ ⊥ := fun h0 => v.ne_bot (by
      have := P.2.2.over
      rw [h0, Ideal.under_def, Ideal.comap_bot_of_injective (algebraMap O (𝓞 L))
        (algebraMap_O_OL_injective L)] at this
      exact this)
    ⟨⟨P.1, P.2.1, hne⟩, (primeUnderK_eq_iff_liesOver L ⟨P.1, P.2.1, hne⟩ v).mpr P.2.2⟩
  left_inv w := by apply Subtype.ext; exact HeightOneSpectrum.ext rfl
  right_inv P := Subtype.ext rfl

/-- Grouping the Euler product of `NumberField.dedekindZeta L` by primes `v` of `O = 𝓞 K`. -/
theorem hasProd_dedekindZeta_by_primeOfK {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum O =>
      have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
      let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
        Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
      ∏ P : v.asIdeal.primesOver (𝓞 L), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta L s) := by
  let Lf : HeightOneSpectrum (𝓞 L) → ℂ := fun w =>
    -Complex.log (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))
  have hsum_w : Summable (fun w : HeightOneSpectrum (𝓞 L) => absNormCpow L s w.asIdeal) :=
    (summable_norm_absNormCpow L hs).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hsumL : Summable Lf := by
    refine hsum_w.clog_one_sub.neg.congr fun w => ?_
    simp [Lf, absNormCpow, w.ne_bot]
  let eSig : Sigma (fun v : HeightOneSpectrum O =>
      {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v}) ≃ HeightOneSpectrum (𝓞 L) :=
    Equiv.sigmaFiberEquiv (primeUnderK L)
  have hsig : HasSum (fun q : Sigma (fun v : HeightOneSpectrum O =>
      {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v}) => Lf q.2.1)
      (∑' w : HeightOneSpectrum (𝓞 L), Lf w) :=
    eSig.hasSum_iff.mpr hsumL.hasSum
  let fibSum : HeightOneSpectrum O → ℂ := fun v =>
    have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
    let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
    ∑ P : v.asIdeal.primesOver (𝓞 L), -Complex.log (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))
  have hfib : ∀ v : HeightOneSpectrum O,
      HasSum (fun w : {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v} => Lf w.1)
        (fibSum v) := by
    intro v
    have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
    let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
    let : Fintype {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v} :=
      Fintype.ofEquiv (v.asIdeal.primesOver (𝓞 L)) (fiberEquivPrimesOver L v).symm
    have hsum_eq :
        (∑ w : {w : HeightOneSpectrum (𝓞 L) // primeUnderK L w = v}, Lf w.1) = fibSum v := by
      refine Fintype.sum_equiv (fiberEquivPrimesOver L v) _ _ fun w => rfl
    rw [← hsum_eq]
    exact hasSum_fintype _
  have hsumP : HasSum fibSum (∑' w : HeightOneSpectrum (𝓞 L), Lf w) :=
    hsig.sigma hfib
  have hexp := hsumP.cexp
  rw [exp_tsum_dedekindZeta L hs] at hexp
  refine hexp.congr_fun fun v => ?_
  dsimp only [Function.comp_apply, fibSum]
  have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
  let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
    Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun P _ => ?_
  let w := (fiberEquivPrimesOver L v).symm P
  have hwP : w.1.asIdeal = P.1 := rfl
  have hn1 : 1 < Ideal.absNorm P.1 := hwP ▸ one_lt_absNorm_of_heightOne L w.1
  have hlt1 : ‖(Ideal.absNorm P.1 : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re,
      Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hn1) (by linarith))
  have hne : 1 - (Ideal.absNorm P.1 : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h1 : (Ideal.absNorm P.1 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  simp only [Complex.exp_neg, Complex.exp_log hne]

private lemma hasProd_finset_prod_K {ι α : Type*} (S : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ S, HasProd (f i) (g i)) :
    HasProd (fun a => ∏ i ∈ S, f i a) (∏ i ∈ S, g i) := by
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact hasProd_one
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Prime-of-`K` local-to-global Euler-factor theorem**: if `chars : Fin deg → Character`
matches the `v`-local Euler factor of `dedekindZeta L` at every `v : HeightOneSpectrum O`
and `1 < s.re`, then `HasDedekindFactorization χ L` holds. -/
def hasDedekindFactorization_of_local_euler_over_K {χ : Character}
    (deg : ℕ) (chars : Fin deg → Character)
    (hmem : ∃ i : Fin deg, IsInducedBy χ (chars i))
    (hloc : ∀ (v : HeightOneSpectrum O) (s : ℂ), 1 < s.re →
      have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
      let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
        Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
      (∏ P : v.asIdeal.primesOver (𝓞 L), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
        ∏ i : Fin deg,
          (1 - idealChar (chars i) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) :
    HasDedekindFactorization χ L where
  deg := deg
  chars := chars
  mem_chars := hmem
  euler_eq := fun s hs => by
    have hL := hasProd_dedekindZeta_by_primeOfK L hs
    have hR := hasProd_finset_prod_K Finset.univ
      (fun (i : Fin deg) (v : HeightOneSpectrum O) =>
        (1 - idealChar (chars i) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (fun i => LFunction (chars i) s)
      (fun i _ => hasProd_LFunction (chars i) hs)
    have hcongr : (fun v : HeightOneSpectrum O =>
        have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
        let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
          Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
        ∏ P : v.asIdeal.primesOver (𝓞 L), (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))⁻¹) =
        fun v : HeightOneSpectrum O =>
          ∏ i : Fin deg,
            (1 - idealChar (chars i) v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      ext v
      have : Module.Finite O (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ O (𝓞 L)
      let : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
        Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
      rw [Finset.prod_inv_distrib, hloc v s hs, Finset.prod_inv_distrib]
    rw [hcongr] at hL
    exact hL.unique hR

end PrimeOfKFibers

/-! ### Section 5: Local splitting & ramification at EVERY prime `v` of `O = ℤ[ω]` -/

section LocalSplitting

variable {c : O} (hc : IsRamifiedCubicConductor c)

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
private def valQ (Q I : Ideal (𝓞 (CubicKummerField c hc))) : ℕ :=
  (normalizedFactors I).count Q

private lemma valQ_mul {Q I J : Ideal (𝓞 (CubicKummerField c hc))} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    valQ hc Q (I * J) = valQ hc Q I + valQ hc Q J := by
  unfold valQ
  rw [normalizedFactors_mul hI hJ, Multiset.count_add]

private lemma valQ_pow {Q I : Ideal (𝓞 (CubicKummerField c hc))} (n : ℕ) :
    valQ hc Q (I ^ n) = n * valQ hc Q I := by
  unfold valQ
  rw [normalizedFactors_pow, Multiset.count_nsmul]

private lemma pow_dvd_iff_le_valQ {Q I : Ideal (𝓞 (CubicKummerField c hc))}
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

private lemma mem_pow_iff_le_valQ {Q : Ideal (𝓞 (CubicKummerField c hc))}
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) {x : 𝓞 (CubicKummerField c hc)} (hx : x ≠ 0) (k : ℕ) :
    x ∈ Q ^ k ↔ k ≤ valQ hc Q (Ideal.span ({x} : Set _)) := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  exact pow_dvd_iff_le_valQ hc hQp hQ0 (Ideal.span_singleton_eq_bot.not.mpr hx) k

private lemma valQ_map_not_dvd {q u : O} (hq : Prime q)
    {Q : Ideal (𝓞 (CubicKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) (hu : ¬ q ∣ u) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) u} : Set _)) = 0 := by
  have halg_inj := algebraMap_O_OL_injective (CubicKummerField c hc)
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (CubicKummerField c hc))) halg_inj] at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  have hu0 : algebraMap O (𝓞 (CubicKummerField c hc)) u ≠ 0 := by
    intro h0
    have : u = 0 := halg_inj (by rwa [map_zero])
    exact hu (by rw [this]; exact dvd_zero q)
  by_contra hne
  have hge1 : 1 ≤ valQ hc Q (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) u} : Set _)) :=
    Nat.pos_of_ne_zero hne
  have hmem : algebraMap O (𝓞 (CubicKummerField c hc)) u ∈ Q := by
    simpa [pow_one] using (mem_pow_iff_le_valQ hc hQp hQ0 hu0 1).mpr hge1
  have hu_mem : u ∈ Ideal.span ({q} : Set O) := by
    rw [hlo.over, Ideal.mem_comap]; exact hmem
  exact hu (Ideal.mem_span_singleton.mp hu_mem)

private lemma valQ_map_gen {q : O} (hq : Prime q)
    {Q : Ideal (𝓞 (CubicKummerField c hc))}
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) q} : Set _)) =
      Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_injective (CubicKummerField c hc)
  have hmap : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (CubicKummerField c hc))) =
      Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) q} : Set _) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hne : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (CubicKummerField c hc))) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact hq.ne_zero (halg_inj (by rwa [map_zero]))
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span ({q} : Set O)) Q hne
  rw [hmap] at h
  exact h.symm

/-- **Case 1 (Ramified primes `q ∣ 3 * c`)**: every prime `Q` above `(q)` has `3 ∣ e(Q/v)`. -/
private lemma three_dvd_ramificationIdx_of_dvd {q : O} (hq : Prime q) (hdvd : q ∣ 3 * c)
    {Q : Ideal (𝓞 (CubicKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    3 ∣ Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_injective (CubicKummerField c hc)
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (CubicKummerField c hc))) halg_inj] at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  by_cases hqc : q ∣ c
  · -- Simple divisor `q ∣ c`, `¬ q^2 ∣ c`: `3 * valQ(α) = valQ(c) = e`
    obtain ⟨u, hu⟩ := hqc
    have hqu : ¬ q ∣ u := fun h => hc.2.1 q hq ⟨u, hu⟩ (by
      obtain ⟨w, rfl⟩ := h; exact ⟨w, by rw [hu]; ring⟩)
    have hu0 : u ≠ 0 := fun h0 => hc.1 (by rw [hu, h0, mul_zero])
    have hα0 : kummerRoot c hc ≠ 0 := fun h0 => by
      have h1 := kummerRoot_cube c hc
      rw [h0, zero_pow (by norm_num)] at h1
      exact hc.1 (halg_inj (by rw [map_zero, h1]))
    have hc_span : Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) c} : Set _) =
        Ideal.span ({kummerRoot c hc} : Set _) ^ 3 := by
      rw [Ideal.span_singleton_pow, kummerRoot_cube]
    have hval1 : valQ hc Q (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) c} : Set _)) =
        3 * valQ hc Q (Ideal.span ({kummerRoot c hc} : Set _)) := by
      rw [hc_span, valQ_pow hc 3]
    have hval2 : valQ hc Q (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) c} : Set _)) =
        Q.ramificationIdx O := by
      have hceq : algebraMap O (𝓞 (CubicKummerField c hc)) c =
          algebraMap O (𝓞 (CubicKummerField c hc)) q *
          algebraMap O (𝓞 (CubicKummerField c hc)) u := by
        rw [← map_mul]; exact congrArg _ hu
      rw [hceq, ← Ideal.span_singleton_mul_span_singleton,
        valQ_mul hc
          (Ideal.span_singleton_eq_bot.not.mpr (fun h => hq.ne_zero (halg_inj (by rwa [map_zero]))))
          (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
        valQ_map_gen hc hq hlo, valQ_map_not_dvd hc hq hQp hlo hqu, add_zero]
    rw [← hval2, hval1]
    exact dvd_mul_right 3 _
  · -- `¬ q ∣ c`, so `q ∣ 3`, hence `Associated q (1 - ω)` and `¬ (1 - ω)^3 ∣ c ± 1`
    have hq3 : q ∣ (3 : O) := (hq.dvd_or_dvd hdvd).resolve_right hqc
    have hq3' : q ∣ (1 - ω) ^ 2 := by
      have : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
      rw [this]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hq3) ω
    have hqω_dvd : q ∣ 1 - ω := hq.dvd_of_dvd_pow hq3'
    have hqω : Associated q (1 - ω) := by
      obtain ⟨u, hu⟩ := hqω_dvd
      rcases prime_one_sub_ω.irreducible.isUnit_or_isUnit hu with hqu | huu
      · exact absurd hqu hq.not_isUnit
      · exact ⟨huu.unit, hu.symm⟩
    have hspan_eq : Ideal.span ({q} : Set O) = Ideal.span ({1 - ω} : Set O) :=
      Ideal.span_singleton_eq_span_singleton.mpr hqω
    have hloω : Q.LiesOver (Ideal.span ({1 - ω} : Set O)) := hspan_eq ▸ hlo
    have hnotωc : ¬ (1 - ω) ∣ c := fun h => hqc (hqω.dvd.trans h)
    have hnot3 : ¬ (1 - ω) ^ 3 ∣ c - 1 ∧ ¬ (1 - ω) ^ 3 ∣ c + 1 :=
      hc.2.2.resolve_left hnotωc
    -- Pick `s ∈ {1, -1}` with `(1 - ω) ∣ c - s`
    have hex_s : ∃ s : O, (s = 1 ∨ s = -1) ∧ (1 - ω) ∣ c - s ∧ ¬ (1 - ω) ^ 3 ∣ c - s := by
      rcases one_sub_ω_mod_three_cases c with h0 | h1 | h2
      · exact absurd h0 hnotωc
      · exact ⟨1, Or.inl rfl, h1, hnot3.1⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h2, by simpa using hnot3.2⟩
    obtain ⟨s, hs, h1s, h3s⟩ := hex_s
    -- Write `c - s = (1 - ω)^m * u` with `m ∈ {1, 2}` and `¬ (1 - ω) ∣ u`
    have hex_m : ∃ (m : ℕ) (u : O), (m = 1 ∨ m = 2) ∧ ¬ (1 - ω) ∣ u ∧
        c - s = (1 - ω) ^ m * u := by
      by_cases h2s : (1 - ω) ^ 2 ∣ c - s
      · obtain ⟨u, hu⟩ := h2s
        refine ⟨2, u, Or.inr rfl, fun h => h3s ?_, hu⟩
        obtain ⟨w, rfl⟩ := h
        exact ⟨w, by rw [hu]; ring⟩
      · obtain ⟨u, hu⟩ := h1s
        refine ⟨1, u, Or.inl rfl, fun h => h2s ?_, by simpa using hu⟩
        obtain ⟨w, rfl⟩ := h
        exact ⟨w, by rw [hu]; ring⟩
    obtain ⟨m, u, hm, hωu, hcs_eq⟩ := hex_m
    have hu0 : u ≠ 0 := fun h0 => hωu (by rw [h0]; exact dvd_zero _)
    have hcs0 : c - s ≠ 0 := fun h0 => h3s (by rw [h0]; exact dvd_zero _)
    set e := Q.ramificationIdx O
    have hval_cs : valQ hc Q (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) (c - s)} :
        Set _)) = m * e := by
      rw [hcs_eq, map_mul, map_pow, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow,
        valQ_mul hc
          (pow_ne_zero m (Ideal.span_singleton_eq_bot.not.mpr
            (fun h => prime_one_sub_ω.ne_zero (halg_inj (by rwa [map_zero])))))
          (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
        valQ_pow hc m,
        valQ_map_gen hc prime_one_sub_ω hloω,
        valQ_map_not_dvd hc prime_one_sub_ω hQp hloω hωu, add_zero]
    have hval_3 : valQ hc Q (Ideal.span ({(3 : 𝓞 (CubicKummerField c hc))} : Set _)) = 2 * e := by
      have h3eq : (3 : O) = (1 - ω) ^ 2 * (-ω ^ 2) := by
        have hsq : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_sq_add_ω_add_one
        rw [hsq]
        linear_combination -3 * ω_cube
      have hωu3 : ¬ (1 - ω) ∣ (-ω ^ 2 : O) := by
        intro hdvd
        have hN := N_dvd_of_dvd hdvd
        have hNω : N ω = 1 :=
          (isUnit_iff_N_eq_one ω).mp
            ⟨⟨ω, ω ^ 2, by rw [← pow_succ', ω_cube], by rw [← pow_succ, ω_cube]⟩, rfl⟩
        rw [N_one_sub_ω, N_neg, sq, N_mul, hNω] at hN
        norm_num at hN
      have hmap3 : (3 : 𝓞 (CubicKummerField c hc)) =
          algebraMap O (𝓞 (CubicKummerField c hc)) (3 : O) := (map_ofNat _ 3).symm
      rw [hmap3, h3eq, map_mul, map_pow, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow,
        valQ_mul hc
          (pow_ne_zero 2 (Ideal.span_singleton_eq_bot.not.mpr
            (fun h => prime_one_sub_ω.ne_zero (halg_inj (by rwa [map_zero])))))
          (Ideal.span_singleton_eq_bot.not.mpr (fun h => by
            have : (-ω ^ 2 : O) = 0 := halg_inj (by rwa [map_zero])
            exact hωu3 (by rw [this]; exact dvd_zero _))),
        valQ_pow hc 2,
        valQ_map_gen hc prime_one_sub_ω hloω,
        valQ_map_not_dvd hc prime_one_sub_ω hQp hloω hωu3, add_zero]
    set β : 𝓞 (CubicKummerField c hc) :=
      kummerRoot c hc - algebraMap O (𝓞 (CubicKummerField c hc)) s
    have hs3 : s ^ 3 = s := by rcases hs with rfl | rfl <;> norm_num
    have hβ_eq : β ^ 3 + 3 * algebraMap O (𝓞 (CubicKummerField c hc)) s * β ^ 2 +
        3 * algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) * β =
        algebraMap O (𝓞 (CubicKummerField c hc)) (c - s) := by
      have hα3 := kummerRoot_cube c hc
      have hs3L : algebraMap O (𝓞 (CubicKummerField c hc)) s ^ 3 =
          algebraMap O (𝓞 (CubicKummerField c hc)) s := by rw [← map_pow, hs3]
      simp only [β, map_sub, map_pow]
      linear_combination hα3 - hs3L
    have he_pos : 0 < e := by
      have : Module.Finite O (𝓞 (CubicKummerField c hc)) :=
        Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (CubicKummerField c hc))
      exact Q.ramificationIdx_pos O
    have hβ0 : β ≠ 0 := by
      intro h0
      rw [h0] at hβ_eq
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        add_zero] at hβ_eq
      exact hcs0 (halg_inj (by rw [map_zero, hβ_eq.symm]))
    -- Show `β ∈ Q`, hence `1 ≤ valQ(β)`
    have hβ_mem_Q : β ∈ Q := by
      have h3_mem : (3 : 𝓞 (CubicKummerField c hc)) ∈ Q := by
        have hge : 1 ≤ valQ hc Q (Ideal.span ({(3 : 𝓞 (CubicKummerField c hc))} : Set _)) := by
          rw [hval_3]; omega
        simpa [pow_one] using (mem_pow_iff_le_valQ hc hQp hQ0 (by norm_num) 1).mpr hge
      have hcs_mem : algebraMap O (𝓞 (CubicKummerField c hc)) (c - s) ∈ Q := by
        have hge : 1 ≤ valQ hc Q
            (Ideal.span ({algebraMap O (𝓞 (CubicKummerField c hc)) (c - s)} : Set _)) := by
          rw [hval_cs]; rcases hm with rfl | rfl <;> omega
        simpa [pow_one] using (mem_pow_iff_le_valQ hc hQp hQ0
          (fun h => hcs0 (halg_inj (by rwa [map_zero]))) 1).mpr hge
      have hβ3_mem : β ^ 3 ∈ Q := by
        have heq : β ^ 3 = algebraMap O (𝓞 (CubicKummerField c hc)) (c - s) -
            3 * (algebraMap O (𝓞 (CubicKummerField c hc)) s * β ^ 2 +
              algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) * β) := by
          linear_combination hβ_eq
        rw [heq]
        exact Q.sub_mem hcs_mem (Q.mul_mem_right _ h3_mem)
      exact hQp.mem_of_pow_mem 3 hβ3_mem
    have hval_β_pos : 1 ≤ valQ hc Q (Ideal.span ({β} : Set _)) :=
      (mem_pow_iff_le_valQ hc hQp hQ0 hβ0 1).mp (by simpa [pow_one] using hβ_mem_Q)
    -- Show `3 * s * β^2 + 3 * s^2 * β ∈ Q ^ (m * e + 1)`
    have hrest_mem : 3 * algebraMap O (𝓞 (CubicKummerField c hc)) s * β ^ 2 +
        3 * algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) * β ∈ Q ^ (m * e + 1) := by
      have h3_in : (3 : 𝓞 (CubicKummerField c hc)) ∈ Q ^ (2 * e) :=
        (mem_pow_iff_le_valQ hc hQp hQ0 (by norm_num) (2 * e)).mpr (by rw [hval_3])
      have h3β_in : (3 : 𝓞 (CubicKummerField c hc)) * β ∈ Q ^ (2 * e + 1) := by
        rw [pow_add, pow_one]
        exact Ideal.mul_mem_mul h3_in hβ_mem_Q
      have hle : Q ^ (2 * e + 1) ≤ Q ^ (m * e + 1) := Ideal.pow_le_pow_right (by
        rcases hm with rfl | rfl <;> omega)
      have hterm1 : 3 * algebraMap O (𝓞 (CubicKummerField c hc)) s * β ^ 2 ∈ Q ^ (m * e + 1) := by
        have : 3 * algebraMap O (𝓞 (CubicKummerField c hc)) s * β ^ 2 =
            (3 * β) * (algebraMap O (𝓞 (CubicKummerField c hc)) s * β) := by ring
        rw [this]
        exact (Q ^ (m * e + 1)).mul_mem_right _ (hle h3β_in)
      have hterm2 : 3 * algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) * β ∈
          Q ^ (m * e + 1) := by
        have : 3 * algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) * β =
            (3 * β) * algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) := by ring
        rw [this]
        exact (Q ^ (m * e + 1)).mul_mem_right _ (hle h3β_in)
      exact (Q ^ (m * e + 1)).add_mem hterm1 hterm2
    -- Deduce `β^3 ∈ Q ^ (m * e)` and `β^3 ∉ Q ^ (m * e + 1)`, so `3 * valQ(β) = m * e`
    have hcs_in : algebraMap O (𝓞 (CubicKummerField c hc)) (c - s) ∈ Q ^ (m * e) :=
      (mem_pow_iff_le_valQ hc hQp hQ0 (fun h => hcs0 (halg_inj (by rwa [map_zero]))) (m * e)).mpr
        (by rw [hval_cs])
    have hcs_notin : algebraMap O (𝓞 (CubicKummerField c hc)) (c - s) ∉ Q ^ (m * e + 1) := by
      intro hmem
      have hle := (mem_pow_iff_le_valQ hc hQp hQ0 (fun h => hcs0 (halg_inj (by rwa [map_zero])))
        (m * e + 1)).mp hmem
      omega
    have hβ3_in : β ^ 3 ∈ Q ^ (m * e) := by
      have heq : β ^ 3 = algebraMap O (𝓞 (CubicKummerField c hc)) (c - s) -
          (3 * algebraMap O (𝓞 (CubicKummerField c hc)) s * β ^ 2 +
            3 * algebraMap O (𝓞 (CubicKummerField c hc)) (s ^ 2) * β) := by
        linear_combination hβ_eq
      rw [heq]
      exact (Q ^ (m * e)).sub_mem hcs_in (Ideal.pow_le_pow_right (Nat.le_succ _) hrest_mem)
    have hβ3_notin : β ^ 3 ∉ Q ^ (m * e + 1) := by
      intro hmem
      apply hcs_notin
      rw [← hβ_eq, add_assoc]
      exact (Q ^ (m * e + 1)).add_mem hmem hrest_mem
    have hval_β3_eq : valQ hc Q (Ideal.span ({β ^ 3} : Set _)) = m * e := by
      have hge := (mem_pow_iff_le_valQ hc hQp hQ0 (pow_ne_zero 3 hβ0) (m * e)).mp hβ3_in
      have hlt : ¬ m * e + 1 ≤ valQ hc Q (Ideal.span ({β ^ 3} : Set _)) :=
        fun h => hβ3_notin ((mem_pow_iff_le_valQ hc hQp hQ0 (pow_ne_zero 3 hβ0) (m * e + 1)).mpr h)
      omega
    have hval_β3_eq' : 3 * valQ hc Q (Ideal.span ({β} : Set _)) = m * e := by
      rw [← valQ_pow hc 3, Ideal.span_singleton_pow]
      exact hval_β3_eq
    rcases hm with rfl | rfl <;> omega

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

private def kummerCoords (x : 𝓞 (CubicKummerField c hc)) : O × O × O :=
  let h := three_mul_c_mul_mem_adjoin c hc x
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

private lemma kummerCoords_spec (x : 𝓞 (CubicKummerField c hc)) :
    algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) * x =
      algebraMap O (𝓞 (CubicKummerField c hc)) (kummerCoords hc x).1 +
      algebraMap O (𝓞 (CubicKummerField c hc)) (kummerCoords hc x).2.1 * kummerRoot c hc +
      algebraMap O (𝓞 (CubicKummerField c hc)) (kummerCoords hc x).2.2 * kummerRoot c hc ^ 2 :=
  (three_mul_c_mul_mem_adjoin c hc x).choose_spec.choose_spec.choose_spec

private lemma kummerCoords_eq {x : 𝓞 (CubicKummerField c hc)} {b₀ b₁ b₂ : O}
    (h : algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) * x =
      algebraMap O (𝓞 (CubicKummerField c hc)) b₀ +
      algebraMap O (𝓞 (CubicKummerField c hc)) b₁ * kummerRoot c hc +
      algebraMap O (𝓞 (CubicKummerField c hc)) b₂ * kummerRoot c hc ^ 2) :
    kummerCoords hc x = (b₀, b₁, b₂) := by
  obtain ⟨h0, h1, h2⟩ := adjoin_coords_unique c hc ((kummerCoords_spec hc x).symm.trans h)
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Explicit ring hom `𝓞 (CubicKummerField c hc) →+* Res q` sending `α ↦ r` when `q ∤ 3 * c`
and `r^3 ≡ c (mod q)`. -/
private def splitHom {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    𝓞 (CubicKummerField c hc) →+* Res q :=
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
      have hmul : algebraMap O (𝓞 (CubicKummerField c hc)) ((3 * c) * d₀) +
          algebraMap O (𝓞 (CubicKummerField c hc)) ((3 * c) * d₁) * kummerRoot c hc +
          algebraMap O (𝓞 (CubicKummerField c hc)) ((3 * c) * d₂) * kummerRoot c hc ^ 2 =
          algebraMap O (𝓞 (CubicKummerField c hc)) (a₀ * b₀ + c * (a₁ * b₂ + a₂ * b₁)) +
          algebraMap O (𝓞 (CubicKummerField c hc)) (a₀ * b₁ + a₁ * b₀ + c * (a₂ * b₂)) *
            kummerRoot c hc +
          algebraMap O (𝓞 (CubicKummerField c hc)) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) *
            kummerRoot c hc ^ 2 := by
        have hL : algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) *
            (algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) * (x * y)) =
            (algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) * x) *
            (algebraMap O (𝓞 (CubicKummerField c hc)) (3 * c) * y) := by ring
        rw [kummerCoords_spec hc (x * y), kummerCoords_spec hc x, kummerCoords_spec hc y] at hL
        have hα3 := kummerRoot_cube c hc
        simp only [map_mul, map_add] at hL ⊢
        linear_combination hL +
          (algebraMap O _ a₁ * algebraMap O _ b₂ + algebraMap O _ a₂ * algebraMap O _ b₁ +
            algebraMap O _ a₂ * algebraMap O _ b₂ * kummerRoot c hc) * hα3
      obtain ⟨h0, h1, h2⟩ := adjoin_coords_unique c hc hmul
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
    splitHom hc hq hq3c hr3 (algebraMap O (𝓞 (CubicKummerField c hc)) a) = red q a := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  dsimp only [splitHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : kummerCoords hc (algebraMap O (𝓞 (CubicKummerField c hc)) a) = (3 * c * a, 0, 0) :=
    kummerCoords_eq hc (by simp [map_mul])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero]
  rw [map_mul (red q) (3 * c) a, ← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]

private lemma splitHom_kummerRoot {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    splitHom hc hq hq3c hr3 (kummerRoot c hc) = r := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have h3c_ne : red q (3 * c) ≠ 0 := fun h => hq3c (red_eq_zero_iff.mp h)
  dsimp only [splitHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkα : kummerCoords hc (kummerRoot c hc) = (0, 3 * c, 0) :=
    kummerCoords_eq hc (by simp)
  rw [hkα]
  simp only [map_zero, zero_add, zero_mul, add_zero]
  rw [← mul_assoc, inv_mul_cancel₀ h3c_ne, one_mul]

private lemma ker_splitHom_mem_primesOver {q : O} (hq : IsPrimaryPrime q) (hq3c : ¬ q ∣ 3 * c)
    {r : Res q} (hr3 : r ^ 3 = red q c) :
    RingHom.ker (splitHom hc hq hq3c hr3) ∈ (Ideal.span ({q} : Set O)).primesOver
      (𝓞 (CubicKummerField c hc)) := by
  have : Fact (IsPrimaryPrime q) := ⟨hq⟩
  have hsurj : Function.Surjective (splitHom hc hq hq3c hr3) := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap O (𝓞 (CubicKummerField c hc)) a, splitHom_algebraMap hc hq hq3c hr3 a⟩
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

/-- **Exact `v`-local Euler factor identity** for EVERY prime `v : HeightOneSpectrum O`! -/
theorem local_euler_factor_cubicKummer (v : HeightOneSpectrum O) (s : ℂ) :
    have : Module.Finite O (𝓞 (CubicKummerField c hc)) :=
      Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (CubicKummerField c hc))
    let : Fintype (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc))) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)))
    (∏ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
      ∏ i : Fin 3,
        (1 - idealChar (![trivCharacter, cubicHeckeChar c hc.1, cubicHeckeCharSq c hc.1] i)
          v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have : Module.Finite O (𝓞 (CubicKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (CubicKummerField c hc))
  have : Module.Free O (𝓞 (CubicKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 (CubicKummerField c hc)) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc))) :=
    Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)))
  have hsum_ef :
      ∑ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
        P.1.ramificationIdx O * P.1.inertiaDeg O = 3 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 (CubicKummerField c hc)),
      finrank_O_ringOfIntegers_cubicKummerField c hc]
  have hpos_ef : ∀ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm_P : ∀ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hne_emp : Nonempty (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc))) := by
    by_contra hemp
    have h0 : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
    rw [h0, Finset.sum_empty] at hsum_ef
    omega
  obtain ⟨q, hq, hvq⟩ := heightOne_exists_prime_gen v
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, idealChar_trivCharacter, ite_eq_right v.ne_bot, one_mul]
  by_cases hq3c : q ∣ 3 * c
  · -- CASE 1: Ramified prime `q ∣ 3 * c` (`e = 3, f = 1, g = 1`)
    have h3e : ∀ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
        3 ≤ P.1.ramificationIdx O := fun P => by
      have hlo : P.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P.2.2
      have hdiv := three_dvd_ramificationIdx_of_dvd hc hq hq3c P.2.1 hlo
      have hpos := (hpos_ef P).1
      exact Nat.le_of_dvd hpos hdiv
    obtain ⟨P₀⟩ := hne_emp
    have hcard1 : Finset.univ = ({P₀} : Finset _) := by
      ext P
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hne
      have hsub : P.1.ramificationIdx O * P.1.inertiaDeg O +
          P₀.1.ramificationIdx O * P₀.1.inertiaDeg O ≤
          ∑ Q : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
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
    obtain ⟨hχ0, hχ20⟩ := idealChar_cubicHeckeChar_eq_zero_of_dvd hc.1 hq hq3c
    rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf1, pow_one, hvq, hχ0, hχ20]
    simp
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
    have hχ1 : idealChar (cubicHeckeChar c hc.1) v.asIdeal = cubicRes c q₀ := by
      rw [hq₀_span]; exact idealChar_cubicHeckeChar_span_primPrime c hc.1 hq₀
    have hχ2 : idealChar (cubicHeckeCharSq c hc.1) v.asIdeal = cubicRes c q₀ ^ 2 := by
      rw [hq₀_span]; exact idealChar_cubicHeckeCharSq_span_primPrime c hc.1 hq₀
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
      let toP : Fin 3 → v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)) := fun j =>
        ⟨RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 j)), by
          rw [hq₀_span]
          exact ker_splitHom_mem_primesOver hc hq₀ hq₀3c (hroot3 j)⟩
      have htoP_inj : Function.Injective toP := by
        intro i j hij
        have hker : RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 i)) =
            RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 j)) := congrArg Subtype.val hij
        obtain ⟨rj, hrj⟩ := Ideal.Quotient.mk_surjective (rootOf j)
        have hmem_j : kummerRoot c hc - algebraMap O (𝓞 (CubicKummerField c hc)) rj ∈
            RingHom.ker (splitHom hc hq₀ hq₀3c (hroot3 j)) := by
          rw [RingHom.mem_ker, map_sub, splitHom_kummerRoot, splitHom_algebraMap, hrj, sub_self]
        rw [← hker, RingHom.mem_ker, map_sub, splitHom_kummerRoot, splitHom_algebraMap, hrj,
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
      have hcard_ge3 : 3 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc))) := by
        simpa using Fintype.card_le_of_injective toP htoP_inj
      have hcard_le3 : Fintype.card (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc))) ≤ 3 := by
        calc
          Fintype.card (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)))
              = ∑ _P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)), 1 := by simp
          _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
                P.1.ramificationIdx O * P.1.inertiaDeg O :=
              Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
          _ = 3 := hsum_ef
      have hcard3 : Fintype.card (v.asIdeal.primesOver (𝓞 (CubicKummerField c hc))) = 3 := by
        omega
      have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
          P.1.inertiaDeg O = 1 := by
        intro P
        by_contra hne1
        have hge2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
        have hgt : 3 < ∑ Q : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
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
      have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
          (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 3 := by
        have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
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
            Ideal.comap_bot_of_injective (algebraMap O (𝓞 (CubicKummerField c hc)))
              (algebraMap_O_OL_injective (CubicKummerField c hc))] at this
          exact this)
        exact P₀.2.1.isMaximal hne_bot
      have hlo₀ : P₀.1.LiesOver (Ideal.span ({q₀} : Set O)) := hq₀_span ▸ P₀.2.2
      have hq₀_max : (Ideal.span ({q₀} : Set O)).IsMaximal := isMaximal_span hq₀.1
      let : Field (𝓞 (CubicKummerField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
      have hf_eq : P₀.1.inertiaDeg O =
          Module.finrank (Res q₀) (𝓞 (CubicKummerField c hc) ⧸ P₀.1) :=
        Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({q₀} : Set O)) P₀.1
      -- Show `3 ≤ Module.finrank (Res q₀) (𝓞 L ⧸ P₀)` via `minpoly` of `red_{P₀}(α)`
      have hf_ge3 : 3 ≤ P₀.1.inertiaDeg O := by
        rw [hf_eq]
        set z : 𝓞 (CubicKummerField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (kummerRoot c hc)
        have hz3 : z ^ 3 = algebraMap (Res q₀) (𝓞 (CubicKummerField c hc) ⧸ P₀.1) (red q₀ c) := by
          have h1 : z ^ 3 = Ideal.Quotient.mk P₀.1 (kummerRoot c hc ^ 3) := (map_pow _ _ 3).symm
          rw [h1, kummerRoot_cube]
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
            Module.finrank (Res q₀) (𝓞 (CubicKummerField c hc) ⧸ P₀.1) :=
          Submodule.finrank_le (IntermediateField.adjoin (Res q₀) {z}).toSubalgebra.toSubmodule
        omega
      have hcard1 : Finset.univ = ({P₀} : Finset _) := by
        ext P
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        by_contra hne
        have hsub : P.1.ramificationIdx O * P.1.inertiaDeg O +
            P₀.1.ramificationIdx O * P₀.1.inertiaDeg O ≤
            ∑ Q : v.asIdeal.primesOver (𝓞 (CubicKummerField c hc)),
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

/-! ### Section 6: Master Factorization, ERH Nonvanishing & Infinite Family Corollaries -/

/-- **Arbitrary-conductor Dedekind zeta factorization**:
`ζ_{ℚ(ω, c^{1/3})}(s) = ζ_{ℚ(ω)}(s) · L(cubicHeckeChar c, s) · L(cubicHeckeCharSq c, s)`
for EVERY `c : O` satisfying `IsRamifiedCubicConductor c`. -/
def hasDedekindFactorization_cubicHeckeChar (c : O) (hc : IsRamifiedCubicConductor c)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeChar c hc.1)) :
    HasDedekindFactorization χ (CubicKummerField c hc) :=
  hasDedekindFactorization_of_local_euler_over_K (CubicKummerField c hc) 3
    ![trivCharacter, cubicHeckeChar c hc.1, cubicHeckeCharSq c hc.1]
    ⟨1, hind⟩ (fun v s _ => local_euler_factor_cubicKummer hc v s)

/-- **Arbitrary-conductor ERH nonvanishing theorem**: for EVERY `c : O` satisfying
`IsRamifiedCubicConductor c`, and EVERY Hecke character `χ` induced by `cubicHeckeChar c hc.1`,
verbatim `ERH.ExtendedRiemannHypothesis (CubicKummerField c hc)` implies
`LFunction χ s ≠ 0` on ALL of `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeChar
    (c : O) (hc : IsRamifiedCubicConductor c)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeChar c hc.1))
    (hERH : ERH.ExtendedRiemannHypothesis (CubicKummerField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_cubicHeckeChar c hc hind) hERH hs hs1

/-- Direct corollary for `cubicHeckeChar c hc.1` itself. -/
theorem LFunction_ne_zero_of_ERH_cubicHeckeChar_self
    (c : O) (hc : IsRamifiedCubicConductor c)
    (hERH : ERH.ExtendedRiemannHypothesis (CubicKummerField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (cubicHeckeChar c hc.1) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_cubicHeckeChar c hc (IsInducedBy.refl _) hERH hs hs1

/-! ### Explicit Certified Examples & Infinite Non-Cyclotomic Family -/

/-- `c = 1 - ω` is a ramified cubic conductor (`ℚ(ω, (1 - ω)^{1/3})`). -/
theorem isRamifiedCubicConductor_one_sub_ω : IsRamifiedCubicConductor (1 - ω) := by
  refine ⟨prime_one_sub_ω.ne_zero, fun π hπ hdvd hsq => ?_, Or.inl dvd_rfl⟩
  have hN := N_dvd_of_dvd hsq
  rw [sq, N_mul, N_one_sub_ω] at hN
  have hNgt : 1 < N π := by
    have hpos := N_pos hπ.ne_zero
    have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
    omega
  have hle := Nat.le_of_dvd (by norm_num) hN
  nlinarith

/-- `c = 2` is a ramified cubic conductor (the pure cubic Kummer field `ℚ(ω, 2^{1/3})`). -/
theorem isRamifiedCubicConductor_two : IsRamifiedCubicConductor (2 : O) := by
  have h2p : Prime ((2 : ℕ) : O) :=
    prime_natCast_of_mod_three_eq_two Nat.prime_two (by norm_num)
  have h2eq : (2 : O) = ((2 : ℕ) : O) := by norm_num
  refine ⟨by rw [h2eq]; exact h2p.ne_zero, fun π hπ hdvd hsq => ?_, Or.inr ⟨?_, ?_⟩⟩
  · have hN := N_dvd_of_dvd hsq
    rw [sq, N_mul, h2eq, N_natCast] at hN
    have hNgt : 1 < N π := by
      have hpos := N_pos hπ.ne_zero
      have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
      omega
    have hπdvd : N π ∣ 4 := by
      have hN1 := N_dvd_of_dvd hdvd
      rw [h2eq, N_natCast] at hN1
      exact hN1
    have hN2 : N π = 4 := by
      obtain ⟨u, hu⟩ := hdvd
      rcases h2p.irreducible.isUnit_or_isUnit (by rw [← h2eq]; exact hu) with hπu | huu
      · exact absurd hπu hπ.not_isUnit
      · have := congrArg N hu
        rw [h2eq, N_natCast, N_mul, (isUnit_iff_N_eq_one u).mp huu, mul_one] at this
        omega
    rw [hN2] at hN
    have hle := Nat.le_of_dvd (by norm_num) hN
    omega
  · intro h
    have hN := N_dvd_of_dvd h
    rw [show (2 : O) - 1 = 1 by ring, N_one, pow_succ, sq, N_mul, N_mul, N_one_sub_ω] at hN
    norm_num at hN
  · intro h
    have hN := N_dvd_of_dvd h
    rw [show (2 : O) + 1 = ((3 : ℕ) : O) by norm_num, N_natCast,
      pow_succ, sq, N_mul, N_mul, N_one_sub_ω] at hN
    norm_num at hN

/-- `c = 1 + 3ω` (`N = 7`, non-cyclotomic) is a ramified cubic conductor. -/
theorem isRamifiedCubicConductor_one_add_three_ω :
    IsRamifiedCubicConductor (coordinateElement 1 3) := by
  have hN7 : N (coordinateElement 1 3) = 7 := by rw [N_coordinateElement]; norm_num
  have h7p : Prime (coordinateElement 1 3) := by
    rw [UniqueFactorizationMonoid.irreducible_iff_prime.symm]
    refine ⟨by rw [isUnit_iff_N_eq_one, hN7]; norm_num, fun u v huv => ?_⟩
    have hN : 7 = N u * N v := by rw [← hN7, huv, N_mul]
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp ⟨N v, hN⟩ with h1 | h7
    · exact Or.inl ((isUnit_iff_N_eq_one u).mpr h1)
    · right; rw [isUnit_iff_N_eq_one]; rw [h7] at hN; omega
  refine ⟨h7p.ne_zero, fun π hπ hdvd hsq => ?_, Or.inr ⟨?_, ?_⟩⟩
  · have hN := N_dvd_of_dvd hsq
    rw [sq, N_mul, hN7] at hN
    have hNgt : 1 < N π := by
      have hpos := N_pos hπ.ne_zero
      have hne1 : N π ≠ 1 := fun h => hπ.not_isUnit ((isUnit_iff_N_eq_one π).mpr h)
      omega
    have hπdvd : N π ∣ 7 := dvd_trans (dvd_mul_right _ _) hN
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hπdvd with h1 | h7
    · omega
    · rw [h7] at hN
      have := Nat.le_of_dvd (by norm_num) hN
      omega
  · intro h
    have hN := N_dvd_of_dvd h
    have hsub : coordinateElement 1 3 - 1 = coordinateElement 0 3 := by
      have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
      rw [this, coordinateElement_sub]; norm_num
    rw [hsub, N_coordinateElement, pow_succ, sq, N_mul, N_mul, N_one_sub_ω] at hN
    norm_num at hN
  · intro h
    have hN := N_dvd_of_dvd h
    have hadd : coordinateElement 1 3 + 1 = coordinateElement 2 3 := by
      have : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
      rw [this, coordinateElement_add]; norm_num
    rw [hadd, N_coordinateElement, pow_succ, sq, N_mul, N_mul, N_one_sub_ω] at hN
    norm_num at hN

/-- **Explicit infinite non-cyclotomic family**: for EVERY primary prime `π` of `ℤ[ω]`,
`c = (1 - ω) * π` satisfies `IsRamifiedCubicConductor c`, yielding ERH nonvanishing on `Re s > 1/2`
for infinitely many arbitrary-conductor cubic Hecke characters `cubicHeckeChar ((1 - ω) * π)`. -/
theorem isRamifiedCubicConductor_one_sub_ω_mul_primPrime {π : O} (hπ : IsPrimaryPrime π) :
    IsRamifiedCubicConductor ((1 - ω) * π) := by
  refine ⟨mul_ne_zero prime_one_sub_ω.ne_zero hπ.1.ne_zero, fun ρ hρ hdvd hsq => ?_,
    Or.inl (dvd_mul_right _ _)⟩
  rcases hρ.dvd_or_dvd hdvd with hρω | hρπ
  · have hass : Associated ρ (1 - ω) := by
      obtain ⟨u, hu⟩ := hρω
      rcases prime_one_sub_ω.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 hρ.not_isUnit
      · exact ⟨h2.unit, hu.symm⟩
    have hsqω : (1 - ω) ^ 2 ∣ (1 - ω) * π := (pow_dvd_pow_of_dvd hass.symm.dvd 2).trans hsq
    obtain ⟨w, hw⟩ := hsqω
    have hωπ : (1 - ω) ∣ π := ⟨w, mul_left_cancel₀ prime_one_sub_ω.ne_zero (by
      rw [hw]; ring)⟩
    exact not_dvd_one_sub_ω_of_isPrimary hπ.2.1 hωπ
  · have hass : Associated ρ π := by
      obtain ⟨u, hu⟩ := hρπ
      rcases hπ.1.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 hρ.not_isUnit
      · exact ⟨h2.unit, hu.symm⟩
    have hsqπ : π ^ 2 ∣ (1 - ω) * π := (pow_dvd_pow_of_dvd hass.symm.dvd 2).trans hsq
    obtain ⟨w, hw⟩ := hsqπ
    have hπω : π ∣ 1 - ω := ⟨w, mul_right_cancel₀ hπ.1.ne_zero (by
      rw [hw]; ring)⟩
    have hassω : Associated π (1 - ω) := by
      obtain ⟨u, hu⟩ := hπω
      rcases prime_one_sub_ω.irreducible.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 hπ.1.not_isUnit
      · exact ⟨h2.unit, hu.symm⟩
    exact hπ.2.2 hassω

end

end HeckeOnERH.CubicKummerERH

