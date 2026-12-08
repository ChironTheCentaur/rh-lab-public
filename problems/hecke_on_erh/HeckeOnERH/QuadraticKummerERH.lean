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
# Quadratic Kummer Dedekind Factorization and ERH Nonvanishing for an Infinite Family

Quadratic analogue of `HeckeOnERH.CubicKummerERH` over `K = ℚ(ω) = ℚ(√-3)`, `O = ℤ[ω]`.

1. **Explicit quadratic Hecke characters `quadHeckeChar d`**: for every `d : ℤ`, `d ≠ 0`, the
   character of modulus `Ideal.span {12 * d}` and period `12 * |d|` with values
   `quadVal d α = χ_{1-ω}(α) · J(d | N α)`, where `χ_{1-ω}` (`chiOneSubω`) is an explicit
   character modulo `12`: a table modulo `4` times the Legendre symbol modulo `3`.
2. **Quadratic reciprocity for the family** (`quadraticChar_red_quadKummer`): for every primary
   prime `q ∤ 2 d`, `((1 - ω) d / q)₂ = quadVal d q`, derived from rational Jacobi reciprocity:
   - `quadraticChar_red_intCast`: `(d / q)₂ = J(d | N q)` at split and inert primes;
   - `quadraticChar_red_one_sub_ω_split`: `(1 - ω / q)₂ = χ_{1-ω}(q)` at split primes, via
     `jacobiSym_split_key`: `J((y - 2x) y | x² - xy + y²) = χ₄(y) · J(x + y | 3)`;
   - `quadraticChar_red_one_sub_ω_inert`: via Frobenius `(1 + 2ω)^l = -(1 + 2ω)` in `𝔽_{l²}`.
3. **Quadratic Kummer field `QuadraticKummerField c hc := AdjoinRoot (X^2 - C (c : K))`** for every
   `IsRamifiedQuadConductor c` (`c ≠ 0` squarefree in `O` with `2 ∣ c`): irreducibility,
   `[Field L]`, `[NumberField L]`, `Module.finrank K L = 2`, `Module.finrank O (𝓞 L) = 2`, and the
   trace conductor `(2 * c) * x ∈ O[√c]` (`two_mul_c_mul_mem_adjoin`).
4. **Local Euler factors at EVERY prime of `O`** (`local_euler_factor_quadKummer`) for any
   character realizing `(c / ·)₂` (`IsQuadResidueCharOf`): ramified `q ∣ c` (`e = 2`), split
   (two explicit ring homs `𝓞 L →+* O ⧸ (q)`), inert (`X^2 - c` irreducible mod `q`, `f = 2`);
   the resulting `hasDedekindFactorization_of_isQuadResidueCharOf` reuses
   `hasDedekindFactorization_of_local_euler_over_K`.
5. **Master results** for the explicit family `c = (1 - ω) d` with `IsQuadKummerParam d`
   (`d` squarefree, `2 ∣ d`, `3 ∤ d`; e.g. `d = ±2` and `d = 2 p` for every prime `p ≥ 5`, an
   infinite set by `infinite_setOf_isQuadKummerParam`):
   - `dedekindZeta_quadraticKummerField_eq`: for `1 < s.re`,
     `ζ_{ℚ(ω, √((1 - ω) d))}(s) = ζ_{ℚ(ω)}(s) · L(quadHeckeChar d, s)`, packaged as
     `hasDedekindFactorization_quadHeckeChar`;
   - `LFunction_ne_zero_of_ERH_quadHeckeChar`: under verbatim
     `ERH.ExtendedRiemannHypothesis (QuadraticKummerField ((1 - ω) d) _)`, `LFunction χ s ≠ 0`
     for all `1 / 2 < s.re`, `s ≠ 1`, and every `χ` induced by `quadHeckeChar d`;
   - `not_isSquare_quadKummer_mul_conjO`: `c · conj(c) = 3 d²` is not a square in `K`.

## Scope

General `c ∈ O` (for example `c = 2 π` with `π` a split prime) needs the full quadratic
reciprocity law in `ℤ[ω]`, which is not proved here; the family `c = (1 - ω) d` only needs the
`1 - ω` supplement. By Kummer theory, `not_isSquare_quadKummer_mul_conjO` says
`K(√c) ≠ K(√conj(c))`, so `ℚ(ω, √c) / ℚ` is not normal; that Galois-theoretic consequence is
not formalized here.
-/

set_option autoImplicit false

namespace HeckeOnERH.QuadraticKummerERH

open Algebra Complex Filter Ideal IsDedekindDomain NumberField Polynomial UniqueFactorizationMonoid
open HeckeOnERH HeckeOnERH.CubicReciprocity HeckeOnERH.CubicSupplements HeckeOnERH.CubicKummerERH
open HeckeBridge
open OAI.SevenEighths.HeckeFamily (K Character coordinateElement omega elementCoeff LFunction)
open scoped BigOperators Topology NumberTheorySymbols

noncomputable section

/-! ### Section 1: The explicit quadratic character `χ_{1-ω}` modulo `12` -/

/-- The `2`-adic factor of `χ_{1-ω}(x + y ω)`, a function of `(x mod 4, y mod 4)`. -/
def quadTab4 (x y : ZMod 4) : ℤ :=
  if 2 * x = 0 then (if y = 1 then 1 else if y = 3 then -1 else 0)
  else if 2 * y = 0 then (if x - y = 1 then 1 else -1)
  else (if x = 3 then 1 else -1)

/-- The `(1 - ω)`-adic factor of `χ_{1-ω}`: the Legendre symbol modulo `3`. -/
def quadTab3 (z : ZMod 3) : ℤ := if z = 1 then 1 else if z = 2 then -1 else 0

lemma quadTab4_mul : ∀ a b c d : ZMod 4,
    quadTab4 (a * c - b * d) (a * d + b * c - b * d) = quadTab4 a b * quadTab4 c d := by
  unfold quadTab4; decide

lemma quadTab3_mul : ∀ a b : ZMod 3, quadTab3 (a * b) = quadTab3 a * quadTab3 b := by
  unfold quadTab3; decide

private lemma intCast_zmod_eq_of_emod {n : ℕ} {a r : ℤ} (h : a % n = r) :
    (a : ZMod n) = (r : ZMod n) := by
  rw [← ZMod.intCast_mod a n, h]

/-- First integer coordinate of `α = x + y ω`. -/
def cx (α : O) : ℤ := (coordEquiv.symm α).1

/-- Second integer coordinate of `α = x + y ω`. -/
def cy (α : O) : ℤ := (coordEquiv.symm α).2

lemma coordinateElement_cx_cy (α : O) : coordinateElement (cx α) (cy α) = α := by
  have h := coordEquiv.apply_symm_apply α
  rw [coordEquiv_apply] at h
  exact h

lemma cx_coordinateElement (x y : ℤ) : cx (coordinateElement x y) = x := by
  simp [cx, coordEquiv_symm_coordinateElement]

lemma cy_coordinateElement (x y : ℤ) : cy (coordinateElement x y) = y := by
  simp [cy, coordEquiv_symm_coordinateElement]

/-- `χ_{1-ω}` in coordinates. -/
def chiCoord (x y : ℤ) : ℤ := quadTab4 (x : ZMod 4) (y : ZMod 4) * quadTab3 ((x + y : ℤ) : ZMod 3)

lemma chiCoord_mul (x₁ y₁ x₂ y₂ : ℤ) :
    chiCoord (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂ - y₁ * y₂) =
      chiCoord x₁ y₁ * chiCoord x₂ y₂ := by
  have h4 := quadTab4_mul (x₁ : ZMod 4) (y₁ : ZMod 4) (x₂ : ZMod 4) (y₂ : ZMod 4)
  have h3 := quadTab3_mul ((x₁ + y₁ : ℤ) : ZMod 3) ((x₂ + y₂ : ℤ) : ZMod 3)
  have hz : (((x₁ * x₂ - y₁ * y₂) + (x₁ * y₂ + y₁ * x₂ - y₁ * y₂) : ℤ) : ZMod 3) =
      ((x₁ + y₁ : ℤ) : ZMod 3) * ((x₂ + y₂ : ℤ) : ZMod 3) := by
    have h3z : (3 : ZMod 3) = 0 := by decide
    push_cast
    linear_combination (-(y₁ : ZMod 3) * (y₂ : ZMod 3)) * h3z
  unfold chiCoord
  rw [hz, h3]
  push_cast
  rw [h4]
  ring

lemma chiCoord_congr {x₁ y₁ x₂ y₂ : ℤ} (hx : (12 : ℤ) ∣ x₁ - x₂) (hy : (12 : ℤ) ∣ y₁ - y₂) :
    chiCoord x₁ y₁ = chiCoord x₂ y₂ := by
  have h4x : (x₁ : ZMod 4) = x₂ := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x₁ - x₂) 4).mpr
      (dvd_trans (by norm_num) hx)
    push_cast at this
    exact sub_eq_zero.mp this
  have h4y : (y₁ : ZMod 4) = y₂ := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (y₁ - y₂) 4).mpr
      (dvd_trans (by norm_num) hy)
    push_cast at this
    exact sub_eq_zero.mp this
  have h3 : ((x₁ + y₁ : ℤ) : ZMod 3) = ((x₂ + y₂ : ℤ) : ZMod 3) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x₁ + y₁) - (x₂ + y₂)) 3).mpr
      (by
        have h1 : ((3 : ℕ) : ℤ) ∣ x₁ - x₂ := dvd_trans (by norm_num) hx
        have h2 : ((3 : ℕ) : ℤ) ∣ y₁ - y₂ := dvd_trans (by norm_num) hy
        have := dvd_add h1 h2
        rwa [show x₁ - x₂ + (y₁ - y₂) = x₁ + y₁ - (x₂ + y₂) by ring] at this)
    rw [Int.cast_sub] at this
    exact sub_eq_zero.mp this
  unfold chiCoord
  rw [h4x, h4y, h3]

lemma chiCoord_eq_zero_of_even {x y : ℤ} (hx : x % 2 = 0) (hy : y % 2 = 0) :
    chiCoord x y = 0 := by
  unfold chiCoord
  have hq : quadTab4 (x : ZMod 4) (y : ZMod 4) = 0 := by
    rcases (show x % 4 = 0 ∨ x % 4 = 2 by omega) with hx4 | hx4 <;>
    rcases (show y % 4 = 0 ∨ y % 4 = 2 by omega) with hy4 | hy4 <;>
    · rw [intCast_zmod_eq_of_emod hx4, intCast_zmod_eq_of_emod hy4]; decide
  rw [hq, zero_mul]

lemma chiCoord_eq_zero_of_three_dvd {x y : ℤ} (h : (3 : ℤ) ∣ x + y) : chiCoord x y = 0 := by
  unfold chiCoord
  have h0 : ((x + y : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  rw [h0, show quadTab3 0 = 0 by decide, mul_zero]

/-- The quadratic character `χ_{1-ω}` on `O`, via integer coordinates. -/
def chiOneSubω (α : O) : ℤ := chiCoord (cx α) (cy α)

lemma chiOneSubω_coordinateElement (x y : ℤ) :
    chiOneSubω (coordinateElement x y) = chiCoord x y := by
  rw [chiOneSubω, cx_coordinateElement, cy_coordinateElement]

lemma chiOneSubω_mul (α β : O) : chiOneSubω (α * β) = chiOneSubω α * chiOneSubω β := by
  obtain ⟨⟨x₁, y₁⟩, rfl⟩ := coordEquiv.surjective α
  obtain ⟨⟨x₂, y₂⟩, rfl⟩ := coordEquiv.surjective β
  simp only [coordEquiv_apply]
  rw [coordinateElement_mul, chiOneSubω_coordinateElement, chiOneSubω_coordinateElement,
    chiOneSubω_coordinateElement, chiCoord_mul]

lemma chiOneSubω_pow (α : O) (n : ℕ) : chiOneSubω (α ^ n) = chiOneSubω α ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : O) = coordinateElement 1 0 by simp [coordinateElement],
      chiOneSubω_coordinateElement]
    decide
  | succ n ih => rw [pow_succ, chiOneSubω_mul, ih, pow_succ]

lemma chiOneSubω_one : chiOneSubω 1 = 1 := by
  simpa using chiOneSubω_pow 1 0

lemma chiOneSubω_zero : chiOneSubω 0 = 0 := by
  rw [show (0 : O) = coordinateElement 0 0 by simp [coordinateElement],
    chiOneSubω_coordinateElement]
  decide

lemma chiOneSubω_neg_one : chiOneSubω (-1) = 1 := by
  rw [show (-1 : O) = coordinateElement (-1) 0 by simp [coordinateElement],
    chiOneSubω_coordinateElement]
  decide

lemma ω_eq_coordinateElement : ω = coordinateElement 0 1 := by
  simp [coordinateElement, omega_eq_ω]

lemma chiOneSubω_ω : chiOneSubω ω = 1 := by
  rw [ω_eq_coordinateElement, chiOneSubω_coordinateElement]
  decide

lemma chiOneSubω_unit (u : Oˣ) : chiOneSubω (u : O) = 1 := by
  obtain ⟨s, k, hs, -, hu⟩ := unit_eq_pm_ω_pow u
  rw [hu, chiOneSubω_mul, chiOneSubω_pow, chiOneSubω_ω, one_pow, mul_one]
  rcases hs with rfl | rfl
  · simpa using chiOneSubω_one
  · simpa using chiOneSubω_neg_one

lemma chiOneSubω_isUnit_mul {u : O} (hu : IsUnit u) (α : O) :
    chiOneSubω (u * α) = chiOneSubω α := by
  rw [chiOneSubω_mul, show u = ((hu.unit : Oˣ) : O) from rfl, chiOneSubω_unit, one_mul]

/-! ### Section 2: The quadratic Hecke character `quadHeckeChar d` of modulus `12 d` -/

/-- Values of `χ_{(1 - ω) d}`: `χ_{1-ω}(α) · J(d | N α)`. -/
def quadVal (d : ℤ) (α : O) : ℤ := chiOneSubω α * J(d | N α)

lemma quadVal_one (d : ℤ) : quadVal d 1 = 1 := by
  rw [quadVal, chiOneSubω_one, N_one, jacobiSym.one_right, one_mul]

lemma quadVal_mul (d : ℤ) (α β : O) : quadVal d (α * β) = quadVal d α * quadVal d β := by
  by_cases hα : α = 0
  · subst hα; simp [quadVal, chiOneSubω_zero]
  by_cases hβ : β = 0
  · subst hβ; simp [quadVal, chiOneSubω_zero]
  unfold quadVal
  rw [chiOneSubω_mul, N_mul, jacobiSym.mul_right' d (N_pos hα).ne' (N_pos hβ).ne']
  ring

lemma quadVal_unit (d : ℤ) (u : Oˣ) : quadVal d (u : O) = 1 := by
  rw [quadVal, chiOneSubω_unit, (isUnit_iff_N_eq_one _).mp u.isUnit, jacobiSym.one_right,
    one_mul]

lemma quadVal_isUnit_mul (d : ℤ) {u : O} (hu : IsUnit u) (α : O) :
    quadVal d (u * α) = quadVal d α := by
  rw [quadVal_mul, show u = ((hu.unit : Oˣ) : O) from rfl, quadVal_unit, one_mul]

private lemma normForm_odd {x y : ℤ} (h : ¬ (x % 2 = 0 ∧ y % 2 = 0)) :
    (x ^ 2 - x * y + y ^ 2) % 2 = 1 := by
  have hz : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) → a ^ 2 - a * b + b ^ 2 = 1 := by decide
  have hx' : ¬ ((x : ZMod 2) = 0 ∧ (y : ZMod 2) = 0) := by
    rintro ⟨h1, h2⟩
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    exact h ⟨by omega, by omega⟩
  have := hz _ _ hx'
  have h' : ((x ^ 2 - x * y + y ^ 2 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
    push_cast; exact this
  rw [ZMod.intCast_eq_intCast_iff'] at h'
  simpa using h'

private lemma normForm_not_three_dvd {x y : ℤ} (h : ¬ (3 : ℤ) ∣ x + y) :
    ¬ (3 : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
  intro h3
  apply h
  have h' : x ^ 2 - x * y + y ^ 2 = (x + y) ^ 2 - 3 * (x * y) := by ring
  rw [h'] at h3
  have h2 : (3 : ℤ) ∣ (x + y) ^ 2 := by
    have := dvd_add h3 (dvd_mul_right 3 (x * y))
    rwa [sub_add_cancel] at this
  exact Int.prime_three.dvd_of_dvd_pow h2

lemma quadVal_congr (d : ℤ) {α β : O} (h : ((12 * d : ℤ) : O) ∣ α - β) :
    quadVal d α = quadVal d β := by
  obtain ⟨⟨x₁, y₁⟩, rfl⟩ := coordEquiv.surjective α
  obtain ⟨⟨x₂, y₂⟩, rfl⟩ := coordEquiv.surjective β
  simp only [coordEquiv_apply] at h ⊢
  rw [coordinateElement_sub, intCast_dvd_coordinateElement_iff] at h
  obtain ⟨hx, hy⟩ := h
  unfold quadVal
  rw [chiOneSubω_coordinateElement, chiOneSubω_coordinateElement,
    chiCoord_congr (dvd_trans (dvd_mul_right 12 d) hx) (dvd_trans (dvd_mul_right 12 d) hy)]
  by_cases h0 : chiCoord x₂ y₂ = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    have hne2 : ¬ (x₂ % 2 = 0 ∧ y₂ % 2 = 0) := fun h2 => h0 (chiCoord_eq_zero_of_even h2.1 h2.2)
    have hne1 : ¬ (x₁ % 2 = 0 ∧ y₁ % 2 = 0) := by
      rintro ⟨h1, h2⟩
      apply hne2
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      have ha' : x₁ - x₂ = 2 * (6 * d * a) := by rw [ha]; ring
      have hb' : y₁ - y₂ = 2 * (6 * d * b) := by rw [hb]; ring
      constructor <;> omega
    have hodd : ∀ x y : ℤ, ¬ (x % 2 = 0 ∧ y % 2 = 0) → N (coordinateElement x y) % 2 = 1 := by
      intro x y hxy
      have h1 := normForm_odd hxy
      have h2 := N_coordinateElement_cast x y
      omega
    rw [jacobiSym.mod_right d (Nat.odd_iff.mpr (hodd x₁ y₁ hne1)),
      jacobiSym.mod_right d (Nat.odd_iff.mpr (hodd x₂ y₂ hne2))]
    congr 1
    have hdiv : (4 * d : ℤ) ∣
        (N (coordinateElement x₂ y₂) : ℤ) - N (coordinateElement x₁ y₁) := by
      rw [N_coordinateElement_cast, N_coordinateElement_cast]
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨-3 * (a * (x₁ + x₂) - x₁ * b - y₂ * a + b * (y₁ + y₂)), ?_⟩
      have hx1 : x₁ = x₂ + 12 * d * a := by linarith
      have hy1 : y₁ = y₂ + 12 * d * b := by linarith
      subst hx1 hy1
      ring
    have hdiv' : ((4 * d.natAbs : ℕ) : ℤ) ∣
        (N (coordinateElement x₂ y₂) : ℤ) - N (coordinateElement x₁ y₁) := by
      have := Int.natAbs_dvd.mpr hdiv
      rwa [Int.natAbs_mul] at this
    have key : (N (coordinateElement x₁ y₁) : ℤ) % ((4 * d.natAbs : ℕ) : ℤ) =
        (N (coordinateElement x₂ y₂) : ℤ) % ((4 * d.natAbs : ℕ) : ℤ) :=
      (Int.modEq_iff_dvd).mpr hdiv'
    exact_mod_cast key

/-- If `gcd(N α, m) = 1` then `α` is a unit modulo `m`. -/
lemma isUnit_mk_of_isCoprime_N {m : ℤ} {α : O} (h : IsCoprime (N α : ℤ) m) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : O)} : Set O)) α) := by
  obtain ⟨u, v, huv⟩ := h
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ ((u : O) * conjO α)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(v : O), ?_⟩
  have h1 : α * conjO α = (N α : O) := mul_conjO α
  have h2 : ((u * (N α : ℤ) + v * m : ℤ) : O) = 1 := by rw [huv, Int.cast_one]
  push_cast at h2
  linear_combination (u : O) * h1 + h2

lemma isUnit_of_quadVal_ne_zero (d : ℤ) {α : O} (h : quadVal d α ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({((12 * d : ℤ) : O)} : Set O)) α) := by
  have hχ : chiOneSubω α ≠ 0 := fun h0 => h (by rw [quadVal, h0, zero_mul])
  have hJ : J(d | N α) ≠ 0 := fun h0 => h (by rw [quadVal, h0, mul_zero])
  apply isUnit_mk_of_isCoprime_N
  obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective α
  simp only [coordEquiv_apply] at hχ hJ ⊢
  rw [chiOneSubω_coordinateElement] at hχ
  have h2 : ¬ (x % 2 = 0 ∧ y % 2 = 0) := fun h2 => hχ (chiCoord_eq_zero_of_even h2.1 h2.2)
  have h3 : ¬ (3 : ℤ) ∣ x + y := fun h3 => hχ (chiCoord_eq_zero_of_three_dvd h3)
  have hNcast := N_coordinateElement_cast x y
  have hN2 : ¬ (2 : ℤ) ∣ (N (coordinateElement x y) : ℤ) := by
    have := normForm_odd h2
    omega
  have hN3 : ¬ (3 : ℤ) ∣ (N (coordinateElement x y) : ℤ) := by
    rw [hNcast]; exact normForm_not_three_dvd h3
  have hc2 : IsCoprime (N (coordinateElement x y) : ℤ) 2 :=
    ((Irreducible.coprime_iff_not_dvd Int.prime_two.irreducible).mpr hN2).symm
  have hc3 : IsCoprime (N (coordinateElement x y) : ℤ) 3 :=
    ((Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).mpr hN3).symm
  have hcd : IsCoprime (N (coordinateElement x y) : ℤ) d := by
    have hN0 : N (coordinateElement x y) ≠ 0 := by
      have := normForm_odd h2
      omega
    have hg : d.gcd (N (coordinateElement x y) : ℤ) = 1 := by
      by_contra hg
      exact hJ (jacobiSym.eq_zero_iff.mpr ⟨hN0, hg⟩)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).symm
  rw [show (12 : ℤ) * d = 2 * (2 * (3 * d)) by ring]
  exact hc2.mul_right (hc2.mul_right (hc3.mul_right hcd))

/-- Lift of a function `G : O → ℤ` constant on residue classes modulo `m` to `O ⧸ (m)`. -/
def liftRes (m : O) (G : O → ℤ) (a : O ⧸ Ideal.span ({m} : Set O)) : ℂ :=
  (G (Function.surjInv Ideal.Quotient.mk_surjective a) : ℂ)

lemma liftRes_mk {m : O} {G : O → ℤ} (hG : ∀ α β : O, m ∣ α - β → G α = G β) (α : O) :
    liftRes m G (Ideal.Quotient.mk _ α) = G α := by
  unfold liftRes
  have h := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span ({m} : Set O)))
    (Ideal.Quotient.mk _ α)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  rw [hG _ α h]

/-- A `MulChar` on `O ⧸ (m)` from a multiplicative, `m`-periodic `G : O → ℤ` vanishing off
units. -/
def mulCharOfFun (m : O) (G : O → ℤ) (h1 : G 1 = 1) (hmul : ∀ α β, G (α * β) = G α * G β)
    (hper : ∀ α β : O, m ∣ α - β → G α = G β)
    (hunit : ∀ α : O, G α ≠ 0 → IsUnit (Ideal.Quotient.mk (Ideal.span ({m} : Set O)) α)) :
    MulChar (O ⧸ Ideal.span ({m} : Set O)) ℂ where
  toFun := liftRes m G
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({m} : Set O))), liftRes_mk hper, h1,
      Int.cast_one]
  map_mul' a b := by
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, liftRes_mk hper, liftRes_mk hper, liftRes_mk hper, hmul, Int.cast_mul]
  map_nonunit' a ha := by
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [liftRes_mk hper]
    by_contra hne
    exact ha (hunit α (fun h0 => hne (by rw [h0, Int.cast_zero])))

lemma mulCharOfFun_mk (m : O) (G : O → ℤ) (h1 : G 1 = 1) (hmul : ∀ α β, G (α * β) = G α * G β)
    (hper : ∀ α β : O, m ∣ α - β → G α = G β)
    (hunit : ∀ α : O, G α ≠ 0 → IsUnit (Ideal.Quotient.mk (Ideal.span ({m} : Set O)) α))
    (α : O) :
    mulCharOfFun m G h1 hmul hper hunit (Ideal.Quotient.mk _ α) = G α :=
  liftRes_mk hper α

/-- **The quadratic Hecke character** `χ_{(1 - ω) d}` of `K = ℚ(ω)`:
modulus `Ideal.span {12 * d}`, period `12 * |d|`, value `χ_{1-ω}(α) · J(d | N α)`. -/
def quadHeckeChar (d : ℤ) (hd : d ≠ 0) : Character where
  modulus := Ideal.span {((12 * d : ℤ) : O)}
  modulus_ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hd)
  residue := mulCharOfFun _ (quadVal d) (quadVal_one d) (quadVal_mul d)
    (fun _ _ h => quadVal_congr d h) (fun _ h => isUnit_of_quadVal_ne_zero d h)
  unit_trivial u := by
    rw [mulCharOfFun_mk, quadVal_unit, Int.cast_one]
  period := 12 * d.natAbs
  period_pos := by have := Int.natAbs_pos.mpr hd; omega
  period_mem := by
    rw [Ideal.mem_span_singleton]
    rw [← Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact Int.cast_dvd_cast _ _ (mul_dvd_mul_left 12 (Int.dvd_natAbs.mpr dvd_rfl))

lemma elementCoeff_quadHeckeChar (d : ℤ) (hd : d ≠ 0) (α : O) :
    elementCoeff (quadHeckeChar d hd) α = quadVal d α :=
  mulCharOfFun_mk _ (quadVal d) (quadVal_one d) (quadVal_mul d)
    (fun _ _ h => quadVal_congr d h) (fun _ h => isUnit_of_quadVal_ne_zero d h) α

lemma idealChar_quadHeckeChar_span (d : ℤ) (hd : d ≠ 0) {α : O} (hα : α ≠ 0) :
    idealChar (quadHeckeChar d hd) (Ideal.span ({α} : Set O)) = quadVal d α := by
  rw [idealChar_span_singleton _ hα, elementCoeff_quadHeckeChar]

/-! ### Section 3: Rational Jacobi reciprocity and the split-prime supplement for `1 - ω` -/

/-- `quadraticChar` of an integer in a field with `p` elements is the Jacobi symbol `J(n | p)`. -/
lemma quadraticChar_intCast_eq_jacobiSym {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card F = p) (n : ℤ) :
    quadraticChar F (n : F) = J(n | p) := by
  have : Fact p.Prime := ⟨hp⟩
  set e : ZMod p ≃+* F := ZMod.ringEquivOfPrime F hp hcard
  have hn : (n : F) = e (n : ZMod p) := (map_intCast e n).symm
  have hsq : IsSquare (e (n : ZMod p)) ↔ IsSquare (n : ZMod p) := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨e.symm r, e.injective (by rw [map_mul, RingEquiv.apply_symm_apply, hr])⟩
    · rintro ⟨r, hr⟩
      exact ⟨e r, by rw [hr, map_mul]⟩
  rw [hn, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, quadraticChar_apply,
    quadraticChar_apply, quadraticCharFun, quadraticCharFun]
  simp only [RingEquiv.map_eq_zero_iff, hsq]

/-- Signed Jacobi reciprocity for an odd integer `a` and an odd natural number `b`. -/
lemma jacobiSym_odd_reciprocity {a : ℤ} {b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    J(a | b) = (if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1) * J(b | a.natAbs) := by
  have hbo : Odd b := Nat.odd_iff.mpr hb
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hn : n % 2 = 1 := by omega
    have hno : Odd n := Nat.odd_iff.mpr hn
    rw [Int.natAbs_natCast]
    rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with hn4 | hn4
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hn4 hbo]
      simp only [show ¬ ((n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, ↓reduceIte, one_mul]
    · rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with hb4 | hb4
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hno hb4]
        simp only [show ¬ ((n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, ↓reduceIte, one_mul]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four hn4 hb4]
        simp only [show ((n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, and_self, ↓reduceIte, neg_one_mul]
  · have hn : n % 2 = 1 := by omega
    have hno : Odd n := Nat.odd_iff.mpr hn
    rw [Int.natAbs_neg, Int.natAbs_natCast, jacobiSym.neg _ hbo]
    rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with hn4 | hn4 <;>
    rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with hb4 | hb4
    · rw [ZMod.χ₄_nat_one_mod_four hb4, jacobiSym.quadratic_reciprocity_one_mod_four hn4 hbo]
      simp only [show ¬ (-(n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, ↓reduceIte]
    · rw [ZMod.χ₄_nat_three_mod_four hb4, jacobiSym.quadratic_reciprocity_one_mod_four hn4 hbo]
      simp only [show (-(n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, and_self, ↓reduceIte]
    · rw [ZMod.χ₄_nat_one_mod_four hb4, jacobiSym.quadratic_reciprocity_one_mod_four' hno hb4]
      simp only [show ¬ (-(n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, ↓reduceIte]
    · rw [ZMod.χ₄_nat_three_mod_four hb4, jacobiSym.quadratic_reciprocity_three_mod_four hn4 hb4]
      simp only [show ¬ (-(n : ℤ) % 4 = 3 ∧ b % 4 = 3) by omega, ↓reduceIte]
      ring

/-- `J(a | b)` only depends on `a` modulo `b`. -/
private lemma jacobiSym_congr_left {a₁ a₂ : ℤ} {b : ℕ} (h : (b : ℤ) ∣ a₁ - a₂) :
    J(a₁ | b) = J(a₂ | b) :=
  jacobiSym.mod_left' (Int.ModEq.symm ((Int.modEq_iff_dvd).mpr h))

private lemma gcd_natAbs_right' (x y : ℤ) : x.gcd (y.natAbs : ℤ) = x.gcd y := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs]

/-- `J(3 | |z|) = χ₄(z) · J(z | 3)` for odd `z`. -/
private lemma jacobiSym_three_natAbs {z : ℤ} (hz : z % 2 = 1) :
    J(3 | z.natAbs) = (if z % 4 = 3 then -1 else 1) * J(z | 3) := by
  have h1 := jacobiSym_odd_reciprocity (a := 3) (b := z.natAbs) (by norm_num) (by omega)
  rw [show (3 : ℤ).natAbs = 3 from rfl] at h1
  rw [h1]
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [Int.natAbs_of_nonneg hz0]
    rcases (show z % 4 = 1 ∨ z % 4 = 3 by omega) with h4 | h4
    · simp only [show ¬ ((3 : ℤ) % 4 = 3 ∧ z.natAbs % 4 = 3) by omega,
        show ¬ (z % 4 = 3) by omega, ↓reduceIte]
    · simp only [show ((3 : ℤ) % 4 = 3 ∧ z.natAbs % 4 = 3) by omega,
        show (z % 4 = 3) by omega, and_self, ↓reduceIte]
  · rw [Int.ofNat_natAbs_of_nonpos hz0.le, jacobiSym.neg _ (by decide),
      ZMod.χ₄_nat_three_mod_four (by norm_num)]
    rcases (show z % 4 = 1 ∨ z % 4 = 3 by omega) with h4 | h4
    · simp only [show ((3 : ℤ) % 4 = 3 ∧ z.natAbs % 4 = 3) by omega,
        show ¬ (z % 4 = 3) by omega, and_self, ↓reduceIte]
      ring
    · simp only [show ¬ ((3 : ℤ) % 4 = 3 ∧ z.natAbs % 4 = 3) by omega,
        show (z % 4 = 3) by omega, ↓reduceIte]
      ring

/-- **Split-prime supplement (rational form)**: for `x` even, `y` odd, `gcd(x, y) = 1` and
`p = x² - xy + y²`, `J((y - 2x) y | p) = χ₄(y) · J(x + y | 3)`. -/
lemma jacobiSym_split_key {x y : ℤ} {p : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 1)
    (hp : (p : ℤ) = x ^ 2 - x * y + y ^ 2) (hgcd : IsCoprime x y) :
    J((y - 2 * x) * y | p) = (if y % 4 = 1 then 1 else -1) * J(x + y | 3) := by
  have hp2 : p % 2 = 1 := by
    have h1 := normForm_odd (x := x) (y := y) (by omega)
    omega
  set z := y - 2 * x with hz
  have hz2 : z % 2 = 1 := by omega
  have hz4 : z % 4 = y % 4 := by omega
  rw [jacobiSym.mul_left]
  -- `J(y | p) = s(y, p)`
  have hJy : J(y | p) = (if y % 4 = 3 ∧ p % 4 = 3 then -1 else 1) := by
    rw [jacobiSym_odd_reciprocity hy hp2]
    have h1 : J(p | y.natAbs) = J(x ^ 2 | y.natAbs) := by
      apply jacobiSym_congr_left
      rw [hp, show x ^ 2 - x * y + y ^ 2 - x ^ 2 = y * (y - x) by ring]
      exact Dvd.dvd.mul_right (Int.natAbs_dvd.mpr dvd_rfl) _
    have hg : x.gcd (y.natAbs : ℤ) = 1 := by
      rw [gcd_natAbs_right']; exact Int.isCoprime_iff_gcd_eq_one.mp hgcd
    rw [h1, jacobiSym.sq_one' hg, mul_one]
  -- `J(z | p) = s(z, p) · χ₄(z) · J(x + y | 3)`
  have hJz : J(z | p) = (if z % 4 = 3 ∧ p % 4 = 3 then -1 else 1) *
      ((if z % 4 = 3 then -1 else 1) * J(x + y | 3)) := by
    rw [jacobiSym_odd_reciprocity hz2 hp2]
    have h1 : J(p | z.natAbs) = J(3 * x ^ 2 | z.natAbs) := by
      apply jacobiSym_congr_left
      rw [hp, show x ^ 2 - x * y + y ^ 2 - 3 * x ^ 2 = z * (y + x) by rw [hz]; ring]
      exact Dvd.dvd.mul_right (Int.natAbs_dvd.mpr dvd_rfl) _
    have hgz : IsCoprime x z := by
      have := hgcd.add_mul_left_right (-2)
      rwa [show y + x * -2 = z by rw [hz]; ring] at this
    have hg : x.gcd (z.natAbs : ℤ) = 1 := by
      rw [gcd_natAbs_right']; exact Int.isCoprime_iff_gcd_eq_one.mp hgz
    rw [h1, jacobiSym.mul_left, jacobiSym.sq_one' hg, mul_one, jacobiSym_three_natAbs hz2]
    congr 2
    apply jacobiSym_congr_left
    rw [hz, show y - 2 * x - (x + y) = 3 * (-x) by ring]
    exact dvd_mul_right _ _
  rw [hJy, hJz, hz4]
  rcases (show y % 4 = 1 ∨ y % 4 = 3 by omega) with h4 | h4 <;>
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp4 | hp4 <;>
  simp [h4, hp4]

/-! ### Section 4: The residue symbols `(d / q)₂` and `(1 - ω / q)₂` at split and inert primes -/

lemma isUnit_ω : IsUnit ω := IsUnit.of_mul_eq_one (ω ^ 2) (by rw [← pow_succ', ω_cube])

/-- Every `α` prime to `2` has a unit multiple `x + y ω` with `x` even and `y` odd. -/
lemma exists_isUnit_mul_eq_even_odd {α : O} (h2 : ¬ (2 : O) ∣ α) :
    ∃ u : O, IsUnit u ∧ ∃ x y : ℤ, u * α = coordinateElement x y ∧ x % 2 = 0 ∧ y % 2 = 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := coordEquiv.surjective α
  rw [coordEquiv_apply] at h2 ⊢
  dsimp only at h2 ⊢
  have h2' : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
    rw [← intCast_dvd_coordinateElement_iff]; exact_mod_cast h2
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exact absurd ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩ h2'
  · exact ⟨1, isUnit_one, a, b, one_mul _, ha, hb⟩
  · refine ⟨ω, isUnit_ω, -b, a - b, ?_, by omega, by omega⟩
    rw [ω_eq_coordinateElement, coordinateElement_mul]
    congr 1 <;> ring
  · refine ⟨ω ^ 2, isUnit_ω.pow 2, b - a, -a, ?_, by omega, by omega⟩
    rw [show ω ^ 2 = coordinateElement (-1) (-1) by
      simp only [coordinateElement, omega_eq_ω, Int.cast_neg, Int.cast_one]
      linear_combination ω_sq_add_ω_add_one, coordinateElement_mul]
    congr 1 <;> ring

lemma quadTab4_even_odd {x y : ℤ} (hx : x % 2 = 0) (hy : y % 2 = 1) :
    quadTab4 (x : ZMod 4) (y : ZMod 4) = if y % 4 = 1 then 1 else -1 := by
  rcases (show x % 4 = 0 ∨ x % 4 = 2 by omega) with hx4 | hx4 <;>
  rcases (show y % 4 = 1 ∨ y % 4 = 3 by omega) with hy4 | hy4 <;>
  · rw [intCast_zmod_eq_of_emod hx4, intCast_zmod_eq_of_emod hy4]
    simp only [hy4]
    decide

lemma quadTab3_eq_jacobiSym (n : ℤ) : quadTab3 (n : ZMod 3) = J(n | 3) := by
  rw [jacobiSym.mod_left n 3, ← ZMod.intCast_mod n 3]
  rcases (show n % ((3 : ℕ) : ℤ) = 0 ∨ n % ((3 : ℕ) : ℤ) = 1 ∨ n % ((3 : ℕ) : ℤ) = 2 by omega)
    with h | h | h
  · rw [h, show quadTab3 ((0 : ℤ) : ZMod 3) = 0 by decide]; norm_num
  · rw [h, show quadTab3 ((1 : ℤ) : ZMod 3) = 1 by decide]; norm_num
  · rw [h, show quadTab3 ((2 : ℤ) : ZMod 3) = -1 by decide]; norm_num

private lemma card_div_two_eq {l : ℕ} (hl : l % 2 = 1) :
    l ^ 2 / 2 = (l - 1) * ((l + 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = 2 * m + 1 := ⟨l / 2, by omega⟩
  have h1 : (2 * m + 1) ^ 2 = 2 * (2 * m * (m + 1)) + 1 := by ring
  rw [h1, show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  omega

lemma charP_res_neg_natCast {l : ℕ} (hl : l.Prime) [Fact (IsPrimaryPrime (-(l : O)))] :
    CharP (Res (-(l : O))) l := by
  rw [CharP.charP_iff_prime_eq_zero hl, ← map_natCast (red (-(l : O))), red_eq_zero_iff]
  exact ⟨-1, by ring⟩

lemma card_res_neg_natCast (l : ℕ) [Fact (IsPrimaryPrime (-(l : O)))] :
    Fintype.card (Res (-(l : O))) = l ^ 2 := by
  rw [← N_eq_card, N_neg, N_natCast]

/-- **Rational residue symbol**: `(d / q)₂ = J(d | N q)` for every primary prime `q ∤ 2 d`. -/
theorem quadraticChar_red_intCast {q : O} [hq : Fact (IsPrimaryPrime q)] {d : ℤ}
    (hq2 : ¬ q ∣ 2) (hqd : ¬ q ∣ (d : O)) :
    quadraticChar (Res q) (red q (d : O)) = J(d | N q) := by
  rcases isPrimaryPrime_cases hq.out with hp | ⟨l, hl, -, hql⟩
  · rw [map_intCast, quadraticChar_intCast_eq_jacobiSym hp (N_eq_card q).symm]
  · subst hql
    have : Fact l.Prime := ⟨hl⟩
    have : CharP (Res (-(l : O))) l := charP_res_neg_natCast hl
    have hl2 : l ≠ 2 := by rintro rfl; exact hq2 ⟨-1, by push_cast; ring⟩
    have hF : ringChar (Res (-(l : O))) ≠ 2 := by rw [ringChar.eq (Res (-(l : O))) l]; exact hl2
    have hx0 : red (-(l : O)) (d : O) ≠ 0 := fun h => hqd (red_eq_zero_iff.mp h)
    have hld : ¬ (l : ℤ) ∣ d := by
      intro h
      apply hqd
      have h' := Int.cast_dvd_cast (α := O) _ _ h
      rw [Int.cast_natCast] at h'
      exact neg_dvd.mpr h'
    have hg : d.gcd (l : ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hl).mpr
        (fun h => hld (Int.ofNat_dvd_left.mpr h)))
    have hfrob : (red (-(l : O)) (d : O)) ^ l = red (-(l : O)) (d : O) := by
      rw [map_intCast]
      have h := map_intCast (frobenius (Res (-(l : O))) l) d
      rwa [frobenius_def] at h
    have hpow : (red (-(l : O)) (d : O)) ^ (l - 1) = 1 := by
      have h1 : (red (-(l : O)) (d : O)) ^ (l - 1) * red (-(l : O)) (d : O) =
          1 * red (-(l : O)) (d : O) := by
        rw [← pow_succ, Nat.sub_add_cancel hl.one_le, hfrob, one_mul]
      exact mul_right_cancel₀ hx0 h1
    rw [N_neg, N_natCast, jacobiSym.pow_right, jacobiSym.sq_one hg,
      quadraticChar_eq_pow_of_char_ne_two hF hx0, card_res_neg_natCast,
      card_div_two_eq (hl.eq_two_or_odd.resolve_left hl2), pow_mul, hpow, one_pow]
    simp

/-- **Split supplement for `1 - ω`**: `(1 - ω / q)₂ = χ_{1-ω}(q)` at split primary primes. -/
theorem quadraticChar_red_one_sub_ω_split {q : O} [hq : Fact (IsPrimaryPrime q)]
    (hp : (N q).Prime) :
    quadraticChar (Res q) (red q (1 - ω)) = chiOneSubω q := by
  have h2q : ¬ (2 : O) ∣ q := by
    intro h
    have h4 := N_dvd_of_dvd h
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, N_natCast] at h4
    rcases hp.eq_one_or_self_of_dvd 2 (dvd_trans (by norm_num) h4) with h | h
    · norm_num at h
    · rw [← h] at h4; norm_num at h4
  obtain ⟨u, hu, x, y, hxy, hx, hy⟩ := exists_isUnit_mul_eq_even_odd h2q
  have hNq : N (coordinateElement x y) = N q := by
    rw [← hxy, N_mul, (isUnit_iff_N_eq_one u).mp hu, one_mul]
  have hpZ : ((N q : ℕ) : ℤ) = x ^ 2 - x * y + y ^ 2 := by
    rw [← hNq, N_coordinateElement_cast]
  have hgcd : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgO : (((x.gcd y : ℕ) : ℤ) : O) ∣ coordinateElement x y :=
      (intCast_dvd_coordinateElement_iff _ _ _).mpr ⟨Int.gcd_dvd_left x y, Int.gcd_dvd_right x y⟩
    have hN := N_dvd_of_dvd hgO
    rw [N_intCast, Int.natAbs_natCast, hNq] at hN
    rcases hp.eq_one_or_self_of_dvd _ (dvd_trans (dvd_pow_self _ two_ne_zero) hN) with h | h
    · exact h
    · exfalso
      rw [h] at hN
      have := Nat.le_of_dvd hp.pos hN
      nlinarith [hp.two_le]
  set w := red q ω with hw
  have hrel : ((x : ℤ) : Res q) + ((y : ℤ) : Res q) * w = 0 := by
    have h0 : red q (u * q) = 0 := by rw [map_mul, red_eq_zero_iff.mpr dvd_rfl, mul_zero]
    rw [hxy] at h0
    simpa only [coordinateElement, omega_eq_ω, map_add, map_mul, map_intCast] using h0
  have hw3 : w ^ 3 = 1 := red_ω_cube q
  have hw2 : w ^ 2 + w + 1 = 0 := by
    have h := congrArg (red q) ω_sq_add_ω_add_one
    simpa only [map_add, map_pow, map_one, map_zero] using h
  have hw0 : w ≠ 0 := red_ω_ne_zero hq.out.1
  have hy0 : ((y : ℤ) : Res q) ≠ 0 := by
    intro hy0
    have hx0 : ((x : ℤ) : Res q) = 0 := by rw [hy0, zero_mul, add_zero] at hrel; exact hrel
    have hqx : q ∣ (x : O) := red_eq_zero_iff.mp (by rw [map_intCast]; exact hx0)
    have hqy : q ∣ (y : O) := red_eq_zero_iff.mp (by rw [map_intCast]; exact hy0)
    have hpx : ((N q : ℕ) : ℤ) ∣ x := by
      have h := N_dvd_of_dvd hqx
      rw [N_intCast] at h
      exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h)
    have hpy : ((N q : ℕ) : ℤ) ∣ y := by
      have h := N_dvd_of_dvd hqy
      rw [N_intCast] at h
      exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h)
    rcases Int.isUnit_iff.mp (hgcd.isUnit_of_dvd' hpx hpy) with h | h
    · exact hp.one_lt.ne' (by exact_mod_cast h)
    · have := hp.pos; omega
  have hkey : red q (1 - ω) * ((y : ℤ) : Res q) ^ 2 =
      w ^ 2 * (((y - 2 * x) * y : ℤ) : Res q) := by
    have hx' : ((x : ℤ) : Res q) = -((y : ℤ) : Res q) * w := by linear_combination hrel
    rw [map_sub, map_one]
    push_cast
    rw [hx']
    linear_combination (-((y : ℤ) : Res q) ^ 2) * hw2 + (-2 * ((y : ℤ) : Res q) ^ 2) * hw3
  have hqc := congrArg (quadraticChar (Res q)) hkey
  rw [map_mul, map_mul, map_pow, map_pow, quadraticChar_sq_one hy0, quadraticChar_sq_one hw0,
    mul_one, one_mul] at hqc
  rw [hqc, quadraticChar_intCast_eq_jacobiSym hp (N_eq_card q).symm,
    jacobiSym_split_key hx hy hpZ hgcd, ← chiOneSubω_isUnit_mul hu q, hxy,
    chiOneSubω_coordinateElement]
  unfold chiCoord
  rw [quadTab4_even_odd hx hy, quadTab3_eq_jacobiSym]

/-- **Inert supplement for `1 - ω`**: `(1 - ω / -l)₂ = χ_{1-ω}(-l)` for `l ≡ 2 (mod 3)`, `l ≠ 2`,
via Frobenius `(1 + 2ω)^l = -(1 + 2ω)` in `𝔽_{l²}`. -/
theorem quadraticChar_red_one_sub_ω_inert {l : ℕ} (hl : l.Prime) (hl3 : l % 3 = 2) (hl2 : l ≠ 2)
    [hq : Fact (IsPrimaryPrime (-(l : O)))] :
    quadraticChar (Res (-(l : O))) (red (-(l : O)) (1 - ω)) = chiOneSubω (-(l : O)) := by
  have : Fact l.Prime := ⟨hl⟩
  have : CharP (Res (-(l : O))) l := charP_res_neg_natCast hl
  have hF : ringChar (Res (-(l : O))) ≠ 2 := by rw [ringChar.eq (Res (-(l : O))) l]; exact hl2
  have hlodd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl2
  set w := red (-(l : O)) ω with hw
  have hw3 : w ^ 3 = 1 := red_ω_cube _
  have hw2 : w ^ 2 + w + 1 = 0 := by
    have h := congrArg (red (-(l : O))) ω_sq_add_ω_add_one
    simpa only [map_add, map_pow, map_one, map_zero] using h
  have hw0 : w ≠ 0 := red_ω_ne_zero hq.out.1
  set s : Res (-(l : O)) := 1 + 2 * w with hs
  have hs2 : s ^ 2 = -3 := by rw [hs]; linear_combination 4 * hw2
  have h3 : (3 : Res (-(l : O))) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : Res (-(l : O))) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (Res (-(l : O))) l] at h'
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h'
    omega
  have hs0 : s ≠ 0 := by
    intro h
    apply h3
    rw [h] at hs2
    linear_combination hs2
  have hwl : w ^ l = w ^ 2 := by
    have hl' : l = 3 * (l / 3) + 2 := by omega
    calc w ^ l = w ^ (3 * (l / 3) + 2) := by rw [← hl']
      _ = w ^ 2 := by rw [pow_add, pow_mul, hw3, one_pow, one_mul]
  have hsl : s ^ l = -s := by
    have h1 : s ^ l = 1 + 2 * w ^ l := by
      have h := map_add (frobenius (Res (-(l : O))) l) 1 (2 * w)
      simp only [map_mul, map_one, map_ofNat, frobenius_def] at h
      rw [hs]; exact h
    rw [h1, hwl, hs]
    linear_combination 2 * hw2
  have hsl1 : s ^ (l - 1) = -1 := by
    have h : s ^ (l - 1) * s = -1 * s := by
      rw [← pow_succ, Nat.sub_add_cancel hl.one_le, hsl]; ring
    exact mul_right_cancel₀ hs0 h
  have hred : red (-(l : O)) (1 - ω) = w ^ 2 * s := by
    rw [map_sub, map_one, hs]
    linear_combination (-1) * hw2 + (-2) * hw3
  rw [hred, map_mul, map_pow, quadraticChar_sq_one hw0, one_mul,
    quadraticChar_eq_pow_of_char_ne_two hF hs0, card_res_neg_natCast,
    card_div_two_eq hlodd, pow_mul, hsl1]
  have hχ : chiOneSubω (-(l : O)) = chiCoord (l : ℤ) 0 := by
    rw [show (-(l : O)) = (-1) * coordinateElement (l : ℤ) 0 by
        simp only [coordinateElement, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]; ring,
      chiOneSubω_mul, chiOneSubω_neg_one, one_mul, chiOneSubω_coordinateElement]
  rw [hχ]
  unfold chiCoord
  rw [intCast_zmod_eq_of_emod (n := 3) (show ((l : ℤ) + 0) % ((3 : ℕ) : ℤ) = 2 by omega)]
  rcases (show l % 4 = 1 ∨ l % 4 = 3 by omega) with h4 | h4
  · have hodd : Odd ((l + 1) / 2) := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow,
      intCast_zmod_eq_of_emod (n := 4) (show (l : ℤ) % ((4 : ℕ) : ℤ) = 1 by omega)]
    simp only [show ¬ ((-1 : Res (-(l : O))) = 1) from Ring.neg_one_ne_one_of_char_ne_two hF,
      ↓reduceIte]
    decide
  · have hev : Even ((l + 1) / 2) := Nat.even_iff.mpr (by omega)
    rw [hev.neg_one_pow,
      intCast_zmod_eq_of_emod (n := 4) (show (l : ℤ) % ((4 : ℕ) : ℤ) = 3 by omega)]
    simp only [↓reduceIte]
    decide

/-- `(1 - ω / q)₂ = χ_{1-ω}(q)` for every primary prime `q ∤ 2`. -/
theorem quadraticChar_red_one_sub_ω {q : O} [hq : Fact (IsPrimaryPrime q)] (hq2 : ¬ q ∣ 2) :
    quadraticChar (Res q) (red q (1 - ω)) = chiOneSubω q := by
  rcases isPrimaryPrime_cases hq.out with hp | ⟨l, hl, hl3, hql⟩
  · exact quadraticChar_red_one_sub_ω_split hp
  · subst hql
    have hl2 : l ≠ 2 := by rintro rfl; exact hq2 ⟨-1, by push_cast; ring⟩
    exact quadraticChar_red_one_sub_ω_inert hl hl3 hl2

/-- **Quadratic reciprocity for the family**: `((1 - ω) d / q)₂ = χ_{(1-ω)d}(q)` for every primary
prime `q ∤ 2 d`. -/
theorem quadraticChar_red_quadKummer {q : O} [Fact (IsPrimaryPrime q)] {d : ℤ} (hq2 : ¬ q ∣ 2)
    (hqd : ¬ q ∣ (d : O)) :
    quadraticChar (Res q) (red q ((1 - ω) * (d : O))) = quadVal d q := by
  rw [map_mul, map_mul, quadraticChar_red_one_sub_ω hq2, quadraticChar_red_intCast hq2 hqd,
    quadVal]

/-! ### Section 5: Ramified quadratic conductors and the Kummer field `K(√c)` -/

/-- A nonzero Kummer radicand `c : O`, squarefree in `O`, with `2 ∣ c`: every prime dividing
`2 c` divides `c` exactly once, so `K(√c) / K` is ramified at every prime dividing `2 c`. -/
def IsRamifiedQuadConductor (c : O) : Prop :=
  c ≠ 0 ∧ (∀ π : O, Prime π → π ∣ c → ¬ π ^ 2 ∣ c) ∧ (2 : O) ∣ c

lemma prime_two_O : Prime (2 : O) := by
  have h := prime_natCast_of_mod_three_eq_two Nat.prime_two (by norm_num)
  simpa using h

/-- Any `c` with `IsRamifiedQuadConductor c` is not a square in `O`. -/
theorem not_isSquare_of_isRamifiedQuadConductor {c : O} (hc : IsRamifiedQuadConductor c) :
    ¬ ∃ x : O, x ^ 2 = c := by
  rintro ⟨x, rfl⟩
  have h2x : (2 : O) ∣ x := prime_two_O.dvd_of_dvd_pow hc.2.2
  exact hc.2.1 2 prime_two_O hc.2.2 (pow_dvd_pow_of_dvd h2x 2)

/-- The quadratic Kummer polynomial `X ^ 2 - C (c : K) : K[X]`. -/
def quadPoly (c : O) : K[X] := X ^ 2 - C (c : K)

lemma quadPoly_ne_zero (c : O) : quadPoly c ≠ 0 :=
  (monic_X_pow_sub_C (c : K) (by norm_num)).ne_zero

lemma quadPoly_natDegree (c : O) : (quadPoly c).natDegree = 2 := natDegree_X_pow_sub_C

/-- `quadPoly c` is irreducible over `K = ℚ(ω)` whenever `IsRamifiedQuadConductor c`. -/
theorem irreducible_quadPoly {c : O} (hc : IsRamifiedQuadConductor c) :
    Irreducible (quadPoly c) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun r hr => ?_
  have hint_O : IsIntegral O r := by
    refine ⟨X ^ 2 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.mpr hr
  have hint_Z : IsIntegral ℤ r := isIntegral_trans (A := O) r hint_O
  let x : O := ⟨r, hint_Z⟩
  have hx2 : x ^ 2 = c := by
    apply Subtype.ext
    change r ^ 2 = (c : K)
    exact hr
  exact not_isSquare_of_isRamifiedQuadConductor hc ⟨x, hx2⟩

/-- The quadratic Kummer number field `L = ℚ(ω, √c) = AdjoinRoot (X^2 - C (c : K))`. -/
def QuadraticKummerField (c : O) (_hc : IsRamifiedQuadConductor c) : Type :=
  AdjoinRoot (quadPoly c)

section KummerFieldInstances

variable (c : O) (hc : IsRamifiedQuadConductor c)

instance instFieldQuadraticKummerField : Field (QuadraticKummerField c hc) :=
  let : Fact (Irreducible (quadPoly c)) := ⟨irreducible_quadPoly hc⟩
  inferInstanceAs (Field (AdjoinRoot (quadPoly c)))

instance instAlgebraKQuadraticKummerField : Algebra K (QuadraticKummerField c hc) :=
  inferInstanceAs (Algebra K (AdjoinRoot (quadPoly c)))

instance instCharZeroQuadraticKummerField : CharZero (QuadraticKummerField c hc) :=
  charZero_of_injective_algebraMap (algebraMap K (QuadraticKummerField c hc)).injective

instance instIsScalarTowerQKQuadraticKummerField :
    IsScalarTower ℚ K (QuadraticKummerField c hc) :=
  IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (QuadraticKummerField c hc))
      ((algebraMap K (QuadraticKummerField c hc)).comp (algebraMap ℚ K))) q

/-- Power basis `1, √c` of `QuadraticKummerField c hc` over `K`. -/
def quadPowerBasis : PowerBasis K (QuadraticKummerField c hc) :=
  AdjoinRoot.powerBasis (quadPoly_ne_zero c)

lemma quadPowerBasis_dim : (quadPowerBasis c hc).dim = 2 := by
  simp [quadPowerBasis, AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

instance instFiniteDimensionalKQuadraticKummerField :
    FiniteDimensional K (QuadraticKummerField c hc) :=
  (quadPowerBasis c hc).finite

instance instNumberFieldQuadraticKummerField : NumberField (QuadraticKummerField c hc) where
  to_charZero := instCharZeroQuadraticKummerField c hc
  to_finiteDimensional := Module.Finite.trans K (QuadraticKummerField c hc)

lemma finrank_K_quadraticKummerField : Module.finrank K (QuadraticKummerField c hc) = 2 := by
  rw [(quadPowerBasis c hc).finrank, quadPowerBasis_dim]

lemma finrank_rat_quadraticKummerField : Module.finrank ℚ (QuadraticKummerField c hc) = 4 := by
  have hK : Module.finrank ℚ K = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [hfr, Nat.totient_prime Nat.prime_three]
  rw [← Module.finrank_mul_finrank ℚ K (QuadraticKummerField c hc), hK,
    finrank_K_quadraticKummerField c hc]

lemma finrank_O_ringOfIntegers_quadraticKummerField :
    Module.finrank O (𝓞 (QuadraticKummerField c hc)) = 2 := by
  have hfin : Module.Finite O (𝓞 (QuadraticKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (QuadraticKummerField c hc))
  have hfree : Module.Free O (𝓞 (QuadraticKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have h2 : Module.finrank ℤ O = 2 := by
    have hfr := IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
    rw [NumberField.RingOfIntegers.rank, hfr, Nat.totient_prime Nat.prime_three]
  have h4 : Module.finrank ℤ (𝓞 (QuadraticKummerField c hc)) = 4 := by
    rw [NumberField.RingOfIntegers.rank, finrank_rat_quadraticKummerField c hc]
  have hmul : Module.finrank ℤ O * Module.finrank O (𝓞 (QuadraticKummerField c hc)) =
      Module.finrank ℤ (𝓞 (QuadraticKummerField c hc)) :=
    Module.finrank_mul_finrank ℤ O (𝓞 (QuadraticKummerField c hc))
  rw [h2, h4] at hmul
  omega

/-- The root `√c` in `QuadraticKummerField c hc`. -/
def sqrtRootL : QuadraticKummerField c hc := AdjoinRoot.root (quadPoly c)

lemma sqrtRootL_sq :
    sqrtRootL c hc ^ 2 = algebraMap K (QuadraticKummerField c hc) (c : K) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (quadPoly c)) (AdjoinRoot.root (quadPoly c))
      (X ^ 2 - C (c : K)) = 0 := AdjoinRoot.eval₂_root (quadPoly c)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `√c` as an element of the ring of integers `𝓞 (QuadraticKummerField c hc)`. -/
def sqrtRoot : 𝓞 (QuadraticKummerField c hc) :=
  ⟨sqrtRootL c hc, by
    have hint_O : IsIntegral O (sqrtRootL c hc) := by
      refine ⟨X ^ 2 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact sqrtRootL_sq c hc
    exact isIntegral_trans (A := O) (sqrtRootL c hc) hint_O⟩

lemma sqrtRoot_sq :
    sqrtRoot c hc ^ 2 = algebraMap O (𝓞 (QuadraticKummerField c hc)) c := by
  apply Subtype.ext
  change sqrtRootL c hc ^ 2 = algebraMap K (QuadraticKummerField c hc) (c : K)
  exact sqrtRootL_sq c hc

/-! ### Section 6: Trace conductor `(2 * c) * x ∈ O[√c]` -/

private def quadBasis : Module.Basis (Fin 2) K (QuadraticKummerField c hc) :=
  (quadPowerBasis c hc).basis.reindex (finCongr (quadPowerBasis_dim c hc))

private lemma quadBasis_apply (i : Fin 2) :
    quadBasis c hc i = sqrtRootL c hc ^ (i : ℕ) := by
  rw [quadBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

private lemma quadBasis_zero : quadBasis c hc 0 = 1 := by
  rw [quadBasis_apply]; simp

private lemma quadBasis_one : quadBasis c hc 1 = sqrtRootL c hc := by
  rw [quadBasis_apply]; simp

private lemma trace_sqrtRootL_pow :
    Algebra.trace K (QuadraticKummerField c hc) 1 = 2 ∧
    Algebra.trace K (QuadraticKummerField c hc) (sqrtRootL c hc) = 0 := by
  let b := quadBasis c hc
  have h1 : Algebra.trace K (QuadraticKummerField c hc) 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have hdiag : ∀ i : Fin 2, Algebra.leftMulMatrix b 1 i i = 1 := fun i => by
      rw [Algebra.leftMulMatrix_eq_repr_mul, one_mul, b.repr_self, Finsupp.single_eq_same]
    simp only [Matrix.diag_apply, hdiag, Fin.sum_univ_two]
    norm_num
  have hα : Algebra.trace K (QuadraticKummerField c hc) (sqrtRootL c hc) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    have h0 : Algebra.leftMulMatrix b (sqrtRootL c hc) 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 0 = 1 from quadBasis_zero c hc, mul_one,
        show sqrtRootL c hc = b 1 from (quadBasis_one c hc).symm, b.repr_self]
      simp
    have h1' : Algebra.leftMulMatrix b (sqrtRootL c hc) 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, show b 1 = sqrtRootL c hc from quadBasis_one c hc,
        ← sq, sqrtRootL_sq c hc,
        show algebraMap K (QuadraticKummerField c hc) (c : K) = (c : K) • b 0 by
          rw [show b 0 = 1 from quadBasis_zero c hc, Algebra.smul_def, mul_one],
        map_smul, b.repr_self]
      simp
    simp only [Matrix.diag_apply, Fin.sum_univ_two, h0, h1', add_zero]
  exact ⟨h1, hα⟩

/-- **Trace conductor**: for every `x ∈ 𝓞 (QuadraticKummerField c hc)`, `(2 * c) * x` lies in
`O[√c]`, with coordinates `b₀, b₁ : O`. -/
theorem two_mul_c_mul_mem_adjoin (x : 𝓞 (QuadraticKummerField c hc)) :
    ∃ b₀ b₁ : O,
      algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) * x =
        algebraMap O (𝓞 (QuadraticKummerField c hc)) b₀ +
        algebraMap O (𝓞 (QuadraticKummerField c hc)) b₁ * sqrtRoot c hc := by
  let b := quadBasis c hc
  set a₀ : K := b.repr (x : QuadraticKummerField c hc) 0
  set a₁ : K := b.repr (x : QuadraticKummerField c hc) 1
  have hx_eq : (x : QuadraticKummerField c hc) =
      algebraMap K (QuadraticKummerField c hc) a₀ +
      algebraMap K (QuadraticKummerField c hc) a₁ * sqrtRootL c hc := by
    have hsum := (b.sum_repr (x : QuadraticKummerField c hc)).symm
    rw [Fin.sum_univ_two, show b 0 = 1 from quadBasis_zero c hc,
      show b 1 = sqrtRootL c hc from quadBasis_one c hc] at hsum
    simpa [a₀, a₁, Algebra.smul_def, mul_one] using hsum
  obtain ⟨htr1, htrα⟩ := trace_sqrtRootL_pow c hc
  have htr_x : Algebra.trace K (QuadraticKummerField c hc) (x : QuadraticKummerField c hc) =
      2 * a₀ := by
    rw [hx_eq, map_add]
    have h0 : Algebra.trace K (QuadraticKummerField c hc) (algebraMap K _ a₀) = 2 * a₀ := by
      rw [← mul_one (algebraMap K _ a₀), ← Algebra.smul_def, map_smul, htr1, smul_eq_mul,
        mul_comm]
    have h1 : Algebra.trace K (QuadraticKummerField c hc)
        (algebraMap K _ a₁ * sqrtRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    rw [h0, h1, add_zero]
  have htr_αx : Algebra.trace K (QuadraticKummerField c hc)
      ((sqrtRoot c hc * x : 𝓞 (QuadraticKummerField c hc)) : QuadraticKummerField c hc) =
      2 * (c : K) * a₁ := by
    have hmul : ((sqrtRoot c hc * x : 𝓞 (QuadraticKummerField c hc)) :
        QuadraticKummerField c hc) =
        algebraMap K _ a₀ * sqrtRootL c hc + algebraMap K _ (a₁ * (c : K)) := by
      change sqrtRootL c hc * (x : QuadraticKummerField c hc) = _
      rw [hx_eq, map_mul]
      have hc2 := sqrtRootL_sq c hc
      linear_combination algebraMap K (QuadraticKummerField c hc) a₁ * hc2
    rw [hmul, map_add]
    have h0 : Algebra.trace K (QuadraticKummerField c hc)
        (algebraMap K _ a₀ * sqrtRootL c hc) = 0 := by
      rw [← Algebra.smul_def, map_smul, htrα, smul_zero]
    have h1 : Algebra.trace K (QuadraticKummerField c hc) (algebraMap K _ (a₁ * (c : K))) =
        2 * (c : K) * a₁ := by
      rw [← mul_one (algebraMap K _ (a₁ * (c : K))), ← Algebra.smul_def, map_smul, htr1,
        smul_eq_mul]
      ring
    rw [h0, h1, zero_add]
  have hint0 : IsIntegral ℤ (2 * a₀) := by
    rw [← htr_x]; exact isIntegral_trace x.2
  have hint1 : IsIntegral ℤ (2 * (c : K) * a₁) := by
    rw [← htr_αx]; exact isIntegral_trace (sqrtRoot c hc * x).2
  refine ⟨c * ⟨2 * a₀, hint0⟩, ⟨2 * (c : K) * a₁, hint1⟩, ?_⟩
  apply Subtype.ext
  change algebraMap K (QuadraticKummerField c hc) ((2 * c : O) : K) *
      (x : QuadraticKummerField c hc) =
    algebraMap K (QuadraticKummerField c hc) ((c * ⟨2 * a₀, hint0⟩ : O) : K) +
    algebraMap K (QuadraticKummerField c hc) (2 * (c : K) * a₁) * sqrtRootL c hc
  have h2c : ((2 * c : O) : K) = 2 * (c : K) := by
    change ((2 : O) : K) * (c : K) = 2 * (c : K)
    rw [show ((2 : O) : K) = 2 from rfl]
  have hc0 : ((c * ⟨2 * a₀, hint0⟩ : O) : K) = (c : K) * (2 * a₀) := rfl
  rw [hx_eq, h2c, hc0]
  simp only [map_mul, map_ofNat]
  ring

lemma adjoin_coords_unique {b₀ b₁ d₀ d₁ : O}
    (h : algebraMap O (𝓞 (QuadraticKummerField c hc)) b₀ +
        algebraMap O (𝓞 (QuadraticKummerField c hc)) b₁ * sqrtRoot c hc =
      algebraMap O (𝓞 (QuadraticKummerField c hc)) d₀ +
        algebraMap O (𝓞 (QuadraticKummerField c hc)) d₁ * sqrtRoot c hc) :
    b₀ = d₀ ∧ b₁ = d₁ := by
  let b := quadBasis c hc
  have hL : (b₀ : K) • b 0 + (b₁ : K) • b 1 = (d₀ : K) • b 0 + (d₁ : K) • b 1 := by
    have h' := congrArg
      (Subtype.val : 𝓞 (QuadraticKummerField c hc) → QuadraticKummerField c hc) h
    change algebraMap K (QuadraticKummerField c hc) (b₀ : K) +
        algebraMap K (QuadraticKummerField c hc) (b₁ : K) * sqrtRootL c hc =
      algebraMap K (QuadraticKummerField c hc) (d₀ : K) +
        algebraMap K (QuadraticKummerField c hc) (d₁ : K) * sqrtRootL c hc at h'
    simp only [show b 0 = 1 from quadBasis_zero c hc,
      show b 1 = sqrtRootL c hc from quadBasis_one c hc, Algebra.smul_def, mul_one]
    exact h'
  have hcoord : ∀ (x₀ x₁ : K) (i : Fin 2), b.repr (x₀ • b 0 + x₁ • b 1) i = ![x₀, x₁] i := by
    intro x₀ x₁ i
    fin_cases i <;> simp [map_add, b.repr_self]
  have h0 : (b₀ : K) = (d₀ : K) := by
    have := congrArg (fun v => b.repr v 0) hL
    simpa only [hcoord, Matrix.cons_val_zero] using this
  have h1 : (b₁ : K) = (d₁ : K) := by
    have := congrArg (fun v => b.repr v 1) hL
    simpa only [hcoord, Matrix.cons_val_one, Matrix.cons_val_zero] using this
  exact ⟨Subtype.ext h0, Subtype.ext h1⟩

end KummerFieldInstances

/-! ### Section 7: Local splitting at EVERY prime `v` of `O = ℤ[ω]` -/

/-- `χ` realizes the quadratic residue symbol `(c / ·)₂` on prime ideals of `O`: it vanishes at
primes dividing `c`, and equals `1` or `-1` at every other prime `q` according to whether `c` is
a square modulo `q`. -/
structure IsQuadResidueCharOf (χ : Character) (c : O) : Prop where
  ram : ∀ q : O, Prime q → q ∣ c → idealChar χ (Ideal.span ({q} : Set O)) = 0
  sq : ∀ q : O, Prime q → ¬ q ∣ c → (∃ r : O, q ∣ r ^ 2 - c) →
    idealChar χ (Ideal.span ({q} : Set O)) = 1
  nsq : ∀ q : O, Prime q → ¬ q ∣ c → (¬ ∃ r : O, q ∣ r ^ 2 - c) →
    idealChar χ (Ideal.span ({q} : Set O)) = -1

section LocalSplitting

variable {c : O} (hc : IsRamifiedQuadConductor c)

private lemma algebraMap_O_OL_injective' (L : Type*) [Field L] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap O (𝓞 L)) := by
  intro a b hab
  have h1 : algebraMap K L (a : K) = algebraMap K L (b : K) :=
    congrArg (Subtype.val : 𝓞 L → L) hab
  exact Subtype.ext ((algebraMap K L).injective h1)

private lemma natCast_pow_cpow' (m f : ℕ) (s : ℂ) :
    (((m ^ f : ℕ) : ℂ)) ^ s = ((m : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

private lemma heightOne_exists_prime_gen' (v : HeightOneSpectrum O) :
    ∃ q : O, Prime q ∧ v.asIdeal = Ideal.span ({q} : Set O) := by
  set q := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : v.asIdeal = Ideal.span ({q} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hq0 : q ≠ 0 := fun h => v.ne_bot (by rw [hspan, h, Ideal.span_singleton_zero])
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hspan ▸ v.isPrime)
  exact ⟨q, hqp, hspan⟩

/-- Ideal valuation `valQ Q I = (normalizedFactors I).count Q` in `𝓞 L`. -/
private def valQ (Q I : Ideal (𝓞 (QuadraticKummerField c hc))) : ℕ :=
  (normalizedFactors I).count Q

private lemma valQ_mul {Q I J : Ideal (𝓞 (QuadraticKummerField c hc))} (hI : I ≠ ⊥)
    (hJ : J ≠ ⊥) : valQ hc Q (I * J) = valQ hc Q I + valQ hc Q J := by
  unfold valQ
  rw [normalizedFactors_mul hI hJ, Multiset.count_add]

private lemma valQ_pow {Q I : Ideal (𝓞 (QuadraticKummerField c hc))} (n : ℕ) :
    valQ hc Q (I ^ n) = n * valQ hc Q I := by
  unfold valQ
  rw [normalizedFactors_pow, Multiset.count_nsmul]

private lemma pow_dvd_iff_le_valQ {Q I : Ideal (𝓞 (QuadraticKummerField c hc))}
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

private lemma mem_pow_iff_le_valQ {Q : Ideal (𝓞 (QuadraticKummerField c hc))}
    (hQp : Q.IsPrime) (hQ0 : Q ≠ ⊥) {x : 𝓞 (QuadraticKummerField c hc)} (hx : x ≠ 0) (k : ℕ) :
    x ∈ Q ^ k ↔ k ≤ valQ hc Q (Ideal.span ({x} : Set _)) := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  exact pow_dvd_iff_le_valQ hc hQp hQ0 (Ideal.span_singleton_eq_bot.not.mpr hx) k

private lemma valQ_map_not_dvd {q u : O} (hq : Prime q)
    {Q : Ideal (𝓞 (QuadraticKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) (hu : ¬ q ∣ u) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) u} : Set _)) = 0 := by
  have halg_inj := algebraMap_O_OL_injective' (QuadraticKummerField c hc)
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have := hlo.over
    rw [h0, Ideal.under_def,
      Ideal.comap_bot_of_injective (algebraMap O (𝓞 (QuadraticKummerField c hc))) halg_inj]
      at this
    exact hq.ne_zero (Ideal.span_singleton_eq_bot.mp this)
  have hu0 : algebraMap O (𝓞 (QuadraticKummerField c hc)) u ≠ 0 := by
    intro h0
    have : u = 0 := halg_inj (by rwa [map_zero])
    exact hu (by rw [this]; exact dvd_zero q)
  by_contra hne
  have hge1 : 1 ≤ valQ hc Q
      (Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) u} : Set _)) :=
    Nat.pos_of_ne_zero hne
  have hmem : algebraMap O (𝓞 (QuadraticKummerField c hc)) u ∈ Q := by
    simpa [pow_one] using (mem_pow_iff_le_valQ hc hQp hQ0 hu0 1).mpr hge1
  have hu_mem : u ∈ Ideal.span ({q} : Set O) := by
    rw [hlo.over, Ideal.mem_comap]; exact hmem
  exact hu (Ideal.mem_span_singleton.mp hu_mem)

private lemma valQ_map_gen {q : O} (hq : Prime q)
    {Q : Ideal (𝓞 (QuadraticKummerField c hc))}
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    valQ hc Q (Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) q} : Set _)) =
      Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_injective' (QuadraticKummerField c hc)
  have hmap : (Ideal.span ({q} : Set O)).map (algebraMap O (𝓞 (QuadraticKummerField c hc))) =
      Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) q} : Set _) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hne : (Ideal.span ({q} : Set O)).map
      (algebraMap O (𝓞 (QuadraticKummerField c hc))) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact hq.ne_zero (halg_inj (by rwa [map_zero]))
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span ({q} : Set O)) Q hne
  rw [hmap] at h
  exact h.symm

/-- **Ramified primes `q ∣ c`**: every prime `Q` above `(q)` has `2 ∣ e(Q/v)`. -/
private lemma two_dvd_ramificationIdx_of_dvd {q : O} (hq : Prime q) (hqc : q ∣ c)
    {Q : Ideal (𝓞 (QuadraticKummerField c hc))} (hQp : Q.IsPrime)
    (hlo : Q.LiesOver (Ideal.span ({q} : Set O))) :
    2 ∣ Q.ramificationIdx O := by
  have halg_inj := algebraMap_O_OL_injective' (QuadraticKummerField c hc)
  obtain ⟨u, hu⟩ := hqc
  have hqu : ¬ q ∣ u := fun h => hc.2.1 q hq ⟨u, hu⟩ (by
    obtain ⟨w, rfl⟩ := h; exact ⟨w, by rw [hu]; ring⟩)
  have hu0 : u ≠ 0 := fun h0 => hc.1 (by rw [hu, h0, mul_zero])
  have hc_span : Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) c} : Set _) =
      Ideal.span ({sqrtRoot c hc} : Set _) ^ 2 := by
    rw [Ideal.span_singleton_pow, sqrtRoot_sq]
  have hval1 : valQ hc Q
      (Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) c} : Set _)) =
      2 * valQ hc Q (Ideal.span ({sqrtRoot c hc} : Set _)) := by
    rw [hc_span, valQ_pow hc 2]
  have hval2 : valQ hc Q
      (Ideal.span ({algebraMap O (𝓞 (QuadraticKummerField c hc)) c} : Set _)) =
      Q.ramificationIdx O := by
    have hceq : algebraMap O (𝓞 (QuadraticKummerField c hc)) c =
        algebraMap O (𝓞 (QuadraticKummerField c hc)) q *
        algebraMap O (𝓞 (QuadraticKummerField c hc)) u := by
      rw [← map_mul]; exact congrArg _ hu
    rw [hceq, ← Ideal.span_singleton_mul_span_singleton,
      valQ_mul hc
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hq.ne_zero (halg_inj (by rwa [map_zero]))))
        (Ideal.span_singleton_eq_bot.not.mpr (fun h => hu0 (halg_inj (by rwa [map_zero])))),
      valQ_map_gen hc hq hlo, valQ_map_not_dvd hc hq hQp hlo hqu, add_zero]
  rw [← hval2, hval1]
  exact dvd_mul_right 2 _

private def quadCoords (x : 𝓞 (QuadraticKummerField c hc)) : O × O :=
  let h := two_mul_c_mul_mem_adjoin c hc x
  (h.choose, h.choose_spec.choose)

private lemma quadCoords_spec (x : 𝓞 (QuadraticKummerField c hc)) :
    algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) * x =
      algebraMap O (𝓞 (QuadraticKummerField c hc)) (quadCoords hc x).1 +
      algebraMap O (𝓞 (QuadraticKummerField c hc)) (quadCoords hc x).2 * sqrtRoot c hc :=
  (two_mul_c_mul_mem_adjoin c hc x).choose_spec.choose_spec

private lemma quadCoords_eq {x : 𝓞 (QuadraticKummerField c hc)} {b₀ b₁ : O}
    (h : algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) * x =
      algebraMap O (𝓞 (QuadraticKummerField c hc)) b₀ +
      algebraMap O (𝓞 (QuadraticKummerField c hc)) b₁ * sqrtRoot c hc) :
    quadCoords hc x = (b₀, b₁) := by
  obtain ⟨h0, h1⟩ := adjoin_coords_unique c hc ((quadCoords_spec hc x).symm.trans h)
  exact Prod.ext h0 h1

/-- Explicit ring hom `𝓞 (QuadraticKummerField c hc) →+* O ⧸ (q)` sending `√c ↦ r` when `2 c` is
a unit modulo `q` and `r ^ 2 ≡ c (mod q)`. -/
private def splitHom {q : O} (hu : IsUnit (red q (2 * c))) {r : Res q} (hr2 : r ^ 2 = red q c) :
    𝓞 (QuadraticKummerField c hc) →+* Res q :=
  let ι : Res q := ((hu.unit⁻¹ : (Res q)ˣ) : Res q)
  have hι : ι * red q (2 * c) = 1 := hu.val_inv_mul
  let evalR : O × O → Res q := fun b => red q b.1 + red q b.2 * r
  { toFun := fun x => ι * evalR (quadCoords hc x)
    map_one' := by
      have h1 : quadCoords hc 1 = (2 * c, 0) := quadCoords_eq hc (by simp)
      rw [h1]
      simp only [evalR, map_zero, zero_mul, add_zero, hι]
    map_zero' := by
      have h0 : quadCoords hc 0 = (0, 0) := quadCoords_eq hc (by simp)
      rw [h0]
      simp [evalR]
    map_add' := fun x y => by
      have hxy : quadCoords hc (x + y) =
          ((quadCoords hc x).1 + (quadCoords hc y).1,
            (quadCoords hc x).2 + (quadCoords hc y).2) :=
        quadCoords_eq hc (by
          rw [mul_add, quadCoords_spec hc x, quadCoords_spec hc y]
          simp only [map_add]
          ring)
      rw [hxy]
      simp only [evalR, map_add]
      ring
    map_mul' := fun x y => by
      set a₀ := (quadCoords hc x).1
      set a₁ := (quadCoords hc x).2
      set b₀ := (quadCoords hc y).1
      set b₁ := (quadCoords hc y).2
      set d₀ := (quadCoords hc (x * y)).1
      set d₁ := (quadCoords hc (x * y)).2
      have hmul : algebraMap O (𝓞 (QuadraticKummerField c hc)) ((2 * c) * d₀) +
          algebraMap O (𝓞 (QuadraticKummerField c hc)) ((2 * c) * d₁) * sqrtRoot c hc =
          algebraMap O (𝓞 (QuadraticKummerField c hc)) (a₀ * b₀ + c * (a₁ * b₁)) +
          algebraMap O (𝓞 (QuadraticKummerField c hc)) (a₀ * b₁ + a₁ * b₀) * sqrtRoot c hc := by
        have hL : algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) *
            (algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) * (x * y)) =
            (algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) * x) *
            (algebraMap O (𝓞 (QuadraticKummerField c hc)) (2 * c) * y) := by ring
        rw [quadCoords_spec hc (x * y), quadCoords_spec hc x, quadCoords_spec hc y] at hL
        have hα2 := sqrtRoot_sq c hc
        simp only [map_mul, map_add] at hL ⊢
        linear_combination hL + algebraMap O _ a₁ * algebraMap O _ b₁ * hα2
      obtain ⟨h0, h1⟩ := adjoin_coords_unique c hc hmul
      have hprod : red q (2 * c) * evalR (quadCoords hc (x * y)) =
          evalR (quadCoords hc x) * evalR (quadCoords hc y) := by
        have hr0 : red q (2 * c) * red q d₀ = red q (a₀ * b₀ + c * (a₁ * b₁)) := by
          rw [← map_mul, h0]
        have hr1 : red q (2 * c) * red q d₁ = red q (a₀ * b₁ + a₁ * b₀) := by
          rw [← map_mul, h1]
        simp only [evalR, map_add, map_mul] at hr0 hr1 ⊢
        linear_combination hr0 + r * hr1 - red q a₁ * red q b₁ * hr2
      calc
        ι * evalR (quadCoords hc (x * y))
            = ι * (ι * (red q (2 * c) * evalR (quadCoords hc (x * y)))) := by
              rw [← mul_assoc ι (red q (2 * c)), hι, one_mul]
        _ = ι * (ι * (evalR (quadCoords hc x) * evalR (quadCoords hc y))) := by rw [hprod]
        _ = (ι * evalR (quadCoords hc x)) * (ι * evalR (quadCoords hc y)) := by ring }

private lemma splitHom_algebraMap {q : O} (hu : IsUnit (red q (2 * c))) {r : Res q}
    (hr2 : r ^ 2 = red q c) (a : O) :
    splitHom hc hu hr2 (algebraMap O (𝓞 (QuadraticKummerField c hc)) a) = red q a := by
  have hι : ((hu.unit⁻¹ : (Res q)ˣ) : Res q) * red q (2 * c) = 1 := hu.val_inv_mul
  dsimp only [splitHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hka : quadCoords hc (algebraMap O (𝓞 (QuadraticKummerField c hc)) a) = (2 * c * a, 0) :=
    quadCoords_eq hc (by simp [map_mul])
  rw [hka]
  simp only [map_zero, zero_mul, add_zero]
  rw [map_mul (red q) (2 * c) a, ← mul_assoc, hι, one_mul]

private lemma splitHom_sqrtRoot {q : O} (hu : IsUnit (red q (2 * c))) {r : Res q}
    (hr2 : r ^ 2 = red q c) :
    splitHom hc hu hr2 (sqrtRoot c hc) = r := by
  have hι : ((hu.unit⁻¹ : (Res q)ˣ) : Res q) * red q (2 * c) = 1 := hu.val_inv_mul
  dsimp only [splitHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hkα : quadCoords hc (sqrtRoot c hc) = (0, 2 * c) :=
    quadCoords_eq hc (by simp)
  rw [hkα]
  simp only [map_zero, zero_add]
  rw [← mul_assoc, hι, one_mul]

private lemma ker_splitHom_mem_primesOver {q : O} (hq : Prime q) (hu : IsUnit (red q (2 * c)))
    {r : Res q} (hr2 : r ^ 2 = red q c) :
    RingHom.ker (splitHom hc hu hr2) ∈ (Ideal.span ({q} : Set O)).primesOver
      (𝓞 (QuadraticKummerField c hc)) := by
  have : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
  let _ : Field (Res q) := Ideal.Quotient.field _
  have hpr : (RingHom.ker (splitHom hc hu hr2)).IsPrime := RingHom.ker_isPrime (splitHom hc hu hr2)
  have hlo : (RingHom.ker (splitHom hc hu hr2)).LiesOver (Ideal.span ({q} : Set O)) := by
    constructor
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, splitHom_algebraMap, red_eq_zero_iff,
      Ideal.mem_span_singleton]
  exact ⟨hpr, hlo⟩

/-- **Exact `v`-local Euler factor identity** for EVERY prime `v : HeightOneSpectrum O`, for any
character `χ` realizing the quadratic residue symbol `(c / ·)₂`. -/
theorem local_euler_factor_quadKummer {χ : Character} (hχ : IsQuadResidueCharOf χ c)
    (v : HeightOneSpectrum O) (s : ℂ) :
    have : Module.Finite O (𝓞 (QuadraticKummerField c hc)) :=
      Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (QuadraticKummerField c hc))
    let : Fintype (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc))) :=
      Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)))
    (∏ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
      ∏ i : Fin 2,
        (1 - idealChar (![trivCharacter, χ] i) v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have : Module.Finite O (𝓞 (QuadraticKummerField c hc)) :=
    Module.Finite.of_restrictScalars_finite ℤ O (𝓞 (QuadraticKummerField c hc))
  have : Module.Free O (𝓞 (QuadraticKummerField c hc)) :=
    Module.free_of_finite_type_torsion_free'
  have : Module.Flat O (𝓞 (QuadraticKummerField c hc)) := Module.Flat.of_free
  let : Fintype (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc))) :=
    Fintype.ofFinite (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)))
  have hsum_ef :
      ∑ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
        P.1.ramificationIdx O * P.1.inertiaDeg O = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 (QuadraticKummerField c hc)),
      finrank_O_ringOfIntegers_quadraticKummerField c hc]
  have hpos_ef : ∀ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
      1 ≤ P.1.ramificationIdx O ∧ 1 ≤ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    exact ⟨P.1.ramificationIdx_pos O, P.1.inertiaDeg_pos O⟩
  have hnorm_P : ∀ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
      Ideal.absNorm P.1 = Ideal.absNorm v.asIdeal ^ P.1.inertiaDeg O := fun P => by
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver v.asIdeal := P.2.2
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1).symm
  have hne_emp : Nonempty (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc))) := by
    by_contra hemp
    have h0 : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)))) =
        ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)
    rw [h0, Finset.sum_empty] at hsum_ef
    omega
  have hunique : ∀ P₀ : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
      2 ≤ P₀.1.ramificationIdx O * P₀.1.inertiaDeg O → Finset.univ = ({P₀} : Finset _) := by
    intro P₀ hP₀
    ext P
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    by_contra hne
    have hsub : P.1.ramificationIdx O * P.1.inertiaDeg O +
        P₀.1.ramificationIdx O * P₀.1.inertiaDeg O ≤
        ∑ Q : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
          Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
      have hpair : ({P, P₀} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset hpair (f := fun Q =>
        Q.1.ramificationIdx O * Q.1.inertiaDeg O)
      rwa [Finset.sum_pair hne] at hle
    have h1 : 1 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O :=
      Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
    omega
  obtain ⟨q, hq, hvq⟩ := heightOne_exists_prime_gen' v
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    idealChar_trivCharacter, ite_eq_right v.ne_bot, one_mul]
  by_cases hqc : q ∣ c
  · -- CASE 1: Ramified prime `q ∣ c` (`e = 2, f = 1, g = 1`)
    have h2e : ∀ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
        2 ≤ P.1.ramificationIdx O := fun P => by
      have hlo : P.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P.2.2
      exact Nat.le_of_dvd (hpos_ef P).1 (two_dvd_ramificationIdx_of_dvd hc hq hqc P.2.1 hlo)
    obtain ⟨P₀⟩ := hne_emp
    have hcard1 := hunique P₀ (by nlinarith [h2e P₀, (hpos_ef P₀).2])
    have hf1 : P₀.1.inertiaDeg O = 1 := by
      rw [hcard1, Finset.sum_singleton] at hsum_ef
      nlinarith [h2e P₀, (hpos_ef P₀).2]
    rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf1, pow_one, hvq, hχ.ram q hq hqc]
    simp
  · -- CASE 2: Unramified prime `q ∤ c`, so `q ∤ 2 c`
    have hq2 : ¬ q ∣ 2 := fun h => hqc (h.trans hc.2.2)
    have hmax : (Ideal.span ({q} : Set O)).IsMaximal := isMaximal_span hq
    let _ : Field (Res q) := Ideal.Quotient.field _
    have hc0 : red q c ≠ 0 := fun h => hqc (red_eq_zero_iff.mp h)
    have h20 : red q 2 ≠ 0 := fun h => hq2 (red_eq_zero_iff.mp h)
    have hu : IsUnit (red q (2 * c)) := by
      rw [map_mul]; exact (mul_ne_zero h20 hc0).isUnit
    by_cases hsq : ∃ r : O, q ∣ r ^ 2 - c
    · -- SUBCASE 2A: Split (`g = 2, e = 1, f = 1`)
      obtain ⟨r₀, hr₀⟩ := hsq
      have hχ1 : idealChar χ v.asIdeal = 1 := by rw [hvq]; exact hχ.sq q hq hqc ⟨r₀, hr₀⟩
      have hr₀2 : (red q r₀) ^ 2 = red q c := by
        rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact red_eq_zero_iff.mpr hr₀
      have hrm2 : (-red q r₀) ^ 2 = red q c := by rw [neg_sq, hr₀2]
      let toP : Fin 2 → v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)) := fun j =>
        if j = 0 then
          ⟨RingHom.ker (splitHom hc hu hr₀2), by
            rw [hvq]; exact ker_splitHom_mem_primesOver hc hq hu hr₀2⟩
        else
          ⟨RingHom.ker (splitHom hc hu hrm2), by
            rw [hvq]; exact ker_splitHom_mem_primesOver hc hq hu hrm2⟩
      have hr₀_ne : red q r₀ ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hr₀2
        exact hc0 hr₀2.symm
      have hker_ne : RingHom.ker (splitHom hc hu hr₀2) ≠ RingHom.ker (splitHom hc hu hrm2) := by
        intro hker
        have hmem : sqrtRoot c hc - algebraMap O (𝓞 (QuadraticKummerField c hc)) r₀ ∈
            RingHom.ker (splitHom hc hu hr₀2) := by
          rw [RingHom.mem_ker, map_sub, splitHom_sqrtRoot, splitHom_algebraMap, sub_self]
        rw [hker, RingHom.mem_ker, map_sub, splitHom_sqrtRoot, splitHom_algebraMap] at hmem
        have h2r : (2 : Res q) * red q r₀ = 0 := by linear_combination -hmem
        rcases mul_eq_zero.mp h2r with h | h
        · exact h20 (by rw [map_ofNat]; exact h)
        · exact hr₀_ne h
      have htoP_inj : Function.Injective toP := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (congrArg Subtype.val hij) hker_ne
        · exact absurd (congrArg Subtype.val hij).symm hker_ne
        · rfl
      have hcard_ge2 :
          2 ≤ Fintype.card (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc))) := by
        simpa using Fintype.card_le_of_injective toP htoP_inj
      have hcard_le2 :
          Fintype.card (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc))) ≤ 2 := by
        calc
          Fintype.card (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)))
              = ∑ _P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)), 1 := by simp
          _ ≤ ∑ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
                P.1.ramificationIdx O * P.1.inertiaDeg O :=
              Finset.sum_le_sum fun P _ => Nat.mul_pos (hpos_ef P).1 (hpos_ef P).2
          _ = 2 := hsum_ef
      have hcard2 : Fintype.card (v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc))) = 2 := by
        omega
      have hall1 : ∀ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
          P.1.inertiaDeg O = 1 := by
        intro P
        by_contra hne1
        have hge2 : 2 ≤ P.1.inertiaDeg O := by have := (hpos_ef P).2; omega
        have hgt : 2 < ∑ Q : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
            Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
          have hP2 : 2 ≤ P.1.ramificationIdx O * P.1.inertiaDeg O := by
            nlinarith [(hpos_ef P).1, hge2]
          have hrest : (Finset.univ.erase P).card ≤
              ∑ Q ∈ Finset.univ.erase P, Q.1.ramificationIdx O * Q.1.inertiaDeg O := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun Q _ => Nat.mul_pos (hpos_ef Q).1 (hpos_ef Q).2
          have herase : (Finset.univ.erase P).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ P), Finset.card_univ, hcard2]
          omega
        omega
      have hprod_eq : (∏ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
          (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) =
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 2 := by
        have hconst : ∀ P : v.asIdeal.primesOver (𝓞 (QuadraticKummerField c hc)),
            (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)) = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
          fun P => by rw [hnorm_P P, hall1 P, pow_one]
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard2]
      rw [hprod_eq, hχ1]
      ring
    · -- SUBCASE 2B: Inert (`g = 1, e = 1, f = 2`)
      have hχm1 : idealChar χ v.asIdeal = -1 := by rw [hvq]; exact hχ.nsq q hq hqc hsq
      have hno : ∀ r : Res q, r ^ 2 ≠ red q c := by
        intro r hr
        obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
        apply hsq
        refine ⟨r₀, red_eq_zero_iff.mp ?_⟩
        rw [map_sub, map_pow]
        exact sub_eq_zero.mpr hr
      have hirr : Irreducible (X ^ 2 - C (red q c) : (Res q)[X]) :=
        X_pow_sub_C_irreducible_of_prime Nat.prime_two hno
      obtain ⟨P₀⟩ := hne_emp
      have hP₀_max : P₀.1.IsMaximal := by
        have hne_bot : P₀.1 ≠ ⊥ := fun h0 => v.ne_bot (by
          have := P₀.2.2.over
          rw [h0, Ideal.under_def,
            Ideal.comap_bot_of_injective (algebraMap O (𝓞 (QuadraticKummerField c hc)))
              (algebraMap_O_OL_injective' (QuadraticKummerField c hc))] at this
          exact this)
        exact P₀.2.1.isMaximal hne_bot
      have hlo₀ : P₀.1.LiesOver (Ideal.span ({q} : Set O)) := hvq ▸ P₀.2.2
      let : Field (𝓞 (QuadraticKummerField c hc) ⧸ P₀.1) := Ideal.Quotient.field P₀.1
      have hf_eq : P₀.1.inertiaDeg O =
          Module.finrank (Res q) (𝓞 (QuadraticKummerField c hc) ⧸ P₀.1) :=
        Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span ({q} : Set O)) P₀.1
      have hf_ge2 : 2 ≤ P₀.1.inertiaDeg O := by
        rw [hf_eq]
        set z : 𝓞 (QuadraticKummerField c hc) ⧸ P₀.1 := Ideal.Quotient.mk P₀.1 (sqrtRoot c hc)
        have hz2 : z ^ 2 =
            algebraMap (Res q) (𝓞 (QuadraticKummerField c hc) ⧸ P₀.1) (red q c) := by
          have h1 : z ^ 2 = Ideal.Quotient.mk P₀.1 (sqrtRoot c hc ^ 2) := (map_pow _ _ 2).symm
          rw [h1, sqrtRoot_sq]
          rfl
        have haeval : aeval z (X ^ 2 - C (red q c) : (Res q)[X]) = 0 := by
          simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
          exact hz2
        have hint_z : IsIntegral (Res q) z :=
          ⟨X ^ 2 - C (red q c), monic_X_pow_sub_C _ (by norm_num), by
            simpa [aeval_def] using haeval⟩
        have hmin_eq : minpoly (Res q) z = X ^ 2 - C (red q c) :=
          (minpoly.eq_of_irreducible_of_monic hirr haeval
            (monic_X_pow_sub_C _ (by norm_num))).symm
        let hpb := IntermediateField.adjoin.powerBasis hint_z
        have hdim_adjoin :
            Module.finrank (Res q) (IntermediateField.adjoin (Res q) {z}) = 2 := by
          rw [hpb.finrank, IntermediateField.adjoin.powerBasis_dim, hmin_eq,
            natDegree_X_pow_sub_C]
        have hle : Module.finrank (Res q) (IntermediateField.adjoin (Res q) {z}) ≤
            Module.finrank (Res q) (𝓞 (QuadraticKummerField c hc) ⧸ P₀.1) :=
          Submodule.finrank_le (IntermediateField.adjoin (Res q) {z}).toSubalgebra.toSubmodule
        omega
      have hcard1 := hunique P₀ (by nlinarith [(hpos_ef P₀).1, hf_ge2])
      have hf2 : P₀.1.inertiaDeg O = 2 := by
        rw [hcard1, Finset.sum_singleton] at hsum_ef
        nlinarith [(hpos_ef P₀).1, hf_ge2]
      rw [hcard1, Finset.prod_singleton, hnorm_P P₀, hf2, natCast_pow_cpow', hχm1]
      ring

end LocalSplitting

/-! ### Section 8: Master factorization for every quadratic residue character -/

/-- **Quadratic Kummer Dedekind zeta factorization**, packaged as `HasDedekindFactorization`
with factors `![trivCharacter, χ₀]`: for every `IsRamifiedQuadConductor c` and every character
`χ₀` realizing `(c / ·)₂`, `ζ_{K(√c)}(s) = ζ_K(s) · L(χ₀, s)` for `1 < s.re`
(stated explicitly in `dedekindZeta_eq_of_isQuadResidueCharOf`). -/
def hasDedekindFactorization_of_isQuadResidueCharOf {c : O} (hc : IsRamifiedQuadConductor c)
    {χ₀ : Character} (hχ₀ : IsQuadResidueCharOf χ₀ c) {χ : Character} (hind : IsInducedBy χ χ₀) :
    HasDedekindFactorization χ (QuadraticKummerField c hc) :=
  hasDedekindFactorization_of_local_euler_over_K (QuadraticKummerField c hc) 2
    ![trivCharacter, χ₀] ⟨1, hind⟩ (fun v s _ => local_euler_factor_quadKummer hc hχ₀ v s)

/-- **Explicit factorization** `ζ_{K(√c)}(s) = ζ_K(s) · L(χ₀, s)` for `1 < s.re`, for every
`IsRamifiedQuadConductor c` and every character `χ₀` realizing `(c / ·)₂`. -/
theorem dedekindZeta_eq_of_isQuadResidueCharOf {c : O} (hc : IsRamifiedQuadConductor c)
    {χ₀ : Character} (hχ₀ : IsQuadResidueCharOf χ₀ c) {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (QuadraticKummerField c hc) s =
      NumberField.dedekindZeta K s * LFunction χ₀ s := by
  have h := (hasDedekindFactorization_of_isQuadResidueCharOf hc hχ₀
    (IsInducedBy.refl χ₀)).euler_eq s hs
  change _ = ∏ i : Fin 2, LFunction (![trivCharacter, χ₀] i) s at h
  rw [h, Fin.prod_univ_two, ← LFunction_trivCharacter_eq_dedekindZeta hs]
  rfl

/-- **ERH nonvanishing for every quadratic residue character**: under verbatim
`ERH.ExtendedRiemannHypothesis (QuadraticKummerField c hc)`, `LFunction χ s ≠ 0` for every
`1 / 2 < s.re`, `s ≠ 1`, and every `χ` induced by a character realizing `(c / ·)₂`. -/
theorem LFunction_ne_zero_of_ERH_of_isQuadResidueCharOf {c : O} (hc : IsRamifiedQuadConductor c)
    {χ₀ : Character} (hχ₀ : IsQuadResidueCharOf χ₀ c) {χ : Character} (hind : IsInducedBy χ χ₀)
    (hERH : ERH.ExtendedRiemannHypothesis (QuadraticKummerField c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_of_isQuadResidueCharOf hc hχ₀ hind) hERH hs hs1

/-! ### Section 9: The explicit infinite family `c = (1 - ω) d` -/

/-- Parameters of the explicit family: squarefree `d ∈ ℤ` with `2 ∣ d` and `3 ∤ d`. -/
def IsQuadKummerParam (d : ℤ) : Prop := Squarefree d ∧ (2 : ℤ) ∣ d ∧ ¬ (3 : ℤ) ∣ d

lemma IsQuadKummerParam.ne_zero {d : ℤ} (hd : IsQuadKummerParam d) : d ≠ 0 := hd.1.ne_zero

lemma intCast_dvd_intCast_O (a b : ℤ) : (a : O) ∣ (b : O) ↔ a ∣ b := by
  have h := intCast_dvd_coordinateElement_iff a b 0
  rw [show coordinateElement b 0 = (b : O) by simp [coordinateElement]] at h
  rw [h]
  simp

private lemma prime_sq_dvd_of_not_dvd {π a b : O} (hπ : Prime π) (ha : ¬ π ∣ a)
    (h : π ^ 2 ∣ a * b) : π ^ 2 ∣ b := by
  have h1 : π ∣ b :=
    (hπ.dvd_or_dvd (dvd_trans (dvd_pow_self π two_ne_zero) h)).resolve_left ha
  obtain ⟨b', rfl⟩ := h1
  have h2 : π ∣ a * b' := by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, mul_left_cancel₀ hπ.ne_zero ?_⟩
    linear_combination ht
  obtain ⟨b'', rfl⟩ := (hπ.dvd_or_dvd h2).resolve_left ha
  exact ⟨b'', by ring⟩

/-- A split prime `π` (`N π` prime, `N π ≠ 3`) does not divide its conjugate. -/
theorem not_dvd_conjO_of_prime_N {π : O} (hπ : Prime π) (hp : (N π).Prime) (h3 : N π ≠ 3) :
    ¬ π ∣ conjO π := by
  intro hdvd
  obtain ⟨⟨a, b⟩, hab⟩ := coordEquiv.surjective π
  rw [coordEquiv_apply] at hab
  dsimp only at hab
  subst hab
  rw [conjO_coordinateElement] at hdvd
  have hsum : coordinateElement a b ∣ ((2 * a - b : ℤ) : O) := by
    have h : ((2 * a - b : ℤ) : O) = coordinateElement a b + coordinateElement (a - b) (-b) := by
      simp only [coordinateElement]; push_cast; ring
    rw [h]
    exact dvd_add dvd_rfl hdvd
  have hdiff : coordinateElement a b ∣ (b : O) * (1 + 2 * ω) := by
    have h : (b : O) * (1 + 2 * ω) = coordinateElement a b - coordinateElement (a - b) (-b) := by
      simp only [coordinateElement, omega_eq_ω]; push_cast; ring
    rw [h]
    exact dvd_sub dvd_rfl hdvd
  have hN3 : N (1 + 2 * ω) = 3 := by
    rw [show (1 + 2 * ω : O) = coordinateElement 1 2 by
      simp only [coordinateElement, omega_eq_ω]; push_cast; ring, N_coordinateElement]
    norm_num
  have hb : coordinateElement a b ∣ (b : O) := by
    rcases hπ.dvd_or_dvd hdiff with h | h
    · exact h
    · exfalso
      have h' := N_dvd_of_dvd h
      rw [hN3] at h'
      rcases (Nat.dvd_prime Nat.prime_three).mp h' with h1 | h1
      · exact hp.one_lt.ne' h1
      · exact h3 h1
  have hpb : ((N (coordinateElement a b) : ℕ) : ℤ) ∣ b := by
    have h := N_dvd_of_dvd hb
    rw [N_intCast] at h
    exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h)
  have hp2a : ((N (coordinateElement a b) : ℕ) : ℤ) ∣ 2 * a - b := by
    have h := N_dvd_of_dvd hsum
    rw [N_intCast] at h
    exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h)
  have hp2 : N (coordinateElement a b) ≠ 2 := by
    intro h2
    have hdvd2 : coordinateElement a b ∣ (2 : O) := by
      have h := dvd_N (coordinateElement a b)
      rw [h2] at h
      exact_mod_cast h
    obtain ⟨w, hw⟩ := hdvd2
    rcases prime_two_O.irreducible.isUnit_or_isUnit hw with hu | hu
    · exact hπ.not_isUnit hu
    · have h := congrArg N hw
      rw [N_mul, (isUnit_iff_N_eq_one w).mp hu, mul_one,
        show (2 : O) = ((2 : ℕ) : O) by norm_num, N_natCast] at h
      omega
  have hpa : ((N (coordinateElement a b) : ℕ) : ℤ) ∣ a := by
    have h2a : ((N (coordinateElement a b) : ℕ) : ℤ) ∣ 2 * a := by
      have h := dvd_add hp2a hpb
      rwa [sub_add_cancel] at h
    rcases Int.Prime.dvd_mul' hp h2a with h | h
    · exfalso
      have h1 := Int.le_of_dvd (by norm_num) h
      have h2 := hp.two_le
      omega
    · exact h
  have hpO : (((N (coordinateElement a b) : ℕ) : ℤ) : O) ∣ coordinateElement a b :=
    (intCast_dvd_coordinateElement_iff _ _ _).mpr ⟨hpa, hpb⟩
  have h := N_dvd_of_dvd hpO
  rw [N_intCast, Int.natAbs_natCast] at h
  have := Nat.le_of_dvd hp.pos h
  nlinarith [hp.two_le]

/-- `c = (1 - ω) d` is a ramified quadratic conductor for every `IsQuadKummerParam d`. -/
theorem isRamifiedQuadConductor_of_param {d : ℤ} (hd : IsQuadKummerParam d) :
    IsRamifiedQuadConductor ((1 - ω) * (d : O)) := by
  obtain ⟨hsf, h2d, h3d⟩ := hd
  have hd0 : d ≠ 0 := hsf.ne_zero
  have hdO : (d : O) ≠ 0 := Int.cast_ne_zero.mpr hd0
  refine ⟨mul_ne_zero prime_one_sub_ω.ne_zero hdO, fun π hπ _ hsq => ?_, ?_⟩
  · by_cases hπω : π ∣ 1 - ω
    · have hass : Associated π (1 - ω) := by
        obtain ⟨u, hu⟩ := hπω
        rcases prime_one_sub_ω.irreducible.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 hπ.not_isUnit
        · exact ⟨h2.unit, hu.symm⟩
      have hsqω : (1 - ω) ^ 2 ∣ (1 - ω) * (d : O) :=
        (pow_dvd_pow_of_dvd hass.symm.dvd 2).trans hsq
      obtain ⟨w, hw⟩ := hsqω
      have hωd : (1 - ω) ∣ (d : O) :=
        ⟨w, mul_left_cancel₀ prime_one_sub_ω.ne_zero (by rw [hw]; ring)⟩
      exact h3d ((one_sub_ω_dvd_intCast_iff d).mp hωd)
    · have hπd2 : π ^ 2 ∣ (d : O) := prime_sq_dvd_of_not_dvd hπ hπω hsq
      have hπd : π ∣ (d : O) := dvd_trans (dvd_pow_self π two_ne_zero) hπd2
      have hπω' : ¬ Associated π (1 - ω) := fun h => hπω h.dvd
      have hπ₀ := primPart_isPrimaryPrime hπ hπω'
      rcases isPrimaryPrime_cases hπ₀ with hp | ⟨l, hl, -, hql⟩
      · -- split: `N π = p` prime, `π ∣ p`, `π² ∣ p` forces `π ∣ conj π`
        rw [N_primPart] at hp
        have hpd : ((N π : ℕ) : ℤ) ∣ d := by
          have h := N_dvd_of_dvd hπd
          rw [N_intCast] at h
          exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h)
        obtain ⟨d', hd'⟩ := hpd
        have hpd' : ¬ ((N π : ℕ) : ℤ) ∣ d' := by
          rintro ⟨e, he⟩
          have hu := hsf ((N π : ℕ) : ℤ) ⟨e, by rw [hd', he]; ring⟩
          rw [Int.isUnit_iff] at hu
          have := hp.two_le
          omega
        have hπd' : ¬ π ∣ (d' : O) := by
          intro h
          have h' := N_dvd_of_dvd h
          rw [N_intCast] at h'
          exact hpd' (Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h'))
        have hπ2p : π ^ 2 ∣ (d' : O) * ((N π : ℕ) : O) := by
          rw [show (d' : O) * ((N π : ℕ) : O) = (d : O) by rw [hd']; push_cast; ring]
          exact hπd2
        have hπ2p' := prime_sq_dvd_of_not_dvd hπ hπd' hπ2p
        rw [← mul_conjO π, sq] at hπ2p'
        have hπc : π ∣ conjO π := (mul_dvd_mul_iff_left hπ.ne_zero).mp hπ2p'
        have hN3 : N π ≠ 3 := by
          intro h3
          apply hπω
          have h3' : π ∣ (3 : O) := by
            have h := dvd_N π
            rw [h3] at h
            exact_mod_cast h
          exact hπ.dvd_of_dvd_pow (h3'.trans three_dvd_one_sub_ω_sq)
        exact not_dvd_conjO_of_prime_N hπ hp hN3 hπc
      · -- inert: `π ~ l` and `l² ∣ d` in `ℤ`
        have hass : Associated π (l : O) := by
          have h1 : Associated (primPart π) π := primPart_associated π
          rw [hql] at h1
          exact h1.symm.trans ⟨-1, by simp⟩
        have hl2 : (((l : ℤ) ^ 2 : ℤ) : O) ∣ (d : O) := by
          push_cast
          exact (pow_dvd_pow_of_dvd hass.symm.dvd 2).trans hπd2
        rw [intCast_dvd_intCast_O] at hl2
        have hu := hsf (l : ℤ) (by rw [← sq]; exact hl2)
        rw [Int.isUnit_iff] at hu
        have := hl.two_le
        omega
  · have h2 : ((2 : ℤ) : O) ∣ (d : O) := Int.cast_dvd_cast _ _ h2d
    rw [Int.cast_ofNat] at h2
    exact dvd_mul_of_dvd_right h2 _

private lemma idealChar_quadHeckeChar_unram {d : ℤ} (hd0 : d ≠ 0) (h2d : (2 : O) ∣ (d : O))
    {q : O} (hq : Prime q) (hqc : ¬ q ∣ (1 - ω) * (d : O)) :
    ∃ q₀ : O, ∃ _ : Fact (IsPrimaryPrime q₀), Associated q₀ q ∧
      idealChar (quadHeckeChar d hd0) (Ideal.span ({q} : Set O)) =
        ((quadraticChar (Res q₀) (red q₀ ((1 - ω) * (d : O))) : ℤ) : ℂ) := by
  have hqω : ¬ Associated q (1 - ω) := fun h => hqc (dvd_mul_of_dvd_left h.dvd _)
  have hqd : ¬ q ∣ (d : O) := fun h => hqc (dvd_mul_of_dvd_right h _)
  have hq2 : ¬ q ∣ 2 := fun h => hqd (h.trans h2d)
  have hq₀ := primPart_isPrimaryPrime hq hqω
  have hass : Associated (primPart q) q := primPart_associated q
  have hfact : Fact (IsPrimaryPrime (primPart q)) := ⟨hq₀⟩
  refine ⟨primPart q, hfact, hass, ?_⟩
  have hspan : Ideal.span ({q} : Set O) = Ideal.span ({primPart q} : Set O) :=
    Ideal.span_singleton_eq_span_singleton.mpr hass.symm
  rw [hspan, idealChar_quadHeckeChar_span d hd0 hq₀.1.ne_zero,
    quadraticChar_red_quadKummer (fun h => hq2 (hass.symm.dvd.trans h))
      (fun h => hqd (hass.symm.dvd.trans h))]

/-- **`quadHeckeChar d` realizes `((1 - ω) d / ·)₂`** for every `IsQuadKummerParam d`. -/
theorem isQuadResidueCharOf_quadHeckeChar {d : ℤ} (hd : IsQuadKummerParam d) :
    IsQuadResidueCharOf (quadHeckeChar d hd.ne_zero) ((1 - ω) * (d : O)) := by
  obtain ⟨hsf, h2d, -⟩ := hd
  have hd0 := hsf.ne_zero
  have h2dO : (2 : O) ∣ (d : O) := by
    have h2 : ((2 : ℤ) : O) ∣ (d : O) := Int.cast_dvd_cast _ _ h2d
    rwa [Int.cast_ofNat] at h2
  refine ⟨fun q hq hqc => ?_, fun q hq hqc hsq => ?_, fun q hq hqc hsq => ?_⟩
  · -- ramified: `q ∣ 12 d`, so `q` is not a unit modulo `12 d`
    have hq12 : q ∣ ((12 * d : ℤ) : O) := by
      rw [show ((12 * d : ℤ) : O) = 12 * (d : O) by push_cast; ring]
      rcases hq.dvd_or_dvd hqc with h | h
      · exact dvd_mul_of_dvd_left (h.trans (one_sub_ω_dvd_three.trans ⟨4, by norm_num⟩)) _
      · exact dvd_mul_of_dvd_right h _
    have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({((12 * d : ℤ) : O)} : Set O)) q) := by
      intro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : ((12 * d : ℤ) : O) ∣ q * β - 1 := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
          map_one, hy, sub_self]
      have hq1 : q ∣ (1 : O) := by
        have := dvd_sub (dvd_mul_right q β) (dvd_trans hq12 hsub)
        simpa using this
      exact hq.not_isUnit (isUnit_of_dvd_one hq1)
    rw [idealChar_span_singleton _ hq.ne_zero]
    exact MulChar.map_nonunit _ hnu
  · -- split: `c` is a square modulo `q`
    obtain ⟨q₀, _, hass, heq⟩ := idealChar_quadHeckeChar_unram hd0 h2dO hq hqc
    obtain ⟨r, hr⟩ := hsq
    have hc0 : red q₀ ((1 - ω) * (d : O)) ≠ 0 :=
      fun h => hqc (hass.symm.dvd.trans (red_eq_zero_iff.mp h))
    have hsq' : IsSquare (red q₀ ((1 - ω) * (d : O))) := by
      refine ⟨red q₀ r, ?_⟩
      have h0 := red_eq_zero_iff.mpr (hass.dvd.trans hr)
      rw [map_sub, map_pow, sub_eq_zero] at h0
      rw [← h0, sq]
    rw [heq, (quadraticChar_one_iff_isSquare hc0).mpr hsq', Int.cast_one]
  · -- inert: `c` is not a square modulo `q`
    obtain ⟨q₀, _, hass, heq⟩ := idealChar_quadHeckeChar_unram hd0 h2dO hq hqc
    have hnsq : ¬ IsSquare (red q₀ ((1 - ω) * (d : O))) := by
      rintro ⟨t, ht⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
      apply hsq
      refine ⟨r, hass.symm.dvd.trans (red_eq_zero_iff.mp ?_)⟩
      rw [map_sub, map_pow, sq, ← ht, sub_self]
    rw [heq, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq, Int.cast_neg, Int.cast_one]

/-! ### Section 10: Master factorization, ERH nonvanishing, and the infinite family -/

/-- **Quadratic Dedekind zeta factorization for the family**, packaged as
`HasDedekindFactorization` with factors `![trivCharacter, quadHeckeChar d]`:
`ζ_{ℚ(ω, √((1 - ω) d))}(s) = ζ_{ℚ(ω)}(s) · L(quadHeckeChar d, s)` for `1 < s.re` and every
`IsQuadKummerParam d` (stated explicitly in `dedekindZeta_quadraticKummerField_eq`). -/
def hasDedekindFactorization_quadHeckeChar (d : ℤ) (hd : IsQuadKummerParam d) {χ : Character}
    (hind : IsInducedBy χ (quadHeckeChar d hd.ne_zero)) :
    HasDedekindFactorization χ
      (QuadraticKummerField ((1 - ω) * (d : O)) (isRamifiedQuadConductor_of_param hd)) :=
  hasDedekindFactorization_of_isQuadResidueCharOf _ (isQuadResidueCharOf_quadHeckeChar hd) hind

/-- **Explicit factorization for the family**: for every `IsQuadKummerParam d` and `1 < s.re`,
`ζ_{ℚ(ω, √((1 - ω) d))}(s) = ζ_{ℚ(ω)}(s) · L(quadHeckeChar d, s)`. -/
theorem dedekindZeta_quadraticKummerField_eq (d : ℤ) (hd : IsQuadKummerParam d) {s : ℂ}
    (hs : 1 < s.re) :
    NumberField.dedekindZeta
        (QuadraticKummerField ((1 - ω) * (d : O)) (isRamifiedQuadConductor_of_param hd)) s =
      NumberField.dedekindZeta K s * LFunction (quadHeckeChar d hd.ne_zero) s :=
  dedekindZeta_eq_of_isQuadResidueCharOf _ (isQuadResidueCharOf_quadHeckeChar hd) hs

/-- **Quadratic ERH nonvanishing for the family**: for every `IsQuadKummerParam d` and every
Hecke character `χ` induced by `quadHeckeChar d`, verbatim
`ERH.ExtendedRiemannHypothesis (QuadraticKummerField ((1 - ω) d) _)` implies `LFunction χ s ≠ 0`
on ALL of `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem LFunction_ne_zero_of_ERH_quadHeckeChar (d : ℤ) (hd : IsQuadKummerParam d)
    {χ : Character} (hind : IsInducedBy χ (quadHeckeChar d hd.ne_zero))
    (hERH : ERH.ExtendedRiemannHypothesis
      (QuadraticKummerField ((1 - ω) * (d : O)) (isRamifiedQuadConductor_of_param hd)))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization
    (hasDedekindFactorization_quadHeckeChar d hd hind) hERH hs hs1

/-- Direct corollary for `quadHeckeChar d` itself. -/
theorem LFunction_ne_zero_of_ERH_quadHeckeChar_self (d : ℤ) (hd : IsQuadKummerParam d)
    (hERH : ERH.ExtendedRiemannHypothesis
      (QuadraticKummerField ((1 - ω) * (d : O)) (isRamifiedQuadConductor_of_param hd)))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (quadHeckeChar d hd.ne_zero) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_quadHeckeChar d hd (IsInducedBy.refl _) hERH hs hs1

/-- `d = 2 p` is a family parameter for every prime `p ∉ {2, 3}`. -/
theorem isQuadKummerParam_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsQuadKummerParam (2 * (p : ℤ)) := by
  refine ⟨?_, dvd_mul_right 2 _, fun h => ?_⟩
  · have hsq : Squarefree (2 * p) := Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2), Nat.prime_two.prime.squarefree,
        hp.prime.squarefree⟩
    have h := Int.squarefree_natCast.mpr hsq
    push_cast at h
    exact h
  · have h3 : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm

/-- `d = 2` gives the field `ℚ(ω, √(2 (1 - ω)))`. -/
theorem isQuadKummerParam_two : IsQuadKummerParam 2 := by
  refine ⟨?_, dvd_rfl, by norm_num⟩
  have h := Int.squarefree_natCast.mpr Nat.prime_two.prime.squarefree
  push_cast at h
  exact h

/-- `d = -2` gives the field `ℚ(ω, √(-2 (1 - ω)))`. -/
theorem isQuadKummerParam_neg_two : IsQuadKummerParam (-2) := by
  refine ⟨Int.squarefree_natAbs.mp ?_, by norm_num, by norm_num⟩
  exact Nat.prime_two.prime.squarefree

/-- **Infinitely many parameters**: the family `{d | IsQuadKummerParam d}` is infinite (it
contains `2 p` for every prime `p ≥ 5`), giving infinitely many moduli `12 d`. -/
theorem infinite_setOf_isQuadKummerParam : Set.Infinite {d : ℤ | IsQuadKummerParam d} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M.toNat + 5)
  have hmem : (2 * (p : ℤ)) ∈ {d : ℤ | IsQuadKummerParam d} :=
    isQuadKummerParam_two_mul_prime hp (by omega) (by omega)
  have := hM hmem
  omega

/-- `3` is not a square in `K = ℚ(ω)`. -/
theorem not_isSquare_three_K : ¬ ∃ x : K, x ^ 2 = 3 := by
  rintro ⟨x, hx⟩
  have hint_O : IsIntegral O x := by
    refine ⟨X ^ 2 - C 3, monic_X_pow_sub_C 3 (by norm_num), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_ofNat]
    exact sub_eq_zero.mpr hx
  have hint_Z : IsIntegral ℤ x := isIntegral_trans (A := O) x hint_O
  let y : O := ⟨x, hint_Z⟩
  have hy : y ^ 2 = 3 := by
    apply Subtype.ext
    change x ^ 2 = ((3 : O) : K)
    rw [hx]
    rfl
  obtain ⟨⟨a, b⟩, hab⟩ := coordEquiv.surjective y
  rw [coordEquiv_apply] at hab
  dsimp only at hab
  rw [← hab, sq, coordinateElement_mul,
    show (3 : O) = coordinateElement 3 0 by simp [coordinateElement]] at hy
  obtain ⟨h1, h2⟩ := coordinateElement_inj hy
  have hb : b * (2 * a - b) = 0 := by linarith
  rcases mul_eq_zero.mp hb with hb0 | hb0
  · subst hb0
    have ha1 : a ≤ 1 := by nlinarith
    have ha2 : -1 ≤ a := by nlinarith
    interval_cases a <;> omega
  · have hb' : b = 2 * a := by linarith
    subst hb'
    nlinarith [sq_nonneg a]

/-- `(1 - ω) d · conj((1 - ω) d) = 3 d²`. -/
theorem quadKummer_mul_conjO (d : ℤ) :
    (1 - ω) * (d : O) * conjO ((1 - ω) * (d : O)) = 3 * (d : O) ^ 2 := by
  rw [conjO_mul, conjO_sub, conjO_one, conjO_ω, conjO_intCast]
  linear_combination (d : O) ^ 2 * ω_cube - (d : O) ^ 2 * ω_sq_add_ω_add_one

/-- **Non-normality witness**: for `d ≠ 0`, `c · conj(c) = 3 d²` (with `c = (1 - ω) d`) is not a
square in `K`. By Kummer theory (not formalized here) this means `K(√c) ≠ K(√conj(c))`, so
`ℚ(ω, √c) / ℚ` is not normal and the family is not a base change from quadratic fields over `ℚ`.
-/
theorem not_isSquare_quadKummer_mul_conjO {d : ℤ} (hd : d ≠ 0) :
    ¬ ∃ x : K, x ^ 2 = algebraMap O K ((1 - ω) * (d : O) * conjO ((1 - ω) * (d : O))) := by
  rintro ⟨x, hx⟩
  rw [quadKummer_mul_conjO, map_mul, map_pow, map_ofNat, map_intCast] at hx
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply not_isSquare_three_K
  refine ⟨x / (d : K), ?_⟩
  rw [div_pow, hx]
  field_simp

end

end HeckeOnERH.QuadraticKummerERH
