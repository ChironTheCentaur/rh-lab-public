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
import HeckeBridge

/-!
# Target 2 (Rung 1): `O = ℤ[ω]` as a Euclidean PID, `|Oˣ| = 6`, and Ideal-Sum Hecke L-Series

Closes the element-sum to ideal-sum bridge noted in `problems/hecke_bridge/README.md`:
1. `O = 𝓞 (CyclotomicField 3 ℚ)` is a PID (via explicit integer Euclidean division on `basisO`),
   with `|Oˣ| = 6` and `absNorm (Ideal.span {coordinateElement x y}) = (x^2 - xy + y^2).natAbs`.
2. Every `χ : OAI.SevenEighths.HeckeFamily.Character` descends to a well-defined completely
   multiplicative ideal character `idealChar χ : Ideal O → ℂ` (via `χ.unit_trivial`).
3. For every `χ` and `Re s > 1`:
   `LFunction χ s = ∑' I : Ideal O, if I = ⊥ then 0 else idealChar χ I * (absNorm I : ℂ) ^ (-s)`.
4. For the trivial character `trivCharacter` (modulus `⊤`, period `1`),
   `LFunction trivCharacter s = NumberField.dedekindZeta K s` for all `Re s > 1`.
-/

set_option autoImplicit false

namespace HeckeOnERH

open OAI.SevenEighths.HeckeFamily HeckeBridge
open scoped BigOperators

noncomputable section

/-! ### Part 1: Multiplication, conjugation, and norm on `O = ℤ[ω]` -/

/-- `ω^2 = -ω - 1` inside `O = ℤ[ω]`. -/
lemma omega_sq : omega ^ 2 = -omega - 1 := by
  apply Subtype.ext
  have h := HeckeBridge.omega_sq_add_omega_add_one
  change ((omega : O) : K) ^ 2 = -((omega : O) : K) - 1
  linear_combination h

/-- Multiplication of coordinate elements `x + yω`. -/
lemma coordinateElement_mul (x₁ y₁ x₂ y₂ : ℤ) :
    coordinateElement x₁ y₁ * coordinateElement x₂ y₂ =
      coordinateElement (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂ - y₁ * y₂) := by
  unfold coordinateElement
  push_cast
  linear_combination (y₁ : O) * (y₂ : O) * omega_sq

/-- Explicit bijection `ℤ × ℤ ≃ O` given by `(x, y) ↦ x + yω`. -/
def coordEquiv : ℤ × ℤ ≃ O :=
  Equiv.ofBijective (fun z : ℤ × ℤ => coordinateElement z.1 z.2) coordinateElement_bijective

@[simp]
lemma coordEquiv_apply (z : ℤ × ℤ) : coordEquiv z = coordinateElement z.1 z.2 := rfl

lemma coordEquiv_symm_coordinateElement (x y : ℤ) :
    coordEquiv.symm (coordinateElement x y) = (x, y) :=
  coordEquiv.symm_apply_apply (x, y)

/-- Complex conjugation on `O = ℤ[ω]`: `x + yω ↦ (x - y) - yω`. -/
def conjO (z : O) : O :=
  let xy := coordEquiv.symm z
  coordinateElement (xy.1 - xy.2) (-xy.2)

lemma conjO_coordinateElement (x y : ℤ) :
    conjO (coordinateElement x y) = coordinateElement (x - y) (-y) := by
  simp [conjO, coordEquiv_symm_coordinateElement]

/-- `z * conjO z = normForm (x, y)` in `O`. -/
lemma mul_conjO_coordinateElement (x y : ℤ) :
    coordinateElement x y * conjO (coordinateElement x y) = (normForm (x, y) : O) := by
  rw [conjO_coordinateElement, coordinateElement_mul]
  have h1 : x * (x - y) - y * -y = normForm (x, y) := by simp [normForm]; ring
  have h2 : x * -y + y * (x - y) - y * -y = 0 := by ring
  rw [h1, h2]
  simp [coordinateElement]

/-- Integer norm `x^2 - x*y + y^2` of an Eisenstein integer `z : O`. -/
def eisensteinNorm (z : O) : ℕ :=
  (normForm (coordEquiv.symm z)).natAbs

lemma eisensteinNorm_coordinateElement (x y : ℤ) :
    eisensteinNorm (coordinateElement x y) = (normForm (x, y)).natAbs := by
  simp [eisensteinNorm, coordEquiv_symm_coordinateElement]

lemma eisensteinNorm_cast_eq (z : O) :
    (eisensteinNorm z : ℤ) = normForm (coordEquiv.symm z) :=
  Int.natAbs_of_nonneg (normForm_nonneg _)

lemma eisensteinNorm_eq_zero_iff (z : O) : eisensteinNorm z = 0 ↔ z = 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply]
  dsimp only
  rw [eisensteinNorm_coordinateElement, Int.natAbs_eq_zero]
  constructor
  · intro h
    by_contra hz
    have hxy : (x, y) ≠ 0 := by
      intro h0
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      exact hz (by simp [coordinateElement])
    have hpos := normForm_pos hxy
    omega
  · intro h
    have hxy : (x, y) = 0 := (coordinateElement_eq_zero_iff (x, y)).mp h
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    norm_num [normForm]

lemma eisensteinNorm_mul (z w : O) :
    eisensteinNorm (z * w) = eisensteinNorm z * eisensteinNorm w := by
  obtain ⟨⟨x₁, y₁⟩, rfl⟩ := coordEquiv.surjective z
  obtain ⟨⟨x₂, y₂⟩, rfl⟩ := coordEquiv.surjective w
  simp only [coordEquiv_apply, coordinateElement_mul, eisensteinNorm_coordinateElement]
  rw [← Int.natAbs_mul]
  congr 1
  simp only [normForm]
  ring

@[simp]
lemma eisensteinNorm_one : eisensteinNorm 1 = 1 := by
  have h1 : (1 : O) = coordinateElement 1 0 := by simp [coordinateElement]
  rw [h1, eisensteinNorm_coordinateElement]
  norm_num [normForm]

lemma isUnit_iff_eisensteinNorm_eq_one (z : O) : IsUnit z ↔ eisensteinNorm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := eisensteinNorm_mul (u : O) ((u⁻¹ : Oˣ) : O)
    rw [Units.mul_inv, eisensteinNorm_one] at h
    exact Nat.eq_one_of_mul_eq_one_right h.symm
  · intro h
    obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
    rw [coordEquiv_apply] at h ⊢
    dsimp only at h ⊢
    have hnf : normForm (x, y) = 1 := by
      have h1 : (eisensteinNorm (coordinateElement x y) : ℤ) = normForm (x, y) := by
        simpa [coordEquiv_symm_coordinateElement] using
          eisensteinNorm_cast_eq (coordinateElement x y)
      omega
    have hmul := mul_conjO_coordinateElement x y
    rw [hnf, Int.cast_one] at hmul
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-! ### Part 2: `O` is a PID (via explicit Euclidean division) -/

/-- Explicit Euclidean division in `O = ℤ[ω]` with `eisensteinNorm r < eisensteinNorm b`. -/
lemma exists_eisenstein_div (a b : O) (hb : b ≠ 0) :
    ∃ q r : O, a = b * q + r ∧ eisensteinNorm r < eisensteinNorm b := by
  obtain ⟨⟨xb, yb⟩, rfl⟩ := coordEquiv.surjective b
  rw [coordEquiv_apply] at hb ⊢
  dsimp only at hb ⊢
  set n : ℤ := normForm (xb, yb)
  have hxy_ne : (xb, yb) ≠ 0 := by
    intro h0
    rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    exact hb (by simp [coordinateElement])
  have hn_pos : 0 < n := normForm_pos hxy_ne
  obtain ⟨⟨u, v⟩, huv⟩ := coordEquiv.surjective (a * conjO (coordinateElement xb yb))
  rw [coordEquiv_apply] at huv
  dsimp only at huv
  let q₁ : ℤ := (2 * u + n) / (2 * n)
  let q₂ : ℤ := (2 * v + n) / (2 * n)
  let q : O := coordinateElement q₁ q₂
  let r : O := a - coordinateElement xb yb * q
  refine ⟨q, r, by ring, ?_⟩
  have hrem1 : |2 * (u - n * q₁)| ≤ n := by
    have h2n : 0 < 2 * n := by omega
    have hmod := Int.emod_nonneg (2 * u + n) h2n.ne'
    have hlt := Int.emod_lt_of_pos (2 * u + n) h2n
    have hdiv := Int.mul_ediv_add_emod (2 * u + n) (2 * n)
    have heq : 2 * (u - n * q₁) = (2 * u + n) % (2 * n) - n := by
      dsimp only [q₁]; linarith
    rw [heq, abs_le]
    omega
  have hrem2 : |2 * (v - n * q₂)| ≤ n := by
    have h2n : 0 < 2 * n := by omega
    have hmod := Int.emod_nonneg (2 * v + n) h2n.ne'
    have hlt := Int.emod_lt_of_pos (2 * v + n) h2n
    have hdiv := Int.mul_ediv_add_emod (2 * v + n) (2 * n)
    have heq : 2 * (v - n * q₂) = (2 * v + n) % (2 * n) - n := by
      dsimp only [q₂]; linarith
    rw [heq, abs_le]
    omega
  have hr_conj : r * conjO (coordinateElement xb yb) =
      coordinateElement (u - n * q₁) (v - n * q₂) := by
    have h1 : r * conjO (coordinateElement xb yb) =
        a * conjO (coordinateElement xb yb) -
          (coordinateElement xb yb * conjO (coordinateElement xb yb)) * q := by
      dsimp only [r]; ring
    rw [h1, ← huv, mul_conjO_coordinateElement]
    simp only [q, coordinateElement, n]
    push_cast
    ring
  have hnorm_rc : (eisensteinNorm (r * conjO (coordinateElement xb yb)) : ℤ) < n * n := by
    rw [hr_conj, eisensteinNorm_coordinateElement, Int.natAbs_of_nonneg (normForm_nonneg _)]
    simp only [normForm]
    set d₁ := u - n * q₁
    set d₂ := v - n * q₂
    have h1 : (2 * d₁) ^ 2 ≤ n ^ 2 := by nlinarith [abs_le.mp hrem1]
    have h2 : (2 * d₂) ^ 2 ≤ n ^ 2 := by nlinarith [abs_le.mp hrem2]
    have h3 : -(2 * d₁) * (2 * d₂) ≤ n ^ 2 := by
      have hprod : |2 * d₁| * |2 * d₂| ≤ n * n :=
        mul_le_mul hrem1 hrem2 (abs_nonneg _) hn_pos.le
      have habs : -(2 * d₁) * (2 * d₂) ≤ |2 * d₁| * |2 * d₂| := by
        rw [← abs_mul, neg_mul]; exact neg_le_abs _
      nlinarith
    nlinarith
  have hconj_norm : eisensteinNorm (conjO (coordinateElement xb yb)) =
      eisensteinNorm (coordinateElement xb yb) := by
    rw [conjO_coordinateElement, eisensteinNorm_coordinateElement, eisensteinNorm_coordinateElement]
    congr 1; simp only [normForm]; ring
  have hmul_norm := eisensteinNorm_mul r (conjO (coordinateElement xb yb))
  rw [hconj_norm] at hmul_norm
  have hb_norm_eq : (eisensteinNorm (coordinateElement xb yb) : ℤ) = n := by
    rw [eisensteinNorm_coordinateElement, Int.natAbs_of_nonneg hn_pos.le]
  have hmul_lt : (eisensteinNorm r : ℤ) * n < n * n := by
    have : (eisensteinNorm (r * conjO (coordinateElement xb yb)) : ℤ) =
        (eisensteinNorm r : ℤ) * n := by
      rw [hmul_norm, Nat.cast_mul, hb_norm_eq]
    linarith
  have hr_lt_n : (eisensteinNorm r : ℤ) < n := by nlinarith
  omega

/-- `O = ℤ[ω]` is a principal ideal domain (`IsPrincipalIdealRing O`). -/
instance isPrincipalIdealRing_O : IsPrincipalIdealRing O := by
  refine ⟨fun I => ?_⟩
  classical
  by_cases hbot : I = ⊥
  · subst hbot; exact ⟨0, by simp⟩
  have hne : ∃ z : O, z ∈ I ∧ z ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (le_antisymm (fun z hz => by simp [h z hz]) bot_le)
  let S : Set ℕ := {m | ∃ z ∈ I, z ≠ 0 ∧ eisensteinNorm z = m}
  have hSne : S.Nonempty := by
    rcases hne with ⟨z, hzI, hz0⟩
    exact ⟨eisensteinNorm z, z, hzI, hz0, rfl⟩
  let m := Nat.find hSne
  obtain ⟨g, hgI, hg0, hgnorm⟩ := Nat.find_spec hSne
  refine ⟨g, le_antisymm ?_ (Ideal.span_singleton_le_iff_mem I |>.mpr hgI)⟩
  intro a haI
  obtain ⟨q, r, ha_eq, hr_lt⟩ := exists_eisenstein_div a g hg0
  have hrI : r ∈ I := by
    have : r = a - g * q := by linear_combination -ha_eq
    rw [this]
    exact I.sub_mem haI (I.mul_mem_right q hgI)
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hmem : eisensteinNorm r ∈ S := ⟨r, hrI, hr_ne, rfl⟩
    have hle : m ≤ eisensteinNorm r := Nat.find_min' hSne hmem
    omega
  rw [hr0, add_zero] at ha_eq
  rw [Ideal.mem_span_singleton]
  exact ⟨q, ha_eq⟩

/-! ### Part 3: Exact unit count `|Oˣ| = 6` and `Ideal.absNorm (span {z}) = eisensteinNorm z` -/

private def unitCoords : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

lemma mem_unitCoords_iff (z : ℤ × ℤ) : z ∈ unitCoords ↔ normForm z = 1 := by
  rcases z with ⟨x, y⟩
  constructor
  · intro hz
    simp only [unitCoords, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h | h <;> cases h <;> norm_num [normForm]
  · intro h
    simp only [normForm] at h
    have h4 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 4 := by linarith
    have hy_bnd : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * x - y)],
      by nlinarith [sq_nonneg (2 * x - y)]⟩
    have hx_bnd : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * y - x)],
      by nlinarith [sq_nonneg (2 * y - x)]⟩
    simp only [unitCoords, Finset.mem_insert, Finset.mem_singleton]
    rcases hy_bnd with ⟨hy1, hy2⟩
    rcases hx_bnd with ⟨hx1, hx2⟩
    interval_cases y <;> interval_cases x <;> simp at h ⊢

lemma card_units_O : Nat.card Oˣ = 6 := by
  classical
  let f : Oˣ → unitCoords := fun u =>
    ⟨coordEquiv.symm (u : O), by
      rw [mem_unitCoords_iff]
      have h1 := (isUnit_iff_eisensteinNorm_eq_one (u : O)).mp u.isUnit
      have h2 := eisensteinNorm_cast_eq (u : O)
      omega⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v huv
      apply Units.ext
      have h1 : coordEquiv.symm (u : O) = coordEquiv.symm (v : O) := congrArg Subtype.val huv
      exact coordEquiv.symm.injective h1
    · rintro ⟨xy, hxy⟩
      have hnf : normForm xy = 1 := (mem_unitCoords_iff xy).mp hxy
      have hu : IsUnit (coordEquiv xy) := by
        rw [isUnit_iff_eisensteinNorm_eq_one, coordEquiv_apply, eisensteinNorm_coordinateElement]
        rw [hnf]; rfl
      refine ⟨hu.unit, Subtype.ext ?_⟩
      change coordEquiv.symm (coordEquiv xy) = xy
      exact coordEquiv.symm_apply_apply xy
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- The absolute norm of the principal ideal `(z)` in `O = ℤ[ω]` equals `eisensteinNorm z`. -/
lemma absNorm_span_singleton_O (z : O) :
    Ideal.absNorm (Ideal.span ({z} : Set O)) = eisensteinNorm z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
  rw [coordEquiv_apply]
  dsimp only
  rw [Ideal.absNorm_span_singleton, eisensteinNorm_coordinateElement]
  congr 1
  rw [Algebra.norm_eq_matrix_det basisO]
  have hb0 : basisO 0 = 1 := by
    have h := HeckeBridge.coordinateElement_eq 1 0
    simpa [coordinateElement, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm
  have hb1 : basisO 1 = omega := by
    have h := HeckeBridge.coordinateElement_eq 0 1
    simpa [coordinateElement, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm
  have h00 : coordinateElement x y * basisO 0 = x • basisO 0 + y • basisO 1 := by
    simp only [hb0, hb1, mul_one, zsmul_eq_mul, coordinateElement]
  have h01 : coordinateElement x y * basisO 1 = (-y) • basisO 0 + (x - y) • basisO 1 := by
    simp only [hb0, hb1, zsmul_eq_mul, mul_one, coordinateElement]
    push_cast
    linear_combination (y : O) * omega_sq
  have hm : ∀ i j : Fin 2,
      Algebra.leftMulMatrix basisO (coordinateElement x y) i j =
        basisO.repr (coordinateElement x y * basisO j) i := fun i j => by
    change LinearMap.toMatrix basisO basisO (Algebra.lmul ℤ O (coordinateElement x y)) i j = _
    rw [LinearMap.toMatrix_apply]; rfl
  rw [Matrix.det_fin_two, hm, hm, hm, hm, h00, h01]
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    basisO.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, normForm]
  ring

/-! ### Part 4: Well-defined ideal character `idealChar` and the ideal-sum bridge -/

/-- Well-defined ideal character on `Ideal O` induced by `χ : Character`.
Returns `0` on `⊥`, and `elementCoeff χ g` for any generator `g` of `I ≠ ⊥`
(independent of the choice of generator by `χ.unit_trivial`). -/
def idealChar (χ : Character) (I : Ideal O) : ℂ :=
  open scoped Classical in
  if I = ⊥ then 0 else elementCoeff χ (Submodule.IsPrincipal.generator I)

lemma elementCoeff_mul (χ : Character) (z w : O) :
    elementCoeff χ (z * w) = elementCoeff χ z * elementCoeff χ w := by
  simp [elementCoeff, map_mul]

lemma elementCoeff_unit (χ : Character) (u : Oˣ) :
    elementCoeff χ (u : O) = 1 :=
  χ.unit_trivial u

lemma idealChar_span_singleton (χ : Character) {z : O} (hz : z ≠ 0) :
    idealChar χ (Ideal.span ({z} : Set O)) = elementCoeff χ z := by
  classical
  have hne : Ideal.span ({z} : Set O) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hz
  simp only [idealChar, hne, ↓reduceIte]
  set g := Submodule.IsPrincipal.generator (Ideal.span ({z} : Set O))
  have hspan : Ideal.span ({g} : Set O) = Ideal.span ({z} : Set O) :=
    Submodule.IsPrincipal.span_singleton_generator (Ideal.span ({z} : Set O))
  have hassoc : Associated g z := Ideal.span_singleton_eq_span_singleton.mp hspan
  rcases hassoc with ⟨u, hu⟩
  rw [← hu, elementCoeff_mul, elementCoeff_unit, mul_one]

@[simp]
lemma idealChar_bot (χ : Character) : idealChar χ ⊥ = 0 := by
  classical simp [idealChar]

@[simp]
lemma idealChar_top (χ : Character) : idealChar χ ⊤ = 1 := by
  have htop : (⊤ : Ideal O) = Ideal.span ({(1 : O)} : Set O) := by simp
  rw [htop, idealChar_span_singleton χ one_ne_zero]
  exact elementCoeff_unit χ 1

lemma idealChar_mul (χ : Character) (I J : Ideal O) :
    idealChar χ (I * J) = idealChar χ I * idealChar χ J := by
  by_cases hI : I = ⊥
  · subst hI; simp
  by_cases hJ : J = ⊥
  · subst hJ; simp
  set gI := Submodule.IsPrincipal.generator I
  set gJ := Submodule.IsPrincipal.generator J
  have hgI : I = Ideal.span ({gI} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hgJ : J = Ideal.span ({gJ} : Set O) :=
    (Submodule.IsPrincipal.span_singleton_generator J).symm
  have hgI0 : gI ≠ 0 := fun h => hI (by rw [hgI, h, Ideal.span_singleton_zero])
  have hgJ0 : gJ ≠ 0 := fun h => hJ (by rw [hgJ, h, Ideal.span_singleton_zero])
  rw [hgI, hgJ, Ideal.span_singleton_mul_span_singleton,
    idealChar_span_singleton χ (mul_ne_zero hgI0 hgJ0),
    idealChar_span_singleton χ hgI0, idealChar_span_singleton χ hgJ0,
    elementCoeff_mul]

lemma norm_idealChar_le_one (χ : Character) (I : Ideal O) : ‖idealChar χ I‖ ≤ 1 := by
  classical
  by_cases hI : I = ⊥
  · simp [hI]
  simp only [idealChar, hI, ↓reduceIte, elementCoeff]
  set x := Ideal.Quotient.mk χ.modulus (Submodule.IsPrincipal.generator I)
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, hu⟩
    rw [← hu]
    have hfin : Finite (O ⧸ χ.modulus) :=
      Ideal.finiteQuotientOfFreeOfNeBot χ.modulus χ.modulus_ne_bot
    let : Fintype (O ⧸ χ.modulus) := Fintype.ofFinite _
    have hpow : (χ.residue u) ^ (Fintype.card (O ⧸ χ.modulus)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ.residue u‖ ^ (Fintype.card (O ⧸ χ.modulus)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (O ⧸ χ.modulus)ˣ := Fintype.card_pos
    have hle1 : ‖χ.residue u‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have := one_lt_pow₀ hgt hpos.ne'
      linarith
    exact hle1
  · rw [χ.residue.map_nonunit hx, norm_zero]
    exact zero_le_one

/-- **Ideal-sum bridge**: for every `χ : Character` and `Re s > 1`, `LFunction χ s` equals the
Dirichlet series over nonzero ideals of `O = ℤ[ω]`. -/
theorem hasSum_LFunction_ideals (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal O =>
      if I = ⊥ then 0 else idealChar χ I * (Ideal.absNorm I : ℂ) ^ (-s))
      (LFunction χ s) := by
  classical
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  have hsumO := HeckeBridge.hasSum_LFunction χ φ hs
  let f : O → ℂ := fun z =>
    (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6
  let g : Ideal O → ℂ := fun I =>
    if I = ⊥ then 0 else idealChar χ I * (Ideal.absNorm I : ℂ) ^ (-s)
  have hnorm_eq :
      ∀ z : O, ((‖φ z‖ ^ 2 : ℝ) : ℂ) = (Ideal.absNorm (Ideal.span ({z} : Set O)) : ℂ) := by
    intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := coordEquiv.surjective z
    rw [coordEquiv_apply]
    dsimp only
    rw [absNorm_span_singleton_O, eisensteinNorm_coordinateElement]
    have h1 := HeckeBridge.norm_sq_coordinateElement φ x y
    have hnn : 0 ≤ normForm (x, y) := normForm_nonneg (x, y)
    have h2 : ((normForm (x, y)).natAbs : ℝ) = (normForm (x, y) : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
    rw [h1]
    exact_mod_cast h2.symm
  have hfib : ∀ I : Ideal O,
      HasSum (fun z : {z : O // Ideal.span ({z} : Set O) = I} => f z.1) (g I) := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      have hzero : ∀ z : {z : O // Ideal.span ({z} : Set O) = ⊥}, f z.1 = 0 := by
        rintro ⟨z, hz⟩
        have hz0 : z = 0 := Ideal.span_singleton_eq_bot.mp hz
        simp [f, hz0]
      simp [g, hzero, hasSum_zero]
    · set gen := Submodule.IsPrincipal.generator I
      have hgen_span : Ideal.span ({gen} : Set O) = I :=
        Submodule.IsPrincipal.span_singleton_generator I
      have hgen0 : gen ≠ 0 := fun h => hI (by rw [← hgen_span, h, Ideal.span_singleton_zero])
      let e : Oˣ ≃ {z : O // Ideal.span ({z} : Set O) = I} :=
        { toFun := fun u => ⟨gen * (u : O), by
            rw [Ideal.span_singleton_mul_right_unit u.isUnit, hgen_span]⟩
          invFun := fun z =>
            Classical.choose (Ideal.span_singleton_eq_span_singleton.mp (hgen_span.trans z.2.symm))
          left_inv := fun u => by
            apply Units.ext
            have hspec := Classical.choose_spec
              (Ideal.span_singleton_eq_span_singleton.mp
                (hgen_span.trans (by rw [Ideal.span_singleton_mul_right_unit u.isUnit, hgen_span] :
                  Ideal.span ({gen * (u : O)} : Set O) = I).symm))
            exact mul_left_cancel₀ hgen0 hspec
          right_inv := fun z => by
            apply Subtype.ext
            exact Classical.choose_spec
              (Ideal.span_singleton_eq_span_singleton.mp (hgen_span.trans z.2.symm)) }
      rw [← e.hasSum_iff]
      have hconst : ∀ u : Oˣ, f (e u).1 = g I / 6 := by
        intro u
        have hzu : (e u).1 ≠ 0 := mul_ne_zero hgen0 u.ne_zero
        have hspan : Ideal.span ({(e u).1} : Set O) = I := (e u).2
        simp only [f, g, hzu, hI, ↓reduceIte, hnorm_eq, hspan]
        rw [← idealChar_span_singleton χ hzu, hspan]
      rw [show ((fun z : {z : O // Ideal.span ({z} : Set O) = I} => f z.1) ∘ e) =
          (fun _ : Oˣ => g I / 6) from funext hconst]
      have hfin : Finite Oˣ := Nat.finite_of_card_ne_zero (by rw [card_units_O]; decide)
      let : Fintype Oˣ := Fintype.ofFinite Oˣ
      have hcard : (Fintype.card Oˣ : ℂ) = 6 := by
        rw [← Nat.card_eq_fintype_card, card_units_O]; norm_num
      have hsum_fin := hasSum_fintype (fun _ : Oˣ => g I / 6)
      convert hsum_fin using 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      ring
  have hsigma :
      HasSum (fun p : Sigma (fun I : Ideal O => {z : O // Ideal.span ({z} : Set O) = I}) => f p.2.1)
        (LFunction χ s) := by
    let eSig : Sigma (fun I : Ideal O => {z : O // Ideal.span ({z} : Set O) = I}) ≃ O :=
      Equiv.sigmaFiberEquiv (fun z : O => Ideal.span ({z} : Set O))
    exact eSig.hasSum_iff.mpr hsumO
  exact hsigma.sigma (fun I => hfib I)

theorem LFunction_eq_tsum_ideals (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s =
      ∑' I : Ideal O, if I = ⊥ then 0 else idealChar χ I * (Ideal.absNorm I : ℂ) ^ (-s) :=
  (hasSum_LFunction_ideals χ hs).tsum_eq.symm

/-! ### Part 5: Trivial character and `LFunction trivCharacter = NumberField.dedekindZeta K` -/

/-- The trivial Hecke character of modulus `⊤ = (1)` and period `1`. -/
def trivCharacter : Character where
  modulus := ⊤
  modulus_ne_bot := top_ne_bot
  residue := 1
  unit_trivial := fun u => by
    have : IsUnit (Ideal.Quotient.mk (⊤ : Ideal O) (u : O)) :=
      (u.isUnit).map (Ideal.Quotient.mk (⊤ : Ideal O))
    exact MulChar.one_apply this
  period := 1
  period_pos := Nat.one_pos
  period_mem := trivial

lemma idealChar_trivCharacter (I : Ideal O) :
    idealChar trivCharacter I = if I = ⊥ then 0 else 1 := by
  by_cases hI : I = ⊥
  · simp [hI]
  · simp only [hI, ↓reduceIte]
    set g := Submodule.IsPrincipal.generator I
    have hg : I = Ideal.span ({g} : Set O) :=
      (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg0 : g ≠ 0 := fun h => hI (by rw [hg, h, Ideal.span_singleton_zero])
    rw [hg, idealChar_span_singleton trivCharacter hg0]
    simp only [elementCoeff, trivCharacter]
    have hsub : Subsingleton (O ⧸ (⊤ : Ideal O)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    have hu : IsUnit (Ideal.Quotient.mk (⊤ : Ideal O) g) :=
      isUnit_iff_exists_inv.mpr ⟨1, Subsingleton.elim _ _⟩
    exact MulChar.one_apply hu

/-- For `Re s > 1`, `LFunction trivCharacter s` equals Mathlib's `NumberField.dedekindZeta K s`. -/
theorem LFunction_trivCharacter_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LFunction trivCharacter s = NumberField.dedekindZeta K s := by
  classical
  have hsumI := hasSum_LFunction_ideals trivCharacter hs
  have hsum1 : HasSum (fun I : Ideal O =>
      if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) (LFunction trivCharacter s) := by
    convert hsumI using 1
    funext I
    by_cases hI : I = ⊥
    · simp [hI]
    · simp [hI, idealChar_trivCharacter]
  have hfib : ∀ n : ℕ,
      HasSum (fun I : {I : Ideal O // Ideal.absNorm I = n} =>
        if I.1 = ⊥ then 0 else (Ideal.absNorm I.1 : ℂ) ^ (-s))
        (LSeries.term (fun m : ℕ => (Nat.card {I : Ideal O // Ideal.absNorm I = m} : ℂ)) s n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hzero : ∀ I : {I : Ideal O // Ideal.absNorm I = 0},
          (if I.1 = ⊥ then (0 : ℂ) else (Ideal.absNorm I.1 : ℂ) ^ (-s)) = 0 := by
        rintro ⟨I, hI⟩
        have hbot : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hI
        simp [hbot]
      simp [LSeries.term, hzero, hasSum_zero]
    · have hfin : Finite {I : Ideal O // Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      let : Fintype {I : Ideal O // Ideal.absNorm I = n} := Fintype.ofFinite _
      have hterm : ∀ I : {I : Ideal O // Ideal.absNorm I = n},
          (if I.1 = ⊥ then (0 : ℂ) else (Ideal.absNorm I.1 : ℂ) ^ (-s)) = (n : ℂ) ^ (-s) := by
        rintro ⟨I, hI⟩
        have hbot : I ≠ ⊥ := fun h => hn (by rw [← hI, h, Ideal.absNorm_bot])
        simp [hbot, hI]
      simp_rw [hterm]
      have hf := hasSum_fintype (fun _ : {I : Ideal O // Ideal.absNorm I = n} => (n : ℂ) ^ (-s))
      simpa [LSeries.term, hn, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Complex.cpow_neg, div_eq_mul_inv] using hf
  have hsigma : HasSum (fun p : Sigma (fun n : ℕ => {I : Ideal O // Ideal.absNorm I = n}) =>
      if p.2.1 = ⊥ then 0 else (Ideal.absNorm p.2.1 : ℂ) ^ (-s))
      (LFunction trivCharacter s) :=
    (Equiv.sigmaFiberEquiv (fun I : Ideal O => Ideal.absNorm I)).hasSum_iff.mpr hsum1
  have hL : HasSum
      (LSeries.term (fun m : ℕ => (Nat.card {I : Ideal O // Ideal.absNorm I = m} : ℂ)) s)
      (LFunction trivCharacter s) :=
    hsigma.sigma (fun n => hfib n)
  exact hL.tsum_eq.symm

end

end HeckeOnERH
