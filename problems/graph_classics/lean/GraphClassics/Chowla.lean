import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Chowla's theorem on sums of residues

For `m ≥ 1` and nonempty `A, B ⊆ ℤ/mℤ` with `0 ∈ B` and every nonzero `b ∈ B` coprime to `m`,
`|A + B| ≥ min(m, |A| + |B| - 1)`: `GraphClassics.Chowla.chowla`. For `m` prime this is the
Cauchy–Davenport theorem (in Mathlib as `ZMod.cauchy_davenport`). The statement and proof are those
of Theorem 8 in M. B. Nathanson, "Additive number theory and the Dyson transform",
arXiv:2407.12253, read 2026-10-14, which attributes the theorem to I. Chowla; Chowla's paper itself
was not checked.

* `GraphClassics.Chowla.control`: in `ℤ/10ℤ`, `A = B = {0, 5}` has `|A + B| = 2 < 3`, so the
  coprimality condition cannot be dropped.

## Proof

Induction on `|B|`. If `B = {0}` the bound is `|A + B| = |A|`. Otherwise take `b ∈ B` nonzero, a
unit. If `A + b ⊆ A` then `A` is closed under adding `b`, hence is all of `ℤ/mℤ`. Otherwise pick
`e ∈ A` with `e + b ∉ A` and apply the Dyson transform `A' = A ∪ (B + e)`,
`B' = {b' ∈ B : b' + e ∈ A}`: then `|A'| + |B'| = |A| + |B|`, `A' + B' ⊆ A + B`, `0 ∈ B'` and
`b ∉ B'`, so the induction hypothesis applies to `(A', B')`.
-/

namespace GraphClassics.Chowla

open Finset
open scoped Pointwise

variable {m : ℕ}

/-- The Dyson transform keeps `|A| + |B|`. -/
lemma card_transform (A B : Finset (ZMod m)) (e : ZMod m) :
    #(A ∪ B.image (· + e)) + #(B.filter (· + e ∈ A)) = #A + #B := by
  have h1 : #(A ∪ B.image (· + e)) = #A + #(B.image (· + e) \ A) := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  have h2 : B.image (· + e) \ A = (B.filter (· + e ∉ A)).image (· + e) := by
    ext x
    simp only [mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩; exact ⟨b, ⟨hb, hx⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hx⟩, rfl⟩; exact ⟨⟨b, hb, rfl⟩, hx⟩
  have h3 : #((B.filter (· + e ∉ A)).image (· + e)) = #(B.filter (· + e ∉ A)) :=
    card_image_of_injective _ (add_left_injective e)
  have h4 := card_filter_add_card_filter_not (s := B) (fun b => b + e ∈ A)
  rw [h2, h3] at h1
  omega

/-- The Dyson transform does not enlarge the sumset. -/
lemma add_transform_subset (A B : Finset (ZMod m)) (e : ZMod m) :
    (A ∪ B.image (· + e)) + B.filter (· + e ∈ A) ⊆ A + B := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  rw [mem_filter] at hb
  rcases mem_union.mp ha with ha | ha
  · exact add_mem_add ha hb.1
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    rw [show c + e + b = (b + e) + c by ac_rfl]
    exact add_mem_add hb.2 hc

/-- A set of residues closed under adding a unit is everything. -/
lemma eq_univ_of_closed [NeZero m] {A : Finset (ZMod m)} (hA : A.Nonempty) {b : ZMod m}
    (hb : IsUnit b) (hcl : ∀ a ∈ A, a + b ∈ A) : A = univ := by
  obtain ⟨a, ha⟩ := hA
  have hk : ∀ k : ℕ, a + k • b ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hcl _ ih
  apply eq_univ_of_forall
  intro x
  obtain ⟨u, rfl⟩ := hb
  have := hk ((x - a) * ↑u⁻¹).val
  rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one,
    add_sub_cancel] at this

/-- **Chowla's theorem**: for nonempty `A, B ⊆ ℤ/mℤ` with `0 ∈ B` and every nonzero `b ∈ B`
coprime to `m`, `|A + B| ≥ min(m, |A| + |B| - 1)`. -/
theorem chowla [NeZero m] (A B : Finset (ZMod m)) (hA : A.Nonempty) (h0 : 0 ∈ B)
    (hB : ∀ b ∈ B, b ≠ 0 → b.val.Coprime m) : min m (#A + #B - 1) ≤ #(A + B) := by
  induction hk : #B using Nat.strong_induction_on generalizing A B with
  | _ k ih =>
  by_cases hzero : ∀ b ∈ B, b = 0
  · have hB1 : B = {0} := eq_singleton_iff_unique_mem.mpr ⟨h0, hzero⟩
    have hk1 : #B = 1 := by rw [hB1, card_singleton]
    have hsub : A ⊆ A + B := fun a ha => by simpa using add_mem_add ha h0
    have := card_le_card hsub
    omega
  push Not at hzero
  obtain ⟨b, hbB, hb0⟩ := hzero
  have hbu : IsUnit b := by
    have := (ZMod.isUnit_iff_coprime b.val m).mpr (hB b hbB hb0)
    rwa [ZMod.natCast_zmod_val] at this
  by_cases hcl : ∀ a ∈ A, a + b ∈ A
  · have hAu := eq_univ_of_closed hA hbu hcl
    have : A ⊆ A + B := fun a ha => by simpa using add_mem_add ha h0
    have hle : #(univ : Finset (ZMod m)) ≤ #(A + B) := by
      rw [← hAu]; exact card_le_card this
    rw [card_univ, ZMod.card] at hle
    omega
  push Not at hcl
  obtain ⟨e, heA, heb⟩ := hcl
  have h0' : (0 : ZMod m) ∈ B.filter (· + e ∈ A) := mem_filter.mpr ⟨h0, by simpa using heA⟩
  have hbB' : b ∉ B.filter (· + e ∈ A) := fun h =>
    heb (by simpa [add_comm] using (mem_filter.mp h).2)
  have hsub : B.filter (· + e ∈ A) ⊆ B := filter_subset _ _
  have hlt : #(B.filter (· + e ∈ A)) < k := hk ▸ card_lt_card ⟨hsub, fun h => hbB' (h hbB)⟩
  have hA' : (A ∪ B.image (· + e)).Nonempty := hA.mono subset_union_left
  have := ih _ hlt (A ∪ B.image (· + e)) (B.filter (· + e ∈ A)) hA' h0'
    (fun c hc hc0 => hB c (hsub hc) hc0) rfl
  have hcard := card_transform A B e
  have hsum := card_le_card (add_transform_subset A B e)
  omega

/-- Control: in `ℤ/10ℤ`, `{0, 5} + {0, 5}` has `2 < min 10 3` elements, so the coprimality
hypothesis is needed. -/
theorem control :
    #(({0, 5} : Finset (ZMod 10)) + {0, 5}) = 2 ∧
      #(({0, 5} : Finset (ZMod 10)) + {0, 5}) < min 10 (#({0, 5} : Finset (ZMod 10)) +
        #({0, 5} : Finset (ZMod 10)) - 1) := by
  decide

end GraphClassics.Chowla
