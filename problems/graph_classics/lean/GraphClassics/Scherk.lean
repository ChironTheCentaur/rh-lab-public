import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel

/-!
# Scherk's theorem

In an abelian group, let `A` and `B` be finite sets containing `0` such that `0 = a + b`
(`a ∈ A`, `b ∈ B`) only for `a = b = 0`. Then `|A + B| ≥ |A| + |B| - 1` (Scherk 1955, answering a
question of Moser; the proof here is Kemperman's, by Dyson's `e`-transform).

* `GraphClassics.Scherk.scherk`: the theorem, as `|A| + |B| ≤ |A + B| + 1`.
* `GraphClassics.Scherk.card_add_of_unique`: the translated form: if some sum `a₀ + b₀` has no
  other representation, then `|A| + |B| ≤ |A + B| + 1`.
* `GraphClassics.Scherk.example_zmod5`, `unique_control`: `{0, 1} + {0, 1}` in `ℤ/5` attains the
  bound; in `ℤ/2` the hypothesis fails (`1 + 1 = 0`) and so does the conclusion.

## Proof

Induction on `|B|`. If `|B| ≥ 2`, some `e ∈ A` has `B + e ⊄ A`: otherwise `A + b ⊆ A`, so
`A + b = A` for a `b ≠ 0` in `B`, and `0 ∈ A` gives `x + b = 0` with `x ∈ A`. The transform
`A' = A ∪ (B + e)`, `B' = {b ∈ B : b + e ∈ A}` keeps `0 ∈ A', B'`, keeps the unique
representation of `0`, keeps `|A'| + |B'| = |A| + |B|`, has `A' + B' ⊆ A + B`, and shrinks `B`.
-/

open Finset
open scoped Pointwise

namespace GraphClassics.Scherk

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- One `e`-transform step: if `|B| ≥ 2` some `e ∈ A` moves part of `B` outside `A`. -/
theorem exists_e (A B : Finset G) (hA : 0 ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) (hB : 1 < #B) :
    ∃ e ∈ A, ∃ b ∈ B, b + e ∉ A := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  obtain ⟨b, hb, hb0⟩ := exists_mem_ne hB 0
  have hsub : A.image (· + b) ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simpa [add_comm] using hc x hx b hb
  have heq : A.image (· + b) = A :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ (add_left_injective b)])
  have h0 : (0 : G) ∈ A.image (· + b) := by rw [heq]; exact hA
  obtain ⟨x, hx, hxb⟩ := mem_image.mp h0
  exact hb0 (h x hx b hb hxb).2

/-- **Scherk's theorem.** If `0 ∈ A ∩ B` and `0` has only the trivial representation
`0 = 0 + 0` in `A + B`, then `|A| + |B| ≤ |A + B| + 1`. -/
theorem scherk : ∀ (n : ℕ) (A B : Finset G), #B = n → 0 ∈ A → 0 ∈ B →
    (∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) → #A + #B ≤ #(A + B) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hA hB h
  have hAsub : A ⊆ A + B := fun a ha => by simpa using add_mem_add ha hB
  rcases Nat.lt_or_ge 1 #B with hB2 | hB1
  · obtain ⟨e, he, b₁, hb₁, hb₁e⟩ := exists_e A B hA h hB2
    set A' := A ∪ B.image (· + e)
    set B' := B.filter (fun b => b + e ∈ A)
    have hB'lt : #B' < #B := card_lt_card (filter_ssubset.mpr ⟨b₁, hb₁, hb₁e⟩)
    have hA'0 : (0 : G) ∈ A' := mem_union_left _ hA
    have hB'0 : (0 : G) ∈ B' := mem_filter.mpr ⟨hB, by simpa using he⟩
    have h' : ∀ a ∈ A', ∀ b ∈ B', a + b = 0 → a = 0 ∧ b = 0 := by
      intro a ha b hb hab
      rw [mem_filter] at hb
      rcases mem_union.mp ha with ha | ha
      · exact h a ha b hb.1 hab
      · obtain ⟨b'', hb'', rfl⟩ := mem_image.mp ha
        have h1 := h (b + e) hb.2 b'' hb'' (by rw [← hab]; abel)
        have hbe : e + b = 0 := by rw [add_comm]; exact h1.1
        have h2 := h e he b hb.1 hbe
        refine ⟨?_, h2.2⟩
        rw [h1.2, zero_add, h2.1]
    have hsum : A' + B' ⊆ A + B := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      rw [mem_filter] at hb
      rcases mem_union.mp ha with ha | ha
      · exact add_mem_add ha hb.1
      · obtain ⟨b'', hb'', rfl⟩ := mem_image.mp ha
        have := add_mem_add hb.2 hb''
        convert this using 1; abel
    have hinter : A ∩ B.image (· + e) = B'.image (· + e) := by
      ext x
      simp only [mem_inter, mem_image, mem_filter, B']
      constructor
      · rintro ⟨hx, b, hb, rfl⟩; exact ⟨b, ⟨hb, hx⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hbe⟩, rfl⟩; exact ⟨hbe, b, hb, rfl⟩
    have hcard : #A' + #B' = #A + #B := by
      have := card_union_add_card_inter A (B.image (· + e))
      rw [hinter, card_image_of_injective _ (add_left_injective e),
        card_image_of_injective _ (add_left_injective e)] at this
      omega
    have := ih #B' (hn ▸ hB'lt) A' B' rfl hA'0 hB'0 h'
    have := card_le_card hsum
    omega
  · have := card_le_card hAsub
    omega

/-- **Scherk's theorem, translated form.** If `a₀ + b₀` (`a₀ ∈ A`, `b₀ ∈ B`) has no other
representation as `a + b`, then `|A| + |B| ≤ |A + B| + 1`. -/
theorem card_add_of_unique (A B : Finset G) {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b = a₀ + b₀ → a = a₀ ∧ b = b₀) :
    #A + #B ≤ #(A + B) + 1 := by
  set A₁ := A.image (· - a₀)
  set B₁ := B.image (· - b₀)
  have hA₁ : #A₁ = #A := card_image_of_injective _ (sub_left_injective)
  have hB₁ : #B₁ = #B := card_image_of_injective _ (sub_left_injective)
  have h0A : (0 : G) ∈ A₁ := mem_image.mpr ⟨a₀, ha₀, sub_self _⟩
  have h0B : (0 : G) ∈ B₁ := mem_image.mpr ⟨b₀, hb₀, sub_self _⟩
  have h₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, a + b = 0 → a = 0 ∧ b = 0 := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    have := h a' ha' b' hb' (by rw [← sub_eq_zero, ← hab]; abel)
    simp [this.1, this.2]
  have hsub : A₁ + B₁ ⊆ (A + B).image (· - (a₀ + b₀)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a' + b', add_mem_add ha' hb', by abel⟩
  have := scherk #B₁ A₁ B₁ rfl h0A h0B h₁
  have := (card_le_card hsub).trans card_image_le
  omega

/-- Sharpness: `{0, 1} + {0, 1} = {0, 1, 2}` in `ℤ/5`, with `0` uniquely represented. -/
theorem example_zmod5 :
    (∀ a ∈ ({0, 1} : Finset (ZMod 5)), ∀ b ∈ ({0, 1} : Finset (ZMod 5)), a + b = 0 →
      a = 0 ∧ b = 0) ∧
    #(({0, 1} : Finset (ZMod 5)) + {0, 1}) + 1 = #({0, 1} : Finset (ZMod 5)) +
      #({0, 1} : Finset (ZMod 5)) := by
  decide

/-- Control: in `ℤ/2`, `1 + 1 = 0` breaks the hypothesis, and the conclusion fails:
`|{0, 1} + {0, 1}| = 2 < 3`. -/
theorem unique_control :
    ¬ (∀ a ∈ ({0, 1} : Finset (ZMod 2)), ∀ b ∈ ({0, 1} : Finset (ZMod 2)), a + b = 0 →
      a = 0 ∧ b = 0) ∧
    ¬ (#({0, 1} : Finset (ZMod 2)) + #({0, 1} : Finset (ZMod 2)) ≤
      #(({0, 1} : Finset (ZMod 2)) + {0, 1}) + 1) := by
  decide

end GraphClassics.Scherk
