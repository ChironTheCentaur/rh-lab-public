import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin

/-!
# Mirsky's theorem (dual Dilworth)

In a finite partial order in which every chain has at most `h` elements, the elements can be
split into `h` antichains (Mirsky 1971): `Order.exists_antichain_partition_of_chain_card_le`.

## Proof

Let `height x` be the largest size of a chain all of whose elements are `≤ x`. Then
`1 ≤ height x ≤ h`, and `x < y` gives `height x < height y` (add `y` to a longest chain below
`x`). So each level set of `height` is an antichain.
-/

namespace GraphClassics.Mirsky

open Finset

variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]

/-- Chains whose elements all lie below `x`. -/
noncomputable def chainsBelow (x : α) : Finset (Finset α) := by
  classical
  exact univ.filter fun s => IsChain (· ≤ ·) (s : Set α) ∧ ∀ y ∈ s, y ≤ x

/-- The height of `x`: the largest size of a chain below `x`. -/
noncomputable def height (x : α) : ℕ := (chainsBelow x).sup card

lemma mem_chainsBelow {x : α} {s : Finset α} :
    s ∈ chainsBelow x ↔ IsChain (· ≤ ·) (s : Set α) ∧ ∀ y ∈ s, y ≤ x := by
  classical
  simp [chainsBelow]

lemma one_le_height (x : α) : 1 ≤ height x := by
  have : {x} ∈ chainsBelow x := mem_chainsBelow.mpr ⟨by simp [IsChain], by simp⟩
  have h := le_sup (f := card) this
  rw [card_singleton] at h
  exact h

lemma height_le {h : ℕ} (hc : ∀ s : Finset α, IsChain (· ≤ ·) (s : Set α) → #s ≤ h) (x : α) :
    height x ≤ h :=
  Finset.sup_le fun s hs => hc s (mem_chainsBelow.mp hs).1

lemma height_lt_height {x y : α} (hxy : x < y) : height x < height y := by
  obtain ⟨s, hs, hmax⟩ := exists_mem_eq_sup (chainsBelow x) ⟨{x}, mem_chainsBelow.mpr
    ⟨by simp [IsChain], by simp⟩⟩ card
  obtain ⟨hch, hle⟩ := mem_chainsBelow.mp hs
  have hy : y ∉ s := fun h => (hle y h).not_gt hxy
  have hins : insert y s ∈ chainsBelow y := by
    refine mem_chainsBelow.mpr ⟨?_, ?_⟩
    · rw [coe_insert]
      exact hch.insert fun b hb _ => Or.inr ((hle b hb).trans hxy.le)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (hle z hz).trans hxy.le
  have := le_sup (f := card) hins
  rw [card_insert_of_notMem hy] at this
  unfold height
  omega

end GraphClassics.Mirsky

open GraphClassics.Mirsky in
/-- **Mirsky's theorem**: a finite partial order whose chains have at most `h` elements is the
union of `h` antichains (the level sets of `f`). -/
theorem Order.exists_antichain_partition_of_chain_card_le {α : Type*} [Fintype α]
    [PartialOrder α] {h : ℕ}
    (hc : ∀ s : Finset α, IsChain (· ≤ ·) (s : Set α) → s.card ≤ h) :
    ∃ f : α → Fin h, ∀ i, IsAntichain (· ≤ ·) {x | f x = i} := by
  classical
  refine ⟨fun x => ⟨height x - 1, by have := one_le_height x; have := height_le hc x; omega⟩,
    fun i x hx y hy hne hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  have := height_lt_height (lt_of_le_of_ne hxy hne)
  have h1 := one_le_height x
  rw [← hy, Fin.mk.injEq] at hx
  omega
