import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Hall's theorem with deficiency (König–Ore)

If every set `s` of indices has `|s| ≤ |⋃_{x ∈ s} t x| + d`, then all but at most `d` of the
indices can be given distinct representatives (Ore 1955): `exists_injective_of_card_le_card_biUnion_add`.
Together with the trivial converse this is the defect form of Hall's theorem: the largest matching
from `ι` misses exactly `max_s (|s| - |N(s)|)` indices.

## Proof

Add `d` new elements that every index may use. Hall's condition then holds, so Mathlib's Hall
theorem gives a system of distinct representatives; at most `d` indices use a new element, and the
rest are matched inside the original sets.
-/

open Finset

/-- **Hall's theorem with deficiency `d`**: some set `S` of all but at most `d` indices has distinct
representatives. -/
theorem exists_injective_of_card_le_card_biUnion_add {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ι → Finset α) (d : ℕ) (h : ∀ s : Finset ι, #s ≤ #(s.biUnion t) + d) :
    ∃ S : Finset ι, Fintype.card ι ≤ #S + d ∧
      ∃ f : S → α, Function.Injective f ∧ ∀ x : S, f x ∈ t x := by
  classical
  let t' : ι → Finset (α ⊕ Fin d) := fun x => (t x).disjSum univ
  have hhall : ∀ s : Finset ι, #s ≤ #(s.biUnion t') := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    · have : s.biUnion t' = (s.biUnion t).disjSum univ := by
        ext (a | i)
        · simp [t']
        · simp only [t', mem_biUnion, inr_mem_disjSum, mem_univ, and_true]
          exact ⟨fun _ => trivial, fun _ => ⟨x0, hx0⟩⟩
      rw [this, card_disjSum, card_univ, Fintype.card_fin]
      exact h s
  obtain ⟨f', hinj, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t').1 hhall
  let S : Finset ι := univ.filter fun x => (f' x).isLeft
  refine ⟨S, ?_, fun x => (f' x.1).getLeft (mem_filter.1 x.2).2, fun x y hxy => ?_, fun x => ?_⟩
  · -- at most `d` indices use a new element
    have hcomp : #(univ.filter fun x => ¬ (f' x).isLeft) ≤ d := by
      have hsub : (univ.filter fun x => ¬ (f' x).isLeft).image f' ⊆
          (univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        have hx := (mem_filter.1 hx).2
        rcases hfx : f' x with a | i
        · rw [hfx] at hx; simp at hx
        · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
      have := card_le_card hsub
      rwa [card_image_of_injective _ hinj, card_map, card_univ, Fintype.card_fin] at this
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun x => (f' x).isLeft)
    rw [card_univ] at this
    have hS : #S = #(univ.filter fun x => (f' x).isLeft) := rfl
    omega
  · apply Subtype.ext
    apply hinj
    have hx := (mem_filter.1 x.2).2
    have hy := (mem_filter.1 y.2).2
    rw [← Sum.inl_getLeft _ hx, ← Sum.inl_getLeft _ hy]
    exact congrArg Sum.inl hxy
  · have hx := (mem_filter.1 x.2).2
    have := hmem x.1
    rw [← Sum.inl_getLeft _ hx] at this
    exact inl_mem_disjSum.1 this
