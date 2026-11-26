import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Union-closed families: two cases of Frankl's conjecture

A finite family `F` of finite sets is union-closed when `A ∪ B ∈ F` for all `A, B ∈ F`. An element
`x` is abundant in `F` when it lies in at least half of the members of `F`
(`GraphClassics.UnionClosed.Abundant`). The union-closed sets conjecture says every union-closed
family other than `{∅}` has an abundant element; it is not proved here. Two special cases are:

* `GraphClassics.UnionClosed.singleton_abundant`: if `{x} ∈ F` then `x` is abundant.
* `GraphClassics.UnionClosed.pair_abundant`: if `{x, y} ∈ F` with `x ≠ y` then `x` or `y` is
  abundant.
* `GraphClassics.UnionClosed.control`: `{{0}, {1}, {2}}` contains `{0}`, `0` is not abundant in it,
  and it is not union-closed.

Both cases are credited to Sarvate and Renaud by H. Bruhn and O. Schaudt, "The journey of the
union-closed sets conjecture", arXiv:1309.3297v2, read 2026-10-14; the original paper was not
checked. The proofs here inject the members missing `x` (resp. missing `x` and `y`) into those
containing `x` (resp. both) by `A ↦ A ∪ {x}` (resp. `A ↦ A ∪ {x, y}`).
-/

namespace GraphClassics.UnionClosed

open Finset

variable {α : Type*} [DecidableEq α]

/-- `F` is closed under unions. -/
def IsUnionClosed (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- `x` is abundant in `F`: it lies in at least half of the members. -/
def Abundant (F : Finset (Finset α)) (x : α) : Prop := #F ≤ 2 * #(F.filter (x ∈ ·))

lemma card_split (F : Finset (Finset α)) (x : α) :
    #(F.filter (x ∈ ·)) + #(F.filter (x ∉ ·)) = #F :=
  card_filter_add_card_filter_not _

/-- **Sarvate–Renaud: a singleton member is abundant.** -/
theorem singleton_abundant {F : Finset (Finset α)} (hF : IsUnionClosed F) {x : α}
    (hx : {x} ∈ F) : Abundant F x := by
  have hinj : #(F.filter (x ∉ ·)) ≤ #(F.filter (x ∈ ·)) := by
    refine card_le_card_of_injOn (fun A => insert x A) (fun A hA => ?_) (fun A hA B hB h => ?_)
    · rw [mem_coe, mem_filter] at hA ⊢
      refine ⟨?_, mem_insert_self x A⟩
      show insert x A ∈ F
      rw [← singleton_union]
      exact hF _ hx _ hA.1
    · rw [mem_coe, mem_filter] at hA hB
      ext z
      have hz := congrArg (z ∈ ·) h
      simp only [mem_insert, eq_iff_iff] at hz
      by_cases hzx : z = x
      · subst hzx; exact iff_of_false hA.2 hB.2
      · simpa [hzx] using hz
  have := card_split F x
  unfold Abundant
  omega

/-- **Sarvate–Renaud: one of the two elements of a 2-set member is abundant.** -/
theorem pair_abundant {F : Finset (Finset α)} (hF : IsUnionClosed F) {x y : α} (hxy : x ≠ y)
    (hp : {x, y} ∈ F) : Abundant F x ∨ Abundant F y := by
  -- the four classes by membership of `x` and `y`
  set a := #(F.filter fun A => x ∈ A ∧ y ∈ A)
  set b := #(F.filter fun A => x ∈ A ∧ y ∉ A)
  set c := #(F.filter fun A => x ∉ A ∧ y ∈ A)
  set e := #(F.filter fun A => x ∉ A ∧ y ∉ A)
  have hx : #(F.filter (x ∈ ·)) = a + b := by
    rw [← card_filter_add_card_filter_not (s := F.filter (x ∈ ·)) (fun A => y ∈ A),
      filter_filter, filter_filter]
  have hnx : #(F.filter (x ∉ ·)) = c + e := by
    rw [← card_filter_add_card_filter_not (s := F.filter (x ∉ ·)) (fun A => y ∈ A),
      filter_filter, filter_filter]
  have hy : #(F.filter (y ∈ ·)) = a + c := by
    rw [← card_filter_add_card_filter_not (s := F.filter (y ∈ ·)) (fun A => x ∈ A),
      filter_filter, filter_filter]
    congr 2 <;> ext A <;> simp [and_comm]
  have hF' := card_split F x
  -- `A ↦ A ∪ {x, y}` injects the sets missing both into the sets containing both
  have hinj : e ≤ a := by
    refine card_le_card_of_injOn (fun A => insert x (insert y A)) (fun A hA => ?_)
      (fun A hA B hB h => ?_)
    · rw [mem_coe, mem_filter] at hA ⊢
      refine ⟨?_, mem_insert_self x _, mem_insert_of_mem (mem_insert_self y A)⟩
      show insert x (insert y A) ∈ F
      rw [show insert x (insert y A) = {x, y} ∪ A by ext; simp]
      exact hF _ hp _ hA.1
    · rw [mem_coe, mem_filter] at hA hB
      ext z
      have hz := congrArg (z ∈ ·) h
      simp only [mem_insert, eq_iff_iff] at hz
      by_cases hzx : z = x
      · subst hzx; exact iff_of_false hA.2.1 hB.2.1
      by_cases hzy : z = y
      · subst hzy; exact iff_of_false hA.2.2 hB.2.2
      simpa [hzx, hzy] using hz
  unfold Abundant
  omega

/-- Control: `{{0}, {1}, {2}}` contains the singleton `{0}` but `0` lies in only one of its three
members; the family is not union-closed. -/
theorem control : ¬ Abundant ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) 0 ∧
    ¬ IsUnionClosed ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) := by
  refine ⟨by unfold Abundant; decide, fun h => ?_⟩
  have := h {0} (by decide) {1} (by decide)
  revert this
  decide

end GraphClassics.UnionClosed
