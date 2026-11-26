import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Erdős–Rado sunflower lemma

A family of more than `k! (p - 1)^k` sets of size `k` contains a sunflower with `p` petals: `p`
members whose pairwise intersections are all the same set (Erdős and Rado 1960):
`exists_sunflower_of_factorial_mul_pow_lt`.

## Proof

Induction on `k`. Take a largest pairwise disjoint subfamily `D`. If `|D| ≥ p`, it contains a
sunflower with empty core. Otherwise its union `U` has at most `k (p - 1)` elements and meets every
member, so some `x ∈ U` lies in more than `(k - 1)! (p - 1)^(k - 1)` members. Delete `x` from them,
find a sunflower among the `(k - 1)`-sets by induction, and put `x` back into every petal.
-/

open Finset

/-- `S` is a sunflower: all pairwise intersections of distinct members are one set. -/
def IsSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- **Erdős–Rado sunflower lemma**: more than `k! (p - 1)^k` sets of size `k` contain a sunflower
with `p` petals. -/
theorem exists_sunflower_of_factorial_mul_pow_lt {α : Type*} [DecidableEq α] (k p : ℕ) :
    ∀ F : Finset (Finset α), (∀ A ∈ F, #A = k) → k.factorial * (p - 1) ^ k < #F →
      ∃ S ⊆ F, #S = p ∧ IsSunflower S := by
  induction k with
  | zero =>
    intro F hF hlt
    exfalso
    have : F ⊆ {∅} := fun A hA => mem_singleton.2 (card_eq_zero.1 (hF A hA))
    have := card_le_card this
    simp at hlt this
    omega
  | succ k ih =>
    intro F hF hlt
    -- a largest pairwise disjoint subfamily
    let P : Finset (Finset α) → Prop := fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B
    obtain ⟨D, hDmem, hDmax⟩ := exists_max_image (F.powerset.filter P) card
      ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [P]⟩⟩
    rw [mem_filter, mem_powerset] at hDmem
    obtain ⟨hDF, hDdisj⟩ := hDmem
    by_cases hDp : p ≤ #D
    · obtain ⟨S, hSD, hSp⟩ := exists_subset_card_eq hDp
      refine ⟨S, hSD.trans hDF, hSp, ∅, fun A hA B hB hAB => ?_⟩
      exact disjoint_iff_inter_eq_empty.1 (hDdisj A (hSD hA) B (hSD hB) hAB)
    push Not at hDp
    let U := D.biUnion id
    have hU : #U ≤ (k + 1) * (p - 1) := by
      calc #U ≤ ∑ A ∈ D, #A := card_biUnion_le
        _ = ∑ _A ∈ D, (k + 1) := sum_congr rfl fun A hA => hF A (hDF hA)
        _ = #D * (k + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ (p - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (k + 1) * (p - 1) := Nat.mul_comm _ _
    -- every member meets `U`
    have hmeet : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
      intro A hA
      by_contra hno
      push Not at hno
      by_cases hAD : A ∈ D
      · obtain ⟨x, hx⟩ := card_pos.1 (by rw [hF A hA]; omega : 0 < #A)
        exact hno x (mem_biUnion.2 ⟨A, hAD, hx⟩) hx
      · have hP : P (insert A D) := by
          intro B hB C hC hBC
          rcases mem_insert.1 hB with hBA | hB' <;> rcases mem_insert.1 hC with hCA | hC'
          · exact absurd (hBA.trans hCA.symm) hBC
          · rw [hBA]
            exact disjoint_left.2 fun x hxB hxC => hno x (mem_biUnion.2 ⟨C, hC', hxC⟩) hxB
          · rw [hCA]
            exact disjoint_right.2 fun x hxC hxB => hno x (mem_biUnion.2 ⟨B, hB', hxB⟩) hxC
          · exact hDdisj B hB' C hC' hBC
        have := hDmax (insert A D) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hA hDF), hP⟩)
        rw [card_insert_of_notMem hAD] at this
        omega
    -- some `x` lies in many members
    obtain ⟨x, -, hx⟩ : ∃ x ∈ U, k.factorial * (p - 1) ^ k < #(F.filter (x ∈ ·)) := by
      by_contra hno
      push Not at hno
      have hcov : F ⊆ U.biUnion fun x => F.filter (x ∈ ·) := fun A hA => by
        obtain ⟨x, hxU, hxA⟩ := hmeet A hA
        exact mem_biUnion.2 ⟨x, hxU, mem_filter.2 ⟨hA, hxA⟩⟩
      have := (card_le_card hcov).trans card_biUnion_le
      have h2 := this.trans (sum_le_sum hno)
      rw [sum_const, smul_eq_mul] at h2
      have h3 : #F ≤ (k + 1) * (p - 1) * (k.factorial * (p - 1) ^ k) :=
        h2.trans (Nat.mul_le_mul_right _ hU)
      have h4 : (k + 1) * (p - 1) * (k.factorial * (p - 1) ^ k) =
          (k + 1).factorial * (p - 1) ^ (k + 1) := by
        rw [Nat.factorial_succ]; ring
      omega
    -- delete `x`, apply induction, put `x` back
    let Fx := F.filter (x ∈ ·)
    let G := Fx.image fun A => A.erase x
    have hinj : Set.InjOn (fun A : Finset α => A.erase x) Fx := by
      intro A hA B hB hAB
      simp only [Fx, coe_filter, Set.mem_ofPred_eq] at hA hB
      simp only at hAB
      rw [← insert_erase hA.2, ← insert_erase hB.2, hAB]
    have hG : ∀ B ∈ G, #B = k := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
      have hA' := mem_filter.1 hA
      rw [card_erase_of_mem hA'.2, hF A hA'.1]
      rfl
    have hGcard : #G = #Fx := card_image_of_injOn hinj
    obtain ⟨S', hS'G, hS'p, Y, hY⟩ := ih G hG (by rw [hGcard]; exact hx)
    have hxS' : ∀ B ∈ S', x ∉ B := fun B hB => by
      obtain ⟨A, -, rfl⟩ := mem_image.1 (hS'G hB)
      exact notMem_erase x A
    have hins : Set.InjOn (insert x) (S' : Set (Finset α)) := by
      intro B hB C hC hBC
      rw [← erase_insert (hxS' B hB), ← erase_insert (hxS' C hC), hBC]
    refine ⟨S'.image (insert x), fun A hA => ?_, ?_, insert x Y, fun A hA B hB hAB => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      obtain ⟨A', hA', rfl⟩ := mem_image.1 (hS'G hB)
      have hA'' := mem_filter.1 hA'
      rw [insert_erase hA''.2]
      exact hA''.1
    · rw [card_image_of_injOn hins, hS'p]
    · obtain ⟨B', hB', rfl⟩ := mem_image.1 hA
      obtain ⟨C', hC', rfl⟩ := mem_image.1 hB
      have hne : B' ≠ C' := fun h => hAB (h ▸ rfl)
      rw [← insert_inter_distrib, hY B' hB' C' hC' hne]
