import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The Stirling numbers of the second kind count partitions into `k` parts

The partitions of a finite set `s` into exactly `k` parts number `Nat.stirlingSecond #s k`:
`GraphClassics.StirlingCount.card_finpartition_parts`, and for `Fin n`,
`GraphClassics.StirlingCount.card_finpartition_parts_fin`. Mathlib defines `Nat.stirlingSecond`
by the recursion `S (n + 1) (k + 1) = (k + 1) S n (k + 1) + S n k` and describes it in its
docstring as "the number of ways to partition a set of `n` elements into `k` nonempty subsets",
without a theorem saying so.

## Proof

Fix `a ∈ s` and sort the partitions by the part `B = {a} ∪ T` containing `a`. Removing `B`
leaves a partition of `s \ B` with one part fewer (Mathlib's `Finpartition.avoid` and
`Finpartition.extend` are inverse here). The parts `B = {a}` give `S n k`. For nonempty `T`,
the count `S (n - #T) k` is also the number of `(k + 1)`-part partitions of `s \ {a}` having
`T` as a part, and summing that over `T` counts each such partition once per part, giving
`(k + 1) S n (k + 1)`.
-/

open Finset

namespace GraphClassics.StirlingCount

variable {α : Type*} [DecidableEq α]

/-- The partitions of `s` with a part `C` and `k + 1` parts correspond to the partitions of
`s \ C` with `k` parts. -/
lemma card_parts_fiber (s C : Finset α) (hC : C ⊆ s) (hCne : C.Nonempty) (k : ℕ) :
    #(univ.filter fun P : Finpartition s => C ∈ P.parts ∧ #P.parts = k + 1) =
      #(univ.filter fun Q : Finpartition (s \ C) => #Q.parts = k) := by
  have hBne : C ≠ ⊥ := hCne.ne_empty
  have hdisj : Disjoint (s \ C) C := sdiff_disjoint
  have hsup : s \ C ⊔ C = s := sdiff_union_of_subset hC
  have havoid : ∀ P : Finpartition s, C ∈ P.parts → (P.avoid C).parts = P.parts.erase C := by
    intro P hCP
    ext d
    simp only [Finpartition.mem_avoid, mem_erase]
    constructor
    · rintro ⟨e, he, hle, rfl⟩
      have heC : e ≠ C := fun h => hle (h ▸ le_refl _)
      have hdis : Disjoint e C := P.disjoint he hCP heC
      rw [hdis.sdiff_eq_left]
      exact ⟨heC, he⟩
    · rintro ⟨hdC, hd⟩
      have hdis : Disjoint d C := P.disjoint hd hCP hdC
      exact ⟨d, hd, fun hle => P.ne_bot hd (hdis.eq_bot_of_le hle), hdis.sdiff_eq_left⟩
  have hCnot : ∀ Q : Finpartition (s \ C), C ∉ Q.parts := fun Q h =>
    hBne (hdisj.symm.eq_bot_of_le (Q.le h))
  refine card_nbij' (fun P => P.avoid C) (fun Q => Q.extend hBne hdisj hsup) ?_ ?_ ?_ ?_
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP ⊢
    rw [havoid P hP.1, card_erase_of_mem hP.1, hP.2]
    rfl
  · intro Q hQ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hQ ⊢
    refine ⟨?_, by rw [Finpartition.card_extend, hQ]⟩
    rw [Finpartition.extend_parts]
    exact mem_insert_self _ _
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP
    ext d
    rw [Finpartition.extend_parts, havoid P hP.1, insert_erase hP.1]
  · intro Q _
    ext d
    have hC : C ∈ (Q.extend hBne hdisj hsup).parts := by
      rw [Finpartition.extend_parts]
      exact mem_insert_self _ _
    rw [havoid _ hC, Finpartition.extend_parts, erase_insert (hCnot Q)]

/-- **The Stirling numbers of the second kind count partitions.** A finite set `s` has
`Nat.stirlingSecond #s k` partitions into exactly `k` parts. -/
theorem card_finpartition_parts : ∀ (n : ℕ) (s : Finset α), #s = n → ∀ k : ℕ,
    #(univ.filter fun P : Finpartition s => #P.parts = k) = n.stirlingSecond k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs k
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [card_empty] at hs
    subst hs
    have hP : ∀ P : Finpartition (∅ : Finset α), #P.parts = 0 := fun P =>
      card_eq_zero.2 (P.parts_eq_empty_iff.2 rfl)
    rcases k with - | k
    · rw [Nat.stirlingSecond_zero, filter_true_of_mem fun P _ => hP P, card_univ,
        Fintype.card_eq_one_iff]
      exact ⟨⊥, fun P => Subsingleton.elim (α := Finpartition (⊥ : Finset α)) _ _⟩
    · rw [Nat.stirlingSecond_zero_succ, card_eq_zero, filter_eq_empty_iff]
      intro P _
      rw [hP P]
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := card_pos.2 ⟨a, ha⟩; omega⟩
  rcases k with - | j
  · rw [Nat.stirlingSecond_succ_zero, card_eq_zero, filter_eq_empty_iff]
    intro P _ h
    rw [card_eq_zero, P.parts_eq_empty_iff] at h
    rw [h] at ha
    simp at ha
  set s' := s.erase a
  have hm : #s' = m := by rw [card_erase_of_mem ha]; omega
  -- partitions of `s'` with a given part
  have hcount : ∀ T ∈ s'.powerset, T.Nonempty →
      #(univ.filter fun Q : Finpartition s' => T ∈ Q.parts ∧ #Q.parts = j + 1) =
        (m - #T).stirlingSecond j := by
    intro T hT hTne
    have hTs := mem_powerset.1 hT
    rw [card_parts_fiber s' T hTs hTne j]
    refine ih _ (by have := card_pos.2 hTne; omega) _ ?_ j
    rw [card_sdiff_of_subset hTs, hm]
  -- partitions of `s` by the part containing `a`
  have hsplit : #(univ.filter fun P : Finpartition s => #P.parts = j + 1) =
      ∑ T ∈ s'.powerset, (m - #T).stirlingSecond j := by
    set t := s'.powerset.image (insert a)
    rw [card_eq_sum_card_fiberwise (f := fun P : Finpartition s => P.part a) (t := t)]
    · have hinj : Set.InjOn (insert a) (s'.powerset : Set (Finset α)) := by
        intro T hT T' hT' h
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT hT'
        rw [← erase_insert (fun h => notMem_erase a s (hT h)), h,
          erase_insert (fun h => notMem_erase a s (hT' h))]
      rw [sum_image hinj]
      refine sum_congr rfl fun T hT => ?_
      have hTs := mem_powerset.1 hT
      have haT : a ∉ T := fun h => notMem_erase a s (hTs h)
      have hBs : insert a T ⊆ s := insert_subset ha (hTs.trans (erase_subset _ _))
      rw [filter_filter]
      rw [show (univ.filter fun P : Finpartition s => #P.parts = j + 1 ∧ P.part a = insert a T) =
          univ.filter fun P : Finpartition s => insert a T ∈ P.parts ∧ #P.parts = j + 1 by
        ext P
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2 ▸ P.part_mem.2 ha, h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, P.part_eq_of_mem h1 (mem_insert_self a T)⟩]
      rw [card_parts_fiber s (insert a T) hBs (insert_nonempty a T) j]
      refine ih _ (by omega) _ ?_ j
      rw [card_sdiff_of_subset hBs, card_insert_of_notMem haT]
      have := card_le_card hTs
      omega
    · intro P _
      simp only [t, coe_image, coe_powerset, Set.mem_image, Set.mem_preimage,
        Set.mem_powerset_iff, coe_subset]
      exact ⟨(P.part a).erase a, erase_subset_erase a (P.part_subset a),
        insert_erase (P.mem_part_self.2 ha)⟩
  -- the parts `T ≠ ∅` of `s'`, double counted
  have hdouble : ∑ T ∈ s'.powerset.filter (fun T => T ≠ ∅), (m - #T).stirlingSecond j =
      (j + 1) * m.stirlingSecond (j + 1) := by
    rw [sum_congr rfl fun T hT => (hcount T (mem_filter.1 hT).1
      (nonempty_iff_ne_empty.2 (mem_filter.1 hT).2)).symm]
    simp_rw [card_filter]
    rw [sum_comm, ← ih m (by omega) s' hm (j + 1), card_filter, mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    split_ifs with hQ
    · rw [← hQ, mul_one, ← card_filter]
      congr 1
      ext T
      simp only [mem_filter, mem_powerset, hQ, and_true]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨Q.le h, Q.ne_bot h⟩, h⟩
    · simp [hQ]
  rw [hsplit, ← sum_filter_add_sum_filter_not _ (fun T => T = ∅), hdouble,
    filter_eq' s'.powerset ∅]
  simp only [empty_mem_powerset, ↓reduceIte, sum_singleton, card_empty, Nat.sub_zero]
  rw [Nat.stirlingSecond_succ_succ, add_comm]

/-- **Stirling numbers of the second kind, `Fin n` form.** The set `{0, …, n - 1}` has
`Nat.stirlingSecond n k` partitions into exactly `k` parts. -/
theorem card_finpartition_parts_fin (n k : ℕ) :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin n)) => #P.parts = k) =
      n.stirlingSecond k :=
  card_finpartition_parts n _ (by simp) k

end GraphClassics.StirlingCount
