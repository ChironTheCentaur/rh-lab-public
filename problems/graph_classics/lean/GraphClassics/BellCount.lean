import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Order.Partition.Finpartition

/-!
# The Bell numbers count set partitions

The partitions of a finite set `s` number `Nat.bell #s`:
`GraphClassics.BellCount.card_finpartition`, and for `Fin n`,
`Fintype.card (Finpartition (univ : Finset (Fin n))) = Nat.bell n`
(`GraphClassics.BellCount.card_finpartition_fin`). Mathlib defines `Nat.bell` by the
recursion `B (n + 1) = ∑_i C(n, i) B (n - i)` and lists "Prove that it actually counts the
number of partitions" as a TODO in `Combinatorics/Enumerative/Bell.lean`.

## Proof

Fix `a ∈ s`. A partition of `s` is its part `B ∋ a`, which is `a` together with any subset `T` of
the other elements, and a partition of `s \ B` (Mathlib's `Finpartition.avoid` and
`Finpartition.extend` are inverse here). By induction this gives `∑_T B (#s - 1 - #T)`, which is
the recursion.
-/

open Finset

namespace GraphClassics.BellCount

variable {α : Type*} [DecidableEq α]

/-- The partitions of `s` with a given part `B ∋ a` correspond to the partitions of `s \ B`. -/
lemma card_fiber (s B : Finset α) (hB : B ⊆ s) {a : α} (ha : a ∈ B) :
    #(univ.filter fun P : Finpartition s => P.part a = B) =
      Fintype.card (Finpartition (s \ B)) := by
  have hBne : B ≠ ⊥ := ne_empty_of_mem ha
  have hdisj : Disjoint (s \ B) B := sdiff_disjoint
  have hsup : s \ B ⊔ B = s := sdiff_union_of_subset hB
  rw [← card_univ]
  refine card_nbij' (fun P => P.avoid B) (fun Q => Q.extend hBne hdisj hsup) (fun _ _ => mem_univ _)
    ?_ ?_ ?_
  · intro Q _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact Finpartition.part_eq_of_mem _ (by simp) ha
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP
    have hBP : B ∈ P.parts := hP ▸ P.part_mem.2 (hB ha)
    ext d
    simp only [Finpartition.extend_parts, mem_insert, Finpartition.mem_avoid]
    constructor
    · rintro (rfl | ⟨e, he, hle, rfl⟩)
      · exact hBP
      · by_cases heB : e = B
        · exact absurd (heB ▸ le_refl _) hle
        · have hdis : Disjoint e B := P.disjoint he hBP heB
          rw [hdis.sdiff_eq_left]
          exact he
    · intro hd
      by_cases hdB : d = B
      · exact Or.inl hdB
      · right
        have hdis : Disjoint d B := P.disjoint hd hBP hdB
        refine ⟨d, hd, fun hle => P.ne_bot hd ?_, hdis.sdiff_eq_left⟩
        exact hdis.eq_bot_of_le hle
  · intro Q _
    ext d
    simp only [Finpartition.mem_avoid, Finpartition.extend_parts, mem_insert]
    constructor
    · rintro ⟨e, (rfl | he), hle, rfl⟩
      · exact absurd (le_refl _) hle
      · have hdis : Disjoint e B := hdisj.mono_left (Q.le he)
        rw [hdis.sdiff_eq_left]
        exact he
    · intro hd
      have hdis : Disjoint d B := hdisj.mono_left (Q.le hd)
      exact ⟨d, Or.inr hd, fun hle => Q.ne_bot hd (hdis.eq_bot_of_le hle), hdis.sdiff_eq_left⟩

/-- **The Bell numbers count set partitions.** A finite set `s` has `Nat.bell #s` partitions. -/
theorem card_finpartition : ∀ (n : ℕ) (s : Finset α), #s = n →
    Fintype.card (Finpartition s) = n.bell := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [card_empty] at hs
    subst hs
    rw [Nat.bell_zero, Fintype.card_eq_one_iff]
    exact ⟨⊥, fun P => Subsingleton.elim (α := Finpartition (⊥ : Finset α)) _ _⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := card_pos.2 ⟨a, ha⟩; omega⟩
  have hm : #(s.erase a) = m := by rw [card_erase_of_mem ha]; omega
  set t := (s.erase a).powerset.image (insert a)
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun P : Finpartition s => P.part a) (t := t)]
  · have hinj : Set.InjOn (insert a) ((s.erase a).powerset : Set (Finset α)) := by
      intro T hT T' hT' h
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT hT'
      rw [← erase_insert (fun h => notMem_erase a s (hT h)), h,
        erase_insert (fun h => notMem_erase a s (hT' h))]
    rw [sum_image hinj]
    have hterm : ∀ T ∈ (s.erase a).powerset,
        #(univ.filter fun P : Finpartition s => P.part a = insert a T) = (m - #T).bell := by
      intro T hT
      have hTs := mem_powerset.1 hT
      have haT : a ∉ T := fun h => notMem_erase a s (hTs h)
      rw [card_fiber s (insert a T) (insert_subset ha (hTs.trans (erase_subset _ _)))
        (mem_insert_self a T)]
      refine ih _ (by omega) _ ?_
      rw [card_sdiff_of_subset (insert_subset ha (hTs.trans (erase_subset _ _))),
        card_insert_of_notMem haT]
      have := card_le_card hTs
      omega
    rw [sum_congr rfl hterm, sum_powerset_apply_card (fun i => (m - i).bell), hm, Nat.bell_succ,
      ← Nat.range_succ_eq_Iic]
    simp [smul_eq_mul]
  · intro P _
    refine mem_image.2 ⟨(P.part a).erase a, mem_powerset.2 ?_, insert_erase (P.mem_part_self.2 ha)⟩
    exact erase_subset_erase a (P.part_subset a)

/-- **Bell numbers, `Fin n` form.** The set `{0, …, n - 1}` has `Nat.bell n` partitions. -/
theorem card_finpartition_fin (n : ℕ) :
    Fintype.card (Finpartition (univ : Finset (Fin n))) = n.bell :=
  card_finpartition n _ (by simp)

end GraphClassics.BellCount
