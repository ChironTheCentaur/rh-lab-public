import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Zero-sum subsequences and the Davenport constant of a cyclic group

* `GraphClassics.ZeroSum.exists_le_map_sum_eq_zero`: in a finite abelian group `G`, every sequence
  of at least `|G|` terms (a multiset, through any map `f`) has a nonempty subsequence summing to
  zero; the subsequence can be taken to be a block of consecutive terms of any listing.
* `GraphClassics.ZeroSum.sum_ne_zero_of_le_replicate`: an element of order `e` repeated `e - 1`
  times has no nonempty zero-sum subsequence.
* `GraphClassics.ZeroSum.davenport_zmod`: hence the Davenport constant of `ZMod n` is `n`: every
  `n` elements have a nonempty zero-sum subsequence, and `n - 1` copies of `1` do not.
* `GraphClassics.ZeroSum.exists_le_dvd_sum`: among any `n ≥ 1` integers some nonempty
  subcollection has a sum divisible by `n`.

## Proof

The `|G| + 1` prefix sums of a listing take at most `|G|` values, so two coincide and the block
between them sums to zero. A subsequence of `e - 1` copies of `g` is `k` copies with
`0 < k < e`, and `k • g ≠ 0` for those `k`.
-/

open Multiset

namespace GraphClassics.ZeroSum

variable {α G : Type*} [AddCommGroup G]

/-- If two prefix sums of a list agree, the block between them sums to zero. -/
lemma exists_block (f : α → G) (l : List α) {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (h : ((l.take i).map f).sum = ((l.take j).map f).sum) :
    ∃ t ≤ (l : Multiset α), t ≠ 0 ∧ (t.map f).sum = 0 := by
  refine ⟨((l.drop i).take (j - i) : List α), ?_, ?_, ?_⟩
  · exact Multiset.coe_le.2 ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm
  · rw [Ne, Multiset.coe_eq_zero, ← List.length_eq_zero_iff, List.length_take, List.length_drop]
    omega
  · rw [Multiset.map_coe, Multiset.sum_coe]
    have hsplit : l.take j = l.take i ++ (l.drop i).take (j - i) := by
      rw [← List.take_add]
      congr 1
      omega
    rw [hsplit, List.map_append, List.sum_append] at h
    exact (add_eq_left.1 h.symm)

/-- **Zero-sum subsequences**: in a finite abelian group `G`, any sequence of at least `|G|`
terms has a nonempty subsequence with sum zero. -/
theorem exists_le_map_sum_eq_zero [Fintype G] (f : α → G) (m : Multiset α)
    (hm : Fintype.card G ≤ card m) : ∃ t ≤ m, t ≠ 0 ∧ (t.map f).sum = 0 := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  change Fintype.card G ≤ (l : Multiset α).card at hm
  rw [Multiset.coe_card] at hm
  let P : Fin (l.length + 1) → G := fun k => ((l.take k).map f).sum
  obtain ⟨x, y, hxy, hP⟩ := Fintype.exists_ne_map_eq_of_card_lt P (by simp; omega)
  have hx := x.isLt
  have hy := y.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
  · exact exists_block f l h (by omega) hP
  · exact exists_block f l h (by omega) hP.symm

/-- An element of order `e` repeated `e - 1` times has no nonempty zero-sum subsequence. -/
theorem sum_ne_zero_of_le_replicate (g : G) {t : Multiset G}
    (ht : t ≤ replicate (addOrderOf g - 1) g) (h0 : t ≠ 0) : t.sum ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := Multiset.le_replicate_iff.1 ht
  rw [Multiset.sum_replicate]
  intro hkg
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h0 (Multiset.replicate_zero g)
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hkg
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
  omega

/-- **The Davenport constant of `ZMod n` is `n`**: every `n` elements of `ZMod n` have a
nonempty zero-sum subsequence, and the `n - 1` copies of `1` do not. -/
theorem davenport_zmod (n : ℕ) [NeZero n] :
    (∀ m : Multiset (ZMod n), n ≤ card m → ∃ t ≤ m, t ≠ 0 ∧ t.sum = 0) ∧
      ∀ t ≤ replicate (n - 1) (1 : ZMod n), t ≠ 0 → t.sum ≠ 0 := by
  refine ⟨fun m hm => ?_, fun t ht h0 => ?_⟩
  · obtain ⟨t, ht, h0, hs⟩ := exists_le_map_sum_eq_zero id m (by rw [ZMod.card]; exact hm)
    exact ⟨t, ht, h0, by simpa using hs⟩
  · have ht' : t ≤ replicate (addOrderOf (1 : ZMod n) - 1) 1 := by
      rw [ZMod.addOrderOf_one]
      exact ht
    exact sum_ne_zero_of_le_replicate 1 ht' h0

/-- **Among any `n ≥ 1` integers some nonempty subcollection has sum divisible by `n`.** -/
theorem exists_le_dvd_sum (m : Multiset ℤ) (hm : 1 ≤ card m) :
    ∃ t ≤ m, t ≠ 0 ∧ (card m : ℤ) ∣ t.sum := by
  have : NeZero (card m) := ⟨by omega⟩
  obtain ⟨t, ht, h0, hs⟩ := exists_le_map_sum_eq_zero (Int.cast : ℤ → ZMod (card m)) m
    (by rw [ZMod.card])
  refine ⟨t, ht, h0, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := map_multiset_sum (Int.castRingHom (ZMod (card m))) t
  simp only [eq_intCast] at this
  rw [this]
  exact hs

end GraphClassics.ZeroSum
