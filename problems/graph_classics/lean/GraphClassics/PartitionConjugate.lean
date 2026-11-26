import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Conjugate partitions: number of parts against largest part

Transposing the Young diagram of a partition of `n` swaps its number of parts with its largest
part (Euler; see Andrews, *The Theory of Partitions*, §1.3). Mathlib defines the conjugate
`Nat.Partition.conjugate` and proves it is an involution; this file proves what it does to these
two statistics and the counting identities that follow.

* `GraphClassics.PartitionConjugate.card_parts_conjugate`: the conjugate of `p` has as many parts
  as the largest part of `p` (`p.parts.sup`, which is `0` for the empty partition of `0`).
* `GraphClassics.PartitionConjugate.sup_conjugate`: the largest part of the conjugate is the
  number of parts of `p`.
* `GraphClassics.PartitionConjugate.card_parts_eq`: for every `n` and `k`, the partitions of `n`
  into exactly `k` parts are as many as those with largest part `k`.
* `GraphClassics.PartitionConjugate.card_parts_le`: the partitions of `n` into at most `k` parts
  are as many as those with every part at most `k`.
* `GraphClassics.PartitionConjugate.hasProd_card_parts_le`: so the generating function of
  partitions into at most `k` parts is `∏_{i=1}^{k} 1 / (1 - X^i)`, written as Mathlib writes
  `Nat.Partition.hasProd_powerSeriesMk_card_restricted`.
* `GraphClassics.PartitionConjugate.indiscrete_example`: the conjugate of the one-part partition
  of `n` has `n` parts.
* `GraphClassics.PartitionConjugate.indiscrete_control`: for `n ≥ 2` that conjugate is not the
  partition itself, so conjugation is not the identity and the two statistics are not equal
  partition by partition.

## Proof

The parts of `μ.toPartition` are the row lengths of `μ`, of which there are `μ.colLen 0`, and the
largest is `μ.rowLen 0` because rows weakly decrease. Transposing swaps `colLen 0` with
`rowLen 0`. Conjugation is an involution, so it is a bijection carrying one count to the other.
-/

open Finset

namespace GraphClassics.PartitionConjugate

/-- The largest row length of a Young diagram is the length of row `0`. -/
theorem sup_rowLens (μ : YoungDiagram) : (μ.rowLens : Multiset ℕ).sup = μ.rowLen 0 := by
  apply le_antisymm
  · refine Multiset.sup_le.2 fun b hb => ?_
    rw [Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    exact μ.rowLen_anti 0 i (Nat.zero_le i)
  · by_cases h : 0 < μ.colLen 0
    · apply Multiset.le_sup
      rw [Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map]
      exact ⟨0, List.mem_range.2 h, rfl⟩
    · have h0 : μ.rowLen 0 = 0 := by
        by_contra hne
        exact h (YoungDiagram.mem_iff_lt_colLen.1
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)))
      rw [h0]; exact Nat.zero_le _

theorem card_parts_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (μ.toPartition h).parts.card = μ.colLen 0 := by
  simp [YoungDiagram.toPartition]

theorem sup_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (μ.toPartition h).parts.sup = μ.rowLen 0 :=
  sup_rowLens μ

/-- The largest part of `p` is the first row length of its Young diagram. -/
theorem sup_parts_eq_rowLen {n : ℕ} (p : Nat.Partition n) :
    p.parts.sup = (YoungDiagram.ofPartition p).rowLen 0 := by
  have := sup_toPartition (YoungDiagram.ofPartition p) (YoungDiagram.card_ofPartition p)
  rwa [YoungDiagram.toPartition_ofPartition] at this

/-- **Conjugation**: the conjugate of `p` has as many parts as the largest part of `p`. -/
theorem card_parts_conjugate {n : ℕ} (p : Nat.Partition n) :
    p.conjugate.parts.card = p.parts.sup := by
  rw [sup_parts_eq_rowLen, Nat.Partition.conjugate, card_parts_toPartition,
    YoungDiagram.colLen_transpose]

/-- **Conjugation**: the largest part of the conjugate of `p` is the number of parts of `p`. -/
theorem sup_conjugate {n : ℕ} (p : Nat.Partition n) :
    p.conjugate.parts.sup = p.parts.card := by
  rw [← card_parts_conjugate p.conjugate, Nat.Partition.conjugate_conjugate]

/-- Conjugation as a permutation of the partitions of `n`. -/
def conjEquiv (n : ℕ) : Nat.Partition n ≃ Nat.Partition n where
  toFun := Nat.Partition.conjugate
  invFun := Nat.Partition.conjugate
  left_inv := Nat.Partition.conjugate_conjugate
  right_inv := Nat.Partition.conjugate_conjugate

/-- Conjugation carries partitions satisfying `P (largest part)` onto those satisfying
`P (number of parts)`. -/
theorem card_filter_card_eq_card_filter_sup (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #(univ.filter fun p : Nat.Partition n => P p.parts.card) =
      #(univ.filter fun p : Nat.Partition n => P p.parts.sup) := by
  refine card_bij (fun p _ => p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rwa [sup_conjugate]
  · intro p _ q _ h
    simpa using congrArg Nat.Partition.conjugate h
  · intro q hq
    refine ⟨q.conjugate, ?_, Nat.Partition.conjugate_conjugate q⟩
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    rwa [card_parts_conjugate]

/-- **Euler.** The partitions of `n` into exactly `k` parts are as many as those whose largest
part is `k`. -/
theorem card_parts_eq (n k : ℕ) :
    #(univ.filter fun p : Nat.Partition n => p.parts.card = k) =
      #(univ.filter fun p : Nat.Partition n => p.parts.sup = k) :=
  card_filter_card_eq_card_filter_sup n (· = k)

/-- **Euler.** The partitions of `n` into at most `k` parts are as many as those with every part
at most `k`. -/
theorem card_parts_le (n k : ℕ) :
    #(univ.filter fun p : Nat.Partition n => p.parts.card ≤ k) =
      #(Nat.Partition.restricted n (· ≤ k)) := by
  rw [card_filter_card_eq_card_filter_sup n (· ≤ k), Nat.Partition.restricted]
  congr 1
  ext p
  simp [Multiset.sup_le]

open PowerSeries in
open scoped PowerSeries.WithPiTopology in
/-- The generating function of partitions into at most `k` parts is `∏_{i=1}^{k} 1 / (1 - X^i)`,
each factor written as the series `∑ⱼ X^(i j)`. -/
theorem hasProd_card_parts_le (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [T2Space R] (k : ℕ) :
    HasProd (fun i ↦ if i + 1 ≤ k then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (PowerSeries.mk fun n ↦
        (#(univ.filter fun p : Nat.Partition n => p.parts.card ≤ k) : R)) := by
  simp_rw [card_parts_le]
  exact Nat.Partition.hasProd_powerSeriesMk_card_restricted R (· ≤ k)

/-- Example: the conjugate of the one-part partition of `n` has `n` parts. -/
theorem indiscrete_example (n : ℕ) : (Nat.Partition.indiscrete n).conjugate.parts.card = n := by
  rw [card_parts_conjugate]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.Partition.indiscrete_parts hn.ne']; simp

/-- Control: for `n ≥ 2` the conjugate of the one-part partition is a different partition, so
conjugation is not the identity and `card_parts_conjugate` is not a tautology. -/
theorem indiscrete_control {n : ℕ} (hn : 2 ≤ n) :
    (Nat.Partition.indiscrete n).conjugate ≠ Nat.Partition.indiscrete n := by
  intro h
  have := indiscrete_example n
  rw [h, Nat.Partition.indiscrete_parts (by omega)] at this
  simp at this
  omega

end GraphClassics.PartitionConjugate
