import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A bipartition with every vertex well cut

Every finite graph has a bipartition `(A, Aᶜ)` in which every vertex has at least half of its
neighbours on the other side (Erdős): `SimpleGraph.exists_finset_degree_le_two_mul_cross`.
Equivalently, `G` has a spanning bipartite subgraph `H` with `deg_H v ≥ deg_G v / 2` for every `v`.

## Proof

Take `A` minimizing the number of ordered adjacent pairs on the same side. Moving one vertex `v`
across changes that number by `2 (a - s)`, where `s` and `a` count the neighbours of `v` on its own
side and across; so at a minimum `s ≤ a` for every `v`, i.e. `deg v ≤ 2 a`.
-/

open Finset

namespace GraphClassics.LocalCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `x` on the same side of `A` as `x`. -/
def same (A : Finset V) (x : V) : ℕ := #(univ.filter fun u => G.Adj x u ∧ (u ∈ A ↔ x ∈ A))

/-- Neighbours of `x` on the other side. -/
def cross (A : Finset V) (x : V) : ℕ := #(univ.filter fun u => G.Adj x u ∧ (u ∈ A ↔ x ∉ A))

/-- Ordered adjacent pairs on the same side. -/
def mono (A : Finset V) : ℕ := ∑ x, same G A x

/-- Move `v` to the other side. -/
def flip (A : Finset V) (v : V) : Finset V := if v ∈ A then A.erase v else insert v A

variable {G}

omit [Fintype V] in
lemma mem_flip {A : Finset V} {v u : V} : u ∈ flip A v ↔ (u ∈ A ↔ u ≠ v) := by
  unfold flip
  split_ifs with hv
  · rw [mem_erase]
    by_cases huv : u = v
    · subst huv; simp [hv]
    · simp [huv]
  · rw [mem_insert]
    by_cases huv : u = v
    · subst huv; simp [hv]
    · simp [huv]

lemma same_add_cross (A : Finset V) (x : V) : same G A x + cross G A x = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, same, cross,
    ← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  · rw [disjoint_filter]
    intro u _ h1 h2
    tauto

/-- The flip identity for one vertex `x ≠ v`. -/
lemma same_flip_of_ne (A : Finset V) {v x : V} (hxv : x ≠ v) :
    same G (flip A v) x + (if G.Adj x v ∧ (v ∈ A ↔ x ∈ A) then 1 else 0) =
      same G A x + (if G.Adj x v ∧ (v ∈ A ↔ x ∉ A) then 1 else 0) := by
  unfold same
  rw [card_filter, card_filter, ← add_sum_erase _ _ (mem_univ v),
    ← add_sum_erase _ _ (mem_univ v)]
  have hrest : ∑ u ∈ univ.erase v,
      (if G.Adj x u ∧ (u ∈ flip A v ↔ x ∈ flip A v) then 1 else 0) =
      ∑ u ∈ univ.erase v, (if G.Adj x u ∧ (u ∈ A ↔ x ∈ A) then 1 else 0) := by
    refine sum_congr rfl fun u hu => ?_
    have huv := ne_of_mem_erase hu
    simp only [mem_flip, huv, hxv, ne_eq, not_false_eq_true, iff_true]
  rw [hrest]
  have hv : (v ∈ flip A v ↔ x ∈ flip A v) ↔ (v ∈ A ↔ x ∉ A) := by
    simp only [mem_flip, ne_eq, not_true_eq_false, iff_false, hxv, not_false_eq_true, iff_true]
    tauto
  simp only [hv]
  omega

lemma same_flip_self (A : Finset V) (v : V) : same G (flip A v) v = cross G A v := by
  unfold same cross
  congr 1
  refine filter_congr fun u _ => ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp only [mem_flip, huv, ne_eq, not_true_eq_false, iff_false, not_false_eq_true, iff_true]

lemma sum_ind_same (A : Finset V) (v : V) :
    ∑ x ∈ univ.erase v, (if G.Adj x v ∧ (v ∈ A ↔ x ∈ A) then 1 else 0) = same G A v := by
  rw [same, card_filter, ← add_sum_erase _ _ (mem_univ v)]
  simp only [G.loopless.irrefl v, false_and, ↓reduceIte, zero_add]
  refine sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x v]
  congr 1
  exact propext ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

lemma sum_ind_cross (A : Finset V) (v : V) :
    ∑ x ∈ univ.erase v, (if G.Adj x v ∧ (v ∈ A ↔ x ∉ A) then 1 else 0) = cross G A v := by
  rw [cross, card_filter, ← add_sum_erase _ _ (mem_univ v)]
  simp only [G.loopless.irrefl v, false_and, ↓reduceIte, zero_add]
  refine sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x v]
  congr 1
  exact propext ⟨fun h => ⟨h.1, by tauto⟩, fun h => ⟨h.1, by tauto⟩⟩

lemma mono_flip (A : Finset V) (v : V) :
    mono G (flip A v) + 2 * same G A v = mono G A + 2 * cross G A v := by
  unfold mono
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), same_flip_self]
  have h := sum_congr (s₁ := univ.erase v) rfl fun x hx =>
    same_flip_of_ne (G := G) A (ne_of_mem_erase hx)
  rw [sum_add_distrib, sum_add_distrib, sum_ind_same, sum_ind_cross] at h
  omega

end GraphClassics.LocalCut

open GraphClassics.LocalCut in
/-- **Every graph has a locally maximal cut**: some bipartition `(A, Aᶜ)` puts at least half of
the neighbours of every vertex `v` on the side opposite `v`. -/
theorem SimpleGraph.exists_finset_degree_le_two_mul_cross {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V, ∀ v, G.degree v ≤ 2 * #(univ.filter fun u => G.Adj v u ∧ (u ∈ A ↔ v ∉ A)) := by
  obtain ⟨A, -, hA⟩ := exists_min_image (univ : Finset (Finset V)) (mono G) univ_nonempty
  refine ⟨A, fun v => ?_⟩
  have h1 := mono_flip (G := G) A v
  have h2 := hA (flip A v) (mem_univ _)
  have h3 := same_add_cross (G := G) A v
  change G.degree v ≤ 2 * cross G A v
  omega
