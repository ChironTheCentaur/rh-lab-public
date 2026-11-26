import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Kővári–Sós–Turán counting inequality

If `G` on `n` vertices contains no copy of `K_{s,t}` (`completeBipartiteGraph (Fin s) (Fin t)`),
then `∑_v C(deg v, s) ≤ (t - 1) C(n, s)` (Kővári–Sós–Turán 1954). This is the combinatorial
core of `ex(n, K_{s,t}) = O(n^{2 - 1/s})`; the final power bound follows by convexity of
`x ↦ C(x, s)`, which is not formalized here except for `s = 2`:

* `SimpleGraph.sum_choose_degree_le_of_free_completeBipartiteGraph`: the counting inequality.
* `SimpleGraph.four_mul_sq_card_edgeFinset_le_of_free_K2t`: for `K_{2,t}`-free graphs,
  `4 e² ≤ (t - 1) n² (n - 1) + 2 n e` (with `t = 2` this is Reiman's `C₄` bound).

## Proof

Count pairs `(v, S)` with `S` an `s`-subset of the neighbourhood of `v`. By `v` the count is
`∑_v C(deg v, s)`. By `S`, at most `t - 1` vertices are adjacent to all of `S`, since `t` of them
together with `S` would form a `K_{s,t}` (such a vertex is not in `S`, as `G` has no loops).
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.KST

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An `s`-set and a disjoint `t`-set, completely joined, give a copy of `K_{s,t}`. -/
lemma isContained_of_complete_between {s t : ℕ} (S T : Finset V) (hS : #S = s) (hT : #T = t)
    (hadj : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) :
    (completeBipartiteGraph (Fin s) (Fin t)) ⊑ G := by
  have hdisj : ∀ x ∈ S, ∀ y ∈ T, x ≠ y := fun x hx y hy h => G.loopless.irrefl x (h ▸ hadj x hx y hy)
  let eS : Fin s ≃ S := (S.equivFinOfCardEq hS).symm
  let eT : Fin t ≃ T := (T.equivFinOfCardEq hT).symm
  let f : Fin s ⊕ Fin t → V := Sum.elim (fun i => (eS i).1) (fun j => (eT j).1)
  have hf : ∀ a b, (completeBipartiteGraph (Fin s) (Fin t)).Adj a b → G.Adj (f a) (f b) := by
    rintro (i | j) (i' | j') h <;> simp at h
    · exact hadj _ (eS i).2 _ (eT j').2
    · exact (hadj _ (eS i').2 _ (eT j).2).symm
  have hinj : Function.Injective f := by
    rintro (i | j) (i' | j') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (eS.injective (Subtype.ext h))
    · exact absurd h (hdisj _ (eS i).2 _ (eT j').2)
    · exact absurd h.symm (hdisj _ (eS i').2 _ (eT j).2)
    · exact congrArg Sum.inr (eT.injective (Subtype.ext h))
  exact ⟨⟨⟨f, hf _ _⟩, hinj⟩⟩

end GraphClassics.KST

open GraphClassics.KST Finset in
/-- **Kővári–Sós–Turán counting inequality**: a `K_{s,t}`-free graph on `n` vertices satisfies
`∑_v C(deg v, s) ≤ (t - 1) C(n, s)`. -/
theorem SimpleGraph.sum_choose_degree_le_of_free_completeBipartiteGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ}
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ v, (G.degree v).choose s ≤ (t - 1) * (Fintype.card V).choose s := by
  have hv : ∀ v, (G.degree v).choose s =
      ∑ S ∈ (univ : Finset V).powersetCard s, if S ⊆ G.neighborFinset v then 1 else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_powersetCard, ← card_filter]
    congr 1
    ext S
    simp [mem_powersetCard, and_comm]
  rw [sum_congr rfl fun v _ => hv v, sum_comm]
  calc ∑ S ∈ (univ : Finset V).powersetCard s, ∑ v, (if S ⊆ G.neighborFinset v then 1 else 0)
      ≤ ∑ _S ∈ (univ : Finset V).powersetCard s, (t - 1) := by
        refine sum_le_sum fun S hS => ?_
        rw [← card_filter]
        by_contra! hlt
        obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (Nat.le_of_pred_lt hlt)
        refine hfree (isContained_of_complete_between S T (mem_powersetCard.mp hS).2 hTcard
          fun x hx y hy => ?_)
        have := (mem_filter.mp (hTsub hy)).2 hx
        exact ((mem_neighborFinset _ _ _).mp this).symm
    _ = (t - 1) * (Fintype.card V).choose s := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_comm]

open Finset in
/-- **`K_{2,t}`-free edge bound**: a graph on `n` vertices with no `K_{2,t}` and `e` edges
satisfies `4 e² ≤ (t - 1) n² (n - 1) + 2 n e`. -/
theorem SimpleGraph.four_mul_sq_card_edgeFinset_le_of_free_K2t {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    4 * #G.edgeFinset ^ 2 ≤
      (t - 1) * Fintype.card V ^ 2 * (Fintype.card V - 1) + 2 * Fintype.card V * #G.edgeFinset := by
  set n := Fintype.card V
  set e := #G.edgeFinset
  have hkst := G.sum_choose_degree_le_of_free_completeBipartiteGraph hfree
  have hsum : ∑ x, G.degree x = 2 * e := G.sum_degrees_eq_twice_card_edges
  have hcs : (∑ x, G.degree x) ^ 2 ≤ n * ∑ x, G.degree x ^ 2 := by
    simpa [n] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => G.degree x)
  -- `d² = 2 C(d, 2) + d`
  have hsq : ∑ x, G.degree x ^ 2 = 2 * ∑ x, (G.degree x).choose 2 + ∑ x, G.degree x := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, sq]
    rcases Nat.eq_zero_or_pos (G.degree x) with h | h
    · simp [h]
    · rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h)]
  have hn2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  rw [hsum] at hcs hsq
  calc 4 * e ^ 2 = (2 * e) ^ 2 := by ring
    _ ≤ n * ∑ x, G.degree x ^ 2 := hcs
    _ = n * (2 * ∑ x, (G.degree x).choose 2) + n * (2 * e) := by rw [hsq, mul_add]
    _ ≤ n * (2 * ((t - 1) * n.choose 2)) + n * (2 * e) := by gcongr
    _ = (t - 1) * n * (2 * n.choose 2) + 2 * n * e := by ring
    _ = (t - 1) * n ^ 2 * (n - 1) + 2 * n * e := by rw [hn2]; ring
