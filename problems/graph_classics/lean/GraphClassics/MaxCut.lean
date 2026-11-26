import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Every graph has a bipartite subgraph with at least half its edges

`SimpleGraph.exists_le_colorable_two_two_mul_ncard_edgeSet` (Erdős 1965): a finite graph `G`
has a subgraph `H ≤ G` that is 2-colourable and has at least half of the edges of `G`. In
other words the maximum cut has at least `e/2` edges.

## Proof

Average over all `2 ^ n` two-colourings `c : V → Bool`. For an edge `uv`, flipping the colour of
`u` is an involution on colourings that swaps "`uv` crosses" with "`uv` does not cross", so
exactly half the colourings cut `uv`. Summing over edges, the cuts have average size `e/2`, and
some colouring does at least as well as the average.
-/

open Finset

namespace GraphClassics.MaxCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `u ≠ v`, exactly half of the colourings `V → Bool` give `u` and `v` different colours. -/
lemma two_mul_card_ne (u v : V) (huv : u ≠ v) :
    2 * #(univ.filter fun c : V → Bool => c u ≠ c v) = 2 ^ Fintype.card V := by
  let fl : (V → Bool) → (V → Bool) := fun c => Function.update c u (!c u)
  have hfl : ∀ c, fl (fl c) = c := by
    intro c
    funext x
    by_cases hx : x = u
    · subst hx; simp [fl]
    · simp [fl, hx]
  have hflu : ∀ c, fl c u = !c u := fun c => by simp [fl]
  have hflv : ∀ c, fl c v = c v := fun c => by simp [fl, Ne.symm huv]
  have hneg : (univ.filter fun c : V → Bool => ¬ c u ≠ c v) =
      (univ.filter fun c : V → Bool => fl c u ≠ fl c v) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, hflu, hflv]
    cases c u <;> cases c v <;> decide
  have hcard : #(univ.filter fun c : V → Bool => fl c u ≠ fl c v) =
      #(univ.filter fun c : V → Bool => c u ≠ c v) := by
    refine card_nbij' fl fl ?_ ?_ (fun c _ => hfl c) (fun c _ => hfl c)
    · intro c hc
      simpa using hc
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [hfl]
      exact hc
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (V → Bool)))
    (fun c : V → Bool => c u ≠ c v)
  rw [hneg, hcard, card_univ, Fintype.card_fun, Fintype.card_bool] at htot
  omega

end GraphClassics.MaxCut

open Finset GraphClassics.MaxCut in
/-- **Erdős**: every finite graph has a bipartite (2-colourable) subgraph containing at least half
of its edges. -/
theorem SimpleGraph.exists_le_colorable_two_two_mul_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 2 ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let cross : (V → Bool) → Sym2 V → Prop := fun c e => ∃ x y, e = s(x, y) ∧ c x ≠ c y
  have hcross : ∀ c (x y : V), cross c s(x, y) ↔ c x ≠ c y := by
    intro c x y
    constructor
    · rintro ⟨a, b, he, hab⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact Ne.symm hab
    · intro h
      exact ⟨x, y, rfl, h⟩
  let E := G.edgeFinset
  -- each edge is cut by exactly half of the colourings
  have hedge : ∀ e ∈ E, 2 * #(univ.filter fun c : V → Bool => cross c e) =
      2 ^ Fintype.card V := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj (by simpa [E] using he)
      simp only [hcross]
      exact two_mul_card_ne x y hxy
  have hsum : 2 * ∑ c : V → Bool, #(E.filter (cross c)) = #E * 2 ^ Fintype.card V := by
    simp only [card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [show #E * 2 ^ Fintype.card V = ∑ _e ∈ E, 2 ^ Fintype.card V by simp]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← hedge e he, card_filter]
  obtain ⟨c, hc⟩ : ∃ c : V → Bool, #E ≤ 2 * #(E.filter (cross c)) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c : V → Bool, 2 * #(E.filter (cross c)) < ∑ _c : V → Bool, #E :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty fun c _ => hno c
    rw [← Finset.mul_sum, hsum, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ c x ≠ c y
      symm := ⟨fun x y h => ⟨h.1.symm, Ne.symm h.2⟩⟩
      loopless := ⟨fun x h => h.2 rfl⟩ }
  have hHE : H.edgeSet = ((E.filter (cross c) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, coe_filter, Set.mem_ofPred_eq, E, mem_edgeFinset, hcross]
      rfl
  refine ⟨H, fun x y h => h.1, ?_, ?_⟩
  · have := (SimpleGraph.Coloring.mk (G := H) c fun h => h.2).colorable
    rwa [Fintype.card_bool] at this
  · rw [hHE, Set.ncard_coe_finset, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact hc
