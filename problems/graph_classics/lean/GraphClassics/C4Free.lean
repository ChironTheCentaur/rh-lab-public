import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.Chebyshev

/-!
# Edge bound for graphs without 4-cycles (Reiman, 1958)

A graph on `n` vertices with no cycle of length 4 has `e` edges with
`4 e² ≤ n² (n - 1) + 2 n e`, i.e. `e ≤ (n / 4) (1 + √(4n - 3))`.
This is the `k = 2` case of the even-cycle problem (`ex(n, C₄) = O(n^{3/2})`), which
Bondy–Simonovits extends to `C_{2k}`.

## Proof

Two distinct vertices have at most one common neighbour, since two would close a 4-cycle.
Counting triples `(x, u, v)` with `u ≠ v` both adjacent to `x` gives
`∑_x deg x (deg x - 1) ≤ n (n - 1)`. With `∑_x deg x = 2e` and Cauchy–Schwarz
`(∑ deg x)² ≤ n ∑ (deg x)²` this is the bound.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.C4Free

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Without 4-cycles, two distinct vertices have at most one common neighbour. -/
lemma card_common_neighbors_le_one (h4 : ∀ (a : V) (c : G.Walk a a), c.IsCycle → c.length ≠ 4)
    {u v : V} (huv : u ≠ v) :
    #(univ.filter fun x => G.Adj x u ∧ G.Adj x v) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hy
  by_contra hxy
  obtain ⟨hxu, hxv⟩ := hx
  obtain ⟨hyu, hyv⟩ := hy
  -- the 4-cycle u → x → v → y → u
  let c : G.Walk u u := .cons hxu.symm (.cons hxv (.cons hyv.symm (.cons hyu .nil)))
  have hux := hxu.ne.symm
  have hxv' := hxv.ne
  have hvy := hyv.ne.symm
  have hyu' := hyu.ne
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.isPath_def, hxv', hxy, hux.symm, hvy, huv.symm, hyu']
    · simp [Sym2.eq_iff, huv, hux, hxv', hvy, hyu', hxy, huv.symm, hux.symm, hxv'.symm, hvy.symm,
        hyu'.symm, Ne.symm hxy]
  exact h4 u c hc rfl

/-- Counting cherries: `∑_x deg x (deg x - 1) ≤ n (n - 1)`. -/
lemma sum_degree_mul_pred_le (h4 : ∀ (a : V) (c : G.Walk a a), c.IsCycle → c.length ≠ 4) :
    ∑ x, G.degree x * (G.degree x - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hx : ∀ x, G.degree x * (G.degree x - 1) =
      ∑ p ∈ (univ : Finset V).offDiag, if G.Adj x p.1 ∧ G.Adj x p.2 then 1 else 0 := by
    intro x
    rw [← card_filter]
    have : (univ : Finset V).offDiag.filter (fun p => G.Adj x p.1 ∧ G.Adj x p.2) =
        (G.neighborFinset x).offDiag := by
      ext p
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_neighborFinset]
      tauto
    rw [this, offDiag_card, card_neighborFinset_eq_degree, Nat.mul_sub_one]
  rw [sum_congr rfl fun x _ => hx x, sum_comm]
  calc ∑ p ∈ (univ : Finset V).offDiag, ∑ x, (if G.Adj x p.1 ∧ G.Adj x p.2 then 1 else 0)
      ≤ ∑ _p ∈ (univ : Finset V).offDiag, 1 := by
        refine sum_le_sum fun p hp => ?_
        rw [← card_filter]
        exact card_common_neighbors_le_one h4 (mem_offDiag.mp hp).2.2
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [sum_const, smul_eq_mul, mul_one, offDiag_card, card_univ, Nat.mul_sub_one]

end GraphClassics.C4Free

open GraphClassics.C4Free Finset in
/-- **Reiman's bound.** A graph on `n` vertices with no 4-cycle and `e` edges satisfies
`4 e² ≤ n² (n - 1) + 2 n e`, equivalently `e ≤ (n / 4) (1 + √(4n - 3))`. -/
theorem SimpleGraph.four_mul_sq_card_edgeFinset_le_of_no_four_cycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : ∀ (a : V) (c : G.Walk a a), c.IsCycle → c.length ≠ 4) :
    4 * #G.edgeFinset ^ 2 ≤
      Fintype.card V ^ 2 * (Fintype.card V - 1) + 2 * Fintype.card V * #G.edgeFinset := by
  classical
  set n := Fintype.card V
  set e := #G.edgeFinset
  have hsum : ∑ x, G.degree x = 2 * e := G.sum_degrees_eq_twice_card_edges
  have hcs : (∑ x, G.degree x) ^ 2 ≤ n * ∑ x, G.degree x ^ 2 := by
    simpa [n] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => G.degree x)
  have hsq : ∑ x, G.degree x ^ 2 = ∑ x, G.degree x * (G.degree x - 1) + ∑ x, G.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases Nat.eq_zero_or_pos (G.degree x) with h | h
    · simp [h]
    · rw [sq, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h)]
  have hch := sum_degree_mul_pred_le h4 (G := G)
  rw [hsum] at hcs hsq
  calc 4 * e ^ 2 = (2 * e) ^ 2 := by ring
    _ ≤ n * ∑ x, G.degree x ^ 2 := hcs
    _ = n * ∑ x, G.degree x * (G.degree x - 1) + n * (2 * e) := by rw [hsq, mul_add]
    _ ≤ n * (n * (n - 1)) + n * (2 * e) := by gcongr
    _ = n ^ 2 * (n - 1) + 2 * n * e := by ring
