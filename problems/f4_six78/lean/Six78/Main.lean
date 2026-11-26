import Six78.G5

/-!
# Six cubic graphs on 78 vertices with no cycle of length 4, 8 or 16

`G i` (`i : Fin 6`) is the graph on `Fin 78` given by line `i + 1` of `data/f4_78_six.g6` (the lab's classes
0-5; line 4, `G 3`, is Exoo's `G78` as corrected). Main results:

* `six_cubic`: every `G i` is 3-regular;
* `six_connected`: every `G i` is connected;
* `six_noCycles`: no `G i` has a cycle (`Walk.IsCycle`) of length 4, 8 or 16;
* `six_pairwise_nonIso`: `G i` and `G j` are not isomorphic for `i ≠ j`, because their Wiener indices
  (`wiener`, the sum of `SimpleGraph.dist` over ordered pairs) are `six_wiener i`, six distinct numbers.

Incumbents (not formalised here): the graphs are the six isomorphism classes of the 16 valid
H7-orientations of Exoo's base counted by Garcia (arXiv:2609.04686, "exactly 16 of the 3^11
orientations are valid"); Ripatti (BAIKAL 2017) reports Exoo's graph and five others as the smallest
cubic graphs without 4-, 8- and 16-cycles, with no graphs published. This file proves properties of
these six explicit graphs only; it says nothing about minimality or about f(4).
-/

namespace Six78

open SimpleGraph

/-- The six neighbour tables. -/
def tables : Fin 6 → List (List ℕ)
  | 0 => T0 | 1 => T1 | 2 => T2 | 3 => T3 | 4 => T4 | 5 => T5

/-- The six graphs. -/
def G (i : Fin 6) : SimpleGraph (Fin 78) := graph 78 (tables i)

instance (i : Fin 6) : DecidableRel (G i).Adj := inferInstanceAs (DecidableRel (graph 78 (tables i)).Adj)

theorem six_cubic : ∀ i : Fin 6, (G i).IsRegularOfDegree 3
  | 0 => cubic0 | 1 => cubic1 | 2 => cubic2 | 3 => cubic3 | 4 => cubic4 | 5 => cubic5

theorem six_connected : ∀ i : Fin 6, (G i).Connected
  | 0 => connected0 | 1 => connected1 | 2 => connected2 | 3 => connected3 | 4 => connected4
  | 5 => connected5

theorem six_noCycles : ∀ (i : Fin 6) {v : Fin 78} (c : (G i).Walk v v), c.IsCycle →
    c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16
  | 0, _, c, hc => noCycles0 c hc | 1, _, c, hc => noCycles1 c hc | 2, _, c, hc => noCycles2 c hc
  | 3, _, c, hc => noCycles3 c hc | 4, _, c, hc => noCycles4 c hc | 5, _, c, hc => noCycles5 c hc

theorem six_wiener : ∀ i : Fin 6, wiener (G i) = wienerValue i
  | 0 => wiener0 | 1 => wiener1 | 2 => wiener2 | 3 => wiener3 | 4 => wiener4 | 5 => wiener5

theorem wienerValue_injective : Function.Injective wienerValue := by
  intro i j; revert i j; decide +kernel

theorem six_pairwise_nonIso {i j : Fin 6} (h : i ≠ j) : IsEmpty (G i ≃g G j) :=
  ⟨fun f => h (wienerValue_injective (by rw [← six_wiener, ← six_wiener, wiener_congr f]))⟩

end Six78
