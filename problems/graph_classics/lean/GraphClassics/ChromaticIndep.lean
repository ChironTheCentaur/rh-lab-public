import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Chromatic number times independence number is at least the order

If `G` is `k`-colourable then `|V| ≤ k · α(G)`: each colour class is an independent set
(`SimpleGraph.card_le_mul_indepNum_of_colorable`). Equivalently `χ(G) · α(G) ≥ n`.
-/

open Finset

/-- A `k`-colourable graph on `n` vertices has `n ≤ k · α(G)`. -/
theorem SimpleGraph.card_le_mul_indepNum_of_colorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : G.Colorable k) :
    Fintype.card V ≤ k * G.indepNum := by
  classical
  obtain ⟨C⟩ := hk
  rw [← card_univ, card_eq_sum_card_fiberwise (f := C) (t := univ) (fun _ _ => mem_univ _)]
  calc ∑ i : Fin k, #{v | C v = i} ≤ ∑ _i : Fin k, G.indepNum := by
        refine sum_le_sum fun i _ => ?_
        refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
        intro v hv w hw hvw hadj
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
        exact C.valid hadj (hv.trans hw.symm)
    _ = k * G.indepNum := by simp
