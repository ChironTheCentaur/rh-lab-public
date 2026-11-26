import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Gallai's identity `α + τ = n`

In a finite graph the independence number and the vertex cover number add up to the number of
vertices (Gallai 1959): `SimpleGraph.indepNum_add_vertexCoverNum`.

## Proof

The complement of an independent set is a vertex cover and vice versa (Mathlib's
`isVertexCover_compl`). Apply this to a largest independent set and to a smallest cover.
-/

open Finset SimpleGraph in
/-- **Gallai's identity**: `α(G) + τ(G) = n` for a finite graph. -/
theorem SimpleGraph.indepNum_add_vertexCoverNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = Fintype.card V := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨c, hc, hcov⟩ := G.vertexCoverNum_exists
  set cf := c.toFinite.toFinset
  have hcf : (cf : Set V) = c := Set.Finite.coe_toFinset _
  have hτ : G.vertexCoverNum = #cf := by
    rw [← hc, ← hcf, Set.encard_coe_eq_coe_finsetCard]
  have hb : Fintype.card V - #cf ≤ G.indepNum := by
    have hind : G.IsIndepSet ((cfᶜ : Finset V) : Set V) := by
      rw [coe_compl, hcf]
      exact isIndepSet_compl_iff_isVertexCover.mpr hcov
    have := hind.card_le_indepNum
    rwa [card_compl] at this
  have ha : #cf ≤ Fintype.card V - G.indepNum := by
    have hcov' : G.IsVertexCover ((sᶜ : Finset V) : Set V) := by
      rw [coe_compl]
      exact isVertexCover_compl.mpr hs.isIndepSet
    have := hcov'.vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard, card_compl, hs.card_eq, hτ] at this
    exact_mod_cast this
  have hcn : #cf ≤ Fintype.card V := card_le_univ _
  have han : G.indepNum ≤ Fintype.card V := hs.card_eq ▸ card_le_univ s
  rw [hτ]
  norm_cast
  omega
