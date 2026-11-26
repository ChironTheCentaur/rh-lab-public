import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Induced copies of the empty graph are independent sets

`SimpleGraph.bot_isIndContained_iff`: the edgeless graph on a finite type `V` is an induced
subgraph of `H` (Mathlib's `⊥ ⊴ H`) exactly when `H` has an independent set of `card V` vertices
(Mathlib's `IsNIndepSet`). Mathlib lists "Relate `⊥ ⊴ H` to there being an independent set
in `H`" as a TODO in `Combinatorics/SimpleGraph/Copy.lean`.
-/

open Finset

/-- **Induced empty graphs are independent sets.** `⊥ ⊴ H` for the edgeless graph on a finite
type `V` iff `H` has an independent set of exactly `Fintype.card V` vertices. -/
theorem SimpleGraph.bot_isIndContained_iff {V W : Type*} [Fintype V] (H : SimpleGraph W) :
    (⊥ : SimpleGraph V).IsIndContained H ↔
      ∃ s : Finset W, H.IsNIndepSet (Fintype.card V) s := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨univ.map f.toEmbedding, ⟨?_, by simp⟩⟩
    intro a ha b hb hab
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact fun hadj => (f.map_adj_iff.1 hadj : (⊥ : SimpleGraph V).Adj x y)
  · rintro ⟨s, hs, hcard⟩
    let e : V ≃ s := Fintype.equivOfCardEq (by simp [hcard])
    refine ⟨⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun {x y} => ?_⟩⟩
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hne : (e x : W) ≠ e y := hadj.ne
    exact hs (e x).2 (e y).2 hne hadj
