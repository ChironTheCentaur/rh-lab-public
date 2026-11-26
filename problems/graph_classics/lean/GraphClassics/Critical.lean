import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Critical graphs have large minimum degree

If `G` is not `k`-colourable but deleting any one vertex leaves a `k`-colourable graph (so `G` is
`(k + 1)`-vertex-critical), then every vertex has degree at least `k` (Dirac 1952):
`SimpleGraph.le_degree_of_not_colorable_of_forall_colorable_induce`.

## Proof

Colour `G - v` with `k` colours. If `v` had fewer than `k` neighbours, some colour would be missing
from them and could be given to `v`, colouring `G`.
-/

open Finset

namespace SimpleGraph

/-- **Dirac**: a `(k + 1)`-vertex-critical graph has minimum degree at least `k`. -/
theorem le_degree_of_not_colorable_of_forall_colorable_induce {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : ¬ G.Colorable k)
    (hcrit : ∀ v, (G.induce ({v}ᶜ : Set V)).Colorable k) (v : V) : k ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C⟩ := hcrit v
  have hne : ∀ w ∈ G.neighborFinset v, w ∈ ({v}ᶜ : Set V) := fun w hw =>
    fun h => G.irrefl (h ▸ (mem_neighborFinset _ _ _).1 hw)
  -- the colours on the neighbours of `v`
  let used : Finset (Fin k) := (G.neighborFinset v).attach.image fun w => C ⟨w.1, hne w.1 w.2⟩
  have hused : #used < k := by
    refine card_image_le.trans_lt ?_
    rw [card_attach, card_neighborFinset_eq_degree]
    exact hlt
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := used) (t := univ)
    (by rw [card_univ, Fintype.card_fin]; exact hused)
  let f : V → Fin k := fun w => if h : w = v then a else C ⟨w, h⟩
  refine hG ⟨Coloring.mk f fun {x y} hxy hfxy => ?_⟩
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact G.irrefl hxy
  · subst hx
    simp only [f, ↓reduceDIte, hy] at hfxy
    refine ha (mem_image.2 ⟨⟨y, (mem_neighborFinset _ _ _).2 hxy⟩, mem_attach _ _, ?_⟩)
    exact hfxy.symm
  · subst hy
    simp only [f, ↓reduceDIte, hx] at hfxy
    exact ha (mem_image.2 ⟨⟨x, (mem_neighborFinset _ _ _).2 hxy.symm⟩, mem_attach _ _, hfxy⟩)
  · simp only [f, hx, hy, ↓reduceDIte] at hfxy
    exact C.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) hfxy

end SimpleGraph
