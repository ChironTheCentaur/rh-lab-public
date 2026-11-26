import GraphClassics.ForestRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The cycle space of a graph has dimension `m - n + c`

Over `ZMod 2`, the boundary map `∂ : (E → ZMod 2) → (V → ZMod 2)` sends an edge to the sum of its
two ends. Its kernel is the cycle space: by `GraphClassics.CycleSpace.mem_ker_boundary_iff`, a
vector lies in it exactly when every vertex meets an even number of the edges in its support.

* `GraphClassics.CycleSpace.finrank_range_boundary`: the boundaries of the edges span a space of
  dimension `n - c` (the rank of the graphic matroid);
* `GraphClassics.CycleSpace.finrank_ker_boundary_add`: the cycle space has dimension `m - n + c`
  (Kirchhoff's cyclomatic number), stated without subtraction as
  `dim + n = m + c`.

## Proof

A maximal acyclic edge set `F` has independent boundary vectors (`GraphicMatroid.indep_iff`), and
every other edge's vector lies in their span, since adding it would make the set dependent. So the
range of `∂` has dimension `|F| = n - c` (`ForestRank`), and rank-nullity gives the kernel.
-/

open Finset SimpleGraph Module Submodule

namespace GraphClassics.CycleSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The boundary map over `ZMod 2`: an edge goes to the sum of its two ends. -/
def boundary : (G.edgeSet → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (fun e : G.edgeSet => GraphicMatroid.inc (e : Sym2 V))

/-- **The cycle space is the space of even subgraphs**: `x` is in the kernel of the boundary map
exactly when every vertex lies on an even number of the edges `e` with `x e ≠ 0`. -/
theorem mem_ker_boundary_iff (x : G.edgeSet → ZMod 2) :
    x ∈ LinearMap.ker (boundary G) ↔
      ∀ v, Even #{e : G.edgeSet | x e ≠ 0 ∧ v ∈ (e : Sym2 V)} := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [LinearMap.mem_ker, boundary, Fintype.linearCombination_apply, funext_iff]
  refine forall_congr' fun v => ?_
  rw [Finset.sum_apply, Pi.zero_apply, ← ZMod.natCast_eq_zero_iff_even]
  rw [sum_congr rfl fun e _ => (show (x e • GraphicMatroid.inc (e : Sym2 V)) v =
      if x e ≠ 0 ∧ v ∈ (e : Sym2 V) then 1 else 0 by
    rcases h01 (x e) with h | h <;> by_cases hv : v ∈ (e : Sym2 V) <;>
      simp [h, hv, GraphicMatroid.inc]), Finset.sum_boole]

omit [DecidableRel G.Adj] in
/-- The span of the edges' boundary vectors equals the span over a maximal acyclic edge set. -/
lemma span_eq_of_maximal {F : Set (Sym2 V)}
    (hF : Maximal (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) F) :
    span (ZMod 2) (GraphicMatroid.inc '' G.edgeSet) = span (ZMod 2) (GraphicMatroid.inc '' F) := by
  have hind : LinearIndepOn (ZMod 2) GraphicMatroid.inc F :=
    ((GraphicMatroid.indep_iff G F).2 hF.1).2
  refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono hF.1.1))
  rintro _ ⟨e, he, rfl⟩
  by_cases heF : e ∈ F
  · exact subset_span ⟨e, heF, rfl⟩
  by_contra hn
  have h2 : (GraphicMatroid.graphicMatroid G).Indep (insert e F) :=
    ⟨Set.insert_subset he hF.1.1, (linearIndepOn_insert heF).2 ⟨hind, hn⟩⟩
  rw [GraphicMatroid.indep_iff] at h2
  exact heF (hF.2 h2 (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- **The edges' boundary vectors span a space of dimension `n - c`.** -/
theorem finrank_range_boundary :
    finrank (ZMod 2) (LinearMap.range (boundary G)) + Nat.card G.ConnectedComponent =
      Fintype.card V := by
  obtain ⟨F, -, hF⟩ := (Set.toFinite {S : Set (Sym2 V) |
    S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic}).exists_le_maximal
    (a := ∅) ⟨Set.empty_subset _, by simp [fromEdgeSet_empty, isAcyclic_bot]⟩
  have hF' : Maximal (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) F := hF
  have hind : LinearIndepOn (ZMod 2) GraphicMatroid.inc F :=
    ((GraphicMatroid.indep_iff G F).2 hF'.1).2
  have hrange : LinearMap.range (boundary G) = span (ZMod 2) (GraphicMatroid.inc '' G.edgeSet) := by
    rw [boundary, Fintype.range_linearCombination]
    congr 1
    ext w
    simp
  rw [hrange, span_eq_of_maximal G hF', finrank_span_set_eq_ncard hind.id_image,
    hind.injOn.ncard_image]
  exact ForestRank.ncard_add_card_connectedComponent_of_maximal hF'

/-- **The cycle space has dimension `m - n + c`** (the cyclomatic number):
`dim ker ∂ + n = m + c`. -/
theorem finrank_ker_boundary_add :
    finrank (ZMod 2) (LinearMap.ker (boundary G)) + Fintype.card V =
      Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (boundary G)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_range_boundary G
  rw [Nat.card_eq_fintype_card (α := G.edgeSet)]
  omega

end GraphClassics.CycleSpace
