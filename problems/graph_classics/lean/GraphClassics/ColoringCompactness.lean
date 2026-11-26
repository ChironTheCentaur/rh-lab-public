import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# The de Bruijn–Erdős colouring compactness theorem

A graph on any vertex type is `k`-colourable if and only if every finite induced subgraph is
`k`-colourable (de Bruijn and Erdős 1951):
`SimpleGraph.colorable_iff_forall_finset_induce_colorable`.

## Proof

The proper `k`-colourings of the subgraphs induced on finite sets form an inverse system of
nonempty finite sets under restriction, indexed by the directed set of finsets. Its inverse limit
is nonempty (`nonempty_sections_of_finite_inverse_system`, the same compactness step Mathlib uses
for Hall's theorem on infinite families), and a point of the limit is a colouring of the whole
graph: the colour of `v` is read off on `{v}`, and an edge `uv` is checked on `{u, v}`.
-/

open Finset CategoryTheory

namespace GraphClassics.ColoringCompactness

universe u

variable {V : Type u} (G : SimpleGraph V) (k : ℕ)

/-- Proper `k`-colourings of the subgraph induced on a finset. -/
def colorings (s : Finset V) : Type u :=
  { f : s → ULift.{u} (Fin k) // ∀ a b : s, G.Adj a b → f a ≠ f b }

/-- Restricting a colouring to a smaller finset. -/
def colorings.restrict {s t : Finset V} (h : s ⊆ t) (f : colorings G k t) : colorings G k s :=
  ⟨fun a => f.1 ⟨a, h a.2⟩, fun _ _ hab => f.2 _ _ hab⟩

/-- The inverse system of colourings. -/
def coloringsFunctor : (Finset V)ᵒᵖ ⥤ Type u where
  obj s := colorings G k s.unop
  map {_ _} g := ↾(colorings.restrict G k (CategoryTheory.leOfHom g.unop))

instance colorings.finite (s : Finset V) : Finite (colorings G k s) := by
  unfold colorings; infer_instance

end GraphClassics.ColoringCompactness

open GraphClassics.ColoringCompactness in
/-- **The de Bruijn–Erdős theorem**: a graph is `k`-colourable if and only if the subgraph
induced on every finite vertex set is `k`-colourable. -/
theorem SimpleGraph.colorable_iff_forall_finset_induce_colorable {V : Type*} (G : SimpleGraph V)
    (k : ℕ) : G.Colorable k ↔ ∀ s : Finset V, (G.induce (s : Set V)).Colorable k := by
  constructor
  · rintro ⟨C⟩ s
    exact ⟨C.comp (SimpleGraph.Embedding.induce (s : Set V)).toHom⟩
  · intro h
    classical
    have hne : ∀ s : (Finset V)ᵒᵖ, Nonempty ((coloringsFunctor G k).obj s) := by
      intro s
      obtain ⟨C⟩ := h s.unop
      exact ⟨⟨fun a => ULift.up (C a), fun a b hab he => C.valid (by simpa using hab)
        (congrArg ULift.down he)⟩⟩
    have hfin : ∀ s : (Finset V)ᵒᵖ, Finite ((coloringsFunctor G k).obj s) := fun s =>
      colorings.finite G k s.unop
    obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system (coloringsFunctor G k)
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => ((u (Opposite.op ({v} : Finset V))).1 ⟨v, mem_singleton_self v⟩).down) ?_⟩
    intro a b hab he
    have sa : ({a} : Finset V) ⊆ {a, b} := by simp
    have sb : ({b} : Finset V) ⊆ {a, b} := by simp
    rw [← hu (CategoryTheory.homOfLE sa).op, ← hu (CategoryTheory.homOfLE sb).op] at he
    exact (u (Opposite.op ({a, b} : Finset V))).2 ⟨a, by simp⟩ ⟨b, by simp⟩ hab
      (ULift.ext he)
