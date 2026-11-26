import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-!
# Dominating sets

A vertex set `D` dominates `G` when every vertex outside `D` has a neighbour in `D`.

* `GraphClassics.Domination.isDominating_compl` (Ore 1962): in a graph without isolated vertices,
  the complement of a minimal dominating set dominates;
* `GraphClassics.Domination.exists_isDominating_two_mul_card_le` (Ore 1962): a finite graph
  without isolated vertices has a dominating set of at most `n / 2` vertices (stated as
  `2 · |D| ≤ n`), and `GraphClassics.Domination.card_le_of_isDominating_matching` shows it is
  sharp (a perfect matching on `2m` vertices needs `m`);
* `GraphClassics.Domination.exists_isDominating_add_le` (Jaeger–Payan 1972, Nordhaus–Gaddum for
  domination): some dominating set of `G` and some dominating set of `Gᶜ` have at most `n + 1`
  vertices together.

## Proof

If `D` is minimal and `v ∈ D`, then `D \ {v}` fails to dominate some `w`. Either `w = v`, and then
a neighbour of `v` (none is isolated) lies outside `D`; or `w ∉ D`, and `v` is `w`'s only neighbour
in `D`. Either way `v` has a neighbour outside `D`. A smallest dominating set is minimal, and its
complement dominates too, so it has at most half the vertices. For Jaeger–Payan, a vertex `v` of
maximum degree together with its non-neighbours dominates `G` (`n - Δ` vertices), and the closed
neighbourhood of a vertex `u` of minimum degree dominates `Gᶜ` (`δ + 1` vertices).
-/

namespace GraphClassics.Domination

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `D` dominates `G`: every vertex outside `D` has a neighbour in `D`. -/
def IsDominating (D : Finset V) : Prop := ∀ v ∉ D, ∃ u ∈ D, G.Adj v u

variable {G}

/-- **Ore (1962)**: with no isolated vertices, the complement of a minimal dominating set
dominates. -/
theorem isDominating_compl (hiso : ∀ v, ∃ u, G.Adj v u) {D : Finset V} (hD : IsDominating G D)
    (hmin : ∀ v ∈ D, ¬ IsDominating G (D.erase v)) : IsDominating G Dᶜ := by
  intro v hv
  rw [mem_compl, not_not] at hv
  have h := hmin v hv
  unfold IsDominating at h
  push Not at h
  obtain ⟨w, hw, hwn⟩ := h
  by_cases hwv : w = v
  · subst hwv
    obtain ⟨u, hu⟩ := hiso w
    refine ⟨u, mem_compl.mpr fun huD => ?_, hu⟩
    exact hwn u (mem_erase.mpr ⟨hu.ne.symm, huD⟩) hu
  · have hwD : w ∉ D := fun h => hw (mem_erase.mpr ⟨hwv, h⟩)
    obtain ⟨u, huD, hwu⟩ := hD w hwD
    have huv : u = v := by
      by_contra h
      exact hwn u (mem_erase.mpr ⟨h, huD⟩) hwu
    subst huv
    exact ⟨w, mem_compl.mpr hwD, hwu.symm⟩

/-- **Ore (1962)**: a finite graph without isolated vertices has a dominating set with at most
half of the vertices. -/
theorem exists_isDominating_two_mul_card_le (hiso : ∀ v, ∃ u, G.Adj v u) :
    ∃ D : Finset V, IsDominating G D ∧ 2 * #D ≤ Fintype.card V := by
  classical
  have hne : (univ.filter fun D : Finset V => IsDominating G D).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨mem_univ _, fun v hv => absurd (mem_univ v) hv⟩⟩
  obtain ⟨D, hDm, hDmin⟩ := exists_min_image _ (fun D : Finset V => #D) hne
  have hD : IsDominating G D := (mem_filter.mp hDm).2
  have hmin : ∀ v ∈ D, ¬ IsDominating G (D.erase v) := fun v hv h => by
    have := hDmin _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [card_erase_of_mem hv] at this
    have := card_pos.mpr ⟨v, hv⟩
    omega
  have hc := isDominating_compl hiso hD hmin
  have h1 := hDmin _ (mem_filter.mpr ⟨mem_univ _, hc⟩)
  rw [card_compl] at h1
  exact ⟨D, hD, by have := card_le_univ D; omega⟩

/-- Sharpness: in the perfect matching `(i, false) ~ (i, true)` on `Fin m × Bool`, every
dominating set has at least `m` vertices. -/
theorem card_le_of_isDominating_matching (m : ℕ) (D : Finset (Fin m × Bool))
    (hD : IsDominating (SimpleGraph.fromRel fun x y : Fin m × Bool => x.1 = y.1) D) :
    m ≤ #D := by
  classical
  have : ∀ i : Fin m, ∃ b, (i, b) ∈ D := by
    intro i
    by_cases h : (i, false) ∈ D
    · exact ⟨false, h⟩
    · obtain ⟨u, hu, hadj⟩ := hD _ h
      simp only [SimpleGraph.fromRel_adj] at hadj
      obtain ⟨-, h1 | h1⟩ := hadj
      · exact ⟨u.2, by rw [show u = (i, u.2) from Prod.ext h1.symm rfl] at hu; exact hu⟩
      · exact ⟨u.2, by rw [show u = (i, u.2) from Prod.ext h1 rfl] at hu; exact hu⟩
  calc m = #(univ : Finset (Fin m)) := by simp
    _ ≤ #(D.image Prod.fst) := card_le_card fun i _ => by
        obtain ⟨b, hb⟩ := this i
        exact mem_image.mpr ⟨(i, b), hb, rfl⟩
    _ ≤ #D := card_image_le

/-- **Jaeger–Payan (1972)**: some dominating set of `G` and some dominating set of `Gᶜ` have at
most `n + 1` vertices together. -/
theorem exists_isDominating_add_le [DecidableRel G.Adj] [Nonempty V] :
    ∃ D E : Finset V, IsDominating G D ∧ IsDominating Gᶜ E ∧
      #D + #E ≤ Fintype.card V + 1 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  refine ⟨(G.neighborFinset v)ᶜ, insert u (G.neighborFinset u), ?_, ?_, ?_⟩
  · intro w hw
    rw [mem_compl, not_not, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨v, mem_compl.mpr (by simp), hw.symm⟩
  · intro w hw
    rw [mem_insert, not_or, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨u, mem_insert_self _ _, by
      rw [SimpleGraph.compl_adj]; exact ⟨hw.1, fun h => hw.2 h.symm⟩⟩
  · have h2 := card_insert_le u (G.neighborFinset u)
    rw [card_compl, SimpleGraph.card_neighborFinset_eq_degree]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    have h3 := G.minDegree_le_degree v
    have h4 : G.degree v ≤ Fintype.card V := (G.degree_lt_card_verts v).le
    omega

end GraphClassics.Domination
