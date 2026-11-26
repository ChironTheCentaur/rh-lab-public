import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

/-!
# Choosability: complete bipartite graphs with large choice number

A graph is `k`-choosable when every assignment of lists of at least `k` colours to its vertices
has a proper colouring from the lists (Vizing 1976; Erdős, Rubin and Taylor 1979).

* `GraphClassics.Choosability.Choosable.colorable`: `k`-choosable graphs are `k`-colourable.
* `GraphClassics.Choosability.not_choosable`: **Erdős–Rubin–Taylor (1979)**. For every `k` the
  complete bipartite graph with `C(2k − 1, k)` vertices on each side (indexed by the `k`-subsets of
  `[2k − 1]`) is not `k`-choosable.
* `GraphClassics.Choosability.colorable_two`: yet it is 2-colourable, so choice number and chromatic
  number can be arbitrarily far apart.
* `GraphClassics.Choosability.bot_choosable_one`: the edgeless graph is 1-choosable, so the
  definition can hold.
* `GraphClassics.Choosability.three_three_example`: for `k = 2` this is `K_{3,3}`, which is not
  2-choosable.

## Proof

Give each vertex on either side its own `k`-set as its list, and let `C` be the set of colours used
on the left. If `|C| ≥ k`, the right vertex whose list is a `k`-subset of `C` gets a colour already
used on some left vertex, which is adjacent to it. If `|C| ≤ k − 1`, the complement of `C` has at
least `k` elements, and the left vertex whose list is a `k`-subset of it gets a colour outside `C`.
-/

open Finset

namespace GraphClassics.Choosability

variable {V : Type*}

/-- `G` is `k`-choosable: any lists of at least `k` colours have a proper colouring from them. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ #(L v)) →
    ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

/-- A `k`-choosable graph is `k`-colourable (use the list `{0, …, k − 1}` everywhere). -/
theorem Choosable.colorable {G : SimpleGraph V} {k : ℕ} (h : Choosable G k) : G.Colorable k := by
  obtain ⟨f, hf, hadj⟩ := h (fun _ => range k) (fun _ => by simp)
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, mem_range.mp (hf v)⟩)
    fun {u v} huv e => hadj u v huv (congrArg Fin.val e)⟩

/-- The `k`-subsets of `[2k − 1]`. -/
abbrev KSets (k : ℕ) := {A : Finset (Fin (2 * k - 1)) // #A = k}

/-- **Erdős–Rubin–Taylor (1979).** For every `k`, `K_{m,m}` with `m = C(2k − 1, k)` is not
`k`-choosable. -/
theorem not_choosable (k : ℕ) :
    ¬ Choosable (completeBipartiteGraph (KSets k) (KSets k)) k := by
  classical
  intro h
  let S : KSets k ⊕ KSets k → Finset (Fin (2 * k - 1)) :=
    Sum.elim (fun A : KSets k => A.1) (fun A : KSets k => A.1)
  let L : KSets k ⊕ KSets k → Finset ℕ := fun x => (S x).map Fin.valEmbedding
  obtain ⟨f, hf, hadj⟩ := h L (fun x => by
    rcases x with A | A <;> simp [L, S, A.2])
  have hmem : ∀ x, ∃ c ∈ S x, f x = c.val := by
    intro x
    obtain ⟨c, hc, e⟩ := mem_map.mp (hf x)
    exact ⟨c, hc, e.symm⟩
  set C : Finset (Fin (2 * k - 1)) := univ.filter fun c => ∃ A : KSets k, f (Sum.inl A) = c.val
  by_cases hC : k ≤ #C
  · obtain ⟨B, hBC, hB⟩ := exists_subset_card_eq hC
    obtain ⟨b, hb, e⟩ := hmem (Sum.inr ⟨B, hB⟩)
    obtain ⟨A, hA⟩ := (mem_filter.mp (hBC hb)).2
    exact hadj (Sum.inl A) (Sum.inr ⟨B, hB⟩) (by simp) (by rw [hA, e])
  · have hcompl : k ≤ #Cᶜ := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨A, hAC, hA⟩ := exists_subset_card_eq hcompl
    obtain ⟨a, ha, e⟩ := hmem (Sum.inl ⟨A, hA⟩)
    exact mem_compl.mp (hAC ha) (mem_filter.mpr ⟨mem_univ _, ⟨A, hA⟩, e⟩)

/-- Complete bipartite graphs are 2-colourable: colour each side with its own colour. -/
theorem colorable_two (α β : Type*) : (completeBipartiteGraph α β).Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) fun {u v} huv => by
    rcases u with u | u <;> rcases v with v | v <;> simp_all⟩

/-- Example: `K_{3,3}` (`k = 2`, the 2-subsets of a 3-set on each side) is 2-colourable but not
2-choosable. -/
theorem three_three_example :
    Fintype.card (KSets 2) = 3 ∧ (completeBipartiteGraph (KSets 2) (KSets 2)).Colorable 2 ∧
      ¬ Choosable (completeBipartiteGraph (KSets 2) (KSets 2)) 2 :=
  ⟨by decide, colorable_two _ _, not_choosable 2⟩

/-- Control: `Choosable` is not vacuous. The edgeless graph is 1-choosable: pick any colour from
each (nonempty) list. -/
theorem bot_choosable_one : Choosable (⊥ : SimpleGraph V) 1 := by
  classical
  intro L hL
  refine ⟨fun v => (card_pos.mp (hL v)).choose, fun v => (card_pos.mp (hL v)).choose_spec,
    fun u v h => absurd h (by simp)⟩

end GraphClassics.Choosability
