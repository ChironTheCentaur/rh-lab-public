import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# A graph that needs `k` colours has at least `C(k, 2)` edges

If `G` is not `k`-colourable then `G` has at least `C(k + 1, 2)` edges:
`SimpleGraph.choose_le_card_edgeFinset_of_not_colorable`. Equivalently `χ(χ - 1)/2 ≤ |E|`.

## Proof

Take a colouring with the least possible number `m > k` of colours. Any two colour classes are
joined by an edge, since otherwise one class could be recoloured with the other's colour, leaving
`m - 1` colours. Distinct pairs of colours give distinct edges.
-/

open Finset

/-- A graph that is not `k`-colourable has at least `C(k + 1, 2)` edges. -/
theorem SimpleGraph.choose_le_card_edgeFinset_of_not_colorable {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : ¬ G.Colorable k) :
    (k + 1).choose 2 ≤ #G.edgeFinset := by
  classical
  have hex : ∃ m, G.Colorable m := ⟨_, G.colorable_of_fintype⟩
  set m := Nat.find hex with hmdef
  have hm : G.Colorable m := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ G.Colorable m' := fun m' h => Nat.find_min hex h
  have hkm : k + 1 ≤ m := by
    by_contra h
    exact hk (hm.mono (by omega))
  obtain ⟨C⟩ := hm
  -- any two colour classes are joined by an edge
  have hjoin : ∀ i j : Fin m, i ≠ j → ∃ u v, G.Adj u v ∧ C u = i ∧ C v = j := by
    intro i j hij
    by_contra hno
    push Not at hno
    let f : V → {c : Fin m // c ≠ j} := fun v =>
      if h : C v = j then ⟨i, hij⟩ else ⟨C v, h⟩
    have hvalid : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
      intro u v huv hf
      simp only [f] at hf
      split_ifs at hf with hu hv hv
      · exact C.valid huv (hu.trans hv.symm)
      · have := congrArg Subtype.val hf
        simp only at this
        exact hno v u huv.symm (this.symm) hu
      · have := congrArg Subtype.val hf
        simp only at this
        exact hno u v huv this hv
      · have := congrArg Subtype.val hf
        exact C.valid huv this
    have hcol := (SimpleGraph.Coloring.mk f hvalid).colorable
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at hcol
    exact hmin (m - 1) (by have := i.2; omega) hcol
  -- an injection from pairs of colours to edges
  have hpair : ∀ s ∈ powersetCard 2 (univ : Finset (Fin m)),
      ∃ u v, G.Adj u v ∧ ({C u, C v} : Finset (Fin m)) = s := by
    intro s hs
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
    obtain ⟨u, v, huv, hu, hv⟩ := hjoin i j hij
    exact ⟨u, v, huv, by rw [hu, hv]⟩
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hk (.of_isEmpty k)
  choose! u v huv hsu using hpair
  have hle : #(powersetCard 2 (univ : Finset (Fin m))) ≤ #G.edgeFinset := by
    refine card_le_card_of_injOn (fun s => s(u s, v s)) (fun s hs => ?_) (fun s hs t ht he => ?_)
    · simpa using huv s (mem_coe.1 hs)
    · rw [← hsu s (mem_coe.1 hs), ← hsu t (mem_coe.1 ht)]
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, pair_comm]
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hle
  exact (Nat.choose_le_choose 2 hkm).trans hle
