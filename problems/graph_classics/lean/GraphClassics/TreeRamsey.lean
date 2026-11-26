import GraphClassics.TreeEmbedding
import GraphClassics.Critical
import GraphClassics.ChromaticIndep

/-!
# Chvátal's tree–complete graph Ramsey number

For a tree `T` on `m ≥ 1` vertices and `n ≥ 1`, `R(T, Kₙ) = (m - 1)(n - 1) + 1` (Chvátal 1977):
every graph on at least `(m - 1)(n - 1) + 1` vertices contains a copy of `T` or an independent
set of size `n` (`GraphClassics.TreeRamsey.tree_or_indep`, for any forest `T`), and `n - 1`
disjoint copies of `K_{m-1}` contain neither (`GraphClassics.TreeRamsey.cliques_sharp`).

## Proof

If `α(G) < n` then `G` is not `(m - 1)`-colourable, since `|V| ≤ χ α`. A smallest vertex set
inducing a non-`(m - 1)`-colourable graph induces a critical graph, whose minimum degree is at
least `m - 1` (Dirac); the greedy embedding places any forest on `m` vertices in it. In the
disjoint cliques a connected image lies in one clique of `m - 1` vertices, and an independent set
meets each clique at most once.
-/

open Finset

namespace GraphClassics.TreeRamsey

/-- **Chvátal's upper bound.** Every graph on at least `(m - 1)(n - 1) + 1` vertices contains
each forest on `m ≥ 1` vertices or has an independent set of size `n`. -/
theorem tree_or_indep {W V : Type*} [Fintype W] [Fintype V] {T : SimpleGraph W}
    (hT : T.IsAcyclic) (G : SimpleGraph V) {m n : ℕ} (hW : Fintype.card W = m) (hm : 1 ≤ m)
    (hV : (m - 1) * (n - 1) + 1 ≤ Fintype.card V) :
    (∃ f : T →g G, Function.Injective f) ∨ n ≤ G.indepNum := by
  classical
  by_contra hcon
  rw [not_or, not_exists, not_le] at hcon
  obtain ⟨hno, hα⟩ := hcon
  have hG : ¬ G.Colorable (m - 1) := by
    intro hc
    have h1 := G.card_le_mul_indepNum_of_colorable hc
    have h2 : (m - 1) * G.indepNum ≤ (m - 1) * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hne : (univ.filter fun S : Finset V =>
      ¬ (G.induce (S : Set V)).Colorable (m - 1)).Nonempty := by
    refine ⟨univ, mem_filter.2 ⟨mem_univ _, fun hc => hG ?_⟩⟩
    exact hc.of_hom ⟨fun v => ⟨v, by simp⟩, fun h => h⟩
  obtain ⟨S, hS, hSmin⟩ := exists_min_image _ card hne
  rw [mem_filter] at hS
  have hcrit : ∀ v, ((G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V))).Colorable (m - 1) := by
    intro v
    by_contra hv
    have hmem : S.erase v.1 ∈ univ.filter fun S : Finset V =>
        ¬ (G.induce (S : Set V)).Colorable (m - 1) := by
      have hx : ∀ x : ({v}ᶜ : Set (S : Set V)), x.1.1 ∈ ((S.erase v.1 : Finset V) : Set V) :=
        fun x => by
          rw [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨x.1.2, fun h => x.2 (Subtype.ext h)⟩
      exact mem_filter.2 ⟨mem_univ _, fun hc => hv (hc.of_hom ⟨fun x => ⟨x.1.1, hx x⟩,
        fun h => h⟩)⟩
    have h1 := hSmin _ hmem
    have h2 : 0 < #S := card_pos.2 ⟨v.1, v.2⟩
    rw [card_erase_of_mem v.2] at h1
    omega
  have hdeg := fun v => SimpleGraph.le_degree_of_not_colorable_of_forall_colorable_induce
    (G.induce (S : Set V)) (m - 1) hS.2 hcrit v
  have hSne : Nonempty (S : Set V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hS.2 (SimpleGraph.Colorable.of_isEmpty _)
  obtain ⟨f, hf⟩ := SimpleGraph.exists_injective_hom_of_isAcyclic_of_le_degree (T := T)
    (G.induce (S : Set V)) (k := m - 1) hT (by omega) hdeg
  exact hno ((SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom.comp f)
    ((SimpleGraph.Embedding.induce (G := G) (S : Set V)).injective.comp hf)

/-- `a` disjoint cliques on `b` vertices each. -/
def cliques (a b : ℕ) : SimpleGraph (Fin a × Fin b) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- **Sharpness.** `n - 1` disjoint copies of `K_{m-1}` (`(m - 1)(n - 1)` vertices) contain no
copy of a connected graph on `m` vertices and no independent set of size `n ≥ 1`. -/
theorem cliques_sharp {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.Connected) {m n : ℕ}
    (hW : Fintype.card W = m) (hn : 1 ≤ n) :
    (¬ ∃ f : T →g cliques (n - 1) (m - 1), Function.Injective f) ∧
      (cliques (n - 1) (m - 1)).indepNum < n := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨w0⟩ := hT.nonempty
    have hwalk : ∀ {a b : W} (p : T.Walk a b), (f a).1 = (f b).1 := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (f.map_rel h).1.trans ih
    have hfirst : ∀ w, (f w).1 = (f w0).1 := fun w => (hwalk (hT.preconnected w w0).some)
    have hg : Function.Injective fun w => (f w).2 := by
      intro a b h
      exact hf (Prod.ext ((hfirst a).trans (hfirst b).symm) h)
    have := Fintype.card_le_of_injective _ hg
    rw [hW, Fintype.card_fin] at this
    have : 0 < m := hW ▸ Fintype.card_pos_iff.2 ⟨w0⟩
    omega
  · obtain ⟨s, hs⟩ := (cliques (n - 1) (m - 1)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have : #s ≤ #(univ : Finset (Fin (n - 1))) := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      intro x hx y hy hxy
      by_contra hne
      have hsnd : x.2 ≠ y.2 := fun h => hne (Prod.ext hxy h)
      exact hs.isIndepSet hx hy hne ⟨hxy, hsnd⟩
    rw [card_univ, Fintype.card_fin] at this
    omega

end GraphClassics.TreeRamsey
