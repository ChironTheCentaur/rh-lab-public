import GraphClassics.MatchingEdges

/-!
# The second extremal graph for matchings

The graph on `Fin k ⊕ Fin m` in which two distinct vertices are adjacent when at least one lies in
`Fin k` (a `k`-clique joined to `m` independent vertices) has `C(k, 2) + k m` edges, and every
matching covers at most `2k` vertices. With `n = k + m` this attains the second term
`C(k, 2) + k (n - k)` of `GraphClassics.MatchingEdges.card_edgeFinset_le`.

* `GraphClassics.MatchingEdgesSharp.split_attains`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.MatchingEdgesSharp

open Finset SimpleGraph

/-- A `k`-clique joined to `m` independent vertices. -/
def splitGraph (k m : ℕ) : SimpleGraph (Fin k ⊕ Fin m) where
  Adj x y := x ≠ y ∧ (x.isLeft ∨ y.isLeft)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k m : ℕ) : DecidableRel (splitGraph k m).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x.isLeft ∨ y.isLeft)))

/-- Every matching of the split graph covers at most `2k` vertices. -/
lemma ncard_verts_le (k m : ℕ) (M : (splitGraph k m).Subgraph) (hM : M.IsMatching) :
    M.verts.ncard ≤ 2 * k := by
  classical
  set A := M.verts.toFinset
  have hsplit := card_filter_add_card_filter_not (s := A) (fun v => v.isLeft)
  have hk : #(univ.image (Sum.inl : Fin k → Fin k ⊕ Fin m)) = k := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hL : #(A.filter (fun v => v.isLeft)) ≤ k := by
    refine (card_le_card ?_).trans hk.le
    intro v hv
    simp only [mem_filter] at hv
    rcases v with a | b
    · exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
    · simp at hv
  let p : Fin k ⊕ Fin m → Fin k ⊕ Fin m := fun v =>
    if h : v ∈ M.verts then (hM h).exists.choose else v
  have hp : ∀ v ∈ M.verts, M.Adj v (p v) := by
    intro v hv
    simp only [p, hv, ↓reduceDIte]
    exact (hM hv).exists.choose_spec
  have hR : #(A.filter (fun v => ¬ v.isLeft)) ≤ k := by
    refine (card_le_card_of_injOn p ?_ ?_).trans hk.le
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq, A, Set.mem_toFinset] at hv
      have had := M.adj_sub (hp v hv.1)
      rcases hq : p v with a | b
      · exact mem_coe.mpr (mem_image.mpr ⟨a, mem_univ _, rfl⟩)
      · rw [hq] at had
        simp [splitGraph] at had
        exact absurd had.2 hv.2
    · intro v hv w hw hvw
      simp only [coe_filter, Set.mem_ofPred_eq, A, Set.mem_toFinset] at hv hw
      have h1 := hp v hv.1
      have h2 := hp w hw.1
      rw [hvw] at h1
      exact hM.eq_of_adj_right h1 h2
  rw [Set.ncard_eq_toFinset_card']
  have : #A ≤ 2 * k := by omega
  convert this

/-- The split graph has `C(k, 2) + k m` edges. -/
lemma card_edgeFinset (k m : ℕ) :
    #(splitGraph k m).edgeFinset = k.choose 2 + k * m := by
  classical
  set T := (univ : Finset (Fin k ⊕ Fin m)).offDiag.image Sym2.mk.uncurry
  set W0 := ((univ : Finset (Fin m)).image Sum.inr).offDiag.image
    (Sym2.mk.uncurry : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) → _)
  have heq : (splitGraph k m).edgeFinset = T \ W0 := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      simp only [splitGraph, mem_sdiff, T, W0, mem_image,
        mem_offDiag, mem_univ, true_and, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, hl⟩
        refine ⟨⟨x, y, hxy, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨a, b, ⟨⟨a', rfl⟩, ⟨b', rfl⟩, -⟩, h⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hl
      · rintro ⟨⟨a, b, hab, h⟩, hn⟩
        have hxy : x ≠ y := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        refine ⟨hxy, ?_⟩
        by_contra hl
        push Not at hl
        obtain ⟨hx, hy⟩ := hl
        rcases x with x | x
        · simp at hx
        rcases y with y | y
        · simp at hy
        exact hn ⟨.inr x, .inr y, ⟨⟨x, rfl⟩, ⟨y, rfl⟩, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hsub : W0 ⊆ T := image_subset_image (offDiag_mono (subset_univ _))
  rw [heq, card_sdiff_of_subset hsub, Sym2.card_image_offDiag, Sym2.card_image_offDiag,
    card_univ, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  have h1 := MatchingEdges.two_mul_choose_two_add (k + m)
  have h2 := MatchingEdges.two_mul_choose_two_add k
  have h3 := MatchingEdges.two_mul_choose_two_add m
  have h4 : (k + m).choose 2 = k.choose 2 + m.choose 2 + k * m := by linarith
  omega

/-- **The second term is attained.** In the split graph on `n = k + m` vertices every matching
covers at most `2k` vertices and there are `C(k, 2) + k (n - k)` edges. -/
theorem split_attains (k m : ℕ) :
    (∀ M : (splitGraph k m).Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * k) ∧
      #(splitGraph k m).edgeFinset =
        k.choose 2 + k * (Fintype.card (Fin k ⊕ Fin m) - k) := by
  refine ⟨ncard_verts_le k m, ?_⟩
  rw [card_edgeFinset, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel_left]

end GraphClassics.MatchingEdgesSharp
