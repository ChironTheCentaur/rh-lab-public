import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fin.Basic
import GraphClassics.Rademacher

/-!
# Rademacher's bound is attained, and so is Erdős's `q⌊n/2⌋`

* `GraphClassics.RademacherSharp.card_edgeFinset_join`,
  `GraphClassics.RademacherSharp.card_cliqueFinset_three_join`: put a triangle-free graph `H` on
  one side of a complete bipartite graph `K_{α,β}`. The result has `|α||β| + e(H)` edges and
  exactly `e(H)·|β|` triangles.
* `GraphClassics.Rademacher.card_cliqueFinset_three_attained`: for every `n ≥ 3` some graph on `n`
  vertices has `⌊n²/4⌋ + 1` edges and exactly `⌊n/2⌋` triangles (`K_{⌈n/2⌉,⌊n/2⌋}` plus one edge
  inside the larger part), so Rademacher's theorem `GraphClassics.Rademacher.card_cliqueFinset_three`
  is sharp.
* `GraphClassics.Rademacher.isLeast_card_cliqueFinset_three`: for `n ≥ 3`, `⌊n/2⌋` is the least
  number of triangles over all graphs on `n` vertices with at least `⌊n²/4⌋ + 1` edges.
* `GraphClassics.RademacherSharp.exists_card_edgeFinset_eq_add`: for every `q ≤ ⌈n/2⌉ - 1` some
  graph on `n` vertices has `⌊n²/4⌋ + q` edges and exactly `q⌊n/2⌋` triangles (`K_{⌈n/2⌉,⌊n/2⌋}`
  plus a star with `q` edges inside the larger part). This is the extremal example for Erdős's
  `q⌊n/2⌋` bound (Erdős 1962 for `q < cn`; Lovász–Simonovits 1976 and Nikiforov–Khadzhiivanov
  1981 for `q < ⌊n/2⌋`).
* `GraphClassics.RademacherSharp.exists_lt_of_eq_half`: the hypothesis `q < ⌊n/2⌋` of that bound
  cannot be weakened to `q ≤ ⌊n/2⌋`: for even `n = 2r ≥ 6`, `K_{r+1,r-1}` plus a triangle-free graph
  with `r + 1` edges inside the larger part has `⌊n²/4⌋ + r` edges and only `r² - 1 < r·⌊n/2⌋`
  triangles.

## Proof

Edges: sum the degrees. A vertex `a` of `α` has `deg_H(a) + |β|` neighbours, a vertex of `β` has
`|α|`. Triangles: a triangle `t` meets `β` in at most one vertex (`β` is independent) and `α` in at
most two (`H` is triangle-free), so it is `{a, a'} ∪ {b}` for an edge `aa'` of `H` and `b ∈ β`;
conversely every such set is a triangle.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.RademacherSharp

open Finset SimpleGraph

variable {α β : Type*}

/-- `H` on `α`, an independent set `β`, and every edge between `α` and `β`. -/
def join (H : SimpleGraph α) (β : Type*) : SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | .inl a, .inl a' => H.Adj a a'
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> simp_all [H.adj_comm]⟩
  loopless := ⟨by rintro (a | b) h <;> simp_all⟩

@[simp] lemma join_adj_inl_inl (H : SimpleGraph α) (a a' : α) :
    (join H β).Adj (.inl a) (.inl a') ↔ H.Adj a a' := Iff.rfl
@[simp] lemma join_adj_inl_inr (H : SimpleGraph α) (a : α) (b : β) :
    (join H β).Adj (.inl a) (.inr b) := trivial
@[simp] lemma join_adj_inr_inl (H : SimpleGraph α) (a : α) (b : β) :
    (join H β).Adj (.inr b) (.inl a) := trivial
@[simp] lemma join_adj_inr_inr (H : SimpleGraph α) (b b' : β) :
    ¬ (join H β).Adj (.inr b) (.inr b') := id

instance decRelJoin (H : SimpleGraph α) [DecidableRel H.Adj] : DecidableRel (join H β).Adj
  | .inl a, .inl a' => decidable_of_iff _ (join_adj_inl_inl H a a').symm
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr _, .inr _ => isFalse id

/-- The bipartite graph of a relation `R ⊆ α × β`. -/
def bip (R : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | .inl a, .inr b => R a b
    | .inr b, .inl a => R a b
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> simp_all⟩
  loopless := ⟨by rintro (a | b) h <;> simp_all⟩

@[simp] lemma bip_adj_inl_inr (R : α → β → Prop) (a : α) (b : β) :
    (bip R).Adj (.inl a) (.inr b) ↔ R a b := Iff.rfl
@[simp] lemma bip_adj_inr_inl (R : α → β → Prop) (a : α) (b : β) :
    (bip R).Adj (.inr b) (.inl a) ↔ R a b := Iff.rfl
@[simp] lemma bip_adj_inl_inl (R : α → β → Prop) (a a' : α) :
    ¬ (bip R).Adj (.inl a) (.inl a') := id
@[simp] lemma bip_adj_inr_inr (R : α → β → Prop) (b b' : β) :
    ¬ (bip R).Adj (.inr b) (.inr b') := id

instance decRelBip (R : α → β → Prop) [∀ a b, Decidable (R a b)] : DecidableRel (bip R).Adj
  | .inl a, .inr b => decidable_of_iff _ (bip_adj_inl_inr R a b).symm
  | .inr b, .inl a => decidable_of_iff _ (bip_adj_inr_inl R a b).symm
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

section count

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma two_mul_card_edgeFinset (G : SimpleGraph (α ⊕ β)) [DecidableRel G.Adj] :
    2 * #G.edgeFinset = (∑ a, G.degree (.inl a)) + ∑ b, G.degree (.inr b) := by
  rw [← G.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]

lemma degree_join_inl (H : SimpleGraph α) [DecidableRel H.Adj] (a : α) :
    (join H β).degree (.inl a) = H.degree a + Fintype.card β := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_univ,
    ← card_disjSum]
  congr 1
  ext (x | y) <;> simp

lemma degree_join_inr (H : SimpleGraph α) [DecidableRel H.Adj] (b : β) :
    (join H β).degree (.inr b) = Fintype.card α := by
  rw [← card_neighborFinset_eq_degree, ← card_univ, ← add_zero #univ, ← card_empty (α := β),
    ← card_disjSum]
  congr 1
  ext (x | y) <;> simp

/-- `K_{α,β}` plus `H` inside `α` has `|α||β| + e(H)` edges. -/
theorem card_edgeFinset_join (H : SimpleGraph α) [DecidableRel H.Adj] :
    #(join H β).edgeFinset = Fintype.card α * Fintype.card β + #H.edgeFinset := by
  have h := two_mul_card_edgeFinset (join H β)
  simp only [degree_join_inl, degree_join_inr, sum_add_distrib, H.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, smul_eq_mul] at h
  rw [mul_comm (Fintype.card β)] at h
  omega

lemma degree_bip_inl (R : α → β → Prop) [∀ a b, Decidable (R a b)] (a : α) :
    (bip R).degree (.inl a) = #{b | R a b} := by
  rw [← card_neighborFinset_eq_degree, ← zero_add #{b | R a b}, ← card_empty (α := α),
    ← card_disjSum]
  congr 1
  ext (x | y) <;> simp

lemma degree_bip_inr (R : α → β → Prop) [∀ a b, Decidable (R a b)] (b : β) :
    (bip R).degree (.inr b) = #{a | R a b} := by
  rw [← card_neighborFinset_eq_degree, ← add_zero #{a | R a b}, ← card_empty (α := β),
    ← card_disjSum]
  congr 1
  ext (x | y) <;> simp

/-- The bipartite graph of `R` has `|R|` edges. -/
theorem card_edgeFinset_bip (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    #(bip R).edgeFinset = ∑ a, #{b | R a b} := by
  have h := two_mul_card_edgeFinset (bip R)
  simp only [degree_bip_inl, degree_bip_inr, card_filter] at h
  rw [sum_comm (f := fun b a => if R a b then 1 else 0)] at h
  simp only [card_filter]
  omega

/-- A bipartite graph has no triangle. -/
theorem cliqueFree_three_bip (R : α → β → Prop) : (bip R).CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> simp_all

lemma toFinset_injective : Function.Injective (Sym2.toFinset : Sym2 α → Finset α) := by
  intro e f h
  induction e using Sym2.ind with | _ x y => ?_
  induction f using Sym2.ind with | _ u v => ?_
  rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
  have hx : x ∈ ({u, v} : Finset α) := h ▸ by simp
  have hy : y ∈ ({u, v} : Finset α) := h ▸ by simp
  have hu : u ∈ ({x, y} : Finset α) := h.symm ▸ by simp
  have hv : v ∈ ({x, y} : Finset α) := h.symm ▸ by simp
  simp only [mem_insert, mem_singleton] at hx hy hu hv
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [Sym2.eq_swap]

/-- The 2-cliques of `H` are its edges. -/
theorem card_cliqueFinset_two (H : SimpleGraph α) [DecidableRel H.Adj] :
    #(H.cliqueFinset 2) = #H.edgeFinset := by
  rw [← card_image_of_injective _ toFinset_injective]
  congr 1
  ext s
  simp only [SimpleGraph.mem_cliqueFinset_iff, mem_image, SimpleGraph.mem_edgeFinset]
  constructor
  · intro hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hs.card_eq
    have h := hs.isClique
    rw [coe_pair, isClique_pair] at h
    exact ⟨s(x, y), h hxy, Sym2.toFinset_mk_eq⟩
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ x y => ?_
    rw [Sym2.toFinset_mk_eq]
    exact (isNClique_iff _).2 ⟨by rw [coe_pair, isClique_pair]; exact fun _ => he,
      card_pair he.ne⟩

/-- The triangles of `K_{α,β}` plus a triangle-free `H` inside `α`: an edge of `H` and a vertex
of `β`. -/
theorem cliqueFinset_three_join (H : SimpleGraph α) [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    (join H β).cliqueFinset 3 =
      (H.cliqueFinset 2 ×ˢ (univ : Finset β)).image fun p => p.1.disjSum {p.2} := by
  ext t
  simp only [mem_cliqueFinset_iff, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · intro ht
    have hL : H.IsClique (t.toLeft : Set α) := by
      intro a ha a' ha' hne
      have := ht.isClique (mem_toLeft.1 ha) (mem_toLeft.1 ha') (by simpa using hne)
      simpa using this
    have hR : #t.toRight ≤ 1 := by
      refine card_le_one.2 fun b hb b' hb' => ?_
      by_contra hne
      exact (join_adj_inr_inr H b b')
        (ht.isClique (mem_toRight.1 hb) (mem_toRight.1 hb') (by simpa using hne))
    have hL2 : #t.toLeft ≤ 2 := by
      by_contra h3
      obtain ⟨u, hu, hu3⟩ := exists_subset_card_eq (s := t.toLeft) (n := 3) (by omega)
      exact hH u ⟨hL.subset (by simpa using hu), hu3⟩
    have hsum := card_toLeft_add_card_toRight (u := t)
    rw [ht.card_eq] at hsum
    obtain ⟨b, hb⟩ := card_eq_one.1 (show #t.toRight = 1 by omega)
    refine ⟨t.toLeft, b, ⟨hL, by omega⟩, ?_⟩
    rw [← hb, toLeft_disjSum_toRight]
  · rintro ⟨s, b, hs, rfl⟩
    refine ⟨?_, by rw [card_disjSum, hs.card_eq, card_singleton]⟩
    rintro (x | x) hx (y | y) hy hne
    · simp only [mem_coe, inl_mem_disjSum] at hx hy
      exact (join_adj_inl_inl H x y).2 (hs.isClique hx hy (by simpa using hne))
    · exact join_adj_inl_inr H x y
    · exact join_adj_inr_inl H y x
    · simp only [mem_coe, inr_mem_disjSum, mem_singleton] at hx hy
      exact absurd (by rw [hx, hy]) hne

/-- `K_{α,β}` plus a triangle-free `H` inside `α` has exactly `e(H)·|β|` triangles. -/
theorem card_cliqueFinset_three_join (H : SimpleGraph α) [DecidableRel H.Adj]
    (hH : H.CliqueFree 3) :
    #((join H β).cliqueFinset 3) = #H.edgeFinset * Fintype.card β := by
  rw [cliqueFinset_three_join H hH, card_image_of_injective, card_product, card_univ,
    card_cliqueFinset_two]
  rintro ⟨s, b⟩ ⟨s', b'⟩ h
  have h1 := congrArg toLeft h
  have h2 := congrArg toRight h
  simp only [toLeft_disjSum, toRight_disjSum, singleton_inj] at h1 h2
  rw [h1, h2]

end count

/-- Transport along a bijection of vertex types keeps edge and triangle counts. -/
theorem exists_transport {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph W) [DecidableRel G.Adj] (e : W ≃ V) :
    ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
      #G'.edgeFinset = #G.edgeFinset ∧ #(G'.cliqueFinset 3) = #(G.cliqueFinset 3) := by
  classical
  refine ⟨G.map e.toEmbedding, inferInstance, ?_, ?_⟩
  · exact (Iso.map e G).card_edgeFinset_eq.symm
  · rw [cliqueFinset_map _ _ (by norm_num), card_map]

lemma sq_div_four_eq (n : ℕ) : n ^ 2 / 4 = (n + 1) / 2 * (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num),
      show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
  · rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      show (k + 1) * k = k * k + k by ring]
    omega

lemma card_filter_isLeft (p q : ℕ) : #{x : Fin p ⊕ Fin q | x.isLeft = true} = p := by
  rw [card_filter, Fintype.sum_sum_type]
  simp

/-- **Erdős's `q⌊n/2⌋` is attained**: for `q ≤ ⌈n/2⌉ - 1`, `K_{⌈n/2⌉,⌊n/2⌋}` plus a star with `q`
edges inside the larger part has `⌊n²/4⌋ + q` edges and exactly `q⌊n/2⌋` triangles. -/
theorem exists_card_edgeFinset_eq_add {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (hq : q + 1 ≤ (Fintype.card V + 1) / 2) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = Fintype.card V ^ 2 / 4 + q ∧
        #(G.cliqueFinset 3) = q * (Fintype.card V / 2) := by
  set n := Fintype.card V with hn
  let H := bip fun (_ : Fin 1) (x : Fin q ⊕ Fin ((n + 1) / 2 - 1 - q)) => x.isLeft = true
  have hH : #H.edgeFinset = q := by
    simp [H, card_edgeFinset_bip, card_filter_isLeft]
  have hW : Fintype.card ((Fin 1 ⊕ (Fin q ⊕ Fin ((n + 1) / 2 - 1 - q))) ⊕ Fin (n / 2)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨G, _, hE, hT⟩ := exists_transport (join H (Fin (n / 2)))
    (Fintype.equivOfCardEq (hW.trans hn))
  refine ⟨G, inferInstance, ?_, ?_⟩
  · rw [hE, card_edgeFinset_join, hH, sq_div_four_eq]
    simp only [Fintype.card_sum, Fintype.card_fin]
    congr 2
    omega
  · rw [hT, card_cliqueFinset_three_join H (cliqueFree_three_bip _), hH, Fintype.card_fin]

/-- The hypothesis `q < ⌊n/2⌋` in Erdős's `q⌊n/2⌋` bound cannot be weakened to `q ≤ ⌊n/2⌋`: for
`n = 2r ≥ 6`, `K_{r+1,r-1}` plus a triangle-free graph with `r + 1` edges inside the larger part has
`⌊n²/4⌋ + r` edges and `r² - 1 < r⌊n/2⌋` triangles. -/
theorem exists_lt_of_eq_half {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (hr : 3 ≤ r)
    (hV : Fintype.card V = 2 * r) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = Fintype.card V ^ 2 / 4 + r ∧
        #(G.cliqueFinset 3) < r * (Fintype.card V / 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  let H := bip fun (i : Fin 2) (x : Fin 2 ⊕ Fin s) => i = 0 ∨ x.isLeft = true
  have hH : #H.edgeFinset = s + 4 := by
    simp [H, card_edgeFinset_bip, Fin.sum_univ_two, card_filter_isLeft]
    omega
  have hW : Fintype.card ((Fin 2 ⊕ (Fin 2 ⊕ Fin s)) ⊕ Fin (s + 2)) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_fin, hV]
    omega
  obtain ⟨G, _, hE, hT⟩ := exists_transport (join H (Fin (s + 2))) (Fintype.equivOfCardEq hW)
  have h4 : Fintype.card V ^ 2 / 4 = (s + 3) * (s + 3) := by
    rw [hV, show (2 * (s + 3)) ^ 2 = 4 * ((s + 3) * (s + 3)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have h2 : Fintype.card V / 2 = s + 3 := by omega
  refine ⟨G, inferInstance, ?_, ?_⟩
  · rw [hE, card_edgeFinset_join, hH, h4]
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  · rw [hT, card_cliqueFinset_three_join H (cliqueFree_three_bip _), hH, Fintype.card_fin, h2]
    rw [show (s + 3) * (s + 3) = (s + 4) * (s + 2) + 1 by ring]
    omega

end GraphClassics.RademacherSharp

namespace GraphClassics.Rademacher

open Finset SimpleGraph

/-- **Rademacher's bound is attained**: for `n ≥ 3`, `K_{⌈n/2⌉,⌊n/2⌋}` plus one edge inside the
larger part has `⌊n²/4⌋ + 1` edges and exactly `⌊n/2⌋` triangles. -/
theorem card_cliqueFinset_three_attained {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = Fintype.card V ^ 2 / 4 + 1 ∧
        #(G.cliqueFinset 3) = Fintype.card V / 2 := by
  obtain ⟨G, i, hE, hT⟩ := RademacherSharp.exists_card_edgeFinset_eq_add (V := V) 1 (by omega)
  exact ⟨G, i, hE, by rw [hT, one_mul]⟩

/-- **Rademacher's theorem is sharp**: for `n ≥ 3`, the least number of triangles in a graph on
`n` vertices with at least `⌊n²/4⌋ + 1` edges is exactly `⌊n/2⌋`. -/
theorem isLeast_card_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    IsLeast {t | ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      Fintype.card V ^ 2 / 4 + 1 ≤ #G.edgeFinset ∧ #(G.cliqueFinset 3) = t}
      (Fintype.card V / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨G, i, hE, hT⟩ := card_cliqueFinset_three_attained (V := V) hn
    exact ⟨G, i, hE.ge, hT⟩
  · rintro t ⟨G, _, hE, rfl⟩
    exact card_cliqueFinset_three G hE

end GraphClassics.Rademacher
