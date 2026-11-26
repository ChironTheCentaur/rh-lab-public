import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
# König's theorem

In a finite bipartite graph the largest matching has as many edges as the smallest vertex cover
has vertices (Kőnig 1931, Egerváry 1931).

* `SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_vertexCoverNum`: in any graph, a matching has
  at most `vertexCoverNum` edges (each edge needs its own cover vertex).
* `SimpleGraph.exists_isMatching_encard_edgeSet_eq_vertexCoverNum`: in a finite bipartite graph
  some matching has exactly `vertexCoverNum` edges.

## Proof

Take a smallest vertex cover `C` and split it into `C ∩ p₁` and `C \ p₁`; each part is
independent. For `s` inside one part, the neighbours of `s` outside `C` number at least `|s|`:
otherwise `(C \ s) ∪ (those neighbours)` is a smaller cover. By Hall's theorem
(`Finset.all_card_le_biUnion_card_iff_exists_injective`) each part has an injective choice of a
neighbour outside `C`. The choices for the first part lie in `p₂` and those for the second in `p₁`,
so together they give an injective `φ` on `C` with `c ~ φ c` and `φ c ∉ C`, and the edges
`c φ(c)` form a matching with `|C|` edges.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Konig

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Weak duality: a matching has at most as many edges as any vertex cover has vertices. -/
lemma encard_edgeSet_le_encard_of_isVertexCover {M : G.Subgraph} (hM : M.IsMatching) {c : Set V}
    (hc : G.IsVertexCover c) : M.edgeSet.encard ≤ c.encard := by
  classical
  let f : Sym2 V → V := fun e => if e.out.1 ∈ c then e.out.1 else e.out.2
  have hfe : ∀ e : Sym2 V, f e ∈ e := by
    intro e
    by_cases h : e.out.1 ∈ c
    · simp only [f, if_pos h]; exact Sym2.out_fst_mem e
    · simp only [f, if_neg h]; exact Sym2.out_snd_mem e
  refine Set.encard_le_encard_of_injOn (f := f) (fun e he => ?_) (fun e he e' he' hee' => ?_)
  · have hout : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
    have hadj : G.Adj e.out.1 e.out.2 := by
      have := M.edgeSet_subset he
      rw [hout] at this
      exact this
    by_cases h : e.out.1 ∈ c
    · simp only [f, if_pos h]; exact h
    · simp only [f, if_neg h]; exact (hc hadj).resolve_left h
  · -- both edges contain the vertex `v`, which the matching pairs with a unique partner
    have hv : f e ∈ e := hfe e
    have hv' : f e ∈ e' := hee' ▸ hfe e'
    clear hee'
    generalize f e = v at hv hv'
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hv'
    rw [Subgraph.mem_edgeSet] at he he'
    obtain ⟨x, -, hx⟩ := hM (M.edge_vert he)
    rw [hx w he, hx w' he']

variable [Fintype V] [DecidableEq V]

/-- An injective choice `φ` on `C` of neighbours outside `C` gives a matching with `|C|` edges. -/
lemma exists_isMatching_of_partner (C : Finset V) (φ : V → V) (hinj : Set.InjOn φ C)
    (hφ : ∀ c ∈ C, G.Adj c (φ c) ∧ φ c ∉ C) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = #C := by
  let M : G.Subgraph :=
    { verts := ↑C ∪ φ '' ↑C
      Adj := fun x y => (x ∈ C ∧ y = φ x) ∨ (y ∈ C ∧ x = φ y)
      adj_sub := by
        rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact (hφ x hx).1
        · exact (hφ y hy).1.symm
      edge_vert := by
        rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨y, hy, rfl⟩
      symm := ⟨fun _ _ h => Or.symm h⟩ }
  refine ⟨M, ?_, ?_⟩
  · rintro v (hv | ⟨c, hc, rfl⟩)
    · refine ⟨φ v, Or.inl ⟨hv, rfl⟩, fun w hw => ?_⟩
      rcases hw with ⟨-, rfl⟩ | ⟨hw, rfl⟩
      · rfl
      · exact absurd hv (hφ w hw).2
    · refine ⟨c, Or.inr ⟨hc, rfl⟩, fun w hw => ?_⟩
      rcases hw with ⟨hw, -⟩ | ⟨hw, hwc⟩
      · exact absurd hw (hφ c hc).2
      · exact hinj hw hc hwc.symm
  · have hE : M.edgeSet = (fun c => s(c, φ c)) '' ↑C := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        rw [Subgraph.mem_edgeSet]
        simp only [M, Set.mem_image, mem_coe, Sym2.eq_iff]
        constructor
        · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
          · exact ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨y, hy, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨hc, rfl⟩
          · exact Or.inr ⟨hc, rfl⟩
    have hinj' : Set.InjOn (fun c => s(c, φ c)) ↑C := by
      intro c hc c' hc' h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd (h1 ▸ (mem_coe.mp hc)) (hφ c' hc').2
    rw [hE, hinj'.encard_image, Set.encard_coe_eq_coe_finsetCard]

variable [DecidableRel G.Adj]

/-- Hall's condition for an independent part `X` of a smallest cover `C`: some injective choice
of neighbours lands outside `C`. -/
lemma exists_partner_of_independent (C : Finset V) (hC : G.IsVertexCover ↑C)
    (hmin : ∀ C' : Finset V, G.IsVertexCover ↑C' → #C ≤ #C') (X : Finset V) (hXC : X ⊆ C)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    ∃ f : V → V, Set.InjOn f ↑X ∧ ∀ x ∈ X, G.Adj x (f x) ∧ f x ∉ C := by
  let t : X → Finset V := fun x => (G.neighborFinset x).filter (· ∉ C)
  have hhall : ∀ s : Finset X, #s ≤ #(s.biUnion t) := by
    intro s
    by_contra! hlt
    let S : Finset V := s.map (Function.Embedding.subtype _)
    let N := s.biUnion t
    have hSX : S ⊆ X := by
      intro v hv
      obtain ⟨x, -, rfl⟩ := mem_map.mp hv
      exact x.2
    have hcover : G.IsVertexCover ↑((C \ S) ∪ N) := by
      -- if `v ∈ C` is covered by `v`, then `v ~ w` stays covered
      have key : ∀ v w, G.Adj v w → v ∈ C → v ∈ (C \ S) ∪ N ∨ w ∈ (C \ S) ∪ N := by
        intro v w hvw hv
        by_cases hvS : v ∈ S
        · right
          by_cases hwC : w ∈ C
          · refine mem_union_left _ (mem_sdiff.mpr ⟨hwC, fun hwS => ?_⟩)
            exact hX v (hSX hvS) w (hSX hwS) hvw
          · obtain ⟨x, hx, rfl⟩ := mem_map.mp hvS
            refine mem_union_right _ (mem_biUnion.mpr ⟨x, hx, ?_⟩)
            simp only [t, mem_filter, mem_neighborFinset]
            exact ⟨hvw, hwC⟩
        · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hv, hvS⟩))
      intro v w hvw
      simp only [mem_coe]
      rcases hC hvw with hv | hw
      · exact key v w hvw hv
      · exact (key w v hvw.symm hw).symm
    have hcard : #((C \ S) ∪ N) < #C := by
      have h1 := card_union_le (C \ S) N
      have h2 := card_sdiff_add_card_eq_card (hSX.trans hXC)
      have h3 : #S = #s := card_map _
      have h4 : #S ≤ #C := card_le_card (hSX.trans hXC)
      have h5 : #N < #s := hlt
      omega
    exact absurd (hmin _ hcover) (not_le.mpr hcard)
  obtain ⟨f', hf'inj, hf't⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨fun v => if h : v ∈ X then f' ⟨v, h⟩ else v, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · simp only [mem_coe] at hx hy
    simp only [dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (hf'inj hxy)
  · have := hf't ⟨x, hx⟩
    simp only [t, mem_filter, mem_neighborFinset] at this
    simpa only [dif_pos hx] using this

end GraphClassics.Konig

open GraphClassics.Konig in
/-- **Weak duality**: a matching has at most `vertexCoverNum G` edges. -/
theorem SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_vertexCoverNum {V : Type*}
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ G.vertexCoverNum := by
  obtain ⟨c, hc, hcov⟩ := G.vertexCoverNum_exists
  exact hc ▸ encard_edgeSet_le_encard_of_isVertexCover hM hcov

open GraphClassics.Konig Finset in
/-- **König's theorem**: a finite bipartite graph has a matching with `vertexCoverNum G` edges;
with weak duality, the largest matching and the smallest vertex cover have the same size. -/
theorem SimpleGraph.exists_isMatching_encard_edgeSet_eq_vertexCoverNum {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p₁ p₂ : Set V}
    (hb : G.IsBipartiteWith p₁ p₂) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = G.vertexCoverNum := by
  classical
  -- a smallest vertex cover, as a finset
  let P : ℕ → Prop := fun n => ∃ C : Finset V, G.IsVertexCover ↑C ∧ #C = n
  have hP : ∃ n, P n := ⟨_, univ, by simp, rfl⟩
  obtain ⟨C, hC, hCn⟩ := Nat.find_spec hP
  have hmin : ∀ C' : Finset V, G.IsVertexCover ↑C' → #C ≤ #C' :=
    fun C' hC' => hCn ▸ Nat.find_min' hP ⟨C', hC', rfl⟩
  have hnum : G.vertexCoverNum = #C := by
    refine le_antisymm (by simpa using hC.vertexCoverNum_le) ?_
    obtain ⟨s, hs, hscov⟩ := G.vertexCoverNum_exists
    rw [← hs, ← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hmin _ (by simpa using hscov)
  -- the two independent parts of `C`
  have hind₁ : ∀ x ∈ C.filter (· ∈ p₁), ∀ y ∈ C.filter (· ∈ p₁), ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [mem_filter] at hx hy
    rcases hb.mem_of_adj hxy with ⟨-, h⟩ | ⟨h, -⟩
    · exact hb.disjoint.notMem_of_mem_left hy.2 h
    · exact hb.disjoint.notMem_of_mem_left hx.2 h
  have hind₂ : ∀ x ∈ C.filter (· ∉ p₁), ∀ y ∈ C.filter (· ∉ p₁), ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [mem_filter] at hx hy
    rcases hb.mem_of_adj hxy with ⟨h, -⟩ | ⟨-, h⟩
    · exact hx.2 h
    · exact hy.2 h
  obtain ⟨f₁, hf₁inj, hf₁⟩ :=
    exists_partner_of_independent C hC hmin _ (filter_subset _ _) hind₁
  obtain ⟨f₂, hf₂inj, hf₂⟩ :=
    exists_partner_of_independent C hC hmin _ (filter_subset _ _) hind₂
  -- partners of the first part lie in `p₂`, of the second part in `p₁`
  have hp₂ : ∀ c ∈ C, c ∈ p₁ → f₁ c ∈ p₂ := fun c hc h =>
    hb.mem_of_mem_adj h (hf₁ c (mem_filter.mpr ⟨hc, h⟩)).1
  have hp₁ : ∀ c ∈ C, c ∉ p₁ → f₂ c ∈ p₁ := by
    intro c hc h
    rcases hb.mem_of_adj (hf₂ c (mem_filter.mpr ⟨hc, h⟩)).1 with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd h' h
    · exact h'
  let φ : V → V := fun v => if v ∈ p₁ then f₁ v else f₂ v
  have hφ : ∀ c ∈ C, G.Adj c (φ c) ∧ φ c ∉ C := by
    intro c hc
    by_cases h : c ∈ p₁
    · simpa only [φ, if_pos h] using hf₁ c (mem_filter.mpr ⟨hc, h⟩)
    · simpa only [φ, if_neg h] using hf₂ c (mem_filter.mpr ⟨hc, h⟩)
  have hinj : Set.InjOn φ ↑C := by
    intro x hx y hy hxy
    simp only [mem_coe] at hx hy
    by_cases hx₁ : x ∈ p₁ <;> by_cases hy₁ : y ∈ p₁ <;> simp only [φ, hx₁, hy₁, if_true,
      if_false] at hxy
    · exact hf₁inj (by simp [hx, hx₁]) (by simp [hy, hy₁]) hxy
    · exact absurd (hxy ▸ hp₂ x hx hx₁) (hb.disjoint.notMem_of_mem_left (hp₁ y hy hy₁))
    · exact absurd (hxy ▸ hp₁ x hx hx₁) (hb.disjoint.notMem_of_mem_left · (hp₂ y hy hy₁))
    · exact hf₂inj (by simp [hx, hx₁]) (by simp [hy, hy₁]) hxy
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_of_partner C φ hinj hφ
  exact ⟨M, hM, hMcard.trans hnum.symm⟩
