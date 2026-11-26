import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Berge's augmenting path theorem

An *augmenting path* for a matching `M` (`GraphClassics.Berge.IsAugmentingPath`) is a path of
positive length whose two ends are not covered by `M` and whose `i`-th edge is an edge of `M`
exactly when `i` is odd.

`SimpleGraph.Subgraph.IsMatching.forall_ncard_verts_le_iff` (Berge 1957): a matching of a finite
graph covers the largest possible number of vertices exactly when it has no augmenting path.

## Proof

If `p` is augmenting, toggling the edges of `p` gives a matching covering the ends of `p` as
well. Conversely, let `M'` cover more vertices than `M`, and let `H` be the graph of edges in
exactly one of `M`, `M'`. Every vertex has at most one `H`-edge of each kind. The vertices `X`
with only an `M'`-kind `H`-edge outnumber the vertices `Y` with only an `M`-kind one. An `H`-path
from a vertex of `X` alternates between the kinds, so if it ends at another vertex of `X` it is
augmenting for `M`. Otherwise each `X`-vertex is alone in its `H`-component, and the handshake
lemma in that component puts a `Y`-vertex there too, so `|X| ≤ |Y|`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Berge

open Finset SimpleGraph Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `p` is an augmenting path for `M`: a path of positive length from a vertex not covered by
`M` to another such vertex, whose `i`-th edge is an edge of `M` exactly when `i` is odd. -/
def IsAugmentingPath (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ∉ M.verts ∧ v ∉ M.verts ∧ 0 < p.length ∧
    ∀ i < p.length, (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1)

section Hard

variable {M M' : G.Subgraph}

/-- The graph of edges in exactly one of `M` and `M'`. -/
def symmGraph (M M' : G.Subgraph) : SimpleGraph V where
  Adj a b := (M'.Adj a b ∧ ¬ M.Adj a b) ∨ (M.Adj a b ∧ ¬ M'.Adj a b)
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, fun h => h2 h.symm⟩
    · exact Or.inr ⟨h1.symm, fun h => h2 h.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (M'.adj_sub h1).ne rfl
    · exact (M.adj_sub h1).ne rfl⟩

lemma symmGraph_le : symmGraph M M' ≤ G := by
  intro a b h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact M'.adj_sub h1
  · exact M.adj_sub h1

/-- `a` has an `M'`-edge that is not an `M`-edge. -/
def HasA (M M' : G.Subgraph) (a : V) : Prop := ∃ w, M'.Adj a w ∧ ¬ M.Adj a w

/-- `a` has an `M`-edge that is not an `M'`-edge. -/
def HasB (M M' : G.Subgraph) (a : V) : Prop := ∃ w, M.Adj a w ∧ ¬ M'.Adj a w

/-- The degree of `a` in `symmGraph M M'` counts its `A`-edge and its `B`-edge. -/
lemma odd_degree_iff (hM : M.IsMatching)
    (hM' : M'.IsMatching) (a : V) :
    Odd ((symmGraph M M').degree a) ↔
      (HasA M M' a ∧ ¬ HasB M M' a) ∨ (HasB M M' a ∧ ¬ HasA M M' a) := by
  set FA := univ.filter (fun w => M'.Adj a w ∧ ¬ M.Adj a w) with hFA
  set FB := univ.filter (fun w => M.Adj a w ∧ ¬ M'.Adj a w) with hFB
  have hsplit : (symmGraph M M').neighborFinset a = FA ∪ FB := by
    ext w
    rw [mem_neighborFinset, mem_union, hFA, hFB, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rfl
  have hdisj : Disjoint FA FB := by
    rw [hFA, hFB, disjoint_filter]
    intro w _ h1 h2
    exact h1.2 h2.1
  rw [← card_neighborFinset_eq_degree, hsplit, card_union_of_disjoint hdisj]
  have hA : #FA ≤ 1 := by
    rw [card_le_one]
    intro b hb c hc
    rw [hFA, mem_filter] at hb hc
    exact hM'.eq_of_adj_left hb.2.1 hc.2.1
  have hB : #FB ≤ 1 := by
    rw [card_le_one]
    intro b hb c hc
    rw [hFB, mem_filter] at hb hc
    exact hM.eq_of_adj_left hb.2.1 hc.2.1
  have hA0 : #FA = 0 ↔ ¬ HasA M M' a := by
    rw [card_eq_zero, hFA, filter_eq_empty_iff]
    simp [HasA]
  have hB0 : #FB = 0 ↔ ¬ HasB M M' a := by
    rw [card_eq_zero, hFB, filter_eq_empty_iff]
    simp [HasB]
  rw [Nat.odd_iff]
  by_cases ha : HasA M M' a <;> by_cases hb : HasB M M' a
  · have h1 := hA0.not.2 (not_not.2 ha)
    have h2 := hB0.not.2 (not_not.2 hb)
    simp only [ha, hb, not_true_eq_false, and_false, or_self, iff_false]
    omega
  · have h1 := hA0.not.2 (not_not.2 ha)
    have h2 := hB0.2 hb
    simp only [ha, hb, not_false_eq_true, and_self, true_or, iff_true]
    omega
  · have h1 := hA0.2 ha
    have h2 := hB0.not.2 (not_not.2 hb)
    simp only [ha, hb, not_false_eq_true, and_self, or_true, iff_true]
    omega
  · have h1 := hA0.2 ha
    have h2 := hB0.2 hb
    simp only [ha, hb, false_and, or_self, iff_false]
    omega

lemma ncard_verts_eq (N : G.Subgraph) : N.verts.ncard = #(univ.filter fun a => a ∈ N.verts) := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext a
  simp

/-- More vertices covered by `M'` means more `A`-only vertices than `B`-only vertices. -/
lemma card_lt (hM : M.IsMatching) (hM' : M'.IsMatching)
    (hlt : M.verts.ncard < M'.verts.ncard) :
    #(univ.filter fun a => HasB M M' a ∧ ¬ HasA M M' a) <
      #(univ.filter fun a => HasA M M' a ∧ ¬ HasB M M' a) := by
  let Cm : V → Prop := fun a => ∃ w, M.Adj a w ∧ M'.Adj a w
  have h1 : (univ.filter fun a => a ∈ M'.verts) =
      (univ.filter fun a => HasA M M' a) ∪ (univ.filter fun a => Cm a) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro ha
      obtain ⟨w, hw, -⟩ := hM' ha
      by_cases hMw : M.Adj a w
      · exact Or.inr ⟨w, hMw, hw⟩
      · exact Or.inl ⟨w, hw, hMw⟩
    · rintro (⟨w, hw, -⟩ | ⟨w, -, hw⟩) <;> exact M'.edge_vert hw
  have h1d : Disjoint (univ.filter fun a => HasA M M' a) (univ.filter fun a => Cm a) := by
    rw [disjoint_filter]
    rintro a - ⟨w, hw, hnw⟩ ⟨w', hw', hw''⟩
    exact hnw (hM'.eq_of_adj_left hw'' hw ▸ hw')
  have h2 : (univ.filter fun a => a ∈ M.verts) =
      (univ.filter fun a => HasB M M' a) ∪ (univ.filter fun a => Cm a) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro ha
      obtain ⟨w, hw, -⟩ := hM ha
      by_cases hMw : M'.Adj a w
      · exact Or.inr ⟨w, hw, hMw⟩
      · exact Or.inl ⟨w, hw, hMw⟩
    · rintro (⟨w, hw, -⟩ | ⟨w, hw, -⟩) <;> exact M.edge_vert hw
  have h2d : Disjoint (univ.filter fun a => HasB M M' a) (univ.filter fun a => Cm a) := by
    rw [disjoint_filter]
    rintro a - ⟨w, hw, hnw⟩ ⟨w', hw', hw''⟩
    exact hnw (hM.eq_of_adj_left hw' hw ▸ hw'')
  rw [ncard_verts_eq, ncard_verts_eq, h1, h2, card_union_of_disjoint h1d,
    card_union_of_disjoint h2d] at hlt
  have hA := card_filter_add_card_filter_not (s := univ.filter fun a => HasA M M' a)
    (fun a => HasB M M' a)
  have hB := card_filter_add_card_filter_not (s := univ.filter fun a => HasB M M' a)
    (fun a => HasA M M' a)
  simp only [filter_filter] at hA hB
  have hAB : #(univ.filter fun a => HasA M M' a ∧ HasB M M' a) =
      #(univ.filter fun a => HasB M M' a ∧ HasA M M' a) := by
    congr 1
    ext a
    simp [and_comm]
  omega

/-- A vertex with only an `A`-edge is not covered by `M`. -/
lemma not_mem_verts (hM : M.IsMatching) (hM' : M'.IsMatching) {a : V}
    (ha : HasA M M' a ∧ ¬ HasB M M' a) : a ∉ M.verts := by
  intro hv
  obtain ⟨w, hw, -⟩ := hM hv
  obtain ⟨w', hw', hnw'⟩ := ha.1
  have : M'.Adj a w := by
    by_contra h
    exact ha.2 ⟨w, hw, h⟩
  exact hnw' (hM'.eq_of_adj_left this hw' ▸ hw)

/-- An `H`-path from a vertex without a `B`-edge alternates: its `i`-th edge is an `M`-edge
exactly when `i` is odd. -/
lemma alternates (hM : M.IsMatching) (hM' : M'.IsMatching) {x y : V}
    (p : (symmGraph M M').Walk x y) (hp : p.IsPath) (hx : ¬ HasB M M' x) :
    ∀ i < p.length, (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1) := by
  intro i
  induction i with
  | zero =>
    intro h0
    have hadj := p.adj_getVert_succ h0
    rw [Walk.getVert_zero] at hadj ⊢
    simp only [Nat.zero_mod, zero_ne_one, iff_false]
    intro hMa
    rcases hadj with ⟨-, hn⟩ | ⟨hm, hn'⟩
    · exact hn hMa
    · exact hx ⟨_, hm, hn'⟩
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    have hab : p.getVert i ≠ p.getVert (i + 1 + 1) := by
      intro h
      have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h
      omega
    have hwa : (symmGraph M M').Adj (p.getVert i) (p.getVert (i + 1)) :=
      p.adj_getVert_succ (by omega)
    have hwb : (symmGraph M M').Adj (p.getVert (i + 1)) (p.getVert (i + 1 + 1)) :=
      p.adj_getVert_succ hi
    by_cases hMaw : M.Adj (p.getVert i) (p.getVert (i + 1))
    · have hi1 : i % 2 = 1 := ih.1 hMaw
      have : ¬ (i + 1) % 2 = 1 := by omega
      simp only [this, iff_false]
      intro hMwb
      exact hab (hM.eq_of_adj_left hMaw.symm hMwb)
    · have hi1 : ¬ i % 2 = 1 := fun h => hMaw (ih.2 h)
      have : (i + 1) % 2 = 1 := by omega
      simp only [this, iff_true]
      by_contra hn
      have h1 : M'.Adj (p.getVert i) (p.getVert (i + 1)) := by
        rcases hwa with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact (hMaw h).elim
      have h2 : M'.Adj (p.getVert (i + 1)) (p.getVert (i + 1 + 1)) := by
        rcases hwb with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact (hn h).elim
      exact hab (hM'.eq_of_adj_left h1.symm h2)

/-- **Berge, the hard direction.** If some matching covers more vertices than `M`, then `M` has
an augmenting path. -/
lemma exists_isAugmentingPath (hM : M.IsMatching) (hM' : M'.IsMatching)
    (hlt : M.verts.ncard < M'.verts.ncard) :
    ∃ (u v : V) (p : G.Walk u v), IsAugmentingPath M p := by
  by_contra hno
  push Not at hno
  set H := symmGraph M M' with hH
  set X := univ.filter fun a => HasA M M' a ∧ ¬ HasB M M' a with hX
  set Y := univ.filter fun a => HasB M M' a ∧ ¬ HasA M M' a with hY
  have hmemX : ∀ a, a ∈ X ↔ HasA M M' a ∧ ¬ HasB M M' a := fun a => by simp [hX]
  have hmemY : ∀ a, a ∈ Y ↔ HasB M M' a ∧ ¬ HasA M M' a := fun a => by simp [hY]
  -- two vertices of `X` in one `H`-component would be the ends of an augmenting path
  have hsame : ∀ x₁ ∈ X, ∀ x₂ ∈ X, H.Reachable x₁ x₂ → x₁ = x₂ := by
    intro x₁ h₁ x₂ h₂ hr
    by_contra hne
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have halt := alternates hM hM' p hp ((hmemX x₁).1 h₁).2
    refine hno x₁ x₂ (p.mapLe symmGraph_le) ⟨hp.mapLe _, not_mem_verts hM hM' ((hmemX x₁).1 h₁),
      not_mem_verts hM hM' ((hmemX x₂).1 h₂), ?_, ?_⟩
    · rw [Walk.length_mapLe]
      rcases Nat.eq_zero_or_pos p.length with h | h
      · exact (hne (Walk.eq_of_length_eq_zero h)).elim
      · exact h
    · intro i hi
      rw [Walk.length_mapLe] at hi
      simp only [Walk.mapLe, Walk.getVert_map, Hom.ofLE_apply]
      exact halt i hi
  -- the component of a vertex of `X` contains a vertex of `Y`
  have hreachY : ∀ x ∈ X, ∃ y ∈ Y, H.Reachable x y := by
    intro x hx
    by_contra hnone
    push Not at hnone
    let K : SimpleGraph V :=
      { Adj := fun a b => H.Adj a b ∧ H.Reachable x a
        symm := ⟨fun a b h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
        loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩ }
    have hdeg : ∀ v, Odd (K.degree v) ↔ H.Reachable x v ∧ Odd (H.degree v) := by
      intro v
      by_cases hr : H.Reachable x v
      · have : K.neighborFinset v = H.neighborFinset v := by
          ext w
          simp only [mem_neighborFinset]
          exact ⟨fun h => h.1, fun h => ⟨h, hr⟩⟩
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, this]
        simp [hr]
      · have : K.neighborFinset v = ∅ := by
          ext w
          simp only [mem_neighborFinset, notMem_empty, iff_false]
          exact fun h => hr h.2
        rw [← card_neighborFinset_eq_degree, this]
        simp [hr]
    have heven := K.even_card_odd_degree_vertices
    have hset : (univ.filter fun v => Odd (K.degree v)) = {x} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [hdeg, odd_degree_iff hM hM']
      constructor
      · rintro ⟨hr, h | h⟩
        · exact (hsame x hx v ((hmemX v).2 h) hr).symm
        · exact (hnone v ((hmemY v).2 h) hr).elim
      · rintro rfl
        exact ⟨Reachable.refl _, Or.inl ((hmemX v).1 hx)⟩
    rw [hset, card_singleton] at heven
    exact Nat.not_even_one heven
  choose! f hf using hreachY
  have hcard : #X ≤ #Y := by
    refine card_le_card_of_injOn f (fun x hx => (hf x hx).1) ?_
    intro x₁ h₁ x₂ h₂ heq
    exact hsame x₁ h₁ x₂ h₂ ((hf x₁ h₁).2.trans (heq ▸ (hf x₂ h₂).2).symm)
  have h2 : #Y < #X := by convert card_lt hM hM' hlt
  omega

end Hard

section Easy

variable {M : G.Subgraph} {u v : V} {p : G.Walk u v}

/-- The edges of a path at its `i`-th vertex. -/
lemma mem_edges_iff (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) (b : V) :
    s(p.getVert i, b) ∈ p.edges ↔
      (0 < i ∧ b = p.getVert (i - 1)) ∨ (i < p.length ∧ b = p.getVert (i + 1)) := by
  rw [Walk.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨j, hj, he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h1
      subst this
      exact Or.inr ⟨hj, h2.symm⟩
    · have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h2
      subst this
      exact Or.inl ⟨by omega, by simpa using h1.symm⟩
  · rintro (⟨h0, rfl⟩ | ⟨hl, rfl⟩)
    · refine ⟨i - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel h0, Sym2.eq_swap]
    · exact ⟨i, hl, rfl⟩

/-- Toggle the edges of `p` in `M`. -/
def toggle (M : G.Subgraph) (p : G.Walk u v) : G.Subgraph where
  verts := {a | ∃ b, (M.Adj a b ∧ s(a, b) ∉ p.edges) ∨ (¬ M.Adj a b ∧ s(a, b) ∈ p.edges)}
  Adj a b := (M.Adj a b ∧ s(a, b) ∉ p.edges) ∨ (¬ M.Adj a b ∧ s(a, b) ∈ p.edges)
  adj_sub h := h.elim (fun h => M.adj_sub h.1) (fun h => p.adj_of_mem_edges h.2)
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun a b h => by
    rw [Sym2.eq_swap]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2⟩
    · exact Or.inr ⟨fun h => h1 h.symm, h2⟩⟩

variable (hM : M.IsMatching) (hp : IsAugmentingPath M p)
include hM hp

/-- The `M`-status of the edge back from the `i`-th vertex. -/
lemma adj_prev_iff {i : ℕ} (h0 : 0 < i) (hi : i ≤ p.length) :
    M.Adj (p.getVert i) (p.getVert (i - 1)) ↔ (i - 1) % 2 = 1 := by
  have := hp.2.2.2.2 (i - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at this
  exact ⟨fun h => this.1 h.symm, fun h => (this.2 h).symm⟩

lemma last_even : (p.length - 1) % 2 = 0 := by
  have := hp.2.2.2.2 (p.length - 1) (by have := hp.2.2.2.1; omega)
  rw [Nat.sub_add_cancel hp.2.2.2.1, Walk.getVert_length] at this
  by_contra h
  exact hp.2.2.1 (M.edge_vert (this.2 (by omega)).symm)

/-- On the path, every `M`-edge is an edge of the path. -/
lemma mem_edges_of_adj {i : ℕ} (hi : i ≤ p.length) {b : V} (hb : M.Adj (p.getVert i) b) :
    s(p.getVert i, b) ∈ p.edges := by
  rw [mem_edges_iff hp.1 hi]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [Walk.getVert_zero] at hb
    exact (hp.2.1 (M.edge_vert hb)).elim
  rcases hi.lt_or_eq with hl | rfl
  · by_cases hpar : i % 2 = 1
    · exact Or.inr ⟨hl, hM.eq_of_adj_left hb ((hp.2.2.2.2 i hl).2 hpar)⟩
    · exact Or.inl ⟨h0, hM.eq_of_adj_left hb ((adj_prev_iff hM hp h0 hi).2 (by omega))⟩
  · rw [Walk.getVert_length] at hb
    exact (hp.2.2.1 (M.edge_vert hb)).elim

lemma toggle_adj_of_mem {i : ℕ} (hi : i ≤ p.length) (b : V) :
    (toggle M p).Adj (p.getVert i) b ↔
      s(p.getVert i, b) ∈ p.edges ∧ ¬ M.Adj (p.getVert i) b := by
  show (_ ∨ _) ↔ _
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (h2 (mem_edges_of_adj hM hp hi h1)).elim
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨h2, h1⟩

lemma toggle_adj_of_not_mem {a : V} (ha : a ∉ p.support) (b : V) :
    (toggle M p).Adj a b ↔ M.Adj a b := by
  have hne : s(a, b) ∉ p.edges := fun h => ha (p.fst_mem_support_of_mem_edges h)
  show (_ ∨ _) ↔ _
  simp [hne]

lemma toggle_isMatching : (toggle M p).IsMatching := by
  have huniq : ∀ a b₁ b₂, (toggle M p).Adj a b₁ → (toggle M p).Adj a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ h₁ h₂
    by_cases ha : a ∈ p.support
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 ha
      rw [toggle_adj_of_mem hM hp hi] at h₁ h₂
      have e₁ := (mem_edges_iff hp.1 hi b₁).1 h₁.1
      have e₂ := (mem_edges_iff hp.1 hi b₂).1 h₂.1
      rcases e₁ with ⟨h0, rfl⟩ | ⟨hl, rfl⟩ <;> rcases e₂ with ⟨h0', rfl⟩ | ⟨hl', rfl⟩
      · rfl
      · have := (adj_prev_iff hM hp h0 hi).not.1 h₁.2
        have := (hp.2.2.2.2 i hl').not.1 h₂.2
        omega
      · have := (adj_prev_iff hM hp h0' hi).not.1 h₂.2
        have := (hp.2.2.2.2 i hl).not.1 h₁.2
        omega
      · rfl
    · rw [toggle_adj_of_not_mem hM hp ha] at h₁ h₂
      exact hM.eq_of_adj_left h₁ h₂
  intro a ⟨b, hb⟩
  exact ⟨b, hb, fun c hc => huniq a c b hc hb⟩

lemma toggle_verts : (toggle M p).verts = insert u (insert v M.verts) := by
  ext a
  simp only [Set.mem_insert_iff]
  by_cases ha : a ∈ p.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 ha
    have hL := hp.2.2.2.1
    have hlast := last_even hM hp
    have hleft : p.getVert i ∈ (toggle M p).verts := by
      by_cases hc : i < p.length ∧ i % 2 = 0
      · refine ⟨p.getVert (i + 1), (toggle_adj_of_mem hM hp hi _).2
          ⟨(mem_edges_iff hp.1 hi _).2 (Or.inr ⟨hc.1, rfl⟩), ?_⟩⟩
        rw [hp.2.2.2.2 i hc.1]
        omega
      · have h0 : 0 < i := by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · exact (hc ⟨hL, rfl⟩).elim
          · exact h
        refine ⟨p.getVert (i - 1), (toggle_adj_of_mem hM hp hi _).2
          ⟨(mem_edges_iff hp.1 hi _).2 (Or.inl ⟨h0, rfl⟩), ?_⟩⟩
        rw [adj_prev_iff hM hp h0 hi]
        rcases hi.lt_or_eq with hl | rfl
        · omega
        · omega
    have hright : p.getVert i = u ∨ p.getVert i = v ∨ p.getVert i ∈ M.verts := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact Or.inl (Walk.getVert_zero p)
      rcases hi.lt_or_eq with hl | rfl
      · right; right
        by_cases hpar : i % 2 = 1
        · exact M.edge_vert ((hp.2.2.2.2 i hl).2 hpar)
        · exact M.edge_vert ((adj_prev_iff hM hp h0 hi).2 (by omega))
      · exact Or.inr (Or.inl (Walk.getVert_length p))
    exact ⟨fun _ => hright, fun _ => hleft⟩
  · have hu : a ≠ u := fun h => ha (h ▸ p.start_mem_support)
    have hv : a ≠ v := fun h => ha (h ▸ p.end_mem_support)
    simp only [hu, hv, false_or]
    constructor
    · rintro ⟨b, hb⟩
      exact M.edge_vert ((toggle_adj_of_not_mem hM hp ha b).1 hb)
    · intro h
      obtain ⟨b, hb, -⟩ := hM h
      exact ⟨b, (toggle_adj_of_not_mem hM hp ha b).2 hb⟩

/-- **Berge, the easy direction.** Toggling an augmenting path gives a matching covering two
more vertices. -/
lemma toggle_ncard : (toggle M p).verts.ncard = M.verts.ncard + 2 := by
  have huv : u ≠ v := by
    intro h
    have h0mem : (0 : ℕ) ∈ {i | i ≤ p.length} := by simp
    have hLmem : p.length ∈ {i | i ≤ p.length} := by simp
    have := hp.1.getVert_injOn h0mem hLmem (by rw [Walk.getVert_zero, Walk.getVert_length, h])
    have := hp.2.2.2.1
    omega
  rw [toggle_verts hM hp, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem hp.2.2.1]
  rintro (h | h)
  · exact huv h
  · exact hp.2.1 h

end Easy

end GraphClassics.Berge

/-- **Berge's theorem** (Berge 1957). A matching `M` of a finite graph covers the largest number
of vertices of any matching exactly when it has no augmenting path
(`GraphClassics.Berge.IsAugmentingPath`). -/
theorem SimpleGraph.Subgraph.IsMatching.forall_ncard_verts_le_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    (∀ M' : G.Subgraph, M'.IsMatching → M'.verts.ncard ≤ M.verts.ncard) ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), GraphClassics.Berge.IsAugmentingPath M p := by
  constructor
  · rintro hmax ⟨u, v, p, hp⟩
    have h1 := hmax _ (GraphClassics.Berge.toggle_isMatching hM hp)
    rw [GraphClassics.Berge.toggle_ncard hM hp] at h1
    omega
  · intro hno M' hM'
    by_contra hlt
    exact hno (GraphClassics.Berge.exists_isAugmentingPath hM hM' (not_le.1 hlt))
