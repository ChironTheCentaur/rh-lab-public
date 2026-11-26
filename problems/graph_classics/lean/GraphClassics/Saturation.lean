import GraphClassics.Bollobas
import GraphClassics.MatchingEdgesSharp
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Saturation number of cliques

A graph is `K_k`-saturated when it has no `k`-clique but adding any missing edge creates one. A
`K_k`-saturated graph on `n ≥ k ≥ 2` vertices has at least
`(k - 2)(n - k + 2) + C(k - 2, 2) = C(n, 2) - C(n - k + 2, 2)` edges, and a `(k - 2)`-clique joined
to `n - k + 2` independent vertices attains this (Erdős, Hajnal and Moon 1964; stated as Theorem 1
of J. R. Faudree, R. J. Faudree and J. R. Schmitt, "A Survey of Minimum Saturated Graphs",
Electron. J. Combin. DS19, read 2026-10-14).

* `GraphClassics.Saturation.IsCliqueSaturated`: the file's own definition, through Mathlib's
  `CliqueFree` and `edge`.
* `GraphClassics.Saturation.choose_two_le`: `C(n, 2) ≤ e(G) + C(n - k + 2, 2)`, for every `k`.
* `GraphClassics.Saturation.card_edgeFinset_ge`: the lower bound, for `2 ≤ k ≤ n`.
* `GraphClassics.Saturation.split_attains`: the split graph of `GraphClassics.MatchingEdgesSharp`
  attains it. That it is the only extremal graph is not proved here.

## Proof

Bollobás's set-pairs inequality (`card_le_choose_of_disjoint`, which the survey above names as
giving the quantitative part). For each missing edge `uv` pick a `k`-clique `C` of `G + uv`; it
contains `u` and `v`, as `G` has none. Take `A = {u, v}` and `B = V \ C`. If `{u, v} ⊆ C'` for the
clique `C'` of another missing edge `u'v'`, then `uv` is an edge of `G + u'v'` but not of `G`, so
`uv = u'v'`. Hence there are at most `C(2 + (n - k), 2)` missing edges.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Saturation

open Finset SimpleGraph

variable {V : Type*}

/-- `G` is `K_k`-saturated: it has no `k`-clique, and adding any missing edge creates one. -/
def IsCliqueSaturated (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.CliqueFree k ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ edge u v).CliqueFree k

variable [Fintype V] [DecidableEq V]

/-- A `k`-clique of `G ⊔ edge u v` in a `k`-clique-free `G` contains `u` and `v`. -/
lemma mem_of_isNClique_sup_edge {G : SimpleGraph V} {k : ℕ} (hG : G.CliqueFree k) {u v : V}
    {s : Finset V} (hs : (G ⊔ edge u v).IsNClique k s) : u ∈ s ∧ v ∈ s := by
  by_contra h
  apply hG s
  refine ⟨fun x hx y hy hxy => ?_, hs.card_eq⟩
  rcases hs.isClique hx hy hxy with h' | h'
  · exact h'
  · rw [edge_adj] at h'
    rcases h'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨hx, hy⟩ h
    · exact absurd ⟨hy, hx⟩ h

/-- **Erdős–Hajnal–Moon lower bound**, in complement form: a `K_k`-saturated graph on `n` vertices
misses at most `C(n - k + 2, 2)` of the `C(n, 2)` pairs. -/
theorem choose_two_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : IsCliqueSaturated G k) :
    (Fintype.card V).choose 2 ≤ #G.edgeFinset + (Fintype.card V - k + 2).choose 2 := by
  classical
  set I := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  have hI : #I = (Fintype.card V).choose 2 - #G.edgeFinset := by
    rw [card_sdiff_of_subset (edgeFinset_mono le_top), card_edgeFinset_top_eq_card_choose_two]
  have hle : #G.edgeFinset ≤ (Fintype.card V).choose 2 := by
    rw [← card_edgeFinset_top_eq_card_choose_two]
    exact card_le_card (edgeFinset_mono le_top)
  -- the missing pair, as an ordered pair
  have hpair : ∀ e ∈ I, ∃ u v, e = s(u, v) ∧ u ≠ v ∧ ¬ G.Adj u v := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [I, mem_sdiff, mem_edgeFinset, mem_edgeSet, top_adj] at he
      exact ⟨u, v, rfl, he⟩
  have hclique : ∀ e ∈ I, ∃ s : Finset V, ∃ u v, e = s(u, v) ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      (G ⊔ edge u v).IsNClique k s := by
    intro e he
    obtain ⟨u, v, rfl, huv, hn⟩ := hpair e he
    have := hG.2 u v huv hn
    simp only [CliqueFree, not_forall, not_not] at this
    obtain ⟨s, hs⟩ := this
    exact ⟨s, u, v, rfl, huv, hn, hs⟩
  choose! C hC using hclique
  let A : Sym2 V → Finset V := fun e => univ.filter (· ∈ e)
  let B : Sym2 V → Finset V := fun e => univ \ C e
  have hA : ∀ e ∈ I, #(A e) = 2 := by
    intro e he
    obtain ⟨u, v, rfl, huv, -, -⟩ := hC e he
    have : A s(u, v) = {u, v} := by ext x; simp [A]
    rw [this, card_pair huv]
  have hB : ∀ e ∈ I, #(B e) = Fintype.card V - k := by
    intro e he
    obtain ⟨u, v, -, -, -, hs⟩ := hC e he
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hs.card_eq]
  have hdisj : ∀ e ∈ I, Disjoint (A e) (B e) := by
    intro e he
    obtain ⟨u, v, rfl, -, -, hs⟩ := hC e he
    obtain ⟨hu, hv⟩ := mem_of_isNClique_sup_edge hG.1 hs
    rw [Finset.disjoint_left]
    intro x hx hxB
    simp only [A, mem_filter, mem_univ, true_and, Sym2.mem_iff] at hx
    simp only [B, mem_sdiff, mem_univ, true_and] at hxB
    rcases hx with rfl | rfl
    · exact hxB hu
    · exact hxB hv
  have hcross : ∀ e ∈ I, ∀ f ∈ I, e ≠ f → ¬ Disjoint (A e) (B f) := by
    intro e he f hf hef hd
    obtain ⟨u, v, rfl, huv, hn, -⟩ := hC e he
    obtain ⟨u', v', rfl, -, -, hs⟩ := hC f hf
    have hsub : ∀ x, x = u ∨ x = v → x ∈ C s(u', v') := by
      intro x hx
      by_contra hxC
      have hxA : x ∈ A s(u, v) := by
        simp only [A, mem_filter, mem_univ, true_and, Sym2.mem_iff]; exact hx
      have hxB : x ∈ B s(u', v') := by
        simp only [B, mem_sdiff, mem_univ, true_and]; exact hxC
      exact Finset.disjoint_left.mp hd hxA hxB
    rcases hs.isClique (hsub u (Or.inl rfl)) (hsub v (Or.inr rfl)) huv with h | h
    · exact hn h
    · rw [edge_adj] at h
      apply hef
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  have := card_le_choose_of_disjoint A B I 2 (Fintype.card V - k) hA hB hdisj hcross
  rw [add_comm 2] at this
  omega

/-- **Erdős–Hajnal–Moon theorem** (1964), lower bound: a `K_k`-saturated graph on `n ≥ k`
vertices, `k ≥ 2`, has at least `(k - 2)(n - k + 2) + C(k - 2, 2)` edges. -/
theorem card_edgeFinset_ge (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (hG : IsCliqueSaturated G k) :
    (k - 2) * (Fintype.card V - k + 2) + (k - 2).choose 2 ≤ #G.edgeFinset := by
  have h := choose_two_le G hG
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = (k - 2) + m := ⟨Fintype.card V - (k - 2), by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
  rw [hm] at h ⊢
  have e2 : a + 2 - 2 = a := by omega
  rw [e2] at h ⊢
  have e1 : a + m - (a + 2) + 2 = m := by omega
  rw [e1] at h ⊢
  have h1 := MatchingEdges.two_mul_choose_two_add (a + m)
  have h2 := MatchingEdges.two_mul_choose_two_add a
  have h3 := MatchingEdges.two_mul_choose_two_add m
  nlinarith

open MatchingEdgesSharp in
/-- The split graph (an `a`-clique joined to `m` independent vertices) is `K_(a+2)`-saturated. -/
lemma splitGraph_isCliqueSaturated (a m : ℕ) : IsCliqueSaturated (splitGraph a m) (a + 2) := by
  classical
  constructor
  · intro s hs
    have hL : #(s.filter fun x => x.isLeft) ≤ a := by
      calc #(s.filter fun x => x.isLeft) ≤ #((univ : Finset (Fin a)).image Sum.inl) := by
            apply card_le_card
            intro x hx
            simp only [mem_filter] at hx
            obtain ⟨y, rfl⟩ := Sum.isLeft_iff.mp hx.2
            exact mem_image_of_mem _ (mem_univ _)
        _ ≤ a := card_image_le.trans (by simp)
    have hR : #(s.filter fun x => ¬ x.isLeft) ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      simp only [mem_filter] at hx hy
      by_contra hxy
      have := hs.isClique hx.1 hy.1 hxy
      simp only [splitGraph] at this
      rcases this.2 with h | h
      · exact hx.2 h
      · exact hy.2 h
    have := card_filter_add_card_filter_not (s := s) (fun x => x.isLeft)
    rw [hs.card_eq] at this
    omega
  · intro u v huv hn hfree
    have hu : ¬ u.isLeft := fun h => hn ⟨huv, Or.inl h⟩
    have hv : ¬ v.isLeft := fun h => hn ⟨huv, Or.inr h⟩
    set s := (univ : Finset (Fin a)).image Sum.inl ∪ {u, v}
    apply hfree s
    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
    · by_cases h : x.isLeft ∨ y.isLeft
      · exact Or.inl ⟨hxy, h⟩
      · right
        rw [not_or] at h
        simp only [s, coe_union, coe_image, coe_univ, Set.image_univ, coe_insert, coe_singleton,
          Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with ⟨x', rfl⟩ | rfl | rfl
        · exact absurd rfl h.1
        · rcases hy with ⟨y', rfl⟩ | rfl | rfl
          · exact absurd rfl h.2
          · exact absurd rfl hxy
          · exact (edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
        · rcases hy with ⟨y', rfl⟩ | rfl | rfl
          · exact absurd rfl h.2
          · exact (edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hxy⟩
          · exact absurd rfl hxy
    · rw [card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective, card_univ,
        Fintype.card_fin, card_pair huv]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := mem_image.mp hx
      rcases mem_insert.mp hx' with h | h
      · exact hu (h ▸ rfl)
      · exact hv ((mem_singleton.mp h) ▸ rfl)

open MatchingEdgesSharp in
/-- **The Erdős–Hajnal–Moon bound is attained**: for `n = a + m` with `m ≥ 2`, the split graph is
`K_(a+2)`-saturated on `n` vertices with exactly `(k - 2)(n - k + 2) + C(k - 2, 2)` edges,
`k = a + 2`. -/
theorem split_attains (a m : ℕ) (hm : 2 ≤ m) :
    IsCliqueSaturated (splitGraph a m) (a + 2) ∧
      #(splitGraph a m).edgeFinset = (a + 2 - 2) * (Fintype.card (Fin a ⊕ Fin m) - (a + 2) + 2) +
        (a + 2 - 2).choose 2 := by
  refine ⟨splitGraph_isCliqueSaturated a m, ?_⟩
  rw [card_edgeFinset, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have e1 : a + m - (a + 2) + 2 = m := by omega
  have e2 : a + 2 - 2 = a := by omega
  rw [e1, e2, add_comm]

end GraphClassics.Saturation
