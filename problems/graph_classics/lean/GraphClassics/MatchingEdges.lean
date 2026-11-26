import GraphClassics.TutteBerge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Sym.Card

/-!
# Edges of a graph with no large matching

A finite graph on `n` vertices in which every matching covers at most `2k` vertices (so no
matching has `k + 1` edges) has at most `max (C(2k + 1, 2)) (C(k, 2) + k (n - k))` edges
(Erdős and Gallai, 1959).

* `GraphClassics.MatchingEdges.card_edgeFinset_le`: the bound.
* `GraphClassics.MatchingEdges.complete_attains`: the complete graph on `2k + 1` vertices attains
  the first term.

## Proof

By the Tutte–Berge formula (`TutteBerge.lean`) some matching `M` and vertex set `u` (`s = |u|`)
satisfy `|V(M)| + odd(G - u) = n + s`, so `G - u` has at least `n + s - 2k` components, hence
`s ≤ k` once `n ≥ 2k + 2`. Edges touching `u` number at most `C(n, 2) - C(n - s, 2)`; edges of
`G - u` lie inside its components, and `c` components on `n - s` vertices carry at most
`C(n - s - c + 1, 2) ≤ C(2(k - s) + 1, 2)` edges. The resulting bound is convex in `s`, so it is
largest at `s = 0` or `s = k`. For `n ≤ 2k + 1` the bound `C(n, 2)` suffices.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.MatchingEdges

open Finset SimpleGraph

lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- Sum of `C(a, 2)` over parts of size at least one. -/
lemma sum_choose_two_le {ι : Type*} (I : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ I, 1 ≤ a i) :
    ∑ i ∈ I, (a i).choose 2 ≤ (∑ i ∈ I, a i - #I + 1).choose 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [sum_insert hj, sum_insert hj, card_insert_of_notMem hj]
    have h1 : 1 ≤ a j := ha j (mem_insert_self _ _)
    have hI : #I ≤ ∑ i ∈ I, a i := by
      calc #I = ∑ _i ∈ I, 1 := by simp
        _ ≤ ∑ i ∈ I, a i := sum_le_sum fun i hi => ha i (mem_insert_of_mem hi)
    have ih' := ih fun i hi => ha i (mem_insert_of_mem hi)
    set S := ∑ i ∈ I, a i
    obtain ⟨x, hx⟩ : ∃ x, a j = x + 1 := ⟨a j - 1, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, S - #I + 1 = y + 1 := ⟨S - #I, rfl⟩
    have e : a j + S - (#I + 1) + 1 = x + y + 1 := by omega
    rw [e, hx]
    rw [hy] at ih'
    have key : (x + 1).choose 2 + (y + 1).choose 2 ≤ (x + y + 1).choose 2 := by
      have h1 := two_mul_choose_two_add (x + 1)
      have h2 := two_mul_choose_two_add (y + 1)
      have h3 := two_mul_choose_two_add (x + y + 1)
      nlinarith
    omega

/-- In any finite graph, the edges number at most `C(|X| - c + 1, 2)` where `c` counts components. -/
lemma card_edgeFinset_le_components {X : Type*} [Fintype X] [DecidableEq X] (K : SimpleGraph X)
    [DecidableRel K.Adj] [Fintype K.ConnectedComponent] :
    #K.edgeFinset ≤ (Fintype.card X - Fintype.card K.ConnectedComponent + 1).choose 2 := by
  classical
  let S : K.ConnectedComponent → Finset X := fun c => univ.filter (K.connectedComponentMk · = c)
  let f : Sym2 X → K.ConnectedComponent := fun e => K.connectedComponentMk (Quot.out e).1
  have hfib : ∀ c, #(K.edgeFinset.filter (f · = c)) ≤ (#(S c)).choose 2 := by
    intro c
    rw [← Sym2.card_image_offDiag]
    apply card_le_card
    intro e he
    simp only [mem_filter, mem_edgeFinset] at he
    obtain ⟨he, hc⟩ := he
    have hc' : K.connectedComponentMk (Quot.out e : X × X).1 = c := hc
    have hout : Quot.mk (Sym2.Rel X) (Quot.out e : X × X) = e := Quot.out_eq e
    generalize (Quot.out e : X × X) = p at hc' hout
    obtain ⟨x, y⟩ := p
    have hxy : K.Adj x y := by subst hout; exact he
    have hx : K.connectedComponentMk x = c := hc'
    have hy : K.connectedComponentMk y = c := by
      rw [← hx]; exact (ConnectedComponent.eq.mpr hxy.reachable).symm
    simp only [mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair, S, mem_filter,
      mem_univ, true_and]
    exact ⟨x, y, ⟨hx, hy, hxy.ne⟩, by subst hout; rfl⟩
  have hsum : #K.edgeFinset ≤ ∑ c, (#(S c)).choose 2 := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_le_sum fun c _ => hfib c
  have hcard : ∑ c, #(S c) = Fintype.card X := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := K.connectedComponentMk) (t := univ)
      (fun _ _ => mem_univ _)]
  have hpos : ∀ c ∈ (univ : Finset K.ConnectedComponent), 1 ≤ #(S c) := by
    intro c _
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact card_pos.mpr ⟨x, by simp only [S, mem_filter, mem_univ, true_and]; rfl⟩
  have := sum_choose_two_le univ (fun c => #(S c)) hpos
  rw [hcard, card_univ] at this
  exact hsum.trans this


/-- The numerical step: the bound is convex in the size `s` of the deleted set. -/
lemma choose_bound_convex {n k s : ℕ} (hs : s ≤ k) (hn : k ≤ n) :
    (2 * (k - s) + 1).choose 2 + (n.choose 2 - (n - s).choose 2) ≤
      max ((2 * k + 1).choose 2) (k.choose 2 + k * (n - k)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = s + t + m := ⟨n - (s + t), by omega⟩
  have e1 : s + t - s = t := by omega
  have e2 : s + t + m - s = t + m := by omega
  have e3 : s + t + m - (s + t) = m := by omega
  rw [e1, e2, e3]
  have hc : (t + m).choose 2 ≤ (s + t + m).choose 2 := Nat.choose_le_choose 2 (by omega)
  obtain ⟨d, hd⟩ : ∃ d, (s + t + m).choose 2 = (t + m).choose 2 + d := ⟨_, (Nat.add_sub_of_le hc).symm⟩
  rw [hd, Nat.add_sub_cancel_left]
  have ha := two_mul_choose_two_add (2 * t + 1)
  have hb := two_mul_choose_two_add (s + t + m)
  have hc' := two_mul_choose_two_add (t + m)
  have hx := two_mul_choose_two_add (2 * (s + t) + 1)
  have hy := two_mul_choose_two_add (s + t)
  by_contra hlt
  rw [not_le, max_lt_iff] at hlt
  obtain ⟨h1, h2⟩ := hlt
  rcases Nat.eq_zero_or_pos (s + t) with h0 | h0
  · have : s = 0 := by omega
    have : t = 0 := by omega
    subst_vars
    simp at hd
    omega
  · have hid : (s + t) * (2 * ((2 * t + 1).choose 2 + d)) + 3 * s * t * (s + t) =
        t * (2 * (2 * (s + t) + 1).choose 2) + s * (2 * ((s + t).choose 2 + (s + t) * m)) := by
      have ha' : (2 * (2 * t + 1).choose 2 + (2 * t + 1) : ℤ) = (2 * t + 1) * (2 * t + 1) := by
        exact_mod_cast ha
      have hb' : (2 * (s + t + m).choose 2 + (s + t + m) : ℤ) = (s + t + m) * (s + t + m) := by
        exact_mod_cast hb
      have hc'' : (2 * (t + m).choose 2 + (t + m) : ℤ) = (t + m) * (t + m) := by
        exact_mod_cast hc'
      have hx' : (2 * (2 * (s + t) + 1).choose 2 + (2 * (s + t) + 1) : ℤ) =
          (2 * (s + t) + 1) * (2 * (s + t) + 1) := by exact_mod_cast hx
      have hy' : (2 * (s + t).choose 2 + (s + t) : ℤ) = (s + t) * (s + t) := by exact_mod_cast hy
      have hd' : ((s + t + m).choose 2 : ℤ) = (t + m).choose 2 + d := by exact_mod_cast hd
      zify
      linear_combination ((s : ℤ) + t) * ha' - 2 * ((s : ℤ) + t) * hd' + ((s : ℤ) + t) * hb' -
        ((s : ℤ) + t) * hc'' - (t : ℤ) * hx' - (s : ℤ) * hy'
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have hs0 : 0 < s := by omega
      have p2 := Nat.mul_lt_mul_of_pos_left h2 hs0
      have p3 : 0 ≤ 3 * s * 0 * (s + 0) := Nat.zero_le _
      linarith
    · have p1 := Nat.mul_lt_mul_of_pos_left h1 ht
      have p2 := Nat.mul_le_mul_left s h2.le
      have p3 : 0 ≤ 3 * s * t * (s + t) := Nat.zero_le _
      linarith


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edges of `G` touching `u` number at most `C(n, 2) - C(n - |u|, 2)`; the rest are edges of
`G - u`. -/
lemma card_edgeFinset_le_split (u : Set V) [DecidablePred (· ∈ u)]
    [Fintype ((⊤ : G.Subgraph).deleteVerts u).verts]
    [DecidableRel ((⊤ : G.Subgraph).deleteVerts u).coe.Adj] :
    #G.edgeFinset ≤ #((⊤ : G.Subgraph).deleteVerts u).coe.edgeFinset +
      ((Fintype.card V).choose 2 - (#(univ.filter (· ∉ u))).choose 2) := by
  set W : Finset V := univ.filter (· ∉ u)
  set E0 := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∉ u)
  set T := (univ : Finset V).offDiag.image Sym2.mk.uncurry
  set W0 := W.offDiag.image Sym2.mk.uncurry
  have hsub : G.edgeFinset ⊆ E0 ∪ (T \ W0) := by
    intro e he
    by_cases h : ∀ v ∈ e, v ∉ u
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
    · apply mem_union_right
      induction e using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := by simpa using he
        refine mem_sdiff.mpr ⟨?_, ?_⟩
        · simp only [T, mem_image, mem_offDiag, mem_univ, true_and, Prod.exists]
          exact ⟨a, b, hab.ne, rfl⟩
        · simp only [W0, W, mem_image, mem_offDiag, mem_filter, mem_univ, true_and, Prod.exists,
            not_exists, not_and]
          rintro x y ⟨hx, hy, -⟩ hxy
          apply h
          intro v hv
          rw [← hxy] at hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hx
          · exact hy
  have hE0 : E0 ⊆ ((⊤ : G.Subgraph).deleteVerts u).coe.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    simp only [E0, mem_filter, mem_edgeFinset] at he
    obtain ⟨he, hu⟩ := he
    induction e using Sym2.ind with
    | h a b =>
      have ha : a ∉ u := hu a (Sym2.mem_mk_left a b)
      have hb : b ∉ u := hu b (Sym2.mem_mk_right a b)
      have ha' : a ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := by simp [ha]
      have hb' : b ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := by simp [hb]
      refine mem_image.mpr ⟨s(⟨a, ha'⟩, ⟨b, hb'⟩), ?_, rfl⟩
      simp only [mem_edgeFinset, mem_edgeSet, Subgraph.coe_adj, Subgraph.deleteVerts_adj,
        Subgraph.top_adj]
      exact ⟨by simp, ha, by simp, hb, he⟩
  have h1 : #E0 ≤ #((⊤ : G.Subgraph).deleteVerts u).coe.edgeFinset := (card_le_card hE0).trans card_image_le
  have h2 : #(T \ W0) = (Fintype.card V).choose 2 - (#W).choose 2 := by
    rw [card_sdiff_of_subset, Sym2.card_image_offDiag, Sym2.card_image_offDiag, card_univ]
    exact image_subset_image (offDiag_mono (subset_univ _))
  calc #G.edgeFinset ≤ #(E0 ∪ (T \ W0)) := card_le_card hsub
    _ ≤ #E0 + #(T \ W0) := card_union_le _ _
    _ ≤ _ := by rw [h2]; exact Nat.add_le_add_right h1 _


/-- **Erdős–Gallai, matchings.** A graph on `n` vertices in which every matching covers at most
`2k` vertices has at most `max (C(2k + 1, 2)) (C(k, 2) + k (n - k))` edges. -/
theorem card_edgeFinset_le (k : ℕ)
    (h : ∀ M : G.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * k) :
    #G.edgeFinset ≤ max ((2 * k + 1).choose 2) (k.choose 2 + k * (Fintype.card V - k)) := by
  classical
  by_cases hn : Fintype.card V ≤ 2 * k + 1
  · exact (card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_choose 2 hn)).trans
      (le_max_left _ _)
  rw [not_le] at hn
  obtain ⟨M, u, hM, heq⟩ := G.exists_isMatching_ncard_verts_add_eq
  have hMk := h M hM
  have hsplit := card_edgeFinset_le_split G u
  have hcomp := card_edgeFinset_le_components ((⊤ : G.Subgraph).deleteVerts u).coe
  have hq : ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤
      Fintype.card ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent := by
    calc _ ≤ (Set.univ : Set ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _)
      _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcc : Fintype.card ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent ≤
      Fintype.card ((⊤ : G.Subgraph).deleteVerts u).verts :=
    Fintype.card_le_of_surjective ((⊤ : G.Subgraph).deleteVerts u).coe.connectedComponentMk
      fun c => Quot.exists_rep c
  have hN : Fintype.card ((⊤ : G.Subgraph).deleteVerts u).verts = #(univ.filter (· ∉ u)) := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp
  have hs : u.ncard + #(univ.filter (· ∉ u)) = Fintype.card V := by
    have hu : u = ↑(univ.filter (· ∈ u)) := by ext; simp
    rw [hu, Set.ncard_coe_finset, ← card_univ]
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (· ∈ u)
    simpa using this
  rw [hN] at hcc hcomp
  set n := Fintype.card V
  set N := #(univ.filter (· ∉ u))
  set s := u.ncard
  set c := Fintype.card ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent
  set q := ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard
  have hsk : s ≤ k := by omega
  have hcomp' : (N - c + 1).choose 2 ≤ (2 * (k - s) + 1).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hNs : N = n - s := by omega
  rw [hNs] at hsplit
  exact (hsplit.trans (Nat.add_le_add_right (hcomp.trans hcomp') _)).trans
    (choose_bound_convex hsk (by omega))


/-- The first term is attained: in the complete graph on `2k + 1` vertices every matching covers
at most `2k` vertices, and there are `C(2k + 1, 2)` edges. -/
theorem complete_attains (k : ℕ) :
    (∀ M : (⊤ : SimpleGraph (Fin (2 * k + 1))).Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * k) ∧
      #(⊤ : SimpleGraph (Fin (2 * k + 1))).edgeFinset = (2 * k + 1).choose 2 := by
  classical
  refine ⟨fun M hM => ?_, by rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]⟩
  obtain ⟨r, hr⟩ := hM.even_card
  have hle : M.verts.toFinset.card ≤ 2 * k + 1 := by
    simpa using card_le_univ M.verts.toFinset
  rw [Set.ncard_eq_toFinset_card']
  omega

end GraphClassics.MatchingEdges
