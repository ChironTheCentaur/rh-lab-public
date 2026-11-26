import GraphClassics.InLayerTheta
import GraphClassics.DenseCore
import GraphClassics.MaxCut

/-!
# Few edges at and between the layers of a `C₂ₖ`-free graph

The degree bounds of the Bondy–Simonovits theorem on even cycles, in the form of Pikhurko's note
(2012): for `1 ≤ i ≤ k - 1`, `d(H_i) ≤ 2k - 2` and `d(H[V_i]) ≤ 4k - 4`. Here the tree data are as in
`LayerTheta` (`par`, a depth `d`, `v ~ par v` of depth one less when `d v > 0`, one vertex of depth
`0`), `G` has no cycle of length `2k`, `k ≥ 3` and `i + 1 ≤ k`.

* `GraphClassics.LayerDegree.card_edgeFinset_le_of_between`: a graph `H` whose edges are edges of `G`
  between depths `i` and `i + 1` has at most `(k - 1) |V(H)|` edges.
* `GraphClassics.LayerDegree.card_edgeFinset_le_of_in_layer`: a graph `H` whose edges are edges of
  `G` inside layer `i` has at most `2 (k - 1) |V(H)|` edges.

## Proof

If `H` had more than `(k - 1) |V(H)|` edges, the dense core (`DenseCore`) would give a nonempty
vertex set in which every vertex has more than `k - 1` neighbours, that is an induced subgraph of
minimum degree at least `k`, and `LayerTheta` (or `InLayerTheta`) would give a cycle of length
`2k`. Inside a layer, first pass to a bipartite subgraph with at least half the edges (`MaxCut`).
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.LayerDegree

open Finset SimpleGraph GraphClassics.LayerTheta GraphClassics.InLayerTheta

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Degrees in the subgraph induced on `S`. -/
lemma degree_comap_subtype {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (S : Finset W) [DecidableRel (H.comap (Subtype.val : S → W)).Adj]
    (x : S) : (H.comap (Subtype.val : S → W)).degree x = #(H.neighborFinset x.val ∩ S) := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun y _ => y.val) (fun y hy => ?_) (fun a _ b _ e => Subtype.val_injective e)
    (fun v hv => ?_)
  · rw [mem_neighborFinset, comap_adj] at hy
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hy, y.prop⟩
  · obtain ⟨h1, h2⟩ := mem_inter.mp hv
    exact ⟨⟨v, h2⟩, by rw [mem_neighborFinset, comap_adj]; exact (mem_neighborFinset _ _ _).mp h1,
      rfl⟩

/-- A graph with more than `(k - 1) |V|` edges has a nonempty induced subgraph of minimum degree at
least `k`. -/
lemma exists_core {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {k : ℕ} (hlt : (k - 1) * Fintype.card W < #H.edgeFinset) :
    ∃ S : Finset W, S.Nonempty ∧ ∀ x : S, k ≤ #(H.neighborFinset x.val ∩ S) := by
  have hne : H.edgeFinset.Nonempty := card_pos.mp (by omega)
  obtain ⟨S, hSne, hS⟩ := H.exists_lt_card_mul_card_inter hne
  refine ⟨S, hSne, fun x => ?_⟩
  have h := hS x.val x.prop
  have h2 : (k - 1) * Fintype.card W < Fintype.card W * #(H.neighborFinset x.val ∩ S) :=
    hlt.trans h
  rw [Nat.mul_comm] at h2
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- **Between two layers.** A graph whose edges are edges of `G` between depths `i` and `i + 1`
(`i + 1 ≤ k`, `k ≥ 3`) has at most `(k - 1) |V(H)|` edges when `G` has no cycle of length `2k`. -/
theorem card_edgeFinset_le_of_between [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v))
    (hroot : ∀ u v, d u = 0 → d v = 0 → u = v)
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → V)
    (hg : Function.Injective g) (hHG : ∀ x y, H.Adj x y → G.Adj (g x) (g y)) {i k : ℕ}
    (hno : ∀ c (q : G.Walk c c), q.IsCycle → q.length ≠ 2 * k)
    (hdepth : ∀ w, d (g w) = i ∨ d (g w) = i + 1)
    (hflipH : ∀ x y, H.Adj x y → d (g x) ≠ d (g y)) (hk : 3 ≤ k) (hik : i + 1 ≤ k) :
    #H.edgeFinset ≤ (k - 1) * Fintype.card W := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨S, ⟨s0, hs0⟩, hS⟩ := exists_core H hlt
  have : Nonempty S := ⟨⟨s0, hs0⟩⟩
  obtain ⟨c, q, hq, hql⟩ := exists_isCycle_of_layer_subgraph hpar hroot
    (H.comap (Subtype.val : S → W)) (fun x => g x.val) (hg.comp Subtype.val_injective)
    (fun x y h => hHG _ _ h) (fun w => hdepth w.val) (fun x y h => hflipH _ _ h) hk hik
    (fun x => (degree_comap_subtype H S x).symm ▸ hS x)
  exact hno c q hq hql

/-- **Inside a layer.** A graph whose edges are edges of `G` inside layer `i` (`i + 1 ≤ k`, `k ≥ 3`)
has at most `2 (k - 1) |V(H)|` edges when `G` has no cycle of length `2k`. -/
theorem card_edgeFinset_le_of_in_layer [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v))
    (hroot : ∀ u v, d u = 0 → d v = 0 → u = v)
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → V)
    (hg : Function.Injective g) (hHG : ∀ x y, H.Adj x y → G.Adj (g x) (g y)) {i k : ℕ}
    (hno : ∀ c (q : G.Walk c c), q.IsCycle → q.length ≠ 2 * k)
    (hdepth : ∀ w, d (g w) = i) (hk : 3 ≤ k) (hik : i + 1 ≤ k) :
    #H.edgeFinset ≤ 2 * ((k - 1) * Fintype.card W) := by
  classical
  obtain ⟨H', hH'le, ⟨C⟩, hhalf⟩ := H.exists_le_colorable_two_two_mul_ncard_edgeSet
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset] at hhalf
  suffices h : #H'.edgeFinset ≤ (k - 1) * Fintype.card W by omega
  by_contra hlt
  push Not at hlt
  obtain ⟨S, ⟨s0, hs0⟩, hS⟩ := exists_core H' hlt
  have : Nonempty S := ⟨⟨s0, hs0⟩⟩
  have hbip : ∀ x y : S, (H'.comap (Subtype.val : S → W)).Adj x y →
      decide (C x.val = 0) ≠ decide (C y.val = 0) := by
    intro x y h
    have hne := C.valid h
    revert hne
    generalize C x.val = a
    generalize C y.val = b
    intro hne
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨c, q, hq, hql⟩ := exists_isCycle_of_in_layer_subgraph hpar hroot
    (H'.comap (Subtype.val : S → W)) (fun x => g x.val) (hg.comp Subtype.val_injective)
    (fun x y h => hHG _ _ (hH'le h)) (fun x => decide (C x.val = 0)) hbip
    (fun w => hdepth w.val) hk hik (fun x => (degree_comap_subtype H' S x).symm ▸ hS x)
  exact hno c q hq hql

end GraphClassics.LayerDegree
