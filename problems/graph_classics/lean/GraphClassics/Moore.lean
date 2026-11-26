import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Ring

/-!
# The Moore bound

Two forms, both with `M(d, k) = 1 + d * ∑_{i < k} (d - 1)^i`:

* `SimpleGraph.moore_bound_girth`: a finite graph with minimum degree at least `d` and girth at
  least `2k + 1` has at least `M(d, k)` vertices.
* `SimpleGraph.moore_bound_diam`: a finite connected graph with maximum degree at most `d` and
  diameter at most `k` has at most `M(d, k)` vertices.

## Proof

Fix a vertex `v` and let `L i` be the set of vertices at distance exactly `i` from `v`.
Every vertex of `L (i + 1)` has a neighbour in `L i`.

Upper bound: a vertex of `L i` with `i ≥ 1` spends one of its at most `d` edges on `L (i - 1)`,
so `|L (i + 1)| ≤ (d - 1) |L i|`, and every vertex lies in some `L i` with `i ≤ k`.

Lower bound: if there are no cycles of length `≤ 2k`, then two distinct paths with total length
`≤ 2k` and the same endpoints cannot exist (their edges would carry a cycle,
`eq_of_isPath_of_length_add_le`). Hence, for `i < k`, a vertex of `L (i + 1)` has exactly one
neighbour in `L i`, a vertex of `L i` has no neighbour in `L i`, and at most one in `L (i - 1)`.
So `|L (i + 1)| ≥ (d - 1) |L i|`, and the layers `L 0, …, L k` are disjoint.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Moore

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If every cycle is longer than `n`, two paths with the same endpoints and total length at most
`n` are equal: otherwise the graph formed by their edges is not acyclic, and a cycle in it uses
each of its at most `n` edges at most once. -/
lemma eq_of_isPath_of_length_add_le [DecidableEq V] {n : ℕ}
    (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → n < c.length) {v w : V}
    {p q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath) (hn : p.length + q.length ≤ n) :
    p = q := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges ∨ e ∈ q.edges}
  have hHG : H ≤ G := by
    intro a b hab
    simp only [H, fromEdgeSet_adj, Set.mem_setOf_eq] at hab
    rcases hab.1 with h | h
    · exact p.adj_of_mem_edges h
    · exact q.adj_of_mem_edges h
  have hdiag : ∀ e ∈ G.edgeSet, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet he
  have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => by
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, hdiag e (p.edges_subset_edgeSet he)⟩
  have hqH : ∀ e ∈ q.edges, e ∈ H.edgeSet := fun e he => by
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, hdiag e (q.edges_subset_edgeSet he)⟩
  by_cases hac : H.IsAcyclic
  · have := hac.path_unique ⟨p.transfer H hpH, hp.transfer hpH⟩ ⟨q.transfer H hqH, hq.transfer hqH⟩
    apply Walk.support_injective
    have := congrArg (fun r : H.Path v w => r.1.support) this
    simpa only [Walk.support_transfer] using this
  · exfalso
    simp only [IsAcyclic, not_forall, not_not] at hac
    obtain ⟨a, c, hc⟩ := hac
    have hsub : c.edges ⊆ p.edges ++ q.edges := by
      intro e he
      have := c.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at this
      exact List.mem_append.mpr this.1
    have hlen : c.length ≤ p.length + q.length := by
      have := (hc.edges_nodup.subperm hsub).length_le
      simpa only [List.length_append, Walk.length_edges] using this
    have := hg a (c.mapLe hHG) (hc.mapLe hHG)
    rw [Walk.length_mapLe] at this
    omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

open Classical in
/-- The vertices at distance exactly `i` from `v`. -/
noncomputable def layer (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w = i

lemma mem_layer {v w : V} {i : ℕ} : w ∈ layer G v i ↔ G.Reachable v w ∧ G.dist v w = i := by
  simp [layer]

lemma layer_zero (v : V) : layer G v 0 = {v} := by
  ext w
  rw [mem_layer, mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact (hr.dist_eq_zero_iff.mp hd).symm
  · rintro rfl
    exact ⟨Reachable.refl _, dist_self⟩

lemma layer_one (v : V) : layer G v 1 = G.neighborFinset v := by
  ext w
  rw [mem_layer, mem_neighborFinset, dist_eq_one_iff_adj]
  exact ⟨fun h => h.2, fun h => ⟨h.reachable, h⟩⟩

lemma layer_disjoint (v : V) {i j : ℕ} (hij : i ≠ j) : Disjoint (layer G v i) (layer G v j) :=
  Finset.disjoint_left.mpr fun w hi hj => hij ((mem_layer.mp hi).2.symm.trans (mem_layer.mp hj).2)

/-- A vertex on a shortest walk, other than its end, is strictly closer to the start. -/
lemma dist_lt_of_mem_support {v z y : V} (p : G.Walk v z) (hp : p.length = G.dist v z)
    (hy : y ∈ p.support) (hyz : y ≠ z) : G.dist v y < G.dist v z := by
  have hspec := p.take_spec hy
  have hlen : (p.takeUntil y hy).length + (p.dropUntil y hy).length = p.length := by
    rw [← Walk.length_append, hspec]
  have hdrop : (p.dropUntil y hy).length ≠ 0 := fun h => hyz (Walk.eq_of_length_eq_zero h)
  have := dist_le (p.takeUntil y hy)
  omega

/-- Every vertex at distance `i + 1` has a neighbour at distance `i`. -/
lemma exists_adj_of_mem_layer_succ {v x : V} {i : ℕ} (hx : x ∈ layer G v (i + 1)) :
    ∃ w ∈ layer G v i, G.Adj w x := by
  obtain ⟨hr, hd⟩ := mem_layer.mp hx
  obtain ⟨p, hlen⟩ := hr.symm.exists_walk_length_eq_dist
  have hxv : x ≠ v := by
    rintro rfl
    rw [dist_self] at hd
    omega
  obtain ⟨y, h, r, rfl⟩ := Walk.exists_eq_cons_of_ne hxv p
  rw [Walk.length_cons, dist_comm] at hlen
  have hyle : G.dist v y ≤ i := (dist_le r.reverse).trans (by rw [Walk.length_reverse]; omega)
  refine ⟨y, mem_layer.mpr ⟨r.reverse.reachable, ?_⟩, h.symm⟩
  rcases h.symm.diff_dist_adj (u := v) with h' | h' | h' <;> omega

/-- Under the girth hypothesis, a vertex at distance `i + 1 ≤ k` has at most one neighbour at
distance `i`. -/
lemma eq_of_adj_of_mem_layer {k : ℕ} (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k < c.length)
    {v x a b : V} {i : ℕ} (hik : i + 1 ≤ k) (ha : a ∈ layer G v i) (hb : b ∈ layer G v i)
    (hx : x ∈ layer G v (i + 1)) (hax : G.Adj a x) (hbx : G.Adj b x) : a = b := by
  obtain ⟨har, had⟩ := mem_layer.mp ha
  obtain ⟨hbr, hbd⟩ := mem_layer.mp hb
  obtain ⟨_, hxd⟩ := mem_layer.mp hx
  obtain ⟨pa, hpa, hpal⟩ := har.exists_path_of_dist
  obtain ⟨pb, hpb, hpbl⟩ := hbr.exists_path_of_dist
  have hxa : x ∉ pa.support := fun h => by
    have := (dist_le (pa.takeUntil x h)).trans (pa.length_takeUntil_le_length h)
    omega
  have hxb : x ∉ pb.support := fun h => by
    have := (dist_le (pb.takeUntil x h)).trans (pb.length_takeUntil_le_length h)
    omega
  have := eq_of_isPath_of_length_add_le hg (hpa.concat hxa hax) (hpb.concat hxb hbx)
    (by rw [Walk.length_concat, Walk.length_concat]; omega)
  exact (Walk.concat_inj this).1

/-- Under the girth hypothesis, no two vertices at the same distance `i < k` are adjacent. -/
lemma not_adj_of_mem_layer {k : ℕ} (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k < c.length)
    {v w y : V} {i : ℕ} (hik : i + 1 ≤ k) (hw : w ∈ layer G v i) (hy : y ∈ layer G v i) :
    ¬ G.Adj y w := by
  intro hyw
  obtain ⟨hwr, hwd⟩ := mem_layer.mp hw
  obtain ⟨hyr, hyd⟩ := mem_layer.mp hy
  obtain ⟨pw, hpw, hpwl⟩ := hwr.exists_path_of_dist
  obtain ⟨py, hpy, hpyl⟩ := hyr.exists_path_of_dist
  have hwy : w ∉ py.support := fun h => by
    have := dist_lt_of_mem_support py hpyl h hyw.ne.symm
    omega
  have := eq_of_isPath_of_length_add_le hg hpw (hpy.concat hwy hyw)
    (by rw [Walk.length_concat]; omega)
  have := congrArg Walk.length this
  rw [Walk.length_concat] at this
  omega

/-- The adjacent pairs from layer `i` to layer `i + 1`, counted from the left. -/
lemma card_cross (v : V) (i : ℕ) :
    #((layer G v i ×ˢ layer G v (i + 1)).filter fun p => G.Adj p.1 p.2) =
      ∑ w ∈ layer G v i, #((layer G v (i + 1)).filter (G.Adj w)) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun w _ => (card_filter _ _).symm

/-- Layer `i + 1` is the set of right ends of the adjacent pairs from layer `i`. -/
lemma image_cross (v : V) (i : ℕ) :
    ((layer G v i ×ˢ layer G v (i + 1)).filter fun p => G.Adj p.1 p.2).image Prod.snd =
      layer G v (i + 1) := by
  ext x
  simp only [mem_image, mem_filter, mem_product, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨w, ⟨_, hx⟩, _⟩
    exact hx
  · intro hx
    obtain ⟨w, hw, hwx⟩ := exists_adj_of_mem_layer_succ hx
    exact ⟨w, ⟨hw, hx⟩, hwx⟩

/-! ### Lower bound from girth -/

lemma card_layer_succ_ge {k d : ℕ} (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k < c.length)
    (v : V) {i : ℕ} (hd : ∀ w ∈ layer G v i, d ≤ G.degree w) (hi : 1 ≤ i) (hik : i + 1 ≤ k) :
    (d - 1) * #(layer G v i) ≤ #(layer G v (i + 1)) := by
  rw [← image_cross, card_image_of_injOn, card_cross, mul_comm, ← smul_eq_mul, ← sum_const]
  · refine sum_le_sum fun w hw => ?_
    -- the neighbours of `w` lie in layers `i - 1` (at most one) and `i + 1`
    have hsub : G.neighborFinset w ⊆
        (layer G v (i - 1)).filter (G.Adj w) ∪ (layer G v (i + 1)).filter (G.Adj w) := by
      intro y hy
      rw [mem_neighborFinset] at hy
      obtain ⟨hwr, hwd⟩ := mem_layer.mp hw
      have hyr : G.Reachable v y := hwr.trans hy.reachable
      simp only [mem_union, mem_filter, mem_layer]
      rcases hy.diff_dist_adj (u := v) with h | h | h
      · exact absurd hy.symm (not_adj_of_mem_layer hg (by omega) hw (mem_layer.mpr ⟨hyr, by omega⟩))
      · exact Or.inr ⟨⟨hyr, by omega⟩, hy⟩
      · exact Or.inl ⟨⟨hyr, by omega⟩, hy⟩
    have hone : #((layer G v (i - 1)).filter (G.Adj w)) ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      rw [mem_filter] at ha hb
      have hw' : w ∈ layer G v (i - 1 + 1) := by rwa [Nat.sub_add_cancel hi]
      exact eq_of_adj_of_mem_layer hg (by omega) ha.1 hb.1 hw' ha.2.symm hb.2.symm
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at this
    have := hd w hw
    omega
  · rintro ⟨a, x⟩ ha ⟨b, y⟩ hb (hxy : x = y)
    subst hxy
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at ha hb
    rw [eq_of_adj_of_mem_layer hg hik ha.1.1 hb.1.1 ha.1.2 ha.2 hb.2]

lemma card_layer_ge {k d : ℕ} (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k < c.length)
    (hd : ∀ w, d ≤ G.degree w) (v : V) {i : ℕ} (hik : i + 1 ≤ k) :
    d * (d - 1) ^ i ≤ #(layer G v (i + 1)) := by
  induction i with
  | zero => simpa [layer_one, card_neighborFinset_eq_degree] using hd v
  | succ i ih =>
    calc d * (d - 1) ^ (i + 1) = (d - 1) * (d * (d - 1) ^ i) := by ring
      _ ≤ (d - 1) * #(layer G v (i + 1)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ #(layer G v (i + 1 + 1)) :=
          card_layer_succ_ge hg v (fun w _ => hd w) (by omega) (by omega)

/-! ### Upper bound from maximum degree -/

lemma card_layer_succ_le {d : ℕ} (hd : ∀ w, G.degree w ≤ d) (v : V) {i : ℕ} (hi : 1 ≤ i) :
    #(layer G v (i + 1)) ≤ (d - 1) * #(layer G v i) := by
  rw [← image_cross]
  refine card_image_le.trans ?_
  rw [card_cross, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun w hw => ?_
  have hw' : w ∈ layer G v (i - 1 + 1) := by rwa [Nat.sub_add_cancel hi]
  obtain ⟨u, hu, huw⟩ := exists_adj_of_mem_layer_succ hw'
  have hsub : (layer G v (i + 1)).filter (G.Adj w) ⊆ (G.neighborFinset w).erase u := by
    intro y hy
    rw [mem_filter] at hy
    refine mem_erase.mpr ⟨?_, (mem_neighborFinset _ _ _).mpr hy.2⟩
    rintro rfl
    have := (mem_layer.mp hu).2.symm.trans (mem_layer.mp hy.1).2
    omega
  have := (card_le_card hsub).trans_eq
    (card_erase_of_mem ((mem_neighborFinset _ _ _).mpr huw.symm))
  rw [card_neighborFinset_eq_degree] at this
  have := hd w
  omega

lemma card_layer_le {d : ℕ} (hd : ∀ w, G.degree w ≤ d) (v : V) (i : ℕ) :
    #(layer G v (i + 1)) ≤ d * (d - 1) ^ i := by
  induction i with
  | zero => simpa [layer_one, card_neighborFinset_eq_degree] using hd v
  | succ i ih =>
    calc #(layer G v (i + 1 + 1)) ≤ (d - 1) * #(layer G v (i + 1)) :=
          card_layer_succ_le hd v (by omega)
      _ ≤ (d - 1) * (d * (d - 1) ^ i) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (i + 1) := by ring

/-- The sizes of layers `0, …, k` add up to the size of their union. -/
lemma sum_card_layer (v : V) (k : ℕ) :
    ∑ i ∈ range (k + 1), #(layer G v i) = #((range (k + 1)).biUnion (layer G v)) :=
  (card_biUnion fun _ _ _ _ hij => layer_disjoint v hij).symm

end GraphClassics.Moore

open GraphClassics.Moore Finset in
/-- **Moore bound, girth form.** A finite graph with minimum degree at least `d` and girth at least
`2k + 1` has at least `1 + d ∑_{i<k} (d-1)^i` vertices. Here girth is `egirth`, which is `⊤` for
an acyclic graph. -/
theorem SimpleGraph.moore_bound_girth {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d k : ℕ} (hd : d ≤ G.minDegree) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    1 + d * ∑ i ∈ range k, (d - 1) ^ i ≤ Fintype.card V := by
  classical
  have hg' : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k < c.length := fun a c hc => by
    have := (le_egirth.mp hg) a c hc
    exact_mod_cast this
  have hd' : ∀ w, d ≤ G.degree w := fun w => hd.trans (G.minDegree_le_degree w)
  obtain ⟨v⟩ := ‹Nonempty V›
  calc 1 + d * ∑ i ∈ range k, (d - 1) ^ i
      = #(layer G v 0) + ∑ i ∈ range k, d * (d - 1) ^ i := by rw [layer_zero, card_singleton, mul_sum]
    _ ≤ #(layer G v 0) + ∑ i ∈ range k, #(layer G v (i + 1)) := by
        gcongr with i hi
        exact card_layer_ge hg' hd' v (by simp at hi; omega)
    _ = ∑ i ∈ range (k + 1), #(layer G v i) := by rw [sum_range_succ' _ k, add_comm]
    _ = #((range (k + 1)).biUnion (layer G v)) := sum_card_layer v k
    _ ≤ Fintype.card V := card_le_univ _

open GraphClassics.Moore Finset in
/-- **Moore bound, diameter form.** A finite connected graph with maximum degree at most `d` and
diameter at most `k` has at most `1 + d ∑_{i<k} (d-1)^i` vertices. -/
theorem SimpleGraph.moore_bound_diam {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d k : ℕ} (hconn : G.Connected) (hd : G.maxDegree ≤ d)
    (hk : G.diam ≤ k) :
    Fintype.card V ≤ 1 + d * ∑ i ∈ range k, (d - 1) ^ i := by
  classical
  have hd' : ∀ w, G.degree w ≤ d := fun w => (G.degree_le_maxDegree w).trans hd
  have : Nonempty V := hconn.nonempty
  obtain ⟨v⟩ := hconn.nonempty
  have hfin : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hcover : (univ : Finset V) ⊆ (range (k + 1)).biUnion (layer G v) := by
    intro w _
    simp only [mem_biUnion, mem_range]
    exact ⟨G.dist v w, by have := G.dist_le_diam hfin (u := v) (v := w); omega,
      mem_layer.mpr ⟨hconn.preconnected v w, rfl⟩⟩
  calc Fintype.card V ≤ #((range (k + 1)).biUnion (layer G v)) := card_le_card hcover
    _ = ∑ i ∈ range (k + 1), #(layer G v i) := (sum_card_layer v k).symm
    _ = #(layer G v 0) + ∑ i ∈ range k, #(layer G v (i + 1)) := by
        rw [sum_range_succ' _ k, add_comm]
    _ ≤ #(layer G v 0) + ∑ i ∈ range k, d * (d - 1) ^ i := by
        gcongr with i
        exact card_layer_le hd' v i
    _ = 1 + d * ∑ i ∈ range k, (d - 1) ^ i := by rw [layer_zero, card_singleton, mul_sum]
