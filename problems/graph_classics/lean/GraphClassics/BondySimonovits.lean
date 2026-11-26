import GraphClassics.LayerDegree

/-!
# The Bondy–Simonovits theorem on even cycles

A graph on `n` vertices with no cycle of length `2k` has `O(k n ^ (1 + 1 / k))` edges (Bondy and
Simonovits, 1974). Here, for `k ≥ 3` and `m ≥ 1` with `n < m ^ k`, the bound is
`e ≤ 2 (k - 1) (m + 5) n`; taking `m = ⌊n ^ (1 / k)⌋ + 1` gives `e ≤ 2 (k - 1) (n ^ (1 / k) + 6) n`.

* `GraphClassics.BondySimonovits.pow_le_card_of_connected`: a connected graph with no `C₂ₖ` and
  minimum degree at least `2 (k - 1) (m + 5)` has at least `m ^ k` vertices.
* `GraphClassics.BondySimonovits.pow_le_card`: the same for any nonempty graph.
* `GraphClassics.BondySimonovits.card_edgeFinset_le`: the edge bound.

## Proof

Following Pikhurko's note (2012), take the breadth-first layers `V_0, V_1, …` from a root. For
`i + 1 ≤ k` the edges between consecutive layers and inside a layer are few (`LayerDegree`), so
counting the degrees of the vertices of `V_{j+1}` gives `(m + 1) v_{j+1} ≤ v_j + v_{j+2}`, hence
`v_{j+1} ≥ m v_j` and `n ≥ v_k ≥ m ^ k`. A graph with more than `(2 (k - 1) (m + 5) - 1) n` edges has
a subgraph of that minimum degree (`DenseCore`). The constants are not Pikhurko's sharper ones.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.BondySimonovits

open Finset SimpleGraph GraphClassics.LayerDegree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- In a connected graph, every vertex other than `r` has a neighbour one step closer to `r`. -/
lemma exists_parent (hconn : G.Connected) (r v : V) (hv : 0 < G.dist r v) :
    ∃ u, G.dist r u + 1 = G.dist r v ∧ G.Adj v u := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v r
  cases p with
  | nil => simp at hv
  | @cons _ u _ h q =>
    refine ⟨u, ?_, h⟩
    have h1 : G.dist u r ≤ q.length := dist_le q
    have h2 : G.dist r v ≤ G.dist r u + G.dist u v := hconn.dist_triangle
    have h3 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr h.symm
    rw [Walk.length_cons, dist_comm] at hp
    rw [dist_comm] at h1
    omega

/-- A sum over `A` of neighbour counts in `B` is at most twice the number of edges of a graph on
`T ⊇ A ∪ B` containing the `G`-edges from `A` to `B`. -/
lemma sum_card_inter_le (T : Finset V) (H : SimpleGraph T) [DecidableRel H.Adj]
    [DecidableRel G.Adj]
    (A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T)
    (hH : ∀ a b (ha : a ∈ T) (hb : b ∈ T), a ∈ A → b ∈ B → G.Adj a b → H.Adj ⟨a, ha⟩ ⟨b, hb⟩) :
    ∑ a ∈ A, #(G.neighborFinset a ∩ B) ≤ 2 * #H.edgeFinset := by
  classical
  rw [← sum_degrees_eq_twice_card_edges]
  let f : V → ℕ := fun a => if h : a ∈ T then H.degree ⟨a, h⟩ else 0
  have hfT : ∑ a ∈ T, f a = ∑ x : T, H.degree x := by
    rw [← Finset.sum_coe_sort T f]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f, x.prop, ↓reduceDIte]
  rw [← hfT]
  calc ∑ a ∈ A, #(G.neighborFinset a ∩ B) ≤ ∑ a ∈ A, f a := by
        refine sum_le_sum fun a ha => ?_
        simp only [f, hA ha, ↓reduceDIte]
        rw [← card_neighborFinset_eq_degree]
        refine card_le_card_of_injOn (fun b => if hb : b ∈ T then ⟨b, hb⟩ else ⟨a, hA ha⟩)
          (fun b hb => ?_) (fun b hb c hc e => ?_)
        · obtain ⟨h1, h2⟩ := mem_inter.mp (Finset.mem_coe.mp hb)
          simp only [hB h2, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
          exact hH a b (hA ha) (hB h2) ha h2 ((mem_neighborFinset _ _ _).mp h1)
        · have hb2 := (mem_inter.mp (Finset.mem_coe.mp hb)).2
          have hc2 := (mem_inter.mp (Finset.mem_coe.mp hc)).2
          simp only [hB hb2, hB hc2, ↓reduceDIte, Subtype.mk.injEq] at e
          exact e
    _ ≤ ∑ a ∈ T, f a := sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => Nat.zero_le _)

/-- **Layer growth.** A connected graph with no cycle of length `2k` (`k ≥ 3`) and minimum degree
at least `2 (k - 1) (m + 5)` (`m ≥ 1`) has at least `m ^ k` vertices. -/
theorem pow_le_card_of_connected [DecidableRel G.Adj] (hconn : G.Connected) {k m : ℕ}
    (hno : ∀ c (q : G.Walk c c), q.IsCycle → q.length ≠ 2 * k) (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hdeg : ∀ v, 2 * (k - 1) * (m + 5) ≤ G.degree v) : m ^ k ≤ Fintype.card V := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  set d : V → ℕ := fun v => G.dist r v with hd
  have hex : ∀ v, ∃ u, 0 < d v → d u + 1 = d v ∧ G.Adj v u := fun v => by
    by_cases hv : 0 < d v
    · obtain ⟨u, hu⟩ := exists_parent hconn r v hv
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose par hpar using hex
  have hroot : ∀ u v, d u = 0 → d v = 0 → u = v := fun u v hu hv =>
    ((hconn.dist_eq_zero_iff.mp hu).symm).trans (hconn.dist_eq_zero_iff.mp hv)
  let L : ℕ → Finset V := fun i => univ.filter fun v => d v = i
  have hmemL : ∀ v i, v ∈ L i ↔ d v = i := fun v i => by simp [L]
  -- edges between consecutive layers
  have hbet : ∀ j, j + 1 ≤ k →
      (∑ a ∈ L j, #(G.neighborFinset a ∩ L (j + 1)) ≤ 2 * ((k - 1) * (#(L j) + #(L (j + 1))))) ∧
      (∑ a ∈ L (j + 1), #(G.neighborFinset a ∩ L j) ≤ 2 * ((k - 1) * (#(L j) + #(L (j + 1))))) := by
    intro j hjk
    let T := L j ∪ L (j + 1)
    let H : SimpleGraph T :=
      { Adj := fun x y => G.Adj x.val y.val ∧ d x.val ≠ d y.val
        symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h => h.2 rfl⟩ }
    have : DecidableRel H.Adj := Classical.decRel _
    have hE := card_edgeFinset_le_of_between hpar hroot H Subtype.val Subtype.val_injective
      (fun x y h => h.1) hno (fun w => by
        rcases mem_union.mp w.prop with h | h
        · exact Or.inl ((hmemL _ _).mp h)
        · exact Or.inr ((hmemL _ _).mp h)) (fun x y h => h.2) hk hjk
    have hT : Fintype.card T ≤ #(L j) + #(L (j + 1)) := by
      rw [Fintype.card_coe]; exact card_union_le _ _
    have hE2 : 2 * #H.edgeFinset ≤ 2 * ((k - 1) * (#(L j) + #(L (j + 1)))) :=
      Nat.mul_le_mul_left _ (hE.trans (Nat.mul_le_mul_left _ hT))
    refine ⟨(sum_card_inter_le T H _ _ subset_union_left subset_union_right ?_).trans hE2,
      (sum_card_inter_le T H _ _ subset_union_right subset_union_left ?_).trans hE2⟩
    · intro a b _ _ ha hb hab
      refine ⟨hab, ?_⟩
      show d a ≠ d b
      rw [(hmemL _ _).mp ha, (hmemL _ _).mp hb]; omega
    · intro a b _ _ ha hb hab
      refine ⟨hab, ?_⟩
      show d a ≠ d b
      rw [(hmemL _ _).mp ha, (hmemL _ _).mp hb]; omega
  -- edges inside a layer
  have hin : ∀ j, j + 1 ≤ k →
      ∑ a ∈ L j, #(G.neighborFinset a ∩ L j) ≤ 4 * ((k - 1) * #(L j)) := by
    intro j hjk
    let T := L j
    let H : SimpleGraph T := G.comap (Subtype.val : T → V)
    have : DecidableRel H.Adj := Classical.decRel _
    have hE := card_edgeFinset_le_of_in_layer hpar hroot H Subtype.val Subtype.val_injective
      (fun x y h => h) hno (fun w => (hmemL _ _).mp w.prop) hk hjk
    rw [Fintype.card_coe] at hE
    change #H.edgeFinset ≤ 2 * ((k - 1) * #(L j)) at hE
    have := sum_card_inter_le T H (L j) (L j) subset_rfl subset_rfl (fun a b _ _ _ _ h => h)
    omega
  -- neighbours of a vertex at depth `j + 1` lie at depths `j`, `j + 1`, `j + 2`
  have hsplit : ∀ j, ∀ a ∈ L (j + 1), G.degree a ≤ #(G.neighborFinset a ∩ L j) +
      #(G.neighborFinset a ∩ L (j + 1)) + #(G.neighborFinset a ∩ L (j + 2)) := by
    intro j a ha
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset a ⊆ (G.neighborFinset a ∩ L j ∪
        G.neighborFinset a ∩ L (j + 1)) ∪ G.neighborFinset a ∩ L (j + 2) := by
      intro b hb
      have hab := (mem_neighborFinset _ _ _).mp hb
      have hda := (hmemL _ _).mp ha
      rcases hab.diff_dist_adj (u := r) with h | h | h
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hb, (hmemL _ _).mpr (by
          simp only [hd] at hda ⊢; omega)⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hb, (hmemL _ _).mpr (by
          simp only [hd] at hda ⊢; omega)⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hb, (hmemL _ _).mpr (by
          simp only [hd] at hda ⊢; omega)⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  -- the recurrence `(m + 1) v_{j+1} ≤ v_j + v_{j+2}`
  have hrec : ∀ j, j + 2 ≤ k → (m + 1) * #(L (j + 1)) ≤ #(L j) + #(L (j + 2)) := by
    intro j hjk
    have h1 : 2 * (k - 1) * (m + 5) * #(L (j + 1)) ≤ ∑ a ∈ L (j + 1), G.degree a := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a _ => hdeg a
    have h2 := sum_le_sum (hsplit j)
    rw [sum_add_distrib, sum_add_distrib] at h2
    have h3 := (hbet j (by omega)).2
    have h4 := hin (j + 1) (by omega)
    have h5 := (hbet (j + 1) (by omega)).1
    have hc : 0 < k - 1 := by omega
    have h6 : (k - 1) * ((m + 1) * #(L (j + 1))) ≤ (k - 1) * (#(L j) + #(L (j + 2))) := by
      have h7 := h1.trans (h2.trans (Nat.add_le_add (Nat.add_le_add h3 h4) h5))
      generalize k - 1 = c at h7 ⊢
      generalize #(L j) = x at h7 ⊢
      generalize #(L (j + 1)) = y at h7 ⊢
      generalize #(L (j + 2)) = z at h7 ⊢
      generalize #(L (j + 1 + 1)) = z' at h7
      nlinarith
    exact Nat.le_of_mul_le_mul_left h6 hc
  -- the first two layers
  have hL0 : #(L 0) ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => hroot a b ((hmemL _ _).mp ha) ((hmemL _ _).mp hb)
  have hL1 : 2 * (k - 1) * (m + 5) ≤ #(L 1) := by
    refine (hdeg r).trans ?_
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card fun b hb => (hmemL _ _).mpr ?_
    exact dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hb)
  have hgrow : ∀ j, j + 1 ≤ k → #(L j) ≤ #(L (j + 1)) ∧ m ^ (j + 1) ≤ #(L (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : m + 5 ≤ 2 * (k - 1) * (m + 5) := Nat.le_mul_of_pos_left _ (by omega)
      simp only [zero_add, pow_one]
      omega
    | succ j ih =>
      intro hjk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hr := hrec j hjk
      have hmv : #(L (j + 1)) ≤ m * #(L (j + 1)) := Nat.le_mul_of_pos_left _ hm
      have hstep : m * #(L (j + 1)) ≤ #(L (j + 2)) := by nlinarith
      refine ⟨hmv.trans hstep, ?_⟩
      rw [pow_succ]
      calc m ^ (j + 1) * m ≤ #(L (j + 1)) * m := Nat.mul_le_mul_right _ ih2
        _ = m * #(L (j + 1)) := mul_comm _ _
        _ ≤ #(L (j + 1 + 1)) := hstep
  obtain ⟨_, h⟩ := hgrow (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at h
  exact h.trans (card_le_univ _)

/-- No cycle of length `ℓ` passes back along an injective homomorphism. -/
lemma no_cycle_of_hom {W : Type*} {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f)
    {ℓ : ℕ} (hno : ∀ c (q : G.Walk c c), q.IsCycle → q.length ≠ ℓ) :
    ∀ c (q : H.Walk c c), q.IsCycle → q.length ≠ ℓ := fun c q hq hql =>
  hno _ (q.map f) (hq.map hf) (by rw [Walk.length_map, hql])

/-- **Layer growth, any graph.** A nonempty graph with no cycle of length `2k` (`k ≥ 3`) and
minimum degree at least `2 (k - 1) (m + 5)` (`m ≥ 1`) has at least `m ^ k` vertices. -/
theorem pow_le_card [DecidableRel G.Adj] [Nonempty V] {k m : ℕ}
    (hno : ∀ c (q : G.Walk c c), q.IsCycle → q.length ≠ 2 * k) (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hdeg : ∀ v, 2 * (k - 1) * (m + 5) ≤ G.degree v) : m ^ k ≤ Fintype.card V := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk x
  have hle := pow_le_card_of_connected (G := C.toSimpleGraph) C.connected_toSimpleGraph
    (no_cycle_of_hom C.toSimpleGraph_hom Subtype.val_injective hno) hk hm (fun v => ?_)
  · exact hle.trans (Fintype.card_subtype_le _)
  · refine (hdeg v.val).trans ?_
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn
      (fun w => if hw : w ∈ C.supp then (⟨w, hw⟩ : C.supp) else v) (fun w hw => ?_)
      (fun a ha b hb e => ?_)
    · have hvw := (mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp hw)
      have hw' : w ∈ C.supp := C.mem_supp_of_adj_mem_supp v.prop hvw
      simp only [hw', ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
      exact hvw
    · have ha' : a ∈ C.supp := C.mem_supp_of_adj_mem_supp v.prop
        ((mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp ha))
      have hb' : b ∈ C.supp := C.mem_supp_of_adj_mem_supp v.prop
        ((mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp hb))
      simp only [ha', hb', ↓reduceDIte, Subtype.mk.injEq] at e
      exact e

/-- **Bondy–Simonovits.** A graph on `n` vertices with no cycle of length `2k` (`k ≥ 3`) has at
most `2 (k - 1) (m + 5) n` edges whenever `n < m ^ k`; with `m = ⌊n ^ (1 / k)⌋ + 1` this is
`e ≤ 2 (k - 1) (n ^ (1 / k) + 6) n`. -/
theorem card_edgeFinset_le [DecidableRel G.Adj] {k m : ℕ}
    (hno : ∀ c (q : G.Walk c c), q.IsCycle → q.length ≠ 2 * k) (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hn : Fintype.card V < m ^ k) :
    #G.edgeFinset ≤ 2 * (k - 1) * (m + 5) * Fintype.card V := by
  classical
  by_contra hlt
  push Not at hlt
  have hlt' : (2 * (k - 1) * (m + 5) - 1) * Fintype.card V < #G.edgeFinset :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hlt
  obtain ⟨S, ⟨s0, hs0⟩, hS⟩ := exists_core G hlt'
  have : Nonempty S := ⟨⟨s0, hs0⟩⟩
  let f : G.comap (Subtype.val : S → V) →g G := ⟨Subtype.val, fun h => h⟩
  have h := pow_le_card (G := G.comap (Subtype.val : S → V))
    (no_cycle_of_hom f Subtype.val_injective hno) hk hm
    (fun x => (degree_comap_subtype G S x).symm ▸ hS x)
  have hSV : Fintype.card S ≤ Fintype.card V := Fintype.card_subtype_le _
  omega

end GraphClassics.BondySimonovits
