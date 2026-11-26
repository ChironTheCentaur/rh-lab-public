import GraphClassics.BondyChvatal

/-!
# Chvátal's degree condition for Hamiltonicity

`SimpleGraph.isHamiltonian_of_chvatal` (Chvátal 1972): a graph on `n ≥ 3` vertices is Hamiltonian
if for every `1 ≤ k < n / 2`, whenever at least `k` vertices have degree `≤ k`, at least `k + 1`
vertices have degree `≥ n - k`.

With degrees sorted `d₁ ≤ ⋯ ≤ dₙ` this is the usual "`d_k ≤ k` implies `d_{n-k} ≥ n - k`":
`d_k ≤ k` says that at least `k` vertices have degree `≤ k`, and `d_{n-k} ≥ n - k` that at least
`k + 1` have degree `≥ n - k`. It contains Dirac, Ore and Pósa.

## Proof

The condition survives adding edges, since degrees only grow. If some non-adjacent pair has degree
sum `≥ n`, add that edge; the larger graph is Hamiltonian by induction on the number of non-edges,
and so is `G` by the Bondy–Chvátal lemma. Otherwise every non-adjacent pair has degree sum `< n`.
If `G` is not complete, take a non-adjacent pair `u, v` with the largest degree sum and
`k = deg u ≤ deg v`. The `≥ k` non-neighbours of `v` have degree `≤ k`, so at least `k + 1`
vertices have degree `≥ n - k`; but the non-neighbours of `u` have degree `≤ deg v < n - k`, so
only the `k` neighbours of `u` can. (When `k = 0`, use the condition at `k = 1`.) So `G` is complete,
hence Hamiltonian.
-/

open Finset Classical

namespace GraphClassics.Chvatal

variable {V : Type*} [Fintype V]

/-- Chvátal's condition, in counting form. -/
def Chv (G : SimpleGraph V) : Prop :=
  ∀ k, 1 ≤ k → 2 * k < Fintype.card V → k ≤ #(univ.filter fun v => G.degree v ≤ k) →
    k + 1 ≤ #(univ.filter fun v => Fintype.card V - k ≤ G.degree v)

lemma chv_mono {G H : SimpleGraph V} (hle : G ≤ H) (h : Chv G) : Chv H := by
  intro k hk1 hk2 hlow
  have hd : ∀ v, G.degree v ≤ H.degree v := fun v => SimpleGraph.degree_le_of_le hle
  have h1 : #(univ.filter fun v => H.degree v ≤ k) ≤ #(univ.filter fun v => G.degree v ≤ k) :=
    card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact (hd v).trans hv
  have h2 := h k hk1 hk2 (hlow.trans h1)
  refine h2.trans (card_le_card fun v hv => ?_)
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact hv.trans (hd v)

/-- Non-adjacent ordered pairs of distinct vertices. -/
noncomputable def nonEdges (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)

lemma card_nonNeighbours (G : SimpleGraph V) (v : V) :
    #(univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w) + G.degree v + 1 = Fintype.card V := by
  have hs : (univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w) =
      univ \ insert v (G.neighborFinset v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
      SimpleGraph.mem_neighborFinset, not_or]
  have hv : v ∉ G.neighborFinset v := by simp
  rw [hs, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hv, card_univ,
    SimpleGraph.card_neighborFinset_eq_degree]
  have : G.degree v + 1 ≤ Fintype.card V := by
    have := card_le_univ (insert v (G.neighborFinset v))
    rwa [card_insert_of_notMem hv, SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

/-- With no closure step left, Chvátal's condition forces a complete graph. -/
lemma eq_top (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) (h : Chv G)
    (hno : ∀ u v, u ≠ v → ¬ G.Adj u v → G.degree u + G.degree v < Fintype.card V) :
    G = ⊤ := by
  by_contra hne
  have hex : (univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).Nonempty := by
    by_contra hemp
    apply hne
    ext x y
    simp only [SimpleGraph.top_adj]
    refine ⟨G.ne_of_adj, fun hxy => ?_⟩
    by_contra hxy'
    exact hemp ⟨(x, y), by simp [hxy, hxy']⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := exists_max_image _ (fun p : V × V => G.degree p.1 + G.degree p.2)
    hex
  simp only [mem_filter, mem_univ, true_and] at hab hmax
  -- order the pair so that `deg u ≤ deg v`
  obtain ⟨u, v, huv, hnadj, hle, hmax'⟩ : ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u ≤ G.degree v ∧
      ∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x + G.degree y ≤ G.degree u + G.degree v := by
    rcases le_total (G.degree a) (G.degree b) with hd | hd
    · exact ⟨a, b, hab.1, hab.2, hd, fun x y hxy hn => hmax (x, y) ⟨hxy, hn⟩⟩
    · refine ⟨b, a, Ne.symm hab.1, fun h' => hab.2 h'.symm, hd, fun x y hxy hn => ?_⟩
      have := hmax (x, y) ⟨hxy, hn⟩
      simp only at this
      omega
  have hsum := hno u v huv hnadj
  set n := Fintype.card V
  set k := G.degree u
  -- vertices of degree `≥ n - k` are neighbours of `u`
  have hhigh : 0 < k → 2 * k < n →
      (univ.filter fun w => n - k ≤ G.degree w) ⊆ G.neighborFinset u := by
    intro hk hj w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [SimpleGraph.mem_neighborFinset]
    by_contra hn
    have hnk : n - k + k = n := Nat.sub_add_cancel (by omega)
    by_cases hwu : w = u
    · subst hwu; omega
    · have := hmax' u w (Ne.symm hwu) hn
      omega
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- `k = 0`: use the condition at `1`; a vertex of degree `n - 1` is adjacent to `u`
    have hlow : 1 ≤ #(univ.filter fun w => G.degree w ≤ 1) :=
      card_pos.2 ⟨u, by simp only [mem_filter, mem_univ, true_and]; omega⟩
    have hsub : (univ.filter fun w => n - 1 ≤ G.degree w) ⊆ G.neighborFinset u := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [SimpleGraph.mem_neighborFinset]
      by_contra hn
      by_cases hwu : w = u
      · subst hwu; omega
      · have hc := card_nonNeighbours G w
        have : 1 ≤ #(univ.filter fun x => x ≠ w ∧ ¬ G.Adj w x) :=
          card_pos.2 ⟨u, by
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨Ne.symm hwu, fun h' => hn h'.symm⟩⟩
        omega
    have := (h 1 le_rfl (by omega) hlow).trans (card_le_card hsub)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  · have h2k : 2 * k < n := by omega
    have hlow : k ≤ #(univ.filter fun w => G.degree w ≤ k) := by
      have hc := card_nonNeighbours G v
      refine le_trans ?_ (card_le_card (s := univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w) ?_)
      · omega
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        have := hmax' w v hw.1 (fun h' => hw.2 h'.symm)
        omega
    have := (h k hkpos h2k hlow).trans (card_le_card (hhigh hkpos h2k))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega

lemma isHamiltonian (h3 : 3 ≤ Fintype.card V) :
    ∀ m (G : SimpleGraph V), nonEdges G = m → Chv G → G.IsHamiltonian := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm h
    by_cases hstep : ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ Fintype.card V ≤ G.degree u + G.degree v
    · obtain ⟨u, v, huv, hnadj, hdeg⟩ := hstep
      refine G.isHamiltonian_of_isHamiltonian_sup_edge huv hdeg ?_
      have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
      refine ih (nonEdges (G ⊔ SimpleGraph.edge u v)) ?_ _ rfl (chv_mono hle h)
      rw [← hm]
      refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, fun h' => hp.2 (hle h')⟩
      · have : (u, v) ∈ univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
          simp [huv, hnadj]
        have := hsub this
        have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v := by
          simp [SimpleGraph.edge_adj, huv]
        simp only [mem_filter, mem_univ, true_and] at this
        exact this.2 hadj
    · push Not at hstep
      rw [eq_top G h3 h hstep]
      exact SimpleGraph.isHamiltonian_top h3

end GraphClassics.Chvatal

open Finset Classical in
/-- **Chvátal's theorem**: a graph on `n ≥ 3` vertices is Hamiltonian if for every `1 ≤ k < n/2`,
whenever at least `k` vertices have degree `≤ k`, at least `k + 1` vertices have degree `≥ n - k`
(with sorted degrees: `d_k ≤ k → d_{n-k} ≥ n - k`). -/
theorem SimpleGraph.isHamiltonian_of_chvatal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h3 : 3 ≤ Fintype.card V)
    (hch : ∀ k, 1 ≤ k → 2 * k < Fintype.card V →
      k ≤ #(univ.filter fun v => G.degree v ≤ k) →
      k + 1 ≤ #(univ.filter fun v => Fintype.card V - k ≤ G.degree v)) :
    G.IsHamiltonian :=
  GraphClassics.Chvatal.isHamiltonian h3 _ G rfl hch

open Finset Classical in
/-- **Pósa's theorem**: a graph on `n ≥ 3` vertices is Hamiltonian if for every `1 ≤ k < (n-1)/2`
fewer than `k` vertices have degree `≤ k`, and, when `n = 2k + 1` is odd, at most `k` vertices have
degree `≤ k`. -/
theorem SimpleGraph.isHamiltonian_of_posa {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h3 : 3 ≤ Fintype.card V)
    (hp1 : ∀ k, 1 ≤ k → 2 * k + 1 < Fintype.card V → #(univ.filter fun v => G.degree v ≤ k) < k)
    (hp2 : ∀ k, 2 * k + 1 = Fintype.card V → #(univ.filter fun v => G.degree v ≤ k) ≤ k) :
    G.IsHamiltonian := by
  refine G.isHamiltonian_of_chvatal h3 fun k hk1 hk2 hlow => ?_
  rcases Nat.lt_or_ge (2 * k + 1) (Fintype.card V) with hlt | hge
  · exact absurd hlow (not_le.2 (hp1 k hk1 hlt))
  · have hn : 2 * k + 1 = Fintype.card V := by omega
    have hle := hp2 k hn
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun v => G.degree v ≤ k)
    have hcongr : (univ.filter fun v => ¬ G.degree v ≤ k) =
        univ.filter fun v => Fintype.card V - k ≤ G.degree v := by
      refine filter_congr fun v _ => ?_
      omega
    rw [hcongr, card_univ] at hsplit
    omega
