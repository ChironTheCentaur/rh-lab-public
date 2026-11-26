import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Mader's theorem

A graph of average degree at least `4k` (`k ≥ 1`) has a `(k + 1)`-connected subgraph
(Mader 1972, in the form of Diestel, *Graph Theory*, Thm 1.4.3):
`SimpleGraph.exists_connected_induce_sdiff_of_four_mul_le_average_degree`.

`(k + 1)`-connected is stated for the vertex set `H` of the subgraph: `H` has more than `k + 1`
vertices, and the subgraph induced on `H \ X` is connected for every `X ⊆ H` with `|X| ≤ k`.

## Proof

Count ordered adjacent pairs, `P(W) = 2 e(W)`. Among vertex sets `W` with `|W| ≥ 2k` and
`P(W) > 4k(|W| - k)` (the whole graph is one), take `H` of least size. Then `|H| ≠ 2k`, since
`P(W) ≤ |W|(|W| - 1)`. Every vertex of `H` has more than `2k` neighbours in `H`, or deleting it
would give a smaller such set. If deleting `X` with `|X| ≤ k` disconnects `H`, split `H \ X`
into parts `A`, `B` with no edge between them: `A ∪ X` and `B ∪ X` each contain a vertex with
all its neighbours inside, so each has more than `2k` vertices, and each is smaller than `H`, so
`P(A ∪ X) + P(B ∪ X) ≤ 4k(|A ∪ X| + |B ∪ X| - 2k) ≤ 4k(|H| - k)`, while every adjacent pair of
`H` lies in one of them.
-/

open Finset

namespace GraphClassics.Mader

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs inside `W` (twice the number of edges inside `W`). -/
def P (W : Finset V) : ℕ := #((W ×ˢ W).filter fun p => G.Adj p.1 p.2)

variable {G}

lemma P_mono {W W' : Finset V} (h : W ⊆ W') : P G W ≤ P G W' :=
  card_le_card (filter_subset_filter _ (product_subset_product h h))

lemma P_le (W : Finset V) [DecidableEq V] : P G W ≤ #W * #W - #W := by
  rw [← offDiag_card]
  refine card_le_card fun p hp => ?_
  rw [mem_filter, mem_product] at hp
  exact mem_offDiag.2 ⟨hp.1.1, hp.1.2, hp.2.ne⟩

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, #(W.filter (G.Adj v)) := by
  rw [P, card_filter, sum_product]
  exact sum_congr rfl fun v _ => (card_filter _ _).symm

lemma P_erase [DecidableEq V] (W : Finset V) (v : V) :
    P G W ≤ P G (W.erase v) + 2 * #(W.filter (G.Adj v)) := by
  set N := W.filter (G.Adj v)
  have hsub : (W ×ˢ W).filter (fun p => G.Adj p.1 p.2) ⊆
      ((W.erase v ×ˢ W.erase v).filter fun p => G.Adj p.1 p.2) ∪ (({v} ×ˢ N) ∪ (N ×ˢ {v})) := by
    intro p hp
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ q, q = p := ⟨p, rfl⟩
    simp only [mem_filter, mem_product] at hp
    by_cases ha : a = v
    · subst ha
      exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨mem_singleton_self _,
        mem_filter.2 ⟨hp.1.2, hp.2⟩⟩))
    by_cases hb : b = v
    · subst hb
      exact mem_union_right _ (mem_union_right _ (mem_product.2
        ⟨mem_filter.2 ⟨hp.1.1, hp.2.symm⟩, mem_singleton_self _⟩))
    exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨ha, hp.1.1⟩,
      mem_erase.2 ⟨hb, hp.1.2⟩⟩, hp.2⟩)
  calc P G W ≤ _ := card_le_card hsub
    _ ≤ P G (W.erase v) + #(({v} ×ˢ N) ∪ (N ×ˢ {v})) := card_union_le _ _
    _ ≤ P G (W.erase v) + (#({v} ×ˢ N) + #(N ×ˢ {v})) :=
        Nat.add_le_add_left (card_union_le _ _) _
    _ = _ := by rw [card_product, card_product, card_singleton]; omega

lemma P_split [DecidableEq V] {A B X : Finset V} (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    P G (A ∪ B ∪ X) ≤ P G (A ∪ X) + P G (B ∪ X) := by
  refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ q, q = p := ⟨p, rfl⟩
  simp only [mem_filter, mem_product, mem_union] at hp ⊢
  obtain ⟨⟨ha, hb⟩, hab⟩ := hp
  rcases ha with (ha | ha) | ha <;> rcases hb with (hb | hb) | hb
  all_goals first
    | exact Or.inl ⟨⟨by tauto, by tauto⟩, hab⟩
    | exact Or.inr ⟨⟨by tauto, by tauto⟩, hab⟩

/-- The sets the proof minimizes over. -/
def Good (k : ℕ) (W : Finset V) : Prop := 2 * k ≤ #W ∧ 4 * k * #W < P G W + 4 * k * k

lemma main [Fintype V] [DecidableEq V] {k : ℕ} (hgood : Good (G := G) k univ) :
    ∃ H : Finset V, k + 1 < #H ∧ ∀ X ⊆ H, #X ≤ k → (G.induce (↑(H \ X) : Set V)).Connected := by
  classical
  obtain ⟨H, hH, hmin⟩ := exists_min_image ((univ : Finset (Finset V)).filter (Good (G := G) k))
    card ⟨univ, mem_filter.2 ⟨mem_univ _, hgood⟩⟩
  have hHg : Good (G := G) k H := (mem_filter.1 hH).2
  have hmin' : ∀ W, Good (G := G) k W → #H ≤ #W := fun W hW =>
    hmin W (mem_filter.2 ⟨mem_univ _, hW⟩)
  obtain ⟨h2k, hP⟩ := hHg
  have hPle := P_le (G := G) H
  -- `|H| > 2k`
  have hH2k : 2 * k + 1 ≤ #H := by
    by_contra hlt
    have he : #H = 2 * k := by omega
    rw [he] at hP hPle
    have : 2 * k * (2 * k) - 2 * k + 4 * k * k ≤ 4 * k * (2 * k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : 2 * k ≤ 2 * k * (2 * k) := Nat.le_mul_of_pos_right _ (by omega)
        zify [this]
        nlinarith
    omega
  -- every vertex of `H` has more than `2k` neighbours in `H`
  have hdeg : ∀ v ∈ H, 2 * k < #(H.filter (G.Adj v)) := by
    intro v hv
    by_contra hle
    push Not at hle
    have hcard : #(H.erase v) = #H - 1 := card_erase_of_mem hv
    have := hmin' (H.erase v) ⟨by omega, by
      have := P_erase (G := G) H v
      rw [hcard]
      have h1 : 4 * k * (#H - 1) + 4 * k = 4 * k * #H := by
        rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
      omega⟩
    omega
  refine ⟨H, ?_, fun X hXH hXk => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨v, hv⟩ : H.Nonempty := card_pos.1 (by omega)
      obtain ⟨w, hw⟩ := card_pos.1 (hdeg v hv)
      obtain ⟨hwH, hvw⟩ := mem_filter.1 hw
      exact one_lt_card.2 ⟨v, hv, w, hwH, hvw.ne⟩
    · omega
  -- connectivity
  have hne : (H \ X).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hXH]
    omega
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨hne.choose, by simpa using hne.choose_spec⟩⟩⟩
  by_contra huv
  set A := (H \ X).filter fun w =>
    ∃ hw : w ∈ (↑(H \ X) : Set V), (G.induce (↑(H \ X) : Set V)).Reachable u ⟨w, hw⟩
  set B := (H \ X) \ A
  have huA : u.1 ∈ A := mem_filter.2 ⟨u.2, u.2, SimpleGraph.Reachable.refl _⟩
  have hvB : v.1 ∈ B := by
    refine mem_sdiff.2 ⟨v.2, fun h => huv ?_⟩
    obtain ⟨hw, hr⟩ := (mem_filter.1 h).2
    exact hr
  have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨hbY, hbA⟩ := mem_sdiff.1 hb
    obtain ⟨haY, hwa, hr⟩ := mem_filter.1 ha
    refine hbA (mem_filter.2 ⟨hbY, hbY, hr.trans (SimpleGraph.Adj.reachable ?_)⟩)
    simpa using hab
  have hAY : A ⊆ (H \ X) := filter_subset _ _
  have hYH : (H \ X) ⊆ H := sdiff_subset
  -- sizes of the two sides
  have hside : ∀ (C D : Finset V), C ⊆ (H \ X) → D ⊆ (H \ X) → Disjoint C D →
      (∀ c ∈ C, ∀ w ∈ H, G.Adj c w → w ∈ C ∪ X) → ∀ c ∈ C, D.Nonempty →
      2 * k ≤ #(C ∪ X) ∧ #(C ∪ X) < #H := by
    intro C D hC hD hCD hnb c hc hDne
    constructor
    · have := hdeg c (hYH (hC hc))
      have hsub : H.filter (G.Adj c) ⊆ C ∪ X := fun w hw =>
        hnb c hc w (mem_filter.1 hw).1 (mem_filter.1 hw).2
      have := card_le_card hsub
      omega
    · obtain ⟨d, hd⟩ := hDne
      refine card_lt_card (ssubset_of_subset_of_ne (union_subset (hC.trans hYH) hXH) ?_)
      intro heq
      have hdH : d ∈ H := hYH (hD hd)
      rw [← heq, mem_union] at hdH
      rcases hdH with h | h
      · exact disjoint_left.1 hCD h hd
      · exact (mem_sdiff.1 (hD hd)).2 h
  have hAB' : Disjoint A B := disjoint_sdiff
  have hnbA : ∀ c ∈ A, ∀ w ∈ H, G.Adj c w → w ∈ A ∪ X := by
    intro c hc w hw hcw
    by_cases hwX : w ∈ X
    · exact mem_union_right _ hwX
    by_cases hwA : w ∈ A
    · exact mem_union_left _ hwA
    exact absurd hcw (hAB c hc w (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hw, hwX⟩, hwA⟩))
  have hnbB : ∀ c ∈ B, ∀ w ∈ H, G.Adj c w → w ∈ B ∪ X := by
    intro c hc w hw hcw
    by_cases hwX : w ∈ X
    · exact mem_union_right _ hwX
    by_cases hwA : w ∈ A
    · exact absurd hcw.symm (hAB w hwA c hc)
    exact mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hw, hwX⟩, hwA⟩)
  obtain ⟨hA1, hA2⟩ := hside A B hAY sdiff_subset hAB' hnbA _ huA ⟨_, hvB⟩
  obtain ⟨hB1, hB2⟩ := hside B A sdiff_subset hAY hAB'.symm hnbB _ hvB ⟨_, huA⟩
  -- the two sides are not good, so their pair counts are small
  have hAbad : P G (A ∪ X) + 4 * k * k ≤ 4 * k * #(A ∪ X) := by
    by_contra h; push Not at h; exact absurd (hmin' _ ⟨hA1, h⟩) (by omega)
  have hBbad : P G (B ∪ X) + 4 * k * k ≤ 4 * k * #(B ∪ X) := by
    by_contra h; push Not at h; exact absurd (hmin' _ ⟨hB1, h⟩) (by omega)
  have hHeq : H = A ∪ B ∪ X := by
    ext w
    simp only [mem_union]
    constructor
    · intro hw
      by_cases hwX : w ∈ X
      · exact Or.inr hwX
      by_cases hwA : w ∈ A
      · exact Or.inl (Or.inl hwA)
      exact Or.inl (Or.inr (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hw, hwX⟩, hwA⟩))
    · rintro ((h | h) | h)
      · exact hYH (hAY h)
      · exact hYH (mem_sdiff.1 h).1
      · exact hXH h
  have hsplit := P_split (G := G) (X := X) hAB
  rw [← hHeq] at hsplit
  have hcards : #(A ∪ X) + #(B ∪ X) ≤ #H + k := by
    have h1 := card_union_of_disjoint (disjoint_of_subset_left hAY disjoint_sdiff_self_left)
      (s := A) (t := X)
    have h2 := card_union_of_disjoint
      (disjoint_of_subset_left sdiff_subset disjoint_sdiff_self_left) (s := B) (t := X)
    have h3 : #A + #B = #(H \ X) := by rw [← card_union_of_disjoint hAB', union_sdiff_of_subset hAY]
    have h4 : #(H \ X) = #H - #X := card_sdiff_of_subset hXH
    have h5 := card_le_card hXH
    omega
  have : 4 * k * (#(A ∪ X) + #(B ∪ X)) ≤ 4 * k * (#H + k) := Nat.mul_le_mul_left _ hcards
  nlinarith

end GraphClassics.Mader

open GraphClassics.Mader in
/-- **Mader's theorem** (Diestel's form). If `k ≥ 1` and the average degree of a finite
nonempty graph is at least `4k` (`4k · |V| ≤ 2|E|`), then some vertex set `H` with more than
`k + 1` vertices induces a `(k + 1)`-connected subgraph: removing any `k` of its vertices leaves
it connected. -/
theorem SimpleGraph.exists_connected_induce_sdiff_of_four_mul_le_average_degree {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 0 < k) (hdeg : 4 * k * Fintype.card V ≤ 2 * #G.edgeFinset) :
    ∃ H : Finset V, k + 1 < #H ∧ ∀ X ⊆ H, #X ≤ k → (G.induce (↑(H \ X) : Set V)).Connected := by
  classical
  refine main ⟨?_, ?_⟩
  · have hP : P G univ = 2 * #G.edgeFinset := by
      rw [P_eq_sum, ← G.sum_degrees_eq_twice_card_edges]
      exact sum_congr rfl fun v _ => by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    have hle := P_le (G := G) (univ : Finset V)
    rw [hP, card_univ] at hle
    have hn : 0 < Fintype.card V := Fintype.card_pos
    rw [card_univ]
    by_contra hlt
    push Not at hlt
    have : Fintype.card V * Fintype.card V - Fintype.card V < 4 * k * Fintype.card V := by
      have : Fintype.card V ≤ Fintype.card V * Fintype.card V := Nat.le_mul_self _
      zify [this]
      nlinarith
    omega
  · have hP : P G univ = 2 * #G.edgeFinset := by
      rw [P_eq_sum, ← G.sum_degrees_eq_twice_card_edges]
      exact sum_congr rfl fun v _ => by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    rw [hP, card_univ]
    have : 0 < 4 * k * k := by positivity
    omega
