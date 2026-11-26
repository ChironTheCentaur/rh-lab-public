import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Small Ramsey numbers

`R(3,3) = 6`, `R(3,4) = 9`, `R(3,5) = 14` and `R(4,4) = 18` (Greenwood–Gleason 1955):

* upper bounds: every graph on `R(s,t)` vertices has an `s`-clique or an independent `t`-set
  (`SimpleGraph.ramsey_three_four`, `ramsey_three_five`, `ramsey_four_four`; `R(3,3) ≤ 6` is
  `SimpleGraph.not_cliqueFree_three_or_not_cliqueFree_three_compl` in `Ramsey.lean`);
* lower bounds: explicit circulant graphs on `R(s,t) - 1` vertices with neither
  (`exists_ramsey_three_three_lower`, ...): the 5-cycle, the Wagner graph on 8 vertices, the
  cubic-residue graph on 13 vertices and the Paley graph on 17 vertices.

## Proof

`Arrows V s t m` says that every set of `m` vertices of every graph on `V` contains an `s`-clique
or an independent `t`-set. The Erdős–Szekeres step `R(s+1,t+1) ≤ R(s,t+1) + R(s+1,t)` splits the
other vertices at a vertex into neighbours and non-neighbours; when both terms are even, a set of
one fewer vertices would have every vertex of odd degree `R(s,t+1) - 1` inside it, which the
handshake lemma forbids (Greenwood–Gleason). The lower bounds are checked by `decide` over all
vertex tuples.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.SmallRamsey

open Finset SimpleGraph

section Arrows

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (V) in
/-- Every set of at least `m` vertices of every graph on `V` contains an `s`-clique or an
independent set of `t` vertices. -/
def Arrows (s t m : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) (W : Finset V), m ≤ #W →
    (∃ K ⊆ W, G.IsNClique s K) ∨ (∃ K ⊆ W, Gᶜ.IsNClique t K)

lemma Arrows.symm {s t m : ℕ} (h : Arrows V s t m) : Arrows V t s m := by
  intro G W hW
  rcases h Gᶜ W hW with ⟨K, hK, h1⟩ | ⟨K, hK, h2⟩
  · exact Or.inr ⟨K, hK, h1⟩
  · exact Or.inl ⟨K, hK, by simpa using h2⟩

lemma arrows_two (t : ℕ) : Arrows V 2 t t := by
  intro G W hW
  by_cases hedge : ∃ a ∈ W, ∃ b ∈ W, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := hedge
    refine Or.inl ⟨{a, b}, ?_, ⟨by rw [coe_pair]; exact isClique_pair.2 fun _ => hab,
      card_pair hab.ne⟩⟩
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · push Not at hedge
    obtain ⟨K, hKW, hK⟩ := exists_subset_card_eq hW
    refine Or.inr ⟨K, hKW, ⟨fun x hx y hy hxy => ?_, hK⟩⟩
    rw [compl_adj]
    exact ⟨hxy, hedge x (hKW hx) y (hKW hy)⟩

/-- Splitting the rest of `W` at `v` into neighbours `N` and non-neighbours `M`. -/
lemma split (G : SimpleGraph V) (W : Finset V) {v : V} (hv : v ∈ W) :
    #((W.erase v).filter (G.Adj v)) + #((W.erase v).filter fun w => ¬ G.Adj v w) = #W - 1 := by
  rw [card_filter_add_card_filter_not, card_erase_of_mem hv]

lemma clique_of_nbrs {s t a : ℕ} (h1 : Arrows V s (t + 1) a) (G : SimpleGraph V)
    (W : Finset V) {v : V} (hv : v ∈ W) (hN : a ≤ #((W.erase v).filter (G.Adj v))) :
    (∃ K ⊆ W, G.IsNClique (s + 1) K) ∨ (∃ K ⊆ W, Gᶜ.IsNClique (t + 1) K) := by
  have hsub : (W.erase v).filter (G.Adj v) ⊆ W := fun x hx => mem_of_mem_erase (mem_filter.1 hx).1
  rcases h1 G _ hN with ⟨K, hK, hc⟩ | ⟨K, hK, hc⟩
  · refine Or.inl ⟨insert v K, insert_subset hv (hK.trans hsub), hc.insert fun w hw => ?_⟩
    exact (mem_filter.1 (hK hw)).2
  · exact Or.inr ⟨K, hK.trans hsub, hc⟩

lemma clique_of_nonnbrs {s t b : ℕ} (h2 : Arrows V (s + 1) t b) (G : SimpleGraph V)
    (W : Finset V) {v : V} (hv : v ∈ W)
    (hM : b ≤ #((W.erase v).filter fun w => ¬ G.Adj v w)) :
    (∃ K ⊆ W, G.IsNClique (s + 1) K) ∨ (∃ K ⊆ W, Gᶜ.IsNClique (t + 1) K) := by
  have hsub : ((W.erase v).filter fun w => ¬ G.Adj v w) ⊆ W :=
    fun x hx => mem_of_mem_erase (mem_filter.1 hx).1
  rcases h2 G _ hM with ⟨K, hK, hc⟩ | ⟨K, hK, hc⟩
  · exact Or.inl ⟨K, hK.trans hsub, hc⟩
  · refine Or.inr ⟨insert v K, insert_subset hv (hK.trans hsub), hc.insert fun w hw => ?_⟩
    have := mem_filter.1 (hK hw)
    rw [compl_adj]
    exact ⟨(ne_of_mem_erase this.1).symm, this.2⟩

/-- The Erdős–Szekeres step `R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t)`. -/
lemma arrows_step {s t a b : ℕ} (h1 : Arrows V s (t + 1) a) (h2 : Arrows V (s + 1) t b)
    (ha : 1 ≤ a) : Arrows V (s + 1) (t + 1) (a + b) := by
  intro G W hW
  obtain ⟨v, hv⟩ : W.Nonempty := card_pos.1 (by omega)
  have hs := split G W hv
  by_cases hN : a ≤ #((W.erase v).filter (G.Adj v))
  · exact clique_of_nbrs h1 G W hv hN
  · exact clique_of_nonnbrs h2 G W hv (by omega)

/-- The Greenwood–Gleason step: when `R(s, t+1)` and `R(s+1, t)` are both even,
`R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t) - 1`. -/
lemma arrows_step_even {s t a b : ℕ} (h1 : Arrows V s (t + 1) a) (h2 : Arrows V (s + 1) t b)
    (ha : Even a) (hb : Even b) (ha1 : 1 ≤ a) :
    Arrows V (s + 1) (t + 1) (a + b - 1) := by
  intro G W hW
  by_cases hbig : a + b ≤ #W
  · exact arrows_step h1 h2 ha1 G W hbig
  by_contra hno
  have hW' : #W = a + b - 1 := by omega
  -- every vertex of `W` has exactly `a - 1` neighbours in `W`
  have hdeg : ∀ v ∈ W, #((W.erase v).filter (G.Adj v)) = a - 1 := by
    intro v hv
    have hs := split G W hv
    have hN : ¬ a ≤ #((W.erase v).filter (G.Adj v)) :=
      fun h => hno (clique_of_nbrs h1 G W hv h)
    have hM : ¬ b ≤ #((W.erase v).filter fun w => ¬ G.Adj v w) :=
      fun h => hno (clique_of_nonnbrs h2 G W hv h)
    omega
  -- the handshake lemma for the graph induced on `W`
  let K : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ W ∧ y ∈ W
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hKdeg : ∀ v, K.degree v = if v ∈ W then a - 1 else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hv
    · rw [← hdeg v hv]
      congr 1
      ext w
      simp only [mem_neighborFinset, mem_filter, mem_erase]
      constructor
      · rintro ⟨h, -, hw⟩
        exact ⟨⟨h.ne.symm, hw⟩, h⟩
      · rintro ⟨⟨-, hw⟩, h⟩
        exact ⟨h, hv, hw⟩
    · rw [card_eq_zero]
      ext w
      simp only [mem_neighborFinset, notMem_empty, iff_false]
      exact fun h => hv h.2.1
  have hsum := K.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun v _ => hKdeg v), ← sum_filter, sum_const, smul_eq_mul,
    filter_mem_eq_inter, univ_inter, hW'] at hsum
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have : (a + b - 1) * (a - 1) % 2 = 1 := by
    rw [Nat.mul_mod]
    have h1 : (a + b - 1) % 2 = 1 := by omega
    have h2 : (a - 1) % 2 = 1 := by omega
    rw [h1, h2]
  omega

lemma arrows_univ {s t m : ℕ} (h : Arrows V s t m) (G : SimpleGraph V)
    (hV : m ≤ Fintype.card V) : ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t := by
  rcases h G univ (by simpa using hV) with ⟨K, -, hK⟩ | ⟨K, -, hK⟩
  · exact Or.inl fun hf => hf K hK
  · exact Or.inr fun hf => hf K hK

lemma arrows33 : Arrows V 3 3 6 := arrows_step (arrows_two 3) (arrows_two 3).symm (by decide)

lemma arrows34 : Arrows V 3 4 9 :=
  arrows_step_even (arrows_two 4) arrows33 (by decide) (by decide) (by decide)

lemma arrows35 : Arrows V 3 5 14 := arrows_step (arrows_two 5) arrows34 (by decide)

lemma arrows44 : Arrows V 4 4 18 := arrows_step arrows34 arrows34.symm (by decide)

end Arrows

/-! ### Extracting the vertices of small cliques -/

variable {W : Type*} {H : SimpleGraph W}

lemma exists_of_isNClique_three [DecidableEq W] {s : Finset W} (hs : H.IsNClique 3 s) :
    ∃ a b c, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c := by
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
  exact ⟨a, b, c, hab, hac, hbc⟩

lemma exists_of_isNClique_four [DecidableEq W] {s : Finset W} (hs : H.IsNClique 4 s) :
    ∃ a b c d, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c ∧ H.Adj a d ∧ H.Adj b d ∧ H.Adj c d := by
  obtain ⟨d, t, hdt, rfl, ht⟩ := card_eq_succ.1 hs.card_eq
  have ht3 : H.IsNClique 3 t := ⟨hs.isClique.subset (subset_insert _ _), ht⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 ht3
  have hd : ∀ x ∈ ({a, b, c} : Finset W), H.Adj x d := fun x hx =>
    hs.isClique (mem_insert_of_mem hx) (mem_insert_self _ _) (fun h => hdt (h ▸ hx))
  exact ⟨a, b, c, d, hab, hac, hbc, hd a (by simp), hd b (by simp), hd c (by simp)⟩

lemma exists_of_isNClique_five [DecidableEq W] {s : Finset W} (hs : H.IsNClique 5 s) :
    ∃ a b c d e, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c ∧ H.Adj a d ∧ H.Adj b d ∧ H.Adj c d ∧
      H.Adj a e ∧ H.Adj b e ∧ H.Adj c e ∧ H.Adj d e := by
  obtain ⟨e, t, het, rfl, ht⟩ := card_eq_succ.1 hs.card_eq
  have ht4 : H.IsNClique 4 t := ⟨hs.isClique.subset (subset_insert _ _), ht⟩
  have he : ∀ x ∈ t, H.Adj x e := fun x hx =>
    hs.isClique (mem_insert_of_mem hx) (mem_insert_self _ _) (fun h => het (h ▸ hx))
  obtain ⟨d, u, hdu, rfl, hu⟩ := card_eq_succ.1 ht4.card_eq
  have hu3 : H.IsNClique 3 u := ⟨ht4.isClique.subset (subset_insert _ _), hu⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hu3
  have hd : ∀ x ∈ ({a, b, c} : Finset W), H.Adj x d := fun x hx =>
    ht4.isClique (mem_insert_of_mem hx) (mem_insert_self _ _) (fun h => hdu (h ▸ hx))
  exact ⟨a, b, c, d, e, hab, hac, hbc, hd a (by simp), hd b (by simp), hd c (by simp),
    he a (by simp), he b (by simp), he c (by simp), he d (by simp)⟩

/-! ### The circulant graphs

Each graph lives on `Fin n` and joins `i` and `j` when `(j - i) mod n` lies in a set of
differences closed under negation, given as a `Bool` function. -/

/-- Differences of the 5-cycle. -/
def d5 (k : ℕ) : Bool := k == 1 || k == 4

/-- Differences of the Wagner graph (Möbius ladder) on 8 vertices. -/
def d8 (k : ℕ) : Bool := k == 1 || k == 4 || k == 7

/-- Differences of the cubic-residue graph on 13 vertices (nonzero cubes mod 13). -/
def d13 (k : ℕ) : Bool := k == 1 || k == 5 || k == 8 || k == 12

/-- Differences of the Paley graph on 17 vertices (nonzero squares mod 17). -/
def d17 (k : ℕ) : Bool :=
  k == 1 || k == 2 || k == 4 || k == 8 || k == 9 || k == 13 || k == 15 || k == 16

/-- The 5-cycle. -/
def c5 : SimpleGraph (Fin 5) where
  Adj i j := d5 ((j.val + 5 - i.val) % 5) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

/-- The Wagner graph (Möbius ladder) on 8 vertices. -/
def wagner : SimpleGraph (Fin 8) where
  Adj i j := d8 ((j.val + 8 - i.val) % 8) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

/-- The cubic-residue graph on 13 vertices. -/
def cubic13 : SimpleGraph (Fin 13) where
  Adj i j := d13 ((j.val + 13 - i.val) % 13) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

/-- The Paley graph on 17 vertices. -/
def paley17 : SimpleGraph (Fin 17) where
  Adj i j := d17 ((j.val + 17 - i.val) % 17) = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

instance : DecidableRel c5.Adj := fun _ _ => inferInstanceAs (Decidable (d5 _ = true))
instance : DecidableRel wagner.Adj := fun _ _ => inferInstanceAs (Decidable (d8 _ = true))
instance : DecidableRel cubic13.Adj := fun _ _ => inferInstanceAs (Decidable (d13 _ = true))
instance : DecidableRel paley17.Adj := fun _ _ => inferInstanceAs (Decidable (d17 _ = true))

lemma cliqueFree_three_of {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : ∀ a b c, H.Adj a b → H.Adj a c → ¬ H.Adj b c) : H.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_of_isNClique_three hs
  exact h a b c hab hac hbc

lemma cliqueFree_four_of {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : ∀ a b c d, H.Adj a b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d → ¬ H.Adj c d) :
    H.CliqueFree 4 := by
  intro s hs
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩ := exists_of_isNClique_four hs
  exact h a b c d h1 h2 h3 h4 h5 h6

lemma cliqueFree_five_of {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : ∀ a b c d e, H.Adj a b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d →
      H.Adj c d → H.Adj a e → H.Adj b e → H.Adj c e → ¬ H.Adj d e) :
    H.CliqueFree 5 := by
  intro s hs
  obtain ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_of_isNClique_five hs
  exact h a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-! The finite checks behind the lower bounds, each a `decide` over vertex tuples (the larger
ones need a higher instance-size limit to state the nested `∀`). -/

lemma c5_three : ∀ a b c : Fin 5, c5.Adj a b → c5.Adj a c → ¬ c5.Adj b c := by decide

lemma c5_compl_three : ∀ a b c : Fin 5, c5ᶜ.Adj a b → c5ᶜ.Adj a c → ¬ c5ᶜ.Adj b c := by
  decide

lemma wagner_three : ∀ a b c : Fin 8, wagner.Adj a b → wagner.Adj a c → ¬ wagner.Adj b c := by
  decide

lemma wagner_compl_four : ∀ a b c d : Fin 8, wagnerᶜ.Adj a b → wagnerᶜ.Adj a c →
    wagnerᶜ.Adj b c → wagnerᶜ.Adj a d → wagnerᶜ.Adj b d → ¬ wagnerᶜ.Adj c d := by
  decide

lemma cubic13_three : ∀ a b c : Fin 13, cubic13.Adj a b → cubic13.Adj a c →
    ¬ cubic13.Adj b c := by
  decide

/-- Rotation is an automorphism of the complement of `cubic13`. -/
lemma cubic13_compl_shift :
    ∀ a i j : Fin 13, cubic13ᶜ.Adj i j → cubic13ᶜ.Adj (i - a) (j - a) := by
  decide

set_option synthInstance.maxSize 1000000 in
lemma cubic13_compl_five_zero : ∀ b c d e : Fin 13, cubic13ᶜ.Adj 0 b → cubic13ᶜ.Adj 0 c →
    cubic13ᶜ.Adj b c → cubic13ᶜ.Adj 0 d → cubic13ᶜ.Adj b d → cubic13ᶜ.Adj c d →
    cubic13ᶜ.Adj 0 e → cubic13ᶜ.Adj b e → cubic13ᶜ.Adj c e → ¬ cubic13ᶜ.Adj d e := by
  decide

/-- The complement of `cubic13` has no 5-clique: rotate the first vertex to `0`. -/
lemma cubic13_compl_five : ∀ a b c d e : Fin 13, cubic13ᶜ.Adj a b → cubic13ᶜ.Adj a c →
    cubic13ᶜ.Adj b c → cubic13ᶜ.Adj a d → cubic13ᶜ.Adj b d → cubic13ᶜ.Adj c d →
    cubic13ᶜ.Adj a e → cubic13ᶜ.Adj b e → cubic13ᶜ.Adj c e → ¬ cubic13ᶜ.Adj d e := by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have s := cubic13_compl_shift a
  have h0 : ∀ x, cubic13ᶜ.Adj a x → cubic13ᶜ.Adj 0 (x - a) := fun x h => by
    simpa using s a x h
  exact cubic13_compl_five_zero _ _ _ _ (h0 _ h1) (h0 _ h2) (s _ _ h3) (h0 _ h4) (s _ _ h5)
    (s _ _ h6) (h0 _ h7) (s _ _ h8) (s _ _ h9) (s _ _ h10)

set_option synthInstance.maxSize 1000000 in
lemma paley17_four : ∀ a b c d : Fin 17, paley17.Adj a b → paley17.Adj a c →
    paley17.Adj b c → paley17.Adj a d → paley17.Adj b d → ¬ paley17.Adj c d := by
  decide

set_option synthInstance.maxSize 1000000 in
lemma paley17_compl_four : ∀ a b c d : Fin 17, paley17ᶜ.Adj a b → paley17ᶜ.Adj a c →
    paley17ᶜ.Adj b c → paley17ᶜ.Adj a d → paley17ᶜ.Adj b d → ¬ paley17ᶜ.Adj c d := by
  decide

end GraphClassics.SmallRamsey

open GraphClassics.SmallRamsey

/-- **`R(3, 4) ≤ 9`** (Greenwood–Gleason 1955): every graph on at least 9 vertices has a
triangle or 4 pairwise non-adjacent vertices. -/
theorem SimpleGraph.ramsey_three_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : 9 ≤ Fintype.card V) : ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 4 := by
  classical
  exact arrows_univ arrows34 G h

/-- **`R(3, 5) ≤ 14`** (Greenwood–Gleason 1955). -/
theorem SimpleGraph.ramsey_three_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : 14 ≤ Fintype.card V) : ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 5 := by
  classical
  exact arrows_univ arrows35 G h

/-- **`R(4, 4) ≤ 18`** (Greenwood–Gleason 1955). -/
theorem SimpleGraph.ramsey_four_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : 18 ≤ Fintype.card V) : ¬ G.CliqueFree 4 ∨ ¬ Gᶜ.CliqueFree 4 := by
  classical
  exact arrows_univ arrows44 G h

/-- **`R(3, 3) > 5`**: the 5-cycle has no triangle and no 3 pairwise non-adjacent vertices. -/
theorem exists_ramsey_three_three_lower :
    ∃ G : SimpleGraph (Fin 5), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 3 :=
  ⟨c5, cliqueFree_three_of c5_three, cliqueFree_three_of c5_compl_three⟩

/-- **`R(3, 4) > 8`**: the Wagner graph on 8 vertices has no triangle and no 4 pairwise
non-adjacent vertices. -/
theorem exists_ramsey_three_four_lower :
    ∃ G : SimpleGraph (Fin 8), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 4 :=
  ⟨wagner, cliqueFree_three_of wagner_three, cliqueFree_four_of wagner_compl_four⟩

/-- **`R(3, 5) > 13`**: the cubic-residue graph on 13 vertices has no triangle and no 5
pairwise non-adjacent vertices. -/
theorem exists_ramsey_three_five_lower :
    ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 5 :=
  ⟨cubic13, cliqueFree_three_of cubic13_three, cliqueFree_five_of cubic13_compl_five⟩

/-- **`R(4, 4) > 17`**: the Paley graph on 17 vertices has no 4-clique and no 4 pairwise
non-adjacent vertices. -/
theorem exists_ramsey_four_four_lower :
    ∃ G : SimpleGraph (Fin 17), G.CliqueFree 4 ∧ Gᶜ.CliqueFree 4 :=
  ⟨paley17, cliqueFree_four_of paley17_four, cliqueFree_four_of paley17_compl_four⟩
