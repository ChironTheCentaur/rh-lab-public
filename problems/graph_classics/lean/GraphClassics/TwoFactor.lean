import GraphClassics.RegularMatching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Sum

/-!
# Petersen's 2-factor theorem

Every finite `2k`-regular graph with `k ≥ 1` has a 2-factor, i.e. a spanning subgraph in which
every vertex has exactly two neighbours (Petersen 1891): `SimpleGraph.exists_two_factor`.

Along the way: every finite graph with all degrees even has a balanced orientation, one in which
every vertex has as many out-neighbours as in-neighbours
(`GraphClassics.TwoFactor.exists_balanced_orientation`).

## Proof

Balanced orientation: induction on the number of edges. A graph with an edge and all degrees even
has a cycle (extend a longest path at one end); orient it cyclically, delete its edges, and orient
the rest by induction.

2-factor: orient `G` in a balanced way, so every vertex has `k` out- and `k` in-neighbours. The
bipartite graph joining `(a, out)` to `(b, in)` for each arc `a → b` is `k`-regular, so it has a
perfect matching (Kőnig); it is a permutation `σ` with `a → σ a` an arc for every `a`. The edges
`{a, σ a}` form the 2-factor: `σ a ≠ σ⁻¹ a` because an edge is oriented only one way.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.TwoFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Cycles as lists -/

/-- The arcs of the cyclic list `c`: each entry followed by the next one, cyclically. -/
def arcs (c : List V) : List (V × V) := c.zip (c.rotate 1)

lemma map_fst_arcs (c : List V) : (arcs c).map Prod.fst = c :=
  List.map_fst_zip (by simp)

lemma map_snd_arcs (c : List V) : (arcs c).map Prod.snd = c.rotate 1 :=
  List.map_snd_zip (by simp)

lemma arcs_nodup {c : List V} (hc : c.Nodup) : (arcs c).Nodup :=
  List.Nodup.of_map Prod.fst ((map_fst_arcs c).symm ▸ hc)

lemma countP_eq_ite : ∀ {c : List V}, c.Nodup → ∀ v : V,
    c.countP (fun x => decide (x = v)) = if v ∈ c then 1 else 0
  | [], _, v => by simp
  | a :: l, h, v => by
    rw [List.countP_cons, countP_eq_ite (List.nodup_cons.1 h).2 v]
    by_cases hav : a = v
    · subst hav
      simp [(List.nodup_cons.1 h).1]
    · simp only [hav, decide_false, List.mem_cons]
      split_ifs <;> simp_all [eq_comm]

/-- The out-neighbours of `v` in a list of arcs, counted. -/
lemma card_out (P : List (V × V)) (hP : P.Nodup) (v : V) :
    #(univ.filter fun w => (v, w) ∈ P) = (P.map Prod.fst).countP (fun x => decide (x = v)) := by
  rw [List.countP_map, List.countP_eq_length_filter]
  have : (univ.filter fun w => (v, w) ∈ P) =
      (P.filter fun e => decide (e.1 = v)).toFinset.image Prod.snd := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · intro h; exact ⟨(v, w), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
  rw [this, card_image_of_injOn, List.toFinset_card_of_nodup (hP.filter _)]
  · rfl
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' (e : b = b')
    simp only [List.mem_filter, decide_eq_true_eq,
      Set.mem_ofPred_eq, List.coe_toFinset] at h h'
    rw [h.2, h'.2, e]

/-- The in-neighbours of `v` in a list of arcs, counted. -/
lemma card_in (P : List (V × V)) (hP : P.Nodup) (v : V) :
    #(univ.filter fun w => (w, v) ∈ P) = (P.map Prod.snd).countP (fun x => decide (x = v)) := by
  have h := card_out (P.map Prod.swap) ((List.nodup_map_iff Prod.swap_injective).2 hP) v
  rw [List.map_map] at h
  convert h using 2
  all_goals first | rfl | (ext w; simp)

lemma card_out_arcs {c : List V} (hc : c.Nodup) (v : V) :
    #(univ.filter fun w => (v, w) ∈ arcs c) = if v ∈ c then 1 else 0 := by
  rw [card_out _ (arcs_nodup hc), map_fst_arcs, countP_eq_ite hc]

lemma card_in_arcs {c : List V} (hc : c.Nodup) (v : V) :
    #(univ.filter fun w => (w, v) ∈ arcs c) = if v ∈ c then 1 else 0 := by
  rw [card_in _ (arcs_nodup hc), map_snd_arcs, (List.rotate_perm c 1).countP_eq,
    countP_eq_ite hc]

lemma mem_arcs {c : List V} {e : V × V} (he : e ∈ arcs c) :
    ∃ (i : ℕ) (hi : i < c.length), e = (c[i], c[(i + 1) % c.length]'
      (Nat.mod_lt _ (by omega))) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have hi' : i < c.length := by simp [arcs] at hi; omega
  refine ⟨i, hi', ?_⟩
  simp [arcs, List.getElem_zip, List.getElem_rotate]

lemma mod_eq_of_lt_two_mul {m L : ℕ} (h : m < 2 * L) : m % L = if m < L then m else m - L := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- An edge of a cycle of length at least 3 is an arc in only one direction. -/
lemma not_mem_arcs_swap {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) {x y : V}
    (h : (x, y) ∈ arcs c) : (y, x) ∉ arcs c := by
  intro h'
  obtain ⟨i, hi, he⟩ := mem_arcs h
  obtain ⟨j, hj, he'⟩ := mem_arcs h'
  simp only [Prod.mk.injEq] at he he'
  have e1 := (hc.getElem_inj_iff).1 (he.2.symm.trans he'.1)
  have e2 := (hc.getElem_inj_iff).1 (he'.2.symm.trans he.1)
  rw [mod_eq_of_lt_two_mul (by omega)] at e1 e2
  split_ifs at e1 e2 <;> omega

lemma zip_isChain {R : V → V → Prop} (z : V) :
    ∀ (a : V) (l : List V), (a :: l ++ [z]).IsChain R →
      ∀ e ∈ (a :: l).zip (l ++ [z]), R e.1 e.2
  | a, [], h, e, he => by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, List.nil_append] at he
    subst he
    exact (List.isChain_pair.1 h)
  | a, b :: l, h, e, he => by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at he h
    rw [List.isChain_cons_cons] at h
    rcases he with rfl | he
    · exact h.1
    · exact zip_isChain z b l (by simpa using h.2) e (by simpa using he)

lemma arcs_cons_isChain {R : V → V → Prop} {a : V} {l : List V}
    (h : (a :: l ++ [a]).IsChain R) : ∀ e ∈ arcs (a :: l), R e.1 e.2 := by
  have : (a :: l).rotate 1 = l ++ [a] := by simp
  rw [arcs, this]
  exact zip_isChain a a l h

/-! ### A cycle in a graph with all degrees even -/

/-- A graph with an edge and all degrees even contains a cycle of length at least 3. -/
lemma exists_cycle (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v, Even (G.degree v))
    {a b : V} (hab : G.Adj a b) :
    ∃ c : List V, c.Nodup ∧ 3 ≤ c.length ∧ ∀ e ∈ arcs c, G.Adj e.1 e.2 := by
  classical
  let P : ℕ → Prop := fun n => ∃ p : List V, p.Nodup ∧ p.IsChain G.Adj ∧ p.length = n ∧ 2 ≤ n
  have hP2 : P 2 := ⟨[a, b], by simp [G.ne_of_adj hab], List.isChain_pair.2 hab, rfl, le_rfl⟩
  have h2 : 2 ≤ Fintype.card V := by
    have : ({a, b} : Finset V).card = 2 := card_pair (G.ne_of_adj hab)
    rw [← this]; exact card_le_univ _
  obtain ⟨p, hpnd, hpch, hplen, hp2⟩ := Nat.findGreatest_spec h2 hP2
  have hmax : ∀ q : List V, q.Nodup → q.IsChain G.Adj → 2 ≤ q.length →
      q.length ≤ Nat.findGreatest P (Fintype.card V) := fun q hq hqc hq2 =>
    Nat.le_findGreatest hq.length_le_card ⟨q, hq, hqc, rfl, hq2⟩
  obtain ⟨v, u, rest, rfl⟩ : ∃ v u rest, p = v :: u :: rest := by
    rcases p with _ | ⟨v, _ | ⟨u, rest⟩⟩
    · simp at hplen; omega
    · simp at hplen; omega
    · exact ⟨v, u, rest, rfl⟩
  have hvu : G.Adj v u := (List.isChain_cons_cons.1 hpch).1
  -- `v` has a second neighbour `w`
  have hdeg : 1 < G.degree v := by
    have h1 : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.2 ⟨u, (G.mem_neighborFinset _ _).2 hvu⟩
    obtain ⟨r, hr⟩ := heven v
    omega
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne hdeg u
  rw [G.mem_neighborFinset] at hw
  -- `w` lies on the path, else the path extends
  have hwp : w ∈ v :: u :: rest := by
    by_contra hwp
    have := hmax (w :: v :: u :: rest) (List.nodup_cons.2 ⟨hwp, hpnd⟩)
      (List.IsChain.cons_cons hw.symm hpch) (by simp)
    simp only [List.length_cons] at this hplen
    omega
  have hwv : w ≠ v := fun e => G.irrefl (e ▸ hw)
  have hwrest : w ∈ rest := by
    simp only [List.mem_cons] at hwp
    rcases hwp with h | h | h
    · exact absurd h hwv
    · exact absurd h hwu
    · exact h
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hwrest
  refine ⟨v :: u :: s ++ [w], ?_, by simp, ?_⟩
  · refine hpnd.sublist ?_
    simp only [List.cons_append]
    exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _
      (List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _))
  · have hpre : (v :: u :: s ++ [w]).IsChain G.Adj := by
      have : v :: u :: (s ++ w :: t) = (v :: u :: s ++ [w]) ++ t := by simp
      rw [this, List.isChain_append] at hpch
      exact hpch.1
    refine arcs_cons_isChain ?_
    have hgoal : ((v :: u :: s ++ [w]) ++ [v]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hpre, List.isChain_singleton _, fun x hx y hy => ?_⟩
      simp only [List.getLast?_append, List.getLast?_singleton, Option.mem_def] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      simp at hx
      subst hx
      exact hw.symm
    exact hgoal

/-! ### Balanced orientations -/

/-- Every finite graph with all degrees even has an orientation `O` (a set of arcs, one per edge)
in which every vertex has as many out-neighbours as in-neighbours. -/
theorem exists_balanced_orientation (n : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    #(univ.filter fun e : V × V => G.Adj e.1 e.2) = n → (∀ v, Even (G.degree v)) →
    ∃ O : Finset (V × V), (∀ e ∈ O, G.Adj e.1 e.2) ∧
      (∀ a b, G.Adj a b → ((a, b) ∈ O ↔ (b, a) ∉ O)) ∧
      ∀ v, #(univ.filter fun w => (v, w) ∈ O) = #(univ.filter fun w => (w, v) ∈ O) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn heven
  by_cases hG : ∀ a b, ¬ G.Adj a b
  · exact ⟨∅, by simp, fun a b h => absurd h (hG a b), by simp⟩
  push Not at hG
  obtain ⟨a, b, hab⟩ := hG
  obtain ⟨c, hcnd, hc3, hcadj⟩ := exists_cycle G heven hab
  classical
  -- delete the cycle
  let G' : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ (x, y) ∉ arcs c ∧ (y, x) ∉ arcs c
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.irrefl h.1⟩ }
  have hlt : #(univ.filter fun e : V × V => G'.Adj e.1 e.2) < n := by
    rw [← hn]
    refine card_lt_card ((Finset.ssubset_iff_of_subset fun e he => ?_).2 ?_)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.1⟩
    · obtain ⟨e, he⟩ := List.exists_mem_of_length_pos
        (show 0 < (arcs c).length by simp [arcs]; omega)
      exact ⟨e, mem_filter.2 ⟨mem_univ _, hcadj e he⟩, fun h => (mem_filter.1 h).2.2.1 he⟩
  -- the cycle has one out- and one in-arc at each of its vertices
  have hsplit : ∀ v, G.degree v = G'.degree v + 2 * (if v ∈ c then 1 else 0) := by
    intro v
    have ho := card_out_arcs hcnd v
    have hi := card_in_arcs hcnd v
    suffices h : G.degree v = G'.degree v + #(univ.filter fun w => (v, w) ∈ arcs c) +
        #(univ.filter fun w => (w, v) ∈ arcs c) by omega
    rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree,
      ← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1
      ext w
      simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        by_cases h1 : (v, w) ∈ arcs c
        · exact Or.inl (Or.inr h1)
        by_cases h2 : (w, v) ∈ arcs c
        · exact Or.inr h2
        exact Or.inl (Or.inl ⟨h, h1, h2⟩)
      · rintro ((h | h) | h)
        · exact h.1
        · exact hcadj _ h
        · exact (hcadj _ h).symm
    · exact Finset.disjoint_left.2 fun w h1 h2 => by
        simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
          at h1 h2
        rcases h1 with h1 | h1
        · exact h1.2.2 h2
        · exact not_mem_arcs_swap hcnd hc3 h1 h2
    · exact Finset.disjoint_left.2 fun w h1 h2 => by
        simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset] at h1 h2
        exact h1.2.1 h2
  have heven' : ∀ v, Even (G'.degree v) := fun v => by
    have := hsplit v
    have hv := heven v
    rw [this] at hv
    exact (Nat.even_add.1 hv).2 (even_two_mul _)
  obtain ⟨O', hO'adj, hO'one, hO'bal⟩ := ih _ hlt G' rfl heven'
  refine ⟨O' ∪ (arcs c).toFinset, fun e he => ?_, fun x y hxy => ?_, fun v => ?_⟩
  · rcases mem_union.1 he with he | he
    · exact (hO'adj e he).1
    · exact hcadj e (List.mem_toFinset.1 he)
  · simp only [mem_union, List.mem_toFinset]
    by_cases h1 : (x, y) ∈ arcs c
    · have h2 := not_mem_arcs_swap hcnd hc3 h1
      have h3 : (y, x) ∉ O' := fun h => (hO'adj _ h).2.2 h1
      simp [h1, h2, h3]
    by_cases h2 : (y, x) ∈ arcs c
    · have h3 : (x, y) ∉ O' := fun h => (hO'adj _ h).2.2 h2
      simp [h1, h2, h3]
    · simp only [h1, h2, or_false]
      exact hO'one x y ⟨hxy, h1, h2⟩
  · have hout : (univ.filter fun w => (v, w) ∈ O' ∪ (arcs c).toFinset) =
        (univ.filter fun w => (v, w) ∈ O') ∪ (univ.filter fun w => (v, w) ∈ arcs c) := by
      ext w; simp
    have hin : (univ.filter fun w => (w, v) ∈ O' ∪ (arcs c).toFinset) =
        (univ.filter fun w => (w, v) ∈ O') ∪ (univ.filter fun w => (w, v) ∈ arcs c) := by
      ext w; simp
    rw [hout, hin, card_union_of_disjoint, card_union_of_disjoint, hO'bal v, card_out_arcs hcnd,
      card_in_arcs hcnd]
    · exact Finset.disjoint_left.2 fun w h1 h2 => by
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact (hO'adj _ h1).2.1 h2
    · exact Finset.disjoint_left.2 fun w h1 h2 => by
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact (hO'adj _ h1).2.1 h2

end GraphClassics.TwoFactor

open GraphClassics.TwoFactor in
/-- **Petersen's 2-factor theorem** (1891): a finite `2k`-regular graph with `k ≥ 1` has a
spanning subgraph in which every vertex has exactly two neighbours. -/
theorem SimpleGraph.exists_two_factor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hreg : G.IsRegularOfDegree (2 * k)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ ∀ v, (F.neighborSet v).ncard = 2 := by
  classical
  obtain ⟨O, hOadj, hOone, hObal⟩ := exists_balanced_orientation _ G rfl fun v => by
    rw [hreg v]; exact even_two_mul k
  -- every vertex has `k` out- and `k` in-neighbours
  have hsum : ∀ v, #(univ.filter fun w => (v, w) ∈ O) + #(univ.filter fun w => (w, v) ∈ O) =
      2 * k := by
    intro v
    rw [← card_union_of_disjoint, ← hreg v, ← G.card_neighborFinset_eq_degree]
    · congr 1
      ext w
      simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (h | h)
        · exact hOadj _ h
        · exact (hOadj _ h).symm
      · intro h
        by_cases h1 : (v, w) ∈ O
        · exact Or.inl h1
        · exact Or.inr (by by_contra h2; exact h1 ((hOone v w h).2 h2))
    · exact Finset.disjoint_left.2 fun w h1 h2 => by
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact (hOone v w (hOadj _ h1)).1 h1 h2
  have hout : ∀ v, #(univ.filter fun w => (v, w) ∈ O) = k := fun v => by
    have := hsum v; have := hObal v; omega
  have hin : ∀ v, #(univ.filter fun w => (w, v) ∈ O) = k := fun v => by
    have := hsum v; have := hObal v; omega
  -- the bipartite out/in graph
  let H : SimpleGraph (V ⊕ V) :=
    SimpleGraph.fromRel fun p q => ∃ a b, p = Sum.inl a ∧ q = Sum.inr b ∧ (a, b) ∈ O
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hHreg : H.IsRegularOfDegree k := by
    rintro (a | b)
    · rw [← H.card_neighborFinset_eq_degree, ← hout a,
        show H.neighborFinset (Sum.inl a) =
          (univ.filter fun w => (a, w) ∈ O).map Function.Embedding.inr by
            ext q; rcases q with a' | b <;> simp [H], card_map]
    · rw [← H.card_neighborFinset_eq_degree, ← hin b,
        show H.neighborFinset (Sum.inr b) =
          (univ.filter fun w => (w, b) ∈ O).map Function.Embedding.inl by
            ext q; rcases q with a | b' <;> simp [H], card_map]
  have hHbip : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl hb
    · rintro p q h
      simp only [H, SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨a, b, rfl, rfl, -⟩ | ⟨a, b, rfl, rfl, -⟩
      · exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
  obtain ⟨M, hM⟩ := H.exists_isPerfectMatching_of_isRegularOfDegree_of_isBipartiteWith hk hHreg
    hHbip
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  have hHadj : ∀ a q, H.Adj (Sum.inl a) q → ∃ b, q = Sum.inr b ∧ (a, b) ∈ O := by
    intro a q h
    simp only [H, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨a', b, e, rfl, hab⟩ | ⟨a', b, -, e', -⟩
    · exact ⟨b, rfl, Sum.inl_injective e ▸ hab⟩
    · exact absurd e' Sum.inl_ne_inr
  -- the matching is a permutation `σ` with `a → σ a` an arc
  have hσ : ∀ a, ∃ b, M.Adj (Sum.inl a) (Sum.inr b) ∧ (a, b) ∈ O := by
    intro a
    obtain ⟨q, hq, -⟩ := hM (Sum.inl a)
    obtain ⟨b, rfl, hab⟩ := hHadj a q (M.adj_sub hq)
    exact ⟨b, hq, hab⟩
  choose σ hσM hσO using hσ
  have hσinj : Function.Injective σ := by
    intro a a' e
    obtain ⟨q, -, hu⟩ := hM (Sum.inr (σ a))
    have h1 := hu _ (hσM a).symm
    have h2 := hu _ (e ▸ (hσM a').symm)
    exact Sum.inl_injective (h1.trans h2.symm)
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj)
  have he : ∀ a, σ (e.symm a) = a := fun a => e.apply_symm_apply a
  have hne : ∀ a, a ≠ σ a := fun a h => by
    have := hOadj _ (hσO a)
    simp only at this
    rw [← h] at this
    exact G.irrefl this
  refine ⟨SimpleGraph.fromRel fun a b => σ a = b, fun a b h => ?_, fun a => ?_⟩
  · simp only [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h ▸ hOadj _ (hσO a)
    · exact (h ▸ hOadj _ (hσO b)).symm
  · have hset : (SimpleGraph.fromRel fun a b => σ a = b).neighborSet a = {σ a, e.symm a} := by
      ext b
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr (by rw [← h]; exact (e.symm_apply_apply b).symm)
      · rintro (rfl | rfl)
        · exact ⟨hne a, Or.inl rfl⟩
        · refine ⟨fun h => hne a ?_, Or.inr (he a)⟩
          conv_rhs => rw [h, he a]
    rw [hset, Set.ncard_pair]
    intro h
    have h1 := hσO a
    have h2 := hσO (e.symm a)
    rw [he, ← h] at h2
    exact (hOone a (σ a) (hOadj _ h1)).1 h1 h2
