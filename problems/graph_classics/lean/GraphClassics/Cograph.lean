import GraphClassics.Perfect

/-!
# Cographs are perfect

A graph is `P₄`-free when no four vertices `a, b, c, d` induce the path `a - b - c - d`.

* **Seinsche's lemma** (1974): in a `P₄`-free graph every vertex set with at least two vertices
  splits into two nonempty parts with no edge between them, or with every edge between them
  (`GraphClassics.Cograph.exists_split`): the induced subgraph or its complement is disconnected.
* **Seinsche's theorem**: `P₄`-free graphs (cographs) are perfect
  (`GraphClassics.Cograph.isPerfect`).

## Proof

`P₄` is self-complementary, so `Gᶜ` is `P₄`-free too. For the lemma, remove a vertex `v` of `S`;
by induction `S - v` splits, and after passing to the complement if needed, with no edge across
into `A, B`. If `v` sees everything in `S - v`, `S` splits off `{v}` with every edge across.
Otherwise `v` misses some `x`, say in `A`. If `v` sees nothing in `B`, `S` splits as `A + v, B`.
Otherwise let `w ∈ B` be a neighbour of `v` and `M` the non-neighbours of `v` in `A`; if no vertex
of `M` has a neighbour among `v`'s neighbours in `A`, then `M` splits off `S`, and if `m ∈ M` is
adjacent to such a `y`, then `m - y - v - w` is an induced `P₄`.

Colouring: with no edge across, colour the two parts separately (each needs at most `ω(S)`
colours); with every edge across, `ω(S) ≥ ω(A) + ω(B)` and the colours of `B` are shifted past
those of `A`.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Perfect

namespace GraphClassics.Cograph

variable {V : Type*} [DecidableEq V]

/-- `G` has no induced path `a - b - c - d` on four vertices. -/
def P4Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj b d → ¬ G.Adj a d →
    False

/-- `P₄` is self-complementary: the complement of a `P₄`-free graph is `P₄`-free. -/
lemma P4Free.compl {G : SimpleGraph V} (hG : P4Free G) : P4Free Gᶜ := by
  intro a b c d hab hbc hcd hac hbd had
  simp only [SimpleGraph.compl_adj, not_and, not_not] at hab hbc hcd hac hbd had
  have hac' : a ≠ c := fun h => by subst h; exact hcd.2 (had hcd.1)
  have hbd' : b ≠ d := fun h => by subst h; exact hab.2 (had hab.1)
  have had' : a ≠ d := fun h => by subst h; exact hcd.2 (hac hcd.1.symm).symm
  exact hG b d a c (hbd hbd') (had had').symm (hac hac') (fun h => hab.2 h.symm)
    (fun h => hcd.2 h.symm) (fun h => hbc.2 h)

/-- `S` splits into nonempty `A, B` with no edge across, or with every edge across. -/
def Splits (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.Nonempty ∧ B.Nonempty ∧
    ((∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b))

lemma Splits.compl {G : SimpleGraph V} {S : Finset V} (h : Splits Gᶜ S) : Splits G S := by
  obtain ⟨A, B, hd, hu, hA, hB, h⟩ := h
  refine ⟨A, B, hd, hu, hA, hB, ?_⟩
  rcases h with h | h
  · right
    intro a ha b hb
    have hab : a ≠ b := fun e => disjoint_left.1 hd ha (e ▸ hb)
    by_contra hn
    exact h a ha b hb ⟨hab, hn⟩
  · left
    intro a ha b hb hadj
    exact (h a ha b hb).2 hadj

/-- The step of Seinsche's lemma, when `v`'s non-neighbour `x` lies in `A`. -/
lemma step_left {G : SimpleGraph V} (hG : P4Free G) {S A B : Finset V} {v x : V} (hv : v ∈ S)
    (hd : Disjoint A B) (hu : A ∪ B = S.erase v) (hB : B.Nonempty)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hxA : x ∈ A) (hvx : ¬ G.Adj v x) : Splits G S := by
  classical
  have hAS : A ⊆ S.erase v := hu ▸ subset_union_left
  have hBS : B ⊆ S.erase v := hu ▸ subset_union_right
  have hvB : v ∉ B := fun h => (mem_erase.1 (hBS h)).1 rfl
  have hvA : v ∉ A := fun h => (mem_erase.1 (hAS h)).1 rfl
  by_cases hw : ∃ w ∈ B, G.Adj v w
  · obtain ⟨w, hwB, hvw⟩ := hw
    let M := A.filter fun a => ¬ G.Adj v a
    have hMS : M ⊆ S := (filter_subset _ _).trans (hAS.trans (erase_subset _ _))
    by_cases hE : ∃ m ∈ M, ∃ y ∈ A, G.Adj v y ∧ G.Adj m y
    · obtain ⟨m, hm, y, hy, hvy, hmy⟩ := hE
      rw [mem_filter] at hm
      exact (hG m y v w hmy hvy.symm hvw (fun h => hm.2 h.symm) (hno y hy w hwB)
        (hno m hm.1 w hwB)).elim
    · push Not at hE
      refine ⟨M, S \ M, disjoint_sdiff, union_sdiff_of_subset hMS,
        ⟨x, mem_filter.2 ⟨hxA, hvx⟩⟩, ⟨v, mem_sdiff.2 ⟨hv, fun h => hvA (filter_subset _ _ h)⟩⟩,
        Or.inl fun m hm r hr hmr => ?_⟩
      rw [mem_sdiff] at hr
      have hmA := (mem_filter.1 hm).1
      by_cases hrv : r = v
      · subst hrv
        exact (mem_filter.1 hm).2 hmr.symm
      have hr' : r ∈ A ∪ B := hu ▸ mem_erase.2 ⟨hrv, hr.1⟩
      rcases mem_union.1 hr' with hrA | hrB
      · have hvr : G.Adj v r := by
          by_contra h
          exact hr.2 (mem_filter.2 ⟨hrA, h⟩)
        exact hE m hm r hrA hvr hmr
      · exact hno m hmA r hrB hmr
  · push Not at hw
    refine ⟨insert v A, B, ?_, ?_, ⟨v, mem_insert_self _ _⟩, hB, Or.inl fun a ha b hb => ?_⟩
    · rw [disjoint_insert_left]
      exact ⟨hvB, hd⟩
    · rw [insert_union, hu, insert_erase hv]
    · rcases mem_insert.1 ha with rfl | ha
      · exact hw b hb
      · exact hno a ha b hb

/-- The step of Seinsche's lemma: if `S - v` splits with no edge across, `S` splits. -/
lemma step {G : SimpleGraph V} (hG : P4Free G) {S A B : Finset V} {v : V} (hv : v ∈ S)
    (hd : Disjoint A B) (hu : A ∪ B = S.erase v) (hA : A.Nonempty) (hB : B.Nonempty)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : Splits G S := by
  by_cases hall : ∀ x ∈ S.erase v, G.Adj v x
  · refine ⟨{v}, S.erase v, disjoint_singleton_left.2 (fun h => (mem_erase.1 h).1 rfl), ?_,
      singleton_nonempty _, ?_, Or.inr fun a ha b hb => ?_⟩
    · rw [← insert_eq, insert_erase hv]
    · obtain ⟨a, ha⟩ := hA
      exact ⟨a, hu ▸ mem_union_left _ ha⟩
    · rw [mem_singleton] at ha
      subst ha
      exact hall b hb
  · push Not at hall
    obtain ⟨x, hx, hvx⟩ := hall
    rcases mem_union.1 (hu ▸ hx : x ∈ A ∪ B) with hxA | hxB
    · exact step_left hG hv hd hu hB hno hxA hvx
    · obtain ⟨A', B', hd', hu', hA', hB', h⟩ :=
        step_left hG hv hd.symm (by rw [union_comm, hu]) hA
          (fun b hb a ha h => hno a ha b hb h.symm) hxB hvx
      exact ⟨A', B', hd', hu', hA', hB', h⟩

/-- **Seinsche's lemma.** In a `P₄`-free graph every vertex set with at least two vertices splits
into two nonempty parts with no edge across or with every edge across. -/
theorem exists_split : ∀ (n : ℕ) (G : SimpleGraph V), P4Free G → ∀ S : Finset V, #S = n →
    2 ≤ n → Splits G S := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
  intro G hG S hS h2
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  have hT : #(S.erase v) = n := by rw [card_erase_of_mem hv]; omega
  by_cases hn : n = 1
  · subst hn
    obtain ⟨x, hx⟩ := card_eq_one.1 hT
    have hxS : S.erase v = {x} := hx
    refine ⟨{v}, {x}, disjoint_singleton.2 fun h => ?_, ?_, singleton_nonempty _,
      singleton_nonempty _, ?_⟩
    · have : x ∈ S.erase v := hxS ▸ mem_singleton_self x
      exact (mem_erase.1 this).1 h.symm
    · rw [← insert_eq, ← hxS, insert_erase hv]
    · by_cases hvx : G.Adj v x
      · exact Or.inr fun a ha b hb => by
          rw [mem_singleton] at ha hb
          subst ha hb
          exact hvx
      · exact Or.inl fun a ha b hb => by
          rw [mem_singleton] at ha hb
          subst ha hb
          exact hvx
  · obtain ⟨A, B, hd, hu, hA, hB, h⟩ := ih G hG (S.erase v) hT (by omega)
    rcases h with h | h
    · exact step hG hv hd hu hA hB h
    · refine Splits.compl (step hG.compl hv hd hu hA hB fun a ha b hb hadj => ?_)
      exact hadj.2 (h a ha b hb)

variable [Fintype V] {G : SimpleGraph V}

lemma cliqueNumOn_mono {A S : Finset V} (h : A ⊆ S) : cliqueNumOn G A ≤ cliqueNumOn G S := by
  obtain ⟨t, htA, htc, ht⟩ := exists_clique (G := G) A
  rw [← ht]
  exact card_le_cliqueNumOn (htA.trans h) htc

/-- **Seinsche's theorem**: `P₄`-free graphs (cographs) are perfect. -/
theorem isPerfect (hG : P4Free G) : IsPerfect G := by
  classical
  suffices h : ∀ n (S : Finset V), #S = n → ColorableOn G S (cliqueNumOn G S) from
    fun S => h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  by_cases h2 : 2 ≤ n
  · obtain ⟨A, B, hd, hu, hA, hB, h⟩ := exists_split n G hG S hS h2
    have hAS : A ⊆ S := hu ▸ subset_union_left
    have hBS : B ⊆ S := hu ▸ subset_union_right
    have hcard : #A + #B = n := by rw [← card_union_of_disjoint hd, hu, hS]
    have hA0 := card_pos.2 hA
    have hB0 := card_pos.2 hB
    obtain ⟨cA, hcAlt, hcA⟩ := ih #A (by omega) A rfl
    obtain ⟨cB, hcBlt, hcB⟩ := ih #B (by omega) B rfl
    rcases h with h | h
    · refine ⟨fun x => if x ∈ A then cA x else cB x, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          exact (hcAlt x hxA).trans_le (cliqueNumOn_mono hAS)
        · have hxB : x ∈ B := by
            rw [← hu] at hx
            exact (mem_union.1 hx).resolve_left hxA
          simp only [hxA, ↓reduceIte]
          exact (hcBlt x hxB).trans_le (cliqueNumOn_mono hBS)
      · rw [← hu] at hx hy
        rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
        · simp only [hxA, hyA, ↓reduceIte]
          exact hcA x hxA y hyA hxy
        · exact absurd hxy (h x hxA y hyB)
        · exact absurd hxy.symm (h y hyA x hxB)
        · have hxA : x ∉ A := fun h' => disjoint_left.1 hd h' hxB
          have hyA : y ∉ A := fun h' => disjoint_left.1 hd h' hyB
          simp only [hxA, hyA, ↓reduceIte]
          exact hcB x hxB y hyB hxy
    · -- every edge across: `ω(A) + ω(B) ≤ ω(S)`
      have hω : cliqueNumOn G A + cliqueNumOn G B ≤ cliqueNumOn G S := by
        obtain ⟨tA, htA, htAc, htA'⟩ := exists_clique (G := G) A
        obtain ⟨tB, htB, htBc, htB'⟩ := exists_clique (G := G) B
        have hdisj : Disjoint tA tB := disjoint_of_subset_left htA (disjoint_of_subset_right htB hd)
        have hc : G.IsClique ((tA ∪ tB : Finset V) : Set V) := by
          intro x hx y hy hxy
          rw [coe_union, Set.mem_union] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact htAc hx hy hxy
          · exact h x (htA hx) y (htB hy)
          · exact (h y (htA hy) x (htB hx)).symm
          · exact htBc hx hy hxy
        have := card_le_cliqueNumOn (union_subset (htA.trans hAS) (htB.trans hBS)) hc
        rwa [card_union_of_disjoint hdisj, htA', htB'] at this
      refine ⟨fun x => if x ∈ A then cA x else cliqueNumOn G A + cB x, fun x hx => ?_,
        fun x hx y hy hxy => ?_⟩
      · by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have := hcAlt x hxA
          omega
        · have hxB : x ∈ B := by
            rw [← hu] at hx
            exact (mem_union.1 hx).resolve_left hxA
          simp only [hxA, ↓reduceIte]
          have := hcBlt x hxB
          omega
      · rw [← hu] at hx hy
        rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
        · simp only [hxA, hyA, ↓reduceIte]
          exact hcA x hxA y hyA hxy
        · have hyA : y ∉ A := fun h' => disjoint_left.1 hd h' hyB
          simp only [hxA, hyA, ↓reduceIte]
          have := hcAlt x hxA
          omega
        · have hxA : x ∉ A := fun h' => disjoint_left.1 hd h' hxB
          simp only [hxA, hyA, ↓reduceIte]
          have := hcAlt y hyA
          omega
        · have hxA : x ∉ A := fun h' => disjoint_left.1 hd h' hxB
          have hyA : y ∉ A := fun h' => disjoint_left.1 hd h' hyB
          simp only [hxA, hyA, ↓reduceIte]
          have := hcB x hxB y hyB hxy
          omega
  · push Not at h2
    refine ⟨fun _ => 0, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have := card_le_cliqueNumOn (G := G) (singleton_subset_iff.2 hx) (by simp)
      rw [card_singleton] at this
      show 0 < _
      omega
    · have : #S ≤ 1 := by omega
      exact absurd (card_le_one.1 this x hx y hy) hxy.ne

end GraphClassics.Cograph
