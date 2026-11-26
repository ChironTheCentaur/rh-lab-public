import GraphClassics.KonigEdge

/-!
# Galvin's theorem: list edge colouring of bipartite graphs

* **Galvin (1995)**: if every edge of a finite bipartite graph with maximum degree `Δ` carries a
  list of at least `Δ` colours, the edges can be coloured from their lists so that edges sharing
  a vertex get different colours: `SimpleGraph.exists_listEdgeColoring_of_colorable_two`.
* **The Dinitz problem** (Dinitz 1979, settled by Galvin): if each cell of an `n × n` array has
  a list of at least `n` symbols, one symbol can be chosen from each list with no symbol repeated
  in a row or a column: `GraphClassics.Galvin.exists_dinitz`.

## Proof

Two lemmas about a finite set `F` of items with a symmetric conflict relation `A` and a relation
`D` ("`e` points to `e'`").

* (Bondy–Boppana–Siegel) If every subset has a kernel (a conflict-free subset `K` such that every
  other item points into `K`) and every item's list is longer than the number of items it points
  to, the items can be coloured from their lists: pick a colour `c`, colour a kernel `K` of the
  items whose lists contain `c` with `c`, delete `c` from the other lists and recurse on `F \ K`.
  Each item that lost `c` also lost a target in `K`.
* (Gale–Shapley, as a kernel) Edges with a left end, a right end and a proper colour `c`, where
  `e` points to `e'` at a common left end when `c e' < c e` and at a common right end when
  `c e < c e'`, always have kernels. Let each left vertex choose its edge of least colour. If no
  two chosen edges meet, they form a kernel. Otherwise two chosen edges meet at a right vertex;
  the kernel of the rest without the one of smaller colour is a kernel of all.

With a proper `Δ`-edge-colouring (Kőnig) each edge points to fewer than `Δ` edges: those of
smaller colour at its left end and of larger colour at its right end. For the Dinitz problem the
cell `(i, j)` has left end `i`, right end `j` and colour `i + j mod n`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Galvin

section Kernel

variable {E : Type*} [DecidableEq E] (A D : E → E → Prop)

/-- `K` is a kernel of `F`: a conflict-free subset of `F` that every other item of `F` points
into. -/
def IsKernel (F K : Finset E) : Prop :=
  K ⊆ F ∧ (∀ e ∈ K, ∀ e' ∈ K, ¬ A e e') ∧ ∀ e ∈ F, e ∉ K → ∃ k ∈ K, D e k

variable {A D}

/-- **Bondy–Boppana–Siegel**: kernels everywhere and lists longer than out-degrees give a
colouring from the lists. -/
lemma exists_listColoring [DecidableRel D] {α : Type*} [DecidableEq α] [Nonempty α]
    (hker : ∀ F : Finset E, ∃ K, IsKernel A D F K) :
    ∀ (n : ℕ) (F : Finset E) (L : E → Finset α), #F = n →
      (∀ e ∈ F, #(F.filter (D e)) < #(L e)) →
      ∃ f : E → α, (∀ e ∈ F, f e ∈ L e) ∧ ∀ e ∈ F, ∀ e' ∈ F, A e e' → f e ≠ f e' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F L hFn hL
  rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
  obtain ⟨c, hc⟩ : (L e₀).Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (hL e₀ he₀))
  obtain ⟨K, hKF, hKind, hKabs⟩ := hker (F.filter fun e => c ∈ L e)
  have hKF' : K ⊆ F := hKF.trans (filter_subset _ _)
  have hKne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with rfl | h
    · obtain ⟨k, hk, -⟩ := hKabs e₀ (mem_filter.2 ⟨he₀, hc⟩) (notMem_empty _)
      exact absurd hk (notMem_empty _)
    · exact h
  have hlt : #(F \ K) < n := by
    rw [card_sdiff_of_subset hKF', ← hFn]
    have := card_pos.2 hKne
    have := card_le_card hKF'
    omega
  obtain ⟨f, hfL, hfp⟩ := ih _ hlt (F \ K) (fun e => (L e).erase c) rfl (by
    intro e he
    obtain ⟨heF, heK⟩ := mem_sdiff.1 he
    have hsub : (F \ K).filter (D e) ⊆ F.filter (D e) :=
      filter_subset_filter _ sdiff_subset
    by_cases hce : c ∈ L e
    · obtain ⟨k, hkK, hek⟩ := hKabs e (mem_filter.2 ⟨heF, hce⟩) heK
      have hsub' : (F \ K).filter (D e) ⊆ (F.filter (D e)).erase k := by
        intro x hx
        refine mem_erase.2 ⟨?_, hsub hx⟩
        rintro rfl
        exact (mem_sdiff.1 (mem_filter.1 hx).1).2 hkK
      have h1 := card_le_card hsub'
      have h2 := card_erase_of_mem (mem_filter.2 ⟨hKF' hkK, hek⟩)
      have h3 := card_erase_of_mem hce
      have h4 := hL e heF
      have h5 : 0 < #(F.filter (D e)) := card_pos.2 ⟨k, mem_filter.2 ⟨hKF' hkK, hek⟩⟩
      show #((F \ K).filter (D e)) < #((L e).erase c)
      omega
    · rw [erase_eq_of_notMem hce]
      exact (card_le_card hsub).trans_lt (hL e heF))
  refine ⟨fun e => if e ∈ K then c else f e, fun e he => ?_, fun e he e' he' hee' => ?_⟩
  · by_cases heK : e ∈ K
    · simp only [heK, ite_true]
      exact (mem_filter.1 (hKF heK)).2
    · simp only [heK, ite_false]
      exact mem_of_mem_erase (hfL e (mem_sdiff.2 ⟨he, heK⟩))
  · by_cases heK : e ∈ K <;> by_cases he'K : e' ∈ K <;> simp only [heK, he'K, ite_true, ite_false]
    · exact absurd hee' (hKind e heK e' he'K)
    · exact fun h => (notMem_erase c (L e')) (h ▸ hfL e' (mem_sdiff.2 ⟨he', he'K⟩))
    · exact fun h => (notMem_erase c (L e)) (h ▸ hfL e (mem_sdiff.2 ⟨he, heK⟩))
    · exact hfp e (mem_sdiff.2 ⟨he, heK⟩) e' (mem_sdiff.2 ⟨he', he'K⟩) hee'

end Kernel

section Bipartite

variable {E X Y : Type*} [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  (l : E → X) (r : E → Y) (c : E → ℕ)

/-- Conflict: distinct items sharing a left or a right end. -/
def Conf (e e' : E) : Prop := e ≠ e' ∧ (l e = l e' ∨ r e = r e')

/-- `e` points to `e'`: at a common left end when `e'` has smaller colour, at a common right end
when `e'` has larger colour. -/
def Pts (e e' : E) : Prop := (l e = l e' ∧ c e' < c e) ∨ (r e = r e' ∧ c e < c e')

instance : DecidableRel (Pts l r c) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

variable {l r c}

/-- **Kernels of bipartite line graphs** (the stable-marriage lemma). -/
lemma exists_kernel (hl : ∀ e e', l e = l e' → c e = c e' → e = e')
    (hr : ∀ e e', r e = r e' → c e = c e' → e = e') :
    ∀ (n : ℕ) (F : Finset E), #F = n → ∃ K, IsKernel (Conf l r) (Pts l r c) F K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hFn
  -- each left vertex chooses its edge of least colour
  let Ch := F.filter fun e => ∀ e' ∈ F, l e' = l e → c e ≤ c e'
  have hCh : ∀ e ∈ Ch, ∀ e' ∈ F, l e' = l e → c e ≤ c e' := fun e he => (mem_filter.1 he).2
  have hChF : ∀ e ∈ Ch, e ∈ F := fun e he => (mem_filter.1 he).1
  by_cases hind : ∀ e ∈ Ch, ∀ e' ∈ Ch, ¬ Conf l r e e'
  · refine ⟨Ch, filter_subset _ _, hind, fun e he heCh => ?_⟩
    obtain ⟨k, hk, hkmin⟩ := (F.filter fun e' => l e' = l e).exists_min_image c
      ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    obtain ⟨hkF, hkl⟩ := mem_filter.1 hk
    have hkCh : k ∈ Ch := mem_filter.2 ⟨hkF, fun e' he' hl' =>
      hkmin e' (mem_filter.2 ⟨he', hl'.trans hkl⟩)⟩
    refine ⟨k, hkCh, Or.inl ⟨hkl.symm, ?_⟩⟩
    rcases (hkmin e (mem_filter.2 ⟨he, rfl⟩)).lt_or_eq with h | h
    · exact h
    · exact absurd (hl k e hkl h ▸ hkCh) heCh
  push Not at hind
  obtain ⟨e₁, h₁, e₂, h₂, hne, hlr⟩ := hind
  -- two chosen edges meeting at a right vertex: drop the one of smaller colour
  have key : ∀ a ∈ Ch, ∀ b ∈ Ch, r a = r b → c a < c b →
      ∃ K, IsKernel (Conf l r) (Pts l r c) F K := by
    intro a ha b hb hrab hlt
    have haF := hChF a ha
    have hlt' : #(F.erase a) < n := by
      rw [card_erase_of_mem haF]
      have := card_pos.2 ⟨a, haF⟩
      omega
    obtain ⟨K, hKF, hKind, hKabs⟩ := ih _ hlt' (F.erase a) rfl
    refine ⟨K, hKF.trans (erase_subset _ _), hKind, fun e he heK => ?_⟩
    by_cases hea : e = a
    · subst hea
      by_cases hbK : b ∈ K
      · exact ⟨b, hbK, Or.inr ⟨hrab, hlt⟩⟩
      · have hba : b ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        obtain ⟨k, hkK, hbk⟩ := hKabs b (mem_erase.2 ⟨hba, hChF b hb⟩) hbK
        rcases hbk with ⟨hl', hlt'⟩ | ⟨hr', hlt'⟩
        · have := hCh b hb k (mem_of_mem_erase (hKF hkK)) hl'.symm
          omega
        · exact ⟨k, hkK, Or.inr ⟨hrab.trans hr', hlt.trans hlt'⟩⟩
    · exact hKabs e (mem_erase.2 ⟨hea, he⟩) heK
  rcases hlr with hl' | hr'
  · have := hCh e₁ h₁ e₂ (hChF e₂ h₂) hl'.symm
    have := hCh e₂ h₂ e₁ (hChF e₁ h₁) hl'
    exact absurd (hl e₁ e₂ hl' (by omega)) hne
  · rcases lt_trichotomy (c e₁) (c e₂) with h | h | h
    · exact key e₁ h₁ e₂ h₂ hr' h
    · exact absurd (hr e₁ e₂ hr' h) hne
    · exact key e₂ h₂ e₁ h₁ hr'.symm h

/-- With colours below `Δ`, proper at each end, every item points to fewer than `Δ` items. -/
lemma card_filter_pts_lt {Δ : ℕ} (hl : ∀ e e', l e = l e' → c e = c e' → e = e')
    (hr : ∀ e e', r e = r e' → c e = c e' → e = e') (hc : ∀ e, c e < Δ) (F : Finset E) (e : E) :
    #(F.filter (Pts l r c e)) < Δ := by
  have hsub : F.filter (Pts l r c e) ⊆ (F.filter fun e' => l e = l e' ∧ c e' < c e) ∪
      (F.filter fun e' => r e = r e' ∧ c e < c e') := by
    intro x hx
    obtain ⟨hxF, hx⟩ := mem_filter.1 hx
    rcases hx with hx | hx
    · exact mem_union_left _ (mem_filter.2 ⟨hxF, hx⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hxF, hx⟩)
  have h1 : #(F.filter fun e' => l e = l e' ∧ c e' < c e) ≤ #(range (c e)) := by
    refine card_le_card_of_injOn c (by intro x hx; exact mem_range.2 (mem_filter.1 hx).2.2) ?_
    intro x hx y hy hxy
    exact hl x y (((mem_filter.1 hx).2.1).symm.trans (mem_filter.1 hy).2.1) hxy
  have h2 : #(F.filter fun e' => r e = r e' ∧ c e < c e') ≤ #(Ioo (c e) Δ) := by
    refine card_le_card_of_injOn c (by
      intro x hx
      exact mem_Ioo.2 ⟨(mem_filter.1 hx).2.2, hc x⟩) ?_
    intro x hx y hy hxy
    exact hr x y (((mem_filter.1 hx).2.1).symm.trans (mem_filter.1 hy).2.1) hxy
  have h3 := card_le_card hsub
  have h4 := card_union_le (F.filter fun e' => l e = l e' ∧ c e' < c e)
    (F.filter fun e' => r e = r e' ∧ c e < c e')
  rw [card_range] at h1
  rw [Nat.card_Ioo] at h2
  have := hc e
  omega

/-- **List colouring with left and right ends**: items with a proper colouring below `Δ` at each
end and lists of at least `Δ` colours can be coloured from their lists, conflict-free. -/
lemma exists_listColoring_of_ends {Δ : ℕ} (hl : ∀ e e', l e = l e' → c e = c e' → e = e')
    (hr : ∀ e e', r e = r e' → c e = c e' → e = e') (hc : ∀ e, c e < Δ) {α : Type*}
    [DecidableEq α] [Nonempty α] (F : Finset E) (L : E → Finset α) (hL : ∀ e ∈ F, Δ ≤ #(L e)) :
    ∃ f : E → α, (∀ e ∈ F, f e ∈ L e) ∧
      ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (l e = l e' ∨ r e = r e') → f e ≠ f e' := by
  obtain ⟨f, hf, hfp⟩ := exists_listColoring (fun F => exists_kernel hl hr _ F rfl) _ F L rfl
    fun e he => (card_filter_pts_lt hl hr hc F e).trans_le (hL e he)
  exact ⟨f, hf, fun e he e' he' hne h => hfp e he e' he' ⟨hne, h⟩⟩

end Bipartite

/-- **The Dinitz problem** (Galvin 1995): if every cell of an `n × n` array has a list of at
least `n` symbols, a symbol can be chosen from each cell's list so that no symbol repeats in a
row or a column. -/
theorem exists_dinitz {α : Type*} [DecidableEq α] (n : ℕ) (L : Fin n → Fin n → Finset α)
    (hL : ∀ i j, n ≤ #(L i j)) :
    ∃ f : Fin n → Fin n → α, (∀ i j, f i j ∈ L i j) ∧
      (∀ i j j', f i j = f i j' → j = j') ∧ ∀ i i' j, f i j = f i' j → i = i' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have : Nonempty α := by
    obtain ⟨a, -⟩ := card_pos.1 (hn.trans_le (hL ⟨0, hn⟩ ⟨0, hn⟩))
    exact ⟨a⟩
  have hmod : ∀ a b b' : ℕ, b < n → b' < n → (a + b) % n = (a + b') % n → b = b' := by
    intro a b b' hb hb' h
    have := Nat.ModEq.add_left_cancel' a h
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at this
  obtain ⟨f, hf, hfp⟩ := exists_listColoring_of_ends (l := Prod.fst) (r := Prod.snd)
    (c := fun p : Fin n × Fin n => (p.1.val + p.2.val) % n) (Δ := n)
    (fun e e' h hc => Prod.ext h (Fin.ext (hmod _ _ _ e.2.2 e'.2.2 (h ▸ hc))))
    (fun e e' h hc => Prod.ext (Fin.ext (hmod e'.2.val _ _ e.1.2 e'.1.2 (by
      rw [h] at hc
      simpa only [add_comm] using hc))) h)
    (fun _ => Nat.mod_lt _ hn) univ (fun p => L p.1 p.2) fun p _ => hL p.1 p.2
  refine ⟨fun i j => f (i, j), fun i j => hf (i, j) (mem_univ _), fun i j j' h => ?_,
    fun i i' j h => ?_⟩
  · by_contra hne
    exact hfp (i, j) (mem_univ _) (i, j') (mem_univ _) (by simp [hne]) (Or.inl rfl) h
  · by_contra hne
    exact hfp (i, j) (mem_univ _) (i', j) (mem_univ _) (by simp [hne]) (Or.inr rfl) h

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- Every edge of a properly 2-coloured graph has an end of each colour. -/
lemma exists_end (col : G.Coloring Bool) {e : Sym2 V} (he : e ∈ G.edgeSet) (b : Bool) :
    ∃ x ∈ e, col x = b := by
  induction e using Sym2.ind with
  | h u v =>
  have hne : col u ≠ col v := col.valid he
  by_cases hu : col u = b
  · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
  · refine ⟨v, Sym2.mem_mk_right u v, ?_⟩
    cases hb : b <;> cases hcu : col u <;> cases hcv : col v <;> simp_all

/-- The two ends of an edge of a properly 2-coloured graph have different colours. -/
lemma eq_of_mem (col : G.Coloring Bool) {e : Sym2 V} (he : e ∈ G.edgeSet) {x y : V}
    (hx : x ∈ e) (hy : y ∈ e) (h : col x = col y) : x = y := by
  induction e using Sym2.ind with
  | h u v =>
  have hne : col u ≠ col v := col.valid he
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  · rfl
  · exact absurd h hne
  · exact absurd h.symm hne
  · rfl

end Graph

end GraphClassics.Galvin

open GraphClassics.Galvin in
/-- **Galvin's theorem** (1995): if every edge of a finite bipartite graph with maximum degree `Δ`
has a list of at least `Δ` colours, the edges can be coloured from their lists so that edges
sharing a vertex get different colours (the list chromatic index equals `Δ`). -/
theorem SimpleGraph.exists_listEdgeColoring_of_colorable_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : G.Colorable 2) {α : Type*}
    [DecidableEq α] [Nonempty α] (L : Sym2 V → Finset α)
    (hL : ∀ e ∈ G.edgeSet, G.maxDegree ≤ #(L e)) :
    ∃ f : Sym2 V → α, (∀ e ∈ G.edgeSet, f e ∈ L e) ∧
      ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' → ∀ x, x ∈ e → x ∈ e' → f e ≠ f e' := by
  classical
  obtain ⟨c⟩ := h2
  let col : G.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => finTwoEquiv (c x)) fun h e =>
      c.valid h (finTwoEquiv.injective e)
  obtain ⟨f₀, hf₀lt, hf₀⟩ := G.exists_edgeColoring_of_colorable_two ⟨c⟩
  let E := {e : Sym2 V // e ∈ G.edgeSet}
  let l : E → V := fun e => Classical.choose (exists_end col e.2 false)
  let r : E → V := fun e => Classical.choose (exists_end col e.2 true)
  have hl : ∀ e : E, l e ∈ e.1 ∧ col (l e) = false := fun e =>
    Classical.choose_spec (exists_end col e.2 false)
  have hr : ∀ e : E, r e ∈ e.1 ∧ col (r e) = true := fun e =>
    Classical.choose_spec (exists_end col e.2 true)
  -- a vertex of an edge is its left or its right end
  have hends : ∀ (e : E) x, x ∈ e.1 → (col x = false → x = l e) ∧ (col x = true → x = r e) :=
    fun e x hx => ⟨fun h => eq_of_mem col e.2 hx (hl e).1 (h.trans (hl e).2.symm),
      fun h => eq_of_mem col e.2 hx (hr e).1 (h.trans (hr e).2.symm)⟩
  have hproper : ∀ e e' : E, ∀ x, x ∈ e.1 → x ∈ e'.1 → f₀ e.1 = f₀ e'.1 → e = e' := by
    intro e e' x hx hx' h
    by_contra hne
    exact hf₀ e.1 e.2 e'.1 e'.2 (fun h' => hne (Subtype.ext h')) x hx hx' h
  obtain ⟨g, hg, hgp⟩ := exists_listColoring_of_ends (l := l) (r := r) (c := fun e => f₀ e.1)
    (Δ := G.maxDegree)
    (fun e e' h hc => hproper e e' (l e) (hl e).1 (h ▸ (hl e').1) hc)
    (fun e e' h hc => hproper e e' (r e) (hr e).1 (h ▸ (hr e').1) hc)
    (fun e => hf₀lt e.1 e.2) univ (fun e => L e.1) fun e _ => hL e.1 e.2
  refine ⟨fun e => if h : e ∈ G.edgeSet then g ⟨e, h⟩ else Classical.arbitrary α,
    fun e he => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · simp only [he, dite_true]
    exact hg ⟨e, he⟩ (mem_univ _)
  · simp only [he, he', dite_true]
    refine hgp ⟨e, he⟩ (mem_univ _) ⟨e', he'⟩ (mem_univ _) (fun h => hne (congrArg Subtype.val h))
      ?_
    cases hcx : col x
    · exact Or.inl (((hends ⟨e, he⟩ x hx).1 hcx).symm.trans ((hends ⟨e', he'⟩ x hx').1 hcx))
    · exact Or.inr (((hends ⟨e, he⟩ x hx).2 hcx).symm.trans ((hends ⟨e', he'⟩ x hx').2 hcx))
