import GraphClassics.GerencserGyarfas

/-!
# Gerencsér–Gyárfás, sharp form: a monochromatic path on `⌈(2n+1)/3⌉` vertices

Colour the edges of the complete graph on `V` red (`G`) and blue (`Gᶜ`); paths are duplicate-free
lists whose consecutive entries are adjacent (`List.IsChain`), as in `GerencserGyarfas.lean`.

* `GraphClassics.GerencserGyarfasSharp.exists_long_path`: if `|V| = n ≥ 1` there is a monochromatic
  path on at least `⌈(2n+1)/3⌉` vertices, i.e. `2n + 1 ≤ 3 · length`
  (Gerencsér and Gyárfás 1967; the statement as quoted by Letzter, arXiv:1502.07736, and by
  Gyárfás' survey arXiv:1509.05539, Theorem 1).
* `GraphClassics.GerencserGyarfasSharp.sharp`: for every `n ≥ 1` the colouring of
  `K_n` with a red clique on `a = ⌊(2n+3)/3⌋ = ⌈(2n+1)/3⌉` vertices and all other edges blue has
  no monochromatic path on more than `a` vertices, so the bound is attained.
* `GraphClassics.GerencserGyarfasSharp.ramsey_diag`: `R(P_m, P_m) ≤ m + ⌊m/2⌋ - 1` for `m ≥ 2`,
  which with `GerencserGyarfas.lower_bound` (taking `n = m`) gives `R(P_m, P_m) = m + ⌊m/2⌋ - 1`.

The 1967 paper was not read; this is not its proof.

## Proof

Let `P = p₁ … p_k` be a longest monochromatic path, say red, and `W` the other `n - k` vertices.
By maximality every `w ∈ W` is blue to `p₁` and to `p_k`, and to at least one of every two
consecutive `pᵢ, pᵢ₊₁` (else `w` extends or is inserted into `P`). Suppose `3k ≤ 2n`, so
`|W| ≥ ⌈k/2⌉`. Then (`zigzag`) for every `w₀ ∈ W` there is a blue path `p₁, w₀, …` on `k + 1`
vertices, contradicting maximality. `zigzag` is by induction on `k` in steps of two, for an
arbitrary symmetric relation, a sequence `l` of positions and a set `W` with the three properties
above. With `W' = W - w₀`:

* if some `x ∈ W'` and `j ∈ {p₂, p₃}` have `w₀ j` and `x j` blue, apply induction to
  `p₁, p₄, …, p_k` with `W'` and second vertex `x`, and replace the leading `p₁` of that path by
  `p₁, w₀, j`;
* otherwise all of `W'` is blue to the one `b ∈ {p₂, p₃}` that `w₀` is not blue to; apply induction
  to the reversed sequence `p_k, …, p₄, b` with `W'`, and put `p₁, w₀` in front.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.GerencserGyarfasSharp

open Finset

section Zigzag

variable {V : Type*} [DecidableEq V] (r : V → V → Prop)

/-- Positions `l` and outside vertices `W`: each `w ∈ W` is `r`-related to both ends of `l` and to
at least one of any two consecutive positions, and `|W| ≥ ⌈|l|/2⌉`. -/
def Good (l : List V) (W : Finset V) : Prop :=
  l.Nodup ∧ (∀ w ∈ W, w ∉ l) ∧ (l.length + 1) / 2 ≤ W.card ∧
    ∀ w ∈ W, (∀ a ∈ l.head?, r w a) ∧ (∀ a ∈ l.getLast?, r w a) ∧
      l.IsChain (fun a b => r w a ∨ r w b)

/-- The zigzag lemma: an `r`-path on `|l| + 1` vertices from the first position through any
prescribed `w₀ ∈ W`. -/
theorem zigzag (hr : ∀ a b, r a b → r b a) (k : ℕ) : ∀ (l : List V) (W : Finset V), l.length = k →
    l ≠ [] → Good r l W → ∀ w0 ∈ W, ∃ q : List V, q.Nodup ∧ q.IsChain r ∧
      q.head? = l.head? ∧ q.tail.head? = some w0 ∧ l.length + 1 ≤ q.length ∧
      ∀ v ∈ q, v ∈ l ∨ v ∈ W := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro l W hk hne hgood w0 hw0
  obtain ⟨hnd, hdisj, hcard, hw⟩ := hgood
  have h0 := hdisj w0 hw0
  rcases l with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, l5⟩⟩⟩⟩
  · exact absurd rfl hne
  · -- one position: `p₁, w₀`
    have hw1 := (hw w0 hw0).1 p1 rfl
    refine ⟨[p1, w0], ?_, ?_, rfl, rfl, by simp, ?_⟩
    · simp only [List.mem_singleton] at h0
      simp [Ne.symm h0]
    · exact List.IsChain.cons_cons (hr _ _ hw1) (List.isChain_singleton _)
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp
      · exact Or.inr hw0
  · -- two positions: `p₁, w₀, p₂`
    have hw1 := (hw w0 hw0).1 p1 rfl
    have hw2 := (hw w0 hw0).2.1 p2 (by simp)
    refine ⟨[p1, w0, p2], ?_, ?_, rfl, rfl, by simp, ?_⟩
    · simp only [List.mem_cons, not_or, List.not_mem_nil] at h0
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      have := List.nodup_cons.1 hnd
      simp only [List.mem_singleton] at this
      simp [Ne.symm h0.1, h0.2.1, this.1]
    · exact List.IsChain.cons_cons (hr _ _ hw1) (List.IsChain.cons_cons hw2 (List.isChain_singleton _))
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · simp
      · exact Or.inr hw0
      · simp
  · -- three positions: `p₁, w₀, p₃, x`
    have hw1 := (hw w0 hw0).1 p1 rfl
    have hw3 := (hw w0 hw0).2.1 p3 (by simp)
    have hc : 1 ≤ (W.erase w0).card := by
      rw [card_erase_of_mem hw0]; simp at hcard; omega
    obtain ⟨x, hx⟩ := card_pos.1 hc
    have hxW := mem_of_mem_erase hx
    have hxw0 := ne_of_mem_erase hx
    have hx3 := (hw x hxW).2.1 p3 (by simp)
    have h1 := hdisj x hxW
    refine ⟨[p1, w0, p3, x], ?_, ?_, rfl, rfl, by simp, ?_⟩
    · simp only [List.mem_cons, not_or, List.not_mem_nil] at h0 h1
      have := hnd
      simp only [List.nodup_cons, List.mem_cons, not_or,
        List.not_mem_nil] at this
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      simp [Ne.symm h0.1, this.1.2.1, Ne.symm h1.1,
        h0.2.2.1, Ne.symm hxw0, Ne.symm h1.2.2.1]
    · exact List.IsChain.cons_cons (hr _ _ hw1) (List.IsChain.cons_cons hw3
        (List.IsChain.cons_cons (hr _ _ hx3) (List.isChain_singleton _)))
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp
      · exact Or.inr hw0
      · simp
      · exact Or.inr hxW
  · -- four or more positions: induction
    have hk4 : l5.length + 2 < k := by simp at hk; omega
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45, hnd5⟩ := hnd'
    have hlast : ∀ w ∈ W, ∀ a ∈ (p4 :: l5).getLast?, r w a := fun w hw' a ha =>
      (hw w hw').2.1 a (by simpa [List.getLast?_cons_cons] using ha)
    have hch : ∀ w ∈ W, r w p2 ∨ r w p3 := fun w hw' => by
      have := (hw w hw').2.2
      simp only [List.isChain_cons_cons] at this
      exact this.2.1
    have hch4 : ∀ w ∈ W, (p4 :: l5).IsChain (fun a b => r w a ∨ r w b) := fun w hw' => by
      have := (hw w hw').2.2
      simp only [List.isChain_cons_cons] at this
      exact this.2.2.2
    have hW' : ∀ w ∈ W.erase w0, w ∈ W := fun w h => mem_of_mem_erase h
    have hcard' : (W.erase w0).card = W.card - 1 := card_erase_of_mem hw0
    have hnot : ∀ w ∈ W, w ≠ p1 ∧ w ≠ p2 ∧ w ≠ p3 ∧ w ∉ p4 :: l5 := fun w hw' => by
      have := hdisj w hw'
      simp only [List.mem_cons, not_or] at this ⊢
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    have hw01 := (hw w0 hw0).1 p1 rfl
    have h0' := hnot w0 hw0
    by_cases hI : ∃ x ∈ W.erase w0, ∃ j, (j = p2 ∨ j = p3) ∧ r w0 j ∧ r x j
    · -- keep `p₁, p₄, …` and splice `w₀, j` after `p₁`
      obtain ⟨x, hx, j, hj, hw0j, hxj⟩ := hI
      have hgood : Good r (p1 :: p4 :: l5) (W.erase w0) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨n14, n15⟩, n45, hnd5⟩
        · intro w hw'
          have := hnot w (hW' w hw')
          simp only [List.mem_cons, not_or] at this ⊢
          exact ⟨this.1, this.2.2.2⟩
        · simp at hcard ⊢; omega
        · intro w hw'
          refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
            exact ha ▸ (hw w (hW' w hw')).1 p1 rfl
          · exact hlast w (hW' w hw') a (by simpa [List.getLast?_cons_cons] using ha)
          · exact List.IsChain.cons_cons (Or.inl ((hw w (hW' w hw')).1 p1 rfl))
              (hch4 w (hW' w hw'))
      obtain ⟨q, hqnd, hqc, hqh, hqt, hql, hqm⟩ :=
        ih _ (by simpa using hk4) _ _ rfl (by simp) hgood x hx
      rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hqh
      · simp at hqt
      simp only [List.head?_cons, Option.some.injEq] at hqh
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hqt
      subst hqh hqt
      have hjnot : j ∉ a :: b :: rest := by
        intro hm
        rcases hqm j hm with h | h
        · simp only [List.mem_cons] at h
          rcases hj with rfl | rfl
          · rcases h with h | h | h
            · exact n12 h.symm
            · exact n24 h
            · exact n25 h
          · rcases h with h | h | h
            · exact n13 h.symm
            · exact n34 h
            · exact n35 h
        · have := hnot j (hW' j h)
          rcases hj with rfl | rfl
          · exact this.2.1 rfl
          · exact this.2.2.1 rfl
      have hw0not : w0 ∉ a :: b :: rest := by
        intro hm
        rcases hqm w0 hm with h | h
        · simp only [List.mem_cons] at h
          rcases h with h | h | h
          · exact h0'.1 h
          · exact h0'.2.2.2 (by simp [h])
          · exact h0'.2.2.2 (by simp [h])
        · exact (ne_of_mem_erase h) rfl
      refine ⟨a :: w0 :: j :: b :: rest, ?_, ?_, rfl, rfl, ?_, ?_⟩
      · have hq := List.nodup_cons.1 hqnd
        refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hq.2⟩⟩⟩
        · simp only [List.mem_cons, not_or]
          refine ⟨h0'.1.symm, ?_, by simpa using hq.1⟩
          rcases hj with rfl | rfl
          · exact n12
          · exact n13
        · simp only [List.mem_cons, not_or] at hw0not ⊢
          refine ⟨?_, hw0not.2⟩
          rcases hj with rfl | rfl
          · exact h0'.2.1
          · exact h0'.2.2.1
        · exact fun h => hjnot (List.mem_cons_of_mem _ h)
      · rw [List.isChain_cons_cons] at hqc ⊢
        exact ⟨hr _ _ hw01, List.IsChain.cons_cons hw0j (List.IsChain.cons_cons (hr _ _ hxj) hqc.2)⟩
      · simp at hql ⊢; omega
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | hv
        · simp
        · exact Or.inr hw0
        · rcases hj with rfl | rfl <;> simp
        · rcases hqm v (List.mem_cons_of_mem _ (List.mem_cons.2 hv)) with h | h
          · left; simp only [List.mem_cons] at h ⊢; tauto
          · exact Or.inr (hW' v h)
    · -- all of `W - w₀` is related to the position `b ∈ {p₂, p₃}` that `w₀` misses
      push Not at hI
      have caseJ : ∀ b, (b = p2 ∨ b = p3) → (∀ x ∈ W.erase w0, r x b) →
          ∃ q : List V, q.Nodup ∧ q.IsChain r ∧ q.head? = some p1 ∧ q.tail.head? = some w0 ∧
            (p1 :: p2 :: p3 :: p4 :: l5).length + 1 ≤ q.length ∧
            ∀ v ∈ q, v ∈ p1 :: p2 :: p3 :: p4 :: l5 ∨ v ∈ W := by
        intro b hb hxb
        have hb1 : b ≠ p1 := by rcases hb with rfl | rfl <;> [exact Ne.symm n12; exact Ne.symm n13]
        have hb4 : b ∉ p4 :: l5 := by
          simp only [List.mem_cons, not_or]
          rcases hb with rfl | rfl <;> [exact ⟨n24, n25⟩; exact ⟨n34, n35⟩]
        have hbW : ∀ w ∈ W, w ≠ b := fun w hw' => by
          rcases hb with rfl | rfl <;> [exact (hnot w hw').2.1; exact (hnot w hw').2.2.1]
        have hgood : Good r (b :: p4 :: l5).reverse (W.erase w0) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.nodup_reverse]
            exact List.nodup_cons.2 ⟨hb4, List.nodup_cons.2 ⟨n45, hnd5⟩⟩
          · intro w hw'
            rw [List.mem_reverse, List.mem_cons, not_or]
            exact ⟨hbW w (hW' w hw'), (hnot w (hW' w hw')).2.2.2⟩
          · simp at hcard ⊢; omega
          · intro w hw'
            refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
            · rw [List.head?_reverse] at ha
              exact hlast w (hW' w hw') a (by simpa [List.getLast?_cons_cons] using ha)
            · rw [List.getLast?_reverse] at ha
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
              exact ha ▸ hxb w hw'
            · rw [List.isChain_reverse]
              exact List.IsChain.cons_cons (Or.inr (hxb w hw'))
                ((hch4 w (hW' w hw')).imp fun _ _ h => h.symm)
        have hc : 1 ≤ (W.erase w0).card := by
          rw [hcard']; simp at hcard; omega
        obtain ⟨x, hx⟩ := card_pos.1 hc
        obtain ⟨q, hqnd, hqc, hqh, hqt, hql, hqm⟩ :=
          ih _ (by simpa using hk4) _ _ rfl (by simp) hgood x hx
        have hqh' : ∀ a ∈ q.head?, r w0 a := fun a ha => by
          rw [hqh, List.head?_reverse] at ha
          exact hlast w0 hw0 a (by simpa [List.getLast?_cons_cons] using ha)
        have hp1 : p1 ∉ q := fun hm => by
          rcases hqm p1 hm with h | h
          · rw [List.mem_reverse, List.mem_cons] at h
            rcases h with h | h
            · exact hb1 h.symm
            · simp only [List.mem_cons] at h
              rcases h with h | h
              · exact n14 h
              · exact n15 h
          · exact (hnot p1 (hW' p1 h)).1 rfl
        have hw0q : w0 ∉ q := fun hm => by
          rcases hqm w0 hm with h | h
          · rw [List.mem_reverse, List.mem_cons] at h
            rcases h with h | h
            · exact hbW w0 hw0 h
            · exact h0'.2.2.2 h
          · exact (ne_of_mem_erase h) rfl
        refine ⟨p1 :: w0 :: q, ?_, ?_, rfl, rfl, ?_, ?_⟩
        · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hw0q, hqnd⟩⟩
          simp only [List.mem_cons, not_or]
          exact ⟨h0'.1.symm, hp1⟩
        · exact List.IsChain.cons_cons (hr _ _ hw01) (List.isChain_cons.2 ⟨hqh', hqc⟩)
        · simp at hql ⊢; omega
        · intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | rfl | hv
          · simp
          · exact Or.inr hw0
          · rcases hqm v hv with h | h
            · left
              rw [List.mem_reverse, List.mem_cons] at h
              simp only [List.mem_cons]
              rcases h with rfl | h
              · rcases hb with rfl | rfl <;> simp
              · simp only [List.mem_cons] at h; tauto
            · exact Or.inr (hW' v h)
      rcases hch w0 hw0 with h2 | h3
      · refine caseJ p3 (Or.inr rfl) fun x hx => ?_
        rcases hch x (hW' x hx) with hx2 | hx3
        · exact absurd hx2 (hI x hx p2 (Or.inl rfl) h2)
        · exact hx3
      · refine caseJ p2 (Or.inl rfl) fun x hx => ?_
        rcases hch x (hW' x hx) with hx2 | hx3
        · exact hx2
        · exact absurd hx3 (hI x hx p3 (Or.inr rfl) h3)

end Zigzag

section Paths

variable {V : Type*} [DecidableEq V]

/-- If `w ∉ P` is `H`-adjacent to two consecutive vertices of an `H`-path `P`, inserting `w`
between them gives a longer `H`-path with the same first vertex. -/
lemma exists_insert (H : SimpleGraph V) {w : V} : ∀ {P : List V}, P.IsChain H.Adj → P.Nodup →
    w ∉ P → ¬ P.IsChain (fun a b => Hᶜ.Adj w a ∨ Hᶜ.Adj w b) →
    ∃ P' : List V, P'.IsChain H.Adj ∧ P'.Nodup ∧ P'.length = P.length + 1 ∧
      P'.head? = P.head? ∧ ∀ v ∈ P', v = w ∨ v ∈ P
  | [], _, _, _, h => absurd List.IsChain.nil h
  | [a], _, _, _, h => absurd (List.isChain_singleton a) h
  | a :: b :: t, hc, hnd, hw, h => by
    rw [List.isChain_cons_cons] at hc h
    simp only [List.mem_cons, not_or] at hw
    by_cases hab : Hᶜ.Adj w a ∨ Hᶜ.Adj w b
    · have h' : ¬ (b :: t).IsChain (fun a b => Hᶜ.Adj w a ∨ Hᶜ.Adj w b) := fun h' => h ⟨hab, h'⟩
      obtain ⟨P', hc', hnd', hl', hh', hm'⟩ :=
        exists_insert H hc.2 (List.nodup_cons.1 hnd).2 (by simp [hw.2.1, hw.2.2]) h'
      have hP' : P' ≠ [] := by rintro rfl; simp at hl'
      refine ⟨a :: P', List.isChain_cons.2 ⟨fun c hc' => ?_, hc'⟩, List.nodup_cons.2 ⟨?_, hnd'⟩,
        by simp [hl'], rfl, ?_⟩
      · rw [hh'] at hc'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
        exact hc' ▸ hc.1
      · intro ha
        rcases hm' a ha with h1 | h1
        · exact hw.1 h1.symm
        · exact (List.nodup_cons.1 hnd).1 h1
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · simp
        · rcases hm' v hv with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h1)
    · simp only [not_or, SimpleGraph.compl_adj, not_and, not_not] at hab
      have hwa := hab.1 hw.1
      have hwb := hab.2 hw.2.1
      refine ⟨a :: w :: b :: t, ?_, ?_, by simp, rfl, ?_⟩
      · exact List.IsChain.cons_cons hwa.symm (List.IsChain.cons_cons hwb hc.2)
      · have := List.nodup_cons.1 hnd
        refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, this.2⟩⟩
        · simp only [List.mem_cons, not_or] at this ⊢
          exact ⟨Ne.symm hw.1, this.1⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hw.2.1, hw.2.2⟩
      · intro v hv
        simp only [List.mem_cons] at hv ⊢
        tauto

/-- The core: if an `H`-path `P` is at least as long as every monochromatic path, then
`2n + 1 ≤ 3 |P|`. -/
theorem core [Fintype V] (H : SimpleGraph V) {P : List V} (hP : P.Nodup) (hc : P.IsChain H.Adj)
    (hne : P ≠ [])
    (hmax : ∀ q : List V, q.Nodup → (q.IsChain H.Adj ∨ q.IsChain Hᶜ.Adj) → q.length ≤ P.length) :
    2 * Fintype.card V + 1 ≤ 3 * P.length := by
  by_contra hlt
  push Not at hlt
  set W : Finset V := univ.filter (· ∉ P) with hW
  have hWc : W.card = Fintype.card V - P.length := by
    have : W = univ \ P.toFinset := by ext v; simp [hW]
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, List.toFinset_card_of_nodup hP]
  have hPle : P.length ≤ Fintype.card V := hP.length_le_card
  have hmemW : ∀ w ∈ W, w ∉ P := fun w hw => (mem_filter.1 hw).2
  have hgood : Good Hᶜ.Adj P W := by
    refine ⟨hP, hmemW, by omega, fun w hw => ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩⟩
    · -- `w` cannot extend `P` at its first vertex
      rw [SimpleGraph.compl_adj]
      refine ⟨fun h => hmemW w hw (h ▸ List.mem_of_mem_head? ha), fun hwa => ?_⟩
      have := hmax (w :: P) (List.nodup_cons.2 ⟨hmemW w hw, hP⟩)
        (Or.inl (List.isChain_cons.2 ⟨fun b hb => ?_, hc⟩))
      · simp only [List.length_cons] at this; omega
      · rw [ha] at hb; simp only [Option.mem_def, Option.some.injEq] at hb; exact hb ▸ hwa
    · -- nor at its last vertex
      rw [SimpleGraph.compl_adj]
      refine ⟨fun h => hmemW w hw (h ▸ List.mem_of_mem_getLast? ha), fun hwa => ?_⟩
      have := hmax (P ++ [w]) (List.nodup_append.2 ⟨hP, List.nodup_singleton w,
          fun x hx y hy hxy => hmemW w hw (by simp at hy; exact hy ▸ hxy ▸ hx)⟩)
        (Or.inl (List.isChain_append.2 ⟨hc, List.isChain_singleton w, fun x hx y hy => ?_⟩))
      · simp only [List.length_append, List.length_singleton] at this; omega
      · rw [ha] at hx; simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hx ▸ hy ▸ hwa.symm
    · -- nor be inserted between two consecutive vertices
      by_contra hch
      obtain ⟨P', hc', hnd', hl', -, -⟩ := exists_insert H hc hP (hmemW w hw) hch
      have := hmax P' hnd' (Or.inl hc')
      omega
  have hWpos : 0 < W.card := by
    have : 0 < P.length := List.length_pos_iff.2 hne
    omega
  obtain ⟨w0, hw0⟩ := card_pos.1 hWpos
  obtain ⟨q, hqnd, hqc, -, -, hql, -⟩ :=
    zigzag Hᶜ.Adj (fun a b h => h.symm) _ P W rfl hne hgood w0 hw0
  have := hmax q hqnd (Or.inr hqc)
  omega

variable (G : SimpleGraph V)

/-- **Gerencsér–Gyárfás**: every 2-colouring of the edges of `K_n`, `n ≥ 1`, has a monochromatic
path on at least `⌈(2n+1)/3⌉` vertices. -/
theorem exists_long_path [Fintype V] [Nonempty V] :
    ∃ l : List V, l.Nodup ∧ (l.IsChain G.Adj ∨ l.IsChain Gᶜ.Adj) ∧
      2 * Fintype.card V + 1 ≤ 3 * l.length := by
  classical
  have hex : ∃ n, ∀ l : List V, l.Nodup → (l.IsChain G.Adj ∨ l.IsChain Gᶜ.Adj) → l.length ≤ n :=
    ⟨Fintype.card V, fun l hl _ => hl.length_le_card⟩
  set n0 := Nat.find hex with hn0
  have hspec := Nat.find_spec hex
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < n0 := by
    have := hspec [v] (List.nodup_singleton v) (Or.inl (List.isChain_singleton v))
    simp only [List.length_singleton] at this; omega
  have hmin := Nat.find_min hex (show n0 - 1 < n0 by omega)
  push Not at hmin
  obtain ⟨P, hP, hmono, hPl⟩ := hmin
  have hPeq : P.length = n0 := le_antisymm (hspec P hP hmono) (by omega)
  have hmax : ∀ q : List V, q.Nodup → (q.IsChain G.Adj ∨ q.IsChain Gᶜ.Adj) → q.length ≤ P.length :=
    fun q hq hm => hPeq ▸ hspec q hq hm
  have hne : P ≠ [] := by rintro rfl; simp at hPeq; omega
  refine ⟨P, hP, hmono, ?_⟩
  rcases hmono with hr | hb
  · exact core G hP hr hne hmax
  · refine core Gᶜ hP hb hne fun q hq hm => hmax q hq ?_
    rw [compl_compl] at hm
    exact hm.symm

/-- **Ramsey form**: `R(P_m, P_m) ≤ m + ⌊m/2⌋ - 1` for `m ≥ 2`. -/
theorem ramsey_diag [Fintype V] {m : ℕ} (hm : 2 ≤ m) (h : m + m / 2 - 1 ≤ Fintype.card V) :
    ∃ l : List V, l.Nodup ∧ (l.IsChain G.Adj ∨ l.IsChain Gᶜ.Adj) ∧ m ≤ l.length := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨l, hl, hc, hlen⟩ := exists_long_path G
  exact ⟨l, hl, hc, by omega⟩

end Paths

/-- **Sharpness**: for `n ≥ 1`, the colouring of `K_n` by a red clique on `a = ⌊(2n+3)/3⌋`
vertices (all other edges blue) has no monochromatic path on more than `a` vertices, and
`a = ⌈(2n+1)/3⌉` is the least `a` with `2n + 1 ≤ 3a`. -/
theorem sharp {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin ((2 * n + 3) / 3) ⊕ Fin (n - (2 * n + 3) / 3)) = n ∧
    (∀ l : List (Fin ((2 * n + 3) / 3) ⊕ Fin (n - (2 * n + 3) / 3)), l.Nodup →
      (l.IsChain (GerencserGyarfas.redClique _ _).Adj ∨
        l.IsChain (GerencserGyarfas.redClique _ _)ᶜ.Adj) → l.length ≤ (2 * n + 3) / 3) ∧
    2 * n + 1 ≤ 3 * ((2 * n + 3) / 3) ∧ ∀ a, 2 * n + 1 ≤ 3 * a → (2 * n + 3) / 3 ≤ a := by
  refine ⟨by simp; omega, fun l hl hc => ?_, by omega, fun a ha => by omega⟩
  rcases hc with hr | hb
  · have := GerencserGyarfas.red_length_le (by simp) hl hr
    simpa using this
  · have := GerencserGyarfas.blue_length_le hl hb
    simp at this; omega

end GraphClassics.GerencserGyarfasSharp
