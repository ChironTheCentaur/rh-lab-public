import GraphClassics.GerencserGyarfas

/-!
# Red and blue paths closed into a cycle: `R(P_m, P_n) ≤ m + n - 3`

Colour the edges of the complete graph on `V` red (`G`) and blue (`Gᶜ`). Paths are duplicate-free
lists whose consecutive entries are adjacent (`List.IsChain`), as in
`GraphClassics.GerencserGyarfas`.

* `GraphClassics.GerencserGyarfasCycle.exists_long_path`: for `m, n ≥ 3`, if `|V| ≥ m + n - 3`
  there is a red path on at least `m` vertices or a blue path on at least `n` vertices, i.e.
  `R(P_m, P_n) ≤ m + n - 3`.
* `GraphClassics.GerencserGyarfasCycle.control`: the hypothesis `m, n ≥ 3` is needed; for
  `m = n = 2` the bound would be `1`, and the one-vertex graph has no path on two vertices.

As stated in A. Gyárfás, "Vertex covers by monochromatic pieces — a survey of results and
problems", arXiv:1509.05539v1 (Corollary 2, derived there from Gerencsér and Gyárfás's
red-and-blue path partition, Proposition 1, through Corollary 1; read 2026-10-14 and 2026-10-15).
This is weaker than the Gerencsér–Gyárfás theorem `R(P_m, P_n) = m + ⌊n/2⌋ - 1` for `m ≥ n ≥ 2`
(the survey's Theorem 1), whose upper bound is NOT proved here; the lower bound is
`GraphClassics.GerencserGyarfas.lower_bound`.

## Proof

Split `V` into a red path `r` and a blue path `b`
(`GraphClassics.GerencserGyarfas.exists_red_blue_paths`). If neither is long enough, both are
nonempty and `|r| + |b| ∈ {m + n - 3, …}` forces `(|r|, |b|)` close to `(m - 1, n - 1)`. Look at the
edge from the end of `r` to the start of `b` and the edge from the end of `b` to the start of `r`.
Each red one extends `r` by one vertex of `b`, each blue one extends `b` by one vertex of `r`, so
together they add two vertices to the two paths, which is enough.
-/

namespace GraphClassics.GerencserGyarfasCycle

open Finset GraphClassics.GerencserGyarfas

variable {V : Type*}

/-- Lemma of `exists_long_path`: append a vertex at the end of a path. -/
lemma isChain_concat {R : V → V → Prop} {l : List V} {x : V} (hl : l.IsChain R)
    (h : ∀ y ∈ l.getLast?, R y x) : (l ++ [x]).IsChain R :=
  List.isChain_append.2 ⟨hl, List.isChain_singleton x, fun y hy z hz => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
    exact hz ▸ h y hy⟩

/-- Lemma of `exists_long_path`: the end of a list `c :: b'` with `b' ≠ []` differs from `c`
when the list has no duplicates. -/
lemma getLast_ne_head {c : V} {b' : List V} (hb : (c :: b').Nodup) (hne : b' ≠ []) :
    (c :: b').getLast (List.cons_ne_nil _ _) ≠ c := by
  rw [List.getLast_cons hne]
  intro h
  exact (List.nodup_cons.1 hb).1 (h ▸ List.getLast_mem hne)

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **`R(P_m, P_n) ≤ m + n - 3`** for `m, n ≥ 3` (Corollary 2 of Gyárfás's survey): with
`|V| ≥ m + n - 3` there is a red path on at least `m` vertices or a blue path on at least `n`. -/
theorem exists_long_path [Fintype V] {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h : m + n - 3 ≤ Fintype.card V) :
    (∃ r : List V, r.Nodup ∧ r.IsChain G.Adj ∧ m ≤ r.length) ∨
      ∃ b : List V, b.Nodup ∧ b.IsChain Gᶜ.Adj ∧ n ≤ b.length := by
  obtain ⟨r, b, hr, hb, hcov, hdisj, hrc, hbc⟩ := exists_red_blue_paths G
  have hlen := length_add_length hr hb hcov hdisj
  by_cases hmr : m ≤ r.length
  · exact Or.inl ⟨r, hr, hrc, hmr⟩
  by_cases hnb : n ≤ b.length
  · exact Or.inr ⟨b, hb, hbc, hnb⟩
  obtain _ | ⟨a, r'⟩ := r
  · simp only [List.length_nil] at hlen hmr hnb; omega
  obtain _ | ⟨c, b'⟩ := b
  · simp only [List.length_nil, List.length_cons] at hlen hmr hnb; omega
  simp only [List.length_cons] at hlen hmr hnb
  -- the two ends of each path
  set ra := (a :: r').getLast (List.cons_ne_nil _ _) with hra
  set bl := (c :: b').getLast (List.cons_ne_nil _ _) with hbl
  have hra_mem : ra ∈ a :: r' := List.getLast_mem _
  have hbl_mem : bl ∈ c :: b' := List.getLast_mem _
  have hra_last : (a :: r').getLast? = some ra := List.getLast?_eq_some_getLast _
  have hbl_last : (c :: b').getLast? = some bl := List.getLast?_eq_some_getLast _
  have hcr : c ∉ a :: r' := fun h => hdisj c h List.mem_cons_self
  have hblr : bl ∉ a :: r' := fun h => hdisj bl h hbl_mem
  have hrab : ra ∉ c :: b' := hdisj ra hra_mem
  have harb : a ∉ c :: b' := hdisj a List.mem_cons_self
  have hne1 : ra ≠ c := fun h => hrab (h ▸ List.mem_cons_self)
  have hne2 : bl ≠ a := fun h => harb (h ▸ hbl_mem)
  have hcompl : ∀ {u v : V}, u ≠ v → ¬ G.Adj u v → Gᶜ.Adj u v := fun {u v} huv h =>
    (SimpleGraph.compl_adj G u v).2 ⟨huv, h⟩
  -- the four extensions
  have R1 : G.Adj ra c → ((a :: r') ++ [c]).Nodup ∧ ((a :: r') ++ [c]).IsChain G.Adj := fun h =>
    ⟨List.nodup_append.2 ⟨hr, List.nodup_singleton c, by simp only [List.mem_singleton]; rintro x hx y rfl rfl; exact hcr hx⟩,
      isChain_concat hrc (by rw [hra_last]; rintro y ⟨⟩; exact h)⟩
  have R2 : G.Adj bl a → (bl :: a :: r').Nodup ∧ (bl :: a :: r').IsChain G.Adj := fun h =>
    ⟨List.nodup_cons.2 ⟨hblr, hr⟩, hrc.cons (by rintro y ⟨⟩; exact h)⟩
  have B1 : Gᶜ.Adj ra c → (ra :: c :: b').Nodup ∧ (ra :: c :: b').IsChain Gᶜ.Adj := fun h =>
    ⟨List.nodup_cons.2 ⟨hrab, hb⟩, hbc.cons (by rintro y ⟨⟩; exact h)⟩
  have B2 : Gᶜ.Adj bl a → ((c :: b') ++ [a]).Nodup ∧ ((c :: b') ++ [a]).IsChain Gᶜ.Adj :=
    fun h => ⟨List.nodup_append.2 ⟨hb, List.nodup_singleton a, by simp only [List.mem_singleton]; rintro x hx y rfl rfl; exact harb hx⟩,
      isChain_concat hbc (by rw [hbl_last]; rintro y ⟨⟩; exact h)⟩
  by_cases e1 : G.Adj ra c <;> by_cases e2 : G.Adj bl a
  · -- both red
    by_cases hr1 : m ≤ r'.length + 2
    · exact Or.inl ⟨_, (R1 e1).1, (R1 e1).2, by simp; omega⟩
    · -- then `b` has at least two vertices; close `r` at both ends
      have hb' : b' ≠ [] := by rintro rfl; simp at hlen; omega
      have hnd : (bl :: ((a :: r') ++ [c])).Nodup := by
        refine List.nodup_cons.2 ⟨?_, (R1 e1).1⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hblr, getLast_ne_head hb hb'⟩
      have hch : (bl :: ((a :: r') ++ [c])).IsChain G.Adj :=
        (R1 e1).2.cons (by rintro y ⟨⟩; exact e2)
      exact Or.inl ⟨_, hnd, hch, by simp; omega⟩
  · -- red then blue
    have e2' := hcompl hne2 e2
    by_cases hr1 : m ≤ r'.length + 2
    · exact Or.inl ⟨_, (R1 e1).1, (R1 e1).2, by simp; omega⟩
    · exact Or.inr ⟨_, (B2 e2').1, (B2 e2').2, by simp; omega⟩
  · -- blue then red
    have e1' := hcompl hne1 e1
    by_cases hr1 : m ≤ r'.length + 2
    · exact Or.inl ⟨_, (R2 e2).1, (R2 e2).2, by simp; omega⟩
    · exact Or.inr ⟨_, (B1 e1').1, (B1 e1').2, by simp; omega⟩
  · -- both blue
    have e1' := hcompl hne1 e1
    have e2' := hcompl hne2 e2
    by_cases hb1 : n ≤ b'.length + 2
    · exact Or.inr ⟨_, (B1 e1').1, (B1 e1').2, by simp; omega⟩
    · have hr' : r' ≠ [] := by rintro rfl; simp at hlen; omega
      have hnd : (ra :: ((c :: b') ++ [a])).Nodup := by
        refine List.nodup_cons.2 ⟨?_, (B2 e2').1⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hrab, getLast_ne_head hr hr'⟩
      have hch : (ra :: ((c :: b') ++ [a])).IsChain Gᶜ.Adj :=
        (B2 e2').2.cons (by rintro y ⟨⟩; exact e1')
      exact Or.inr ⟨_, hnd, hch, by simp; omega⟩

/-- Control: for `m = n = 2` the formula `m + n - 3` gives `1`, and on one vertex there is no
path on two vertices of either colour, so `3 ≤ m, n` cannot be dropped. -/
theorem control :
    ¬ ((∃ r : List Unit, r.Nodup ∧ 2 ≤ r.length) ∨ ∃ b : List Unit, b.Nodup ∧ 2 ≤ b.length) := by
  rintro (⟨l, hl, h2⟩ | ⟨l, hl, h2⟩) <;>
  · obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := l
    · simp at h2
    · simp at h2
    · exact (List.nodup_cons.1 hl).1 (by simp)

end GraphClassics.GerencserGyarfasCycle
