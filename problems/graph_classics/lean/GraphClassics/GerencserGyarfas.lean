import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Gerencsér–Gyárfás: red and blue paths in 2-coloured complete graphs

Colour the edges of the complete graph on `V` red (`G`) and blue (`Gᶜ`). A path is a duplicate-free
list whose consecutive entries are adjacent (`List.IsChain`); it may be empty.

* `GraphClassics.GerencserGyarfas.exists_red_blue_paths`: the vertices split into a red path and a
  blue path (Gerencsér and Gyárfás 1967, Proposition 1 of A. Gyárfás, "Vertex covers by
  monochromatic pieces — a survey of results and problems", arXiv:1509.05539, read 2026-10-14).
* `GraphClassics.GerencserGyarfas.exists_long_path`: so with `|V| ≥ m + n - 1` there is a red path
  on `m` vertices or a blue path on `n`, i.e. `R(P_m, P_n) ≤ m + n - 1`.
* `GraphClassics.GerencserGyarfas.lower_bound`: for `2 ≤ n ≤ m`, the colouring of
  `K_{m + ⌊n/2⌋ - 2}` with a red clique on `m - 1` vertices and every other edge blue has no red
  path on `m` vertices and no blue path on `n`, so `R(P_m, P_n) ≥ m + ⌊n/2⌋ - 1`.

The survey states the Gerencsér–Gyárfás theorem `R(P_m, P_n) = m + ⌊n/2⌋ - 1` for `m ≥ n ≥ 2` (its
Theorem 1). This file proves the lower bound and only the weaker upper bound `m + n - 1`; the
matching upper bound is not proved here. The 1967 paper itself was not checked.

## Proof

Add vertices one at a time to a red path with head `p` and a blue path with head `q`. A new vertex
`v` goes in front of the red path if `vp` is red, or of the blue path if `vq` is blue. Otherwise
`vp` is blue and `vq` is red: if `qp` is red, `v, q, p, …` is a red path and the blue path loses
`q`; if `qp` is blue, `v, p, q, …` is a blue path and the red path loses `p`. For the lower bound,
a red path with an edge stays inside the clique, and a blue path never has two consecutive clique
vertices, so it has at most one more of them than of the `⌊n/2⌋ - 1` others.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.GerencserGyarfas

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Red and blue paths `r`, `b` (lists, heads at the front) partitioning the finite set `s`. -/
def IsCover (s : Finset V) (r b : List V) : Prop :=
  r.Nodup ∧ b.Nodup ∧ (∀ v, v ∈ r ∨ v ∈ b ↔ v ∈ s) ∧ (∀ v ∈ r, v ∉ b) ∧
    r.IsChain G.Adj ∧ b.IsChain Gᶜ.Adj

lemma exists_cover (s : Finset V) : ∃ r b, IsCover G s r b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], [], by simp [IsCover]⟩
  | @insert v s hv ih =>
    obtain ⟨r, b, hr, hb, hcov, hdisj, hrc, hbc⟩ := ih
    have hvr : v ∉ r := fun h => hv ((hcov v).mp (Or.inl h))
    have hvb : v ∉ b := fun h => hv ((hcov v).mp (Or.inr h))
    -- extend the red path at its head
    have red_ext : ∀ r', (∀ p ∈ r'.head?, G.Adj v p) → r' = r →
        ∃ r b, IsCover G (insert v s) r b := by
      rintro r' hp rfl
      refine ⟨v :: r', b, List.nodup_cons.mpr ⟨hvr, hr⟩, hb, fun x => ?_, ?_, ?_, hbc⟩
      · simp only [List.mem_cons, mem_insert, ← hcov x]; tauto
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hvb
        · exact hdisj x hx
      · exact List.isChain_cons.mpr ⟨hp, hrc⟩
    have blue_ext : ∀ b', (∀ q ∈ b'.head?, Gᶜ.Adj v q) → b' = b →
        ∃ r b, IsCover G (insert v s) r b := by
      rintro b' hq rfl
      refine ⟨r, v :: b', hr, List.nodup_cons.mpr ⟨hvb, hb⟩, fun x => ?_, ?_, hrc, ?_⟩
      · simp only [List.mem_cons, mem_insert, ← hcov x]; tauto
      · intro x hx hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hvr hx
        · exact hdisj x hx hx'
      · exact List.isChain_cons.mpr ⟨hq, hbc⟩
    rcases r with _ | ⟨p, r⟩
    · exact red_ext [] (by simp) rfl
    by_cases hvp : G.Adj v p
    · exact red_ext _ (by simpa using hvp) rfl
    rcases b with _ | ⟨q, b⟩
    · exact blue_ext [] (by simp) rfl
    have hpv : v ≠ p := fun h => hvr (h ▸ List.mem_cons_self)
    have hqv : v ≠ q := fun h => hvb (h ▸ List.mem_cons_self)
    by_cases hvq : G.Adj v q
    swap
    · exact blue_ext _ (by simpa [SimpleGraph.compl_adj, hqv] using hvq) rfl
    have hpq : p ≠ q := fun h => hdisj p List.mem_cons_self (h ▸ List.mem_cons_self)
    by_cases hpq' : G.Adj q p
    · -- red: v, q, p, r…; blue: b
      refine ⟨v :: q :: p :: r, b, ?_, (List.nodup_cons.mp hb).2, fun x => ?_, ?_, ?_,
        hbc.tail⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hr⟩⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hqv, hpv, fun h => hvr (List.mem_cons_of_mem _ h)⟩
        · intro h; exact hdisj q h List.mem_cons_self
      · have := hcov x
        simp only [List.mem_cons, mem_insert] at this ⊢
        constructor
        · rintro ((rfl | rfl | h) | h) <;> [exact Or.inl rfl; skip; skip; skip] <;>
            exact Or.inr (this.mp (by tauto))
        · rintro (rfl | h)
          · exact Or.inl (Or.inl rfl)
          · rcases this.mpr h with h | (rfl | h) <;> tauto
      · intro x hx hxb
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hvb (List.mem_cons_of_mem _ hxb)
        · exact (List.nodup_cons.mp hb).1 hxb
        · exact hdisj x (List.mem_cons.mpr hx) (List.mem_cons_of_mem _ hxb)
      · exact List.IsChain.cons_cons hvq (List.IsChain.cons_cons hpq' hrc)
    · -- blue: v, p, q, b…; red: r
      refine ⟨r, v :: p :: q :: b, (List.nodup_cons.mp hr).2, ?_, fun x => ?_, ?_, hrc.tail, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hb⟩⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hpv, hqv, fun h => hvb (List.mem_cons_of_mem _ h)⟩
        · exact hdisj p List.mem_cons_self
      · have := hcov x
        simp only [List.mem_cons, mem_insert] at this ⊢
        constructor
        · rintro (h | (rfl | rfl | h)) <;> [skip; exact Or.inl rfl; skip; skip] <;>
            exact Or.inr (this.mp (by tauto))
        · rintro (rfl | h)
          · exact Or.inr (Or.inl rfl)
          · rcases this.mpr h with (rfl | h) | h <;> tauto
      · intro x hx hxb
        simp only [List.mem_cons] at hxb
        rcases hxb with rfl | rfl | hxb
        · exact hvr (List.mem_cons_of_mem _ hx)
        · exact (List.nodup_cons.mp hr).1 hx
        · exact hdisj x (List.mem_cons_of_mem _ hx) (List.mem_cons.mpr hxb)
      · refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ hbc)
        · simpa [SimpleGraph.compl_adj, hpv] using hvp
        · simpa [SimpleGraph.compl_adj, hpq, SimpleGraph.adj_comm] using hpq'

/-- **Gerencsér–Gyárfás**: the vertices of a 2-coloured complete graph (red edges `G`, blue edges
`Gᶜ`) split into a red path `r` and a blue path `b`, each possibly empty. -/
theorem exists_red_blue_paths [Fintype V] :
    ∃ r b : List V, r.Nodup ∧ b.Nodup ∧ (∀ v, v ∈ r ∨ v ∈ b) ∧ (∀ v ∈ r, v ∉ b) ∧
      r.IsChain G.Adj ∧ b.IsChain Gᶜ.Adj := by
  obtain ⟨r, b, hr, hb, hcov, hdisj, hrc, hbc⟩ := exists_cover G univ
  exact ⟨r, b, hr, hb, fun v => (hcov v).mpr (mem_univ v), hdisj, hrc, hbc⟩

/-- The two paths have `|V|` vertices together. -/
theorem length_add_length [Fintype V] {r b : List V} (hr : r.Nodup) (hb : b.Nodup)
    (hcov : ∀ v, v ∈ r ∨ v ∈ b) (hdisj : ∀ v ∈ r, v ∉ b) :
    r.length + b.length = Fintype.card V := by
  have hnd : (r ++ b).Nodup :=
    List.nodup_append.mpr ⟨hr, hb, fun x hx y hy h => hdisj x hx (h ▸ hy)⟩
  rw [← List.length_append, ← List.toFinset_card_of_nodup hnd, ← card_univ]
  congr 1
  ext v; simpa using hcov v

/-- **Corollary**: if `|V| ≥ m + n - 1`, there is a red path on at least `m` vertices or a blue path
on at least `n` vertices, so `R(P_m, P_n) ≤ m + n - 1`. -/
theorem exists_long_path [Fintype V] {m n : ℕ} (h : m + n - 1 ≤ Fintype.card V) :
    (∃ r : List V, r.Nodup ∧ r.IsChain G.Adj ∧ m ≤ r.length) ∨
      ∃ b : List V, b.Nodup ∧ b.IsChain Gᶜ.Adj ∧ n ≤ b.length := by
  obtain ⟨r, b, hr, hb, hcov, hdisj, hrc, hbc⟩ := exists_red_blue_paths G
  have := length_add_length hr hb hcov hdisj
  by_cases hm : m ≤ r.length
  · exact Or.inl ⟨r, hr, hrc, hm⟩
  · refine Or.inr ⟨b, hb, hbc, ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · omega
    · omega

/-! ### The lower-bound colouring -/

section Lower

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Red edges form a clique on `A`; every other edge is blue. -/
def redClique (A B : Type*) : SimpleGraph (A ⊕ B) where
  Adj x y := x ≠ y ∧ x.isLeft ∧ y.isLeft
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma length_le_of_isLeft {l : List (A ⊕ B)} (hl : l.Nodup) (h : ∀ x ∈ l, x.isLeft) :
    l.length ≤ Fintype.card A := by
  rw [← List.toFinset_card_of_nodup hl, ← card_univ (α := A),
    ← card_map (⟨Sum.inl, Sum.inl_injective⟩ : A ↪ A ⊕ B)]
  refine card_le_card fun x hx => ?_
  rw [List.mem_toFinset] at hx
  have := h x hx
  rcases x with a | b
  · simp
  · simp at this

lemma length_le_of_isRight {l : List (A ⊕ B)} (hl : l.Nodup) (h : ∀ x ∈ l, x.isRight) :
    l.length ≤ Fintype.card B := by
  rw [← List.toFinset_card_of_nodup hl, ← card_univ (α := B),
    ← card_map (⟨Sum.inr, Sum.inr_injective⟩ : B ↪ A ⊕ B)]
  refine card_le_card fun x hx => ?_
  rw [List.mem_toFinset] at hx
  have := h x hx
  rcases x with a | b
  · simp at this
  · simp

/-- In a red path with at least two vertices every vertex is in `A`. -/
lemma isLeft_of_isChain {l : List (A ⊕ B)} (hc : l.IsChain (redClique A B).Adj)
    (h2 : 2 ≤ l.length) : ∀ x ∈ l, x.isLeft := by
  induction hc with
  | nil => simp at h2
  | singleton => simp at h2
  | @cons_cons a b l hab hc ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab.2.1
    · rcases l with _ | ⟨c, l⟩
      · rw [List.mem_singleton.mp hx]; exact hab.2.2
      · exact ih (by simp) x hx

/-- Red paths have at most `|A|` vertices (when `A` is nonempty). -/
theorem red_length_le (hA : 1 ≤ Fintype.card A) {l : List (A ⊕ B)} (hl : l.Nodup)
    (hc : l.IsChain (redClique A B).Adj) : l.length ≤ Fintype.card A := by
  by_cases h2 : 2 ≤ l.length
  · exact length_le_of_isLeft hl (isLeft_of_isChain hc h2)
  · omega

/-- In a list where no two consecutive entries both satisfy `p`, the entries satisfying `p`
outnumber the others by at most one, and not at all if the first entry fails `p`. -/
lemma countP_le_aux {α : Type*} (p : α → Bool) {R : α → α → Prop}
    (hR : ∀ x y, R x y → ¬(p x ∧ p y)) {l : List α} (hc : l.IsChain R) :
    l.countP p ≤ l.countP (fun x => !p x) + (l.take 1).countP p := by
  induction hc with
  | nil => simp
  | singleton a => cases h : p a <;> simp [h]
  | @cons_cons a b l hab hc ih =>
    have := hR a b hab
    simp only [List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil] at ih ⊢
    cases ha : p a <;> cases hb : p b <;> simp_all
    omega

lemma countP_le {α : Type*} (p : α → Bool) {R : α → α → Prop}
    (hR : ∀ x y, R x y → ¬(p x ∧ p y)) {l : List α} (hc : l.IsChain R) :
    l.countP p ≤ l.countP (fun x => !p x) + 1 := by
  have h := countP_le_aux p hR hc
  have : (l.take 1).countP p ≤ 1 := (List.countP_le_length).trans (by simp)
  omega

/-- Blue paths have at most `2 |B| + 1` vertices. -/
theorem blue_length_le {l : List (A ⊕ B)} (hl : l.Nodup)
    (hc : l.IsChain (redClique A B)ᶜ.Adj) : l.length ≤ 2 * Fintype.card B + 1 := by
  have h1 := countP_le (fun x : A ⊕ B => x.isLeft) (R := (redClique A B)ᶜ.Adj) (fun x y h hxy => by
    simp only [SimpleGraph.compl_adj, redClique, not_and] at h
    exact h.2 h.1 hxy.1 hxy.2) hc
  have h2 : l.countP (fun x => !x.isLeft) ≤ Fintype.card B := by
    rw [List.countP_eq_length_filter]
    refine length_le_of_isRight (hl.filter _) fun x hx => ?_
    have := (List.mem_filter.mp hx).2
    rcases x with a | b <;> simp_all
  have h3 := List.length_eq_countP_add_countP (fun x : A ⊕ B => x.isLeft) (l := l)
  have h4 : l.countP (fun x => !x.isLeft) = l.countP (fun x => ¬x.isLeft) := by
    congr 1
  omega

/-- **Gerencsér–Gyárfás lower bound**: for `2 ≤ n ≤ m`, on `m + n / 2 - 2` vertices there is a
2-colouring with no red path on `m` vertices and no blue path on `n` vertices, so
`R(P_m, P_n) ≥ m + n / 2 - 1`. -/
theorem lower_bound {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    Fintype.card (Fin (m - 1) ⊕ Fin (n / 2 - 1)) = m + n / 2 - 2 ∧
    (∀ l : List (Fin (m - 1) ⊕ Fin (n / 2 - 1)), l.Nodup →
      l.IsChain (redClique (Fin (m - 1)) (Fin (n / 2 - 1))).Adj → l.length < m) ∧
    (∀ l : List (Fin (m - 1) ⊕ Fin (n / 2 - 1)), l.Nodup →
      l.IsChain (redClique (Fin (m - 1)) (Fin (n / 2 - 1)))ᶜ.Adj → l.length < n) := by
  refine ⟨by simp; omega, fun l hl hc => ?_, fun l hl hc => ?_⟩
  · have := red_length_le (by simp; omega) hl hc
    simp at this; omega
  · have := blue_length_le hl hc
    simp at this; omega

end Lower

end GraphClassics.GerencserGyarfas
