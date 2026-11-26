import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Option

/-!
# Gallai's even partition

The vertices of every finite simple graph split into two sets, each inducing a subgraph in
which every degree is even (Gallai; Lovász, *Combinatorial Problems and Exercises*, 5.17):
`SimpleGraph.exists_even_partition`.

## Proof

Induction on the number of vertices, over all graphs at once. If every degree is even, take all
the vertices. Otherwise remove a vertex `v` of odd degree and complement the edges among its
neighbours (local complementation at `v`). Split the smaller graph by induction. Since `v` has
an odd number of neighbours, one side holds an even number of them; add `v` to that side. For a
neighbour `x` of `v` on that side, the complemented edges change its degree inside the side by
an odd amount and the edge to `v` by one more; on the other side they change it by an even
amount.
-/

open Finset

namespace GraphClassics.EvenPartition

open Classical

variable {V : Type*} [DecidableEq V]

lemma card_filter_xor (s : Finset V) (p q : V → Prop) [DecidablePred p] [DecidablePred q] :
    #(s.filter fun y => (p y ∧ ¬ q y) ∨ (¬ p y ∧ q y)) + 2 * #(s.filter fun y => p y ∧ q y) =
      #(s.filter p) + #(s.filter q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [filter_insert]
    by_cases hp : p a <;> by_cases hq : q a <;>
      simp [hp, hq, ha, card_insert_of_notMem, mem_filter] <;> omega

/-- Local complementation at `v`: the edges among the neighbours of `v` are complemented. -/
def lc (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ ¬ (x ≠ y ∧ G.Adj v x ∧ G.Adj v y)) ∨
    (¬ G.Adj x y ∧ (x ≠ y ∧ G.Adj v x ∧ G.Adj v y))
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, fun ⟨a, b, c⟩ => h2 ⟨a.symm, c, b⟩⟩
    · exact Or.inr ⟨fun h => h1 h.symm, ⟨h2.1.symm, h2.2.2, h2.2.1⟩⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact G.loopless.irrefl x h1
    · exact h1.1 rfl⟩

/-- The parity property of a part `A` of `S`. -/
def Good (G : SimpleGraph V) (S A : Finset V) : Prop :=
  A ⊆ S ∧ (∀ x ∈ A, Even #(A.filter (G.Adj x))) ∧ ∀ x ∈ S \ A, Even #((S \ A).filter (G.Adj x))

lemma good_swap {G : SimpleGraph V} {S A : Finset V} (h : Good G S A) : Good G S (S \ A) := by
  obtain ⟨hAS, h1, h2⟩ := h
  refine ⟨sdiff_subset, h2, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self hAS]
  exact h1

lemma exists_good : ∀ (n : ℕ) (S : Finset V), #S = n → ∀ G : SimpleGraph V,
    ∃ A, Good G S A := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS G
    rw [card_eq_zero] at hS
    subst hS
    exact ⟨∅, by simp [Good]⟩
  | succ n ih =>
  intro S hS G
  by_cases hall : ∀ x ∈ S, Even #(S.filter (G.Adj x))
  · exact ⟨S, subset_refl _, hall, by simp⟩
  push Not at hall
  obtain ⟨v, hvS, hodd⟩ := hall
  set S' := S.erase v
  obtain ⟨A₀, hA₀⟩ := ih S' (by rw [card_erase_of_mem hvS]; omega) (lc G v)
  set N := S'.filter (G.Adj v)
  have hN : #(S.filter (G.Adj v)) = #N := by
    congr 1
    ext y
    simp only [N, S', mem_filter, mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun h => G.loopless.irrefl v (h ▸ h2), h1⟩, h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1.2, h2⟩⟩
  rw [hN, Nat.not_even_iff] at hodd
  -- the side holding an even number of neighbours of `v`
  have hsplit : ∀ A ⊆ S', #(A.filter (G.Adj v)) + #((S' \ A).filter (G.Adj v)) = #N := by
    intro A hA
    rw [← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [N, mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩)
        · exact ⟨hA h1, h2⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hy : y ∈ A
        · exact Or.inl ⟨hy, h2⟩
        · exact Or.inr ⟨⟨h1, hy⟩, h2⟩
    · exact disjoint_filter_filter (disjoint_sdiff)
  obtain ⟨A₁, hA₁, hev⟩ : ∃ A₁, Good (lc G v) S' A₁ ∧ Even #(A₁.filter (G.Adj v)) := by
    by_cases he : Even #(A₀.filter (G.Adj v))
    · exact ⟨A₀, hA₀, he⟩
    · refine ⟨S' \ A₀, good_swap hA₀, ?_⟩
      have := hsplit A₀ hA₀.1
      rw [Nat.not_even_iff] at he
      rw [Nat.even_iff]
      omega
  obtain ⟨hA₁S, hgA, hgB⟩ := hA₁
  have hvA₁ : v ∉ A₁ := fun h => by simpa [S'] using hA₁S h
  set B := S' \ A₁
  have hSA : S \ insert v A₁ = B := by
    ext y
    simp only [B, S', mem_sdiff, mem_insert, mem_erase, not_or]
    tauto
  -- parity bookkeeping for one vertex `x ≠ v` and one side `T ⊆ S'`
  have hpar : ∀ (x : V) (T : Finset V), v ∉ T → x ≠ v →
      #(T.filter (G.Adj x)) % 2 = (#(T.filter ((lc G v).Adj x)) +
        if G.Adj v x then #(T.filter fun y => x ≠ y ∧ G.Adj v y) else 0) % 2 := by
    intro x T hvT hxv
    have key := card_filter_xor T (G.Adj x) (fun y => x ≠ y ∧ G.Adj v x ∧ G.Adj v y)
    have hl : T.filter ((lc G v).Adj x) =
        T.filter (fun y => (G.Adj x y ∧ ¬ (x ≠ y ∧ G.Adj v x ∧ G.Adj v y)) ∨
          (¬ G.Adj x y ∧ (x ≠ y ∧ G.Adj v x ∧ G.Adj v y))) := by
      ext y; simp only [mem_filter]; rfl
    split_ifs with hvx
    · have hq : T.filter (fun y => x ≠ y ∧ G.Adj v x ∧ G.Adj v y) =
          T.filter fun y => x ≠ y ∧ G.Adj v y := by
        ext y; simp [hvx]
      rw [hq] at key
      rw [hl]
      omega
    · have hq : T.filter (fun y => x ≠ y ∧ G.Adj v x ∧ G.Adj v y) = ∅ := by
        ext y; simp [hvx]
      rw [hq, card_empty] at key
      rw [hl]
      omega
  -- removing `x` from the neighbours of `v`
  have hdrop : ∀ (x : V) (T : Finset V), G.Adj v x →
      #(T.filter fun y => x ≠ y ∧ G.Adj v y) + (if x ∈ T then 1 else 0) =
        #(T.filter (G.Adj v)) := by
    intro x T hvx
    split_ifs with hxT
    · have : T.filter (G.Adj v) = insert x (T.filter fun y => x ≠ y ∧ G.Adj v y) := by
        ext y
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hxy : x = y
          · exact Or.inl hxy.symm
          · exact Or.inr ⟨h1, hxy, h2⟩
        · rintro (rfl | ⟨h1, -, h2⟩)
          · exact ⟨hxT, hvx⟩
          · exact ⟨h1, h2⟩
      rw [this, card_insert_of_notMem (by simp)]
    · rw [add_zero]
      congr 1
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hxT (h ▸ h1), h2⟩
  have hBN : #(A₁.filter (G.Adj v)) + #(B.filter (G.Adj v)) = #N := hsplit A₁ hA₁S
  have hvB : v ∉ B := by simp [B, S']
  refine ⟨insert v A₁, insert_subset hvS (hA₁S.trans (erase_subset v S)), ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · have : (insert x A₁).filter (G.Adj x) = A₁.filter (G.Adj x) := by
        rw [filter_insert, ite_eq_right (G.loopless.irrefl x)]
      rw [this]
      exact hev
    · have hxv : x ≠ v := fun h => hvA₁ (h ▸ hx)
      have hp := hpar x A₁ hvA₁ hxv
      have hg := hgA x hx
      rw [Nat.even_iff] at hg ⊢
      by_cases hvx : G.Adj v x
      · rw [filter_insert, ite_eq_left hvx.symm, card_insert_of_notMem (by simp [hvA₁])]
        have hd := hdrop x A₁ hvx
        rw [ite_eq_left hx] at hd
        rw [ite_eq_left hvx] at hp
        rw [Nat.even_iff] at hev
        omega
      · rw [filter_insert, ite_eq_right (fun h => hvx h.symm)]
        rw [ite_eq_right hvx] at hp
        omega
  · rw [hSA]
    intro x hx
    have hxv : x ≠ v := fun h => hvB (h ▸ hx)
    have hp := hpar x B hvB hxv
    have hg := hgB x hx
    rw [Nat.even_iff] at hg ⊢
    by_cases hvx : G.Adj v x
    · have hd := hdrop x B hvx
      rw [ite_eq_left hx] at hd
      rw [ite_eq_left hvx] at hp
      rw [Nat.even_iff] at hev
      omega
    · rw [ite_eq_right hvx] at hp
      omega

end GraphClassics.EvenPartition

/-- **Gallai's even partition.** The vertex set of every finite simple graph splits into two sets
`A` and `Aᶜ` such that every vertex has an even number of neighbours on its own side. -/
theorem SimpleGraph.exists_even_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V, (∀ x ∈ A, Even #(A.filter (G.Adj x))) ∧
      ∀ x ∈ Aᶜ, Even #(Aᶜ.filter (G.Adj x)) := by
  classical
  obtain ⟨A, -, h1, h2⟩ := GraphClassics.EvenPartition.exists_good _ univ rfl G
  refine ⟨A, fun x hx => ?_, fun x hx => ?_⟩
  · convert h1 x hx
  · have : Aᶜ = univ \ A := compl_eq_univ_sdiff A
    rw [this] at hx ⊢
    convert h2 x hx

namespace GraphClassics.EvenPartition

/-- `G` with one new vertex `none` joined to every vertex. -/
def cone {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := ⟨by
    rintro (_ | a) (_ | b) h <;> simp_all
    exact h.symm⟩
  loopless := ⟨by rintro (_ | a) h <;> simp_all⟩

lemma cone_adj_some {V : Type*} (G : SimpleGraph V) (a b : V) :
    (cone G).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

lemma cone_adj_none {V : Type*} (G : SimpleGraph V) (a : V) : (cone G).Adj (some a) none :=
  trivial

end GraphClassics.EvenPartition

open GraphClassics.EvenPartition in
/-- **Gallai's even–odd partition.** The vertex set of every finite simple graph splits into two
sets `A` and `Aᶜ` such that every vertex of `A` has an even number of neighbours in `A` and every
vertex of `Aᶜ` has an odd number of neighbours in `Aᶜ`. -/
theorem SimpleGraph.exists_even_odd_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V, (∀ x ∈ A, Even #(A.filter (G.Adj x))) ∧
      ∀ x ∈ Aᶜ, Odd #(Aᶜ.filter (G.Adj x)) := by
  classical
  obtain ⟨A₀, h₀⟩ := exists_good _ (univ : Finset (Option V)) rfl (cone G)
  -- the side without the new vertex
  obtain ⟨A', hA', hB'⟩ : ∃ A', Good (cone G) univ A' ∧ none ∉ A' := by
    by_cases h : none ∈ A₀
    · exact ⟨univ \ A₀, good_swap h₀, by simp [h]⟩
    · exact ⟨A₀, h₀, h⟩
  refine ⟨univ.filter fun x => some x ∈ A', fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : some x ∈ A' := by simpa using hx
    have heq : A'.filter ((cone G).Adj (some x)) =
        ((univ.filter fun y => some y ∈ A').filter (G.Adj x)).map Function.Embedding.some := by
      ext (_ | y)
      · simp [hB']
      · simp [mem_filter, cone_adj_some]
    have := hA'.2.1 (some x) hx'
    rw [heq, card_map] at this
    convert this using 2
  · have hx' : some x ∉ A' := by simpa using hx
    have heq : (univ \ A').filter ((cone G).Adj (some x)) =
        insert none
          (((univ.filter fun y => some y ∈ A')ᶜ.filter (G.Adj x)).map Function.Embedding.some) := by
      ext (_ | y)
      · simp [hB', mem_filter, cone_adj_none]
      · simp [mem_filter, cone_adj_some]
    have := hA'.2.2 (some x) (by simpa using hx')
    rw [heq, card_insert_of_notMem (by simp), card_map, Nat.even_add_one] at this
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at this
    convert (Nat.mod_two_ne_zero.1 this) using 3
