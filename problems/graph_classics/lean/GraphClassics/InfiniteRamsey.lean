import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The infinite Ramsey theorem

Ramsey (1930): for every colouring of the `r`-element subsets of an infinite set `X` with finitely
many colours, there is an infinite `H ⊆ X` all of whose `r`-subsets have the same colour:
`Set.Infinite.exists_ramsey`. For graphs: every infinite graph has an infinite clique or an
infinite independent set (`SimpleGraph.exists_infinite_clique_or_indep`).

## Proof

First for subsets of `ℕ`, by induction on `r`. For `r + 1`, build a decreasing sequence of infinite
sets `Y₀ = X ⊇ Y₁ ⊇ ⋯`: with `xₙ` the least element of `Yₙ`, the set `Yₙ₊₁ ⊆ Yₙ \ {xₙ}` is infinite
and every `r`-subset `A` of it gives `A ∪ {xₙ}` the same colour `cₙ` (the case `r`). Infinitely many
`n` share a colour `cₙ = i`, and the `xₙ` for those `n` form the set `H`: an `(r + 1)`-subset of `H`
is its least element `xₙ` plus an `r`-subset of `Yₙ₊₁`. A general infinite `X` is reached through an
injection `ℕ → X`.
-/

open Finset

namespace GraphClassics.InfiniteRamsey

/-- Pigeonhole: finitely many colours on an infinite set leave one colour infinitely often. -/
lemma exists_infinite_color {α : Type*} : ∀ (k : ℕ) (X : Set α) (f : α → ℕ), X.Infinite →
    (∀ x ∈ X, f x < k) → ∃ i, {x | x ∈ X ∧ f x = i}.Infinite
  | 0, X, f, hX, hf => by
    obtain ⟨x, hx⟩ := hX.nonempty
    exact absurd (hf x hx) (Nat.not_lt_zero _)
  | k + 1, X, f, hX, hf => by
    by_cases hk : {x | x ∈ X ∧ f x = k}.Infinite
    · exact ⟨k, hk⟩
    rw [Set.not_infinite] at hk
    obtain ⟨i, hi⟩ := exists_infinite_color k {x | x ∈ X ∧ f x ≠ k} f
      ((hX.sdiff hk).mono fun x hx => ⟨hx.1, fun e => hx.2 ⟨hx.1, e⟩⟩)
      (fun x hx => by have := hf x hx.1; have := hx.2; omega)
    exact ⟨i, hi.mono fun x hx => ⟨hx.1.1, hx.2⟩⟩

open Classical in
/-- The least element of a set of naturals (`0` for the empty set). -/
noncomputable def least (Y : Set ℕ) : ℕ := if h : Y.Nonempty then Nat.find h else 0

lemma least_mem {Y : Set ℕ} (h : Y.Nonempty) : least Y ∈ Y := by
  classical
  unfold least
  split_ifs
  exact Nat.find_spec h

lemma least_le {Y : Set ℕ} {y : ℕ} (hy : y ∈ Y) : least Y ≤ y := by
  classical
  unfold least
  split_ifs with h'
  · exact Nat.find_min' h' hy
  · exact absurd ⟨y, hy⟩ h'

/-- The infinite Ramsey theorem on `ℕ`, colours as naturals below `k`. -/
lemma exists_homog (r : ℕ) : ∀ (k : ℕ) (c : Finset ℕ → ℕ) (X : Set ℕ), X.Infinite →
    (∀ A, c A < k) → ∃ H ⊆ X, H.Infinite ∧
      ∃ i, ∀ A : Finset ℕ, (A : Set ℕ) ⊆ H → #A = r → c A = i := by
  induction r with
  | zero =>
    intro k c X hX _
    exact ⟨X, subset_rfl, hX, c ∅, fun A _ hA => by rw [card_eq_zero.1 hA]⟩
  | succ r ih =>
    intro k c X hX hc
    -- one step of the construction
    have step : ∀ Y : Set ℕ, Y.Infinite → ∃ Y', Y' ⊆ Y \ {least Y} ∧ Y'.Infinite ∧
        ∃ i, ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Y' → #A = r → c (insert (least Y) A) = i :=
      fun Y hY => ih k (fun A => c (insert (least Y) A)) (Y \ {least Y})
        (hY.sdiff (Set.finite_singleton _)) (fun A => hc _)
    choose! next hnsub hninf col hcol using step
    set Ys : ℕ → Set ℕ := fun n => next^[n] X with hYs
    have hsucc : ∀ n, Ys (n + 1) = next (Ys n) := fun n => Function.iterate_succ_apply' _ _ _
    have hinf : ∀ n, (Ys n).Infinite := by
      intro n
      induction n with
      | zero => exact hX
      | succ n ihn => rw [hsucc]; exact hninf _ ihn
    set xs : ℕ → ℕ := fun n => least (Ys n) with hxs
    have hmem : ∀ n, xs n ∈ Ys n := fun n => least_mem (hinf n).nonempty
    have hstep : ∀ n, Ys (n + 1) ⊆ Ys n \ {xs n} := fun n => by
      rw [hsucc]; exact hnsub _ (hinf n)
    have hanti : ∀ n m, n ≤ m → Ys m ⊆ Ys n := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base => exact subset_rfl
      | succ m _ ihm => exact ((hstep m).trans Set.sdiff_subset).trans ihm
    have hlt : ∀ n m, n < m → xs n < xs m := by
      intro n m hnm
      have h1 : xs m ∈ Ys n \ {xs n} := hstep n (hanti (n + 1) m hnm (hmem m))
      exact lt_of_le_of_ne (least_le h1.1) (fun e => h1.2 e.symm)
    have hsm : StrictMono xs := fun n m h => hlt n m h
    -- the colour seen from `xₙ` is below `k`
    have hcolk : ∀ n, col (Ys n) < k := by
      intro n
      obtain ⟨A, hA, hAc⟩ := (hinf (n + 1)).exists_subset_card_eq r
      rw [hsucc] at hA
      rw [← hcol _ (hinf n) A hA hAc]
      exact hc _
    obtain ⟨i, hi⟩ := exists_infinite_color k Set.univ (fun n => col (Ys n)) Set.infinite_univ
      (fun n _ => hcolk n)
    set S := {n | n ∈ Set.univ ∧ col (Ys n) = i}
    refine ⟨xs '' S, ?_, hi.image hsm.injective.injOn, i, fun A hA hAc => ?_⟩
    · rintro _ ⟨n, -, rfl⟩
      exact hanti 0 n (Nat.zero_le n) (hmem n)
    -- the least element of `A` and the rest
    have hAne : A.Nonempty := card_pos.1 (by omega)
    have haA : least (A : Set ℕ) ∈ A := least_mem (by simpa using hAne)
    set a := least (A : Set ℕ)
    obtain ⟨n, hnS, hna⟩ := hA haA
    have hrest : ((A.erase a : Finset ℕ) : Set ℕ) ⊆ next (Ys n) := by
      intro b hb
      rw [mem_coe, mem_erase] at hb
      obtain ⟨m, -, rfl⟩ := hA hb.2
      have hab : a < xs m := lt_of_le_of_ne (least_le (mem_coe.2 hb.2)) (Ne.symm hb.1)
      have hnm : n < m := by
        by_contra h
        push Not at h
        rcases h.lt_or_eq with h | rfl
        · have := hlt m n h
          omega
        · omega
      rw [← hsucc]
      exact hanti (n + 1) m hnm (hmem m)
    have := hcol _ (hinf n) _ hrest (by rw [card_erase_of_mem haA]; omega)
    rw [show least (Ys n) = a from hna, insert_erase haA] at this
    rw [this]
    exact hnS.2

end GraphClassics.InfiniteRamsey

open GraphClassics.InfiniteRamsey in
/-- **The infinite Ramsey theorem** (Ramsey 1930): for any colouring of the finite subsets of an
infinite set `X` by `k` colours there is an infinite `H ⊆ X` all of whose `r`-element subsets have
the same colour. -/
theorem Set.Infinite.exists_ramsey {α : Type*} [DecidableEq α] {X : Set α} (hX : X.Infinite)
    (r k : ℕ) (c : Finset α → Fin k) :
    ∃ H ⊆ X, H.Infinite ∧ ∃ i, ∀ A : Finset α, (A : Set α) ⊆ H → #A = r → c A = i := by
  let g : ℕ → α := fun n => (hX.natEmbedding X n : α)
  have hg : Function.Injective g := fun a b h => (hX.natEmbedding X).injective (Subtype.ext h)
  obtain ⟨H₀, -, hH₀, i₀, hi₀⟩ := exists_homog r k (fun B => (c (B.image g) : ℕ)) Set.univ
    Set.infinite_univ (fun B => (c _).isLt)
  -- some `r`-subset gives `i₀ < k`
  obtain ⟨B₀, hB₀, hB₀c⟩ := hH₀.exists_subset_card_eq r
  have hi₀k : i₀ < k := by rw [← hi₀ B₀ hB₀ hB₀c]; exact (c _).isLt
  refine ⟨g '' H₀, ?_, hH₀.image hg.injOn, ⟨i₀, hi₀k⟩, fun A hA hAc => ?_⟩
  · rintro _ ⟨n, -, rfl⟩
    exact (hX.natEmbedding X n).2
  obtain ⟨B, hBH, rfl⟩ := Finset.subset_set_image_iff.1 hA
  rw [Finset.card_image_of_injective _ hg] at hAc
  exact Fin.ext (hi₀ B hBH hAc)

open Classical in
/-- **Ramsey for infinite graphs**: an infinite graph has an infinite clique or an infinite
independent set. -/
theorem SimpleGraph.exists_infinite_clique_or_indep {V : Type*} [Infinite V] (G : SimpleGraph V) :
    ∃ H : Set V, H.Infinite ∧ (H.Pairwise G.Adj ∨ H.Pairwise fun a b => ¬ G.Adj a b) := by
  let c : Finset V → Fin 2 := fun A =>
    if ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b then 1 else 0
  obtain ⟨H, -, hH, i, hi⟩ := (Set.infinite_univ (α := V)).exists_ramsey 2 2 c
  have hpair : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → c {a, b} = i := fun a ha b hb hab =>
    hi {a, b} (by intro x hx; simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption) (card_pair hab)
  have hc : ∀ a b, a ≠ b → (c {a, b} = 1 ↔ G.Adj a b) := by
    intro a b hab
    simp only [c, mem_insert, mem_singleton]
    constructor
    · intro h
      split_ifs at h with h'
      · exact h' a (Or.inl rfl) b (Or.inr rfl) hab
      · exact absurd h (by decide)
    · intro h
      have hall : ∀ x, x = a ∨ x = b → ∀ y, y = a ∨ y = b → x ≠ y → G.Adj x y := by
        rintro x (rfl | rfl) y (rfl | rfl) hxy
        · exact absurd rfl hxy
        · exact h
        · exact h.symm
        · exact absurd rfl hxy
      split_ifs
      rfl
  refine ⟨H, hH, ?_⟩
  by_cases hi1 : i = 1
  · exact Or.inl fun a ha b hb hab => (hc a b hab).1 ((hpair a ha b hb hab).trans hi1)
  · exact Or.inr fun a ha b hb hab h => hi1 ((hpair a ha b hb hab).symm.trans ((hc a b hab).2 h))
