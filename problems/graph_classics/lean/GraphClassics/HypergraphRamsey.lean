import Mathlib.Data.Finset.Card

/-!
# Ramsey's theorem for hypergraphs

Ramsey (1930): for all `r`, `s`, `t` there is `N` such that for every 2-colouring of the
`r`-subsets of a set of at least `N` elements, some `s` elements have all their `r`-subsets of the
first colour, or some `t` elements have all theirs of the second:
`Finset.exists_ramsey_hypergraph_two`. With any finite number `k` of colours, some `s` elements
have all their `r`-subsets of one colour: `Finset.exists_ramsey_hypergraph`. The bound `N` does
not depend on the type of the elements.

## Proof

Induction on `r`, and for `r + 1` on `s + t`: remove an element `v`, colour each `r`-subset `A` of
the rest by the colour of `A ∪ {v}`, apply the case `r` to get a large set `S'` on which this
colour is constant, and the case `(s - 1, t)` or `(s, t - 1)` inside `S'`; adding `v` back to a
monochromatic set of the colour seen from `v` keeps it monochromatic. More colours: merge all
colours but the last and recurse into a set avoiding the last colour.
-/

universe u

open Finset

namespace GraphClassics.HypergraphRamsey

/-- Every `r`-subset of `S` has colour `b`. -/
def Mono {α : Type*} (c : Finset α → Bool) (r : ℕ) (b : Bool) (S : Finset α) : Prop :=
  ∀ A ⊆ S, #A = r → c A = b

/-- `N` elements force an `s`-set of the first colour or a `t`-set of the second, for colourings
of `r`-sets. -/
def Arrows (r s t N : ℕ) : Prop :=
  ∀ {α : Type u} [DecidableEq α] (X : Finset α) (c : Finset α → Bool), N ≤ #X →
    (∃ S ⊆ X, #S = s ∧ Mono c r true S) ∨ (∃ S ⊆ X, #S = t ∧ Mono c r false S)

lemma mono_empty {α : Type*} (c : Finset α → Bool) (r : ℕ) (b : Bool) :
    Mono c (r + 1) b ∅ := by
  intro A hA hAc
  rw [subset_empty.1 hA, card_empty] at hAc
  omega

/-- Adding `v` to a monochromatic set `Y` whose `r`-subsets together with `v` have the same
colour. -/
lemma mono_insert {α : Type*} [DecidableEq α] {c : Finset α → Bool} {r : ℕ} {b : Bool} {v : α}
    {Y : Finset α} (hY : Mono c (r + 1) b Y)
    (hv : ∀ A ⊆ Y, #A = r → c (insert v A) = b) : Mono c (r + 1) b (insert v Y) := by
  intro A hA hAc
  by_cases hvA : v ∈ A
  · have hA' : A = insert v (A.erase v) := (insert_erase hvA).symm
    rw [hA']
    refine hv _ (fun x hx => ?_) (by rw [card_erase_of_mem hvA]; omega)
    obtain ⟨hxv, hxA⟩ := mem_erase.1 hx
    exact (mem_insert.1 (hA hxA)).resolve_left hxv
  · exact hY A (fun x hx => (mem_insert.1 (hA hx)).resolve_left fun e => hvA (e ▸ hx)) hAc

lemma exists_arrows (r : ℕ) : ∀ s t, ∃ N, Arrows.{u} r s t N := by
  induction r with
  | zero =>
    intro s t
    refine ⟨max s t, fun X c hX => ?_⟩
    cases hc : c ∅
    · obtain ⟨S, hSX, hS⟩ := exists_subset_card_eq (show t ≤ #X by omega)
      exact Or.inr ⟨S, hSX, hS, fun A _ hA => by rw [card_eq_zero.1 hA]; exact hc⟩
    · obtain ⟨S, hSX, hS⟩ := exists_subset_card_eq (show s ≤ #X by omega)
      exact Or.inl ⟨S, hSX, hS, fun A _ hA => by rw [card_eq_zero.1 hA]; exact hc⟩
  | succ r ih =>
    suffices h : ∀ n s t, s + t = n → ∃ N, Arrows.{u} (r + 1) s t N from
      fun s t => h _ s t rfl
    intro n
    induction n with
    | zero =>
      intro s t hst
      exact ⟨0, fun X c _ => Or.inl ⟨∅, empty_subset _, by simp; omega, mono_empty c r true⟩⟩
    | succ n ihn =>
      intro s t hst
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact ⟨0, fun X c _ => Or.inl ⟨∅, empty_subset _, rfl, mono_empty c r true⟩⟩
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact ⟨0, fun X c _ => Or.inr ⟨∅, empty_subset _, rfl, mono_empty c r false⟩⟩
      obtain ⟨Na, hNa⟩ := ihn (s - 1) t (by omega)
      obtain ⟨Nb, hNb⟩ := ihn s (t - 1) (by omega)
      obtain ⟨N0, hN0⟩ := ih Na Nb
      refine ⟨N0 + 1, fun X c hX => ?_⟩
      obtain ⟨v, hv⟩ : X.Nonempty := card_pos.1 (by omega)
      have hX' : N0 ≤ #(X.erase v) := by rw [card_erase_of_mem hv]; omega
      have hvS : ∀ S ⊆ X.erase v, v ∉ S := fun S hS h' => (mem_erase.1 (hS h')).1 rfl
      have hsub : ∀ S ⊆ X.erase v, insert v S ⊆ X := fun S hS =>
        insert_subset hv (hS.trans (erase_subset _ _))
      rcases hN0 (X.erase v) (fun A => c (insert v A)) hX' with
        ⟨S', hS'X, hS', hm'⟩ | ⟨S', hS'X, hS', hm'⟩
      · rcases hNa S' c (by omega) with ⟨Y, hYS, hY, hYm⟩ | ⟨T, hTS, hT, hTm⟩
        · refine Or.inl ⟨insert v Y, hsub Y (hYS.trans hS'X), ?_,
            mono_insert hYm fun A hA hAc => hm' A (hA.trans hYS) hAc⟩
          rw [card_insert_of_notMem (hvS Y (hYS.trans hS'X)), hY]
          omega
        · exact Or.inr ⟨T, hTS.trans (hS'X.trans (erase_subset _ _)), hT, hTm⟩
      · rcases hNb S' c (by omega) with ⟨T, hTS, hT, hTm⟩ | ⟨Y, hYS, hY, hYm⟩
        · exact Or.inl ⟨T, hTS.trans (hS'X.trans (erase_subset _ _)), hT, hTm⟩
        · refine Or.inr ⟨insert v Y, hsub Y (hYS.trans hS'X), ?_,
            mono_insert hYm fun A hA hAc => hm' A (hA.trans hYS) hAc⟩
          rw [card_insert_of_notMem (hvS Y (hYS.trans hS'X)), hY]
          omega

/-- Many colours, as natural numbers below `k`. -/
lemma exists_multi (r : ℕ) : ∀ k s, ∃ N, ∀ {α : Type u} [DecidableEq α] (X : Finset α)
    (c : Finset α → ℕ), (∀ A ⊆ X, #A = r → c A < k) → N ≤ #X →
      ∃ S ⊆ X, #S = s ∧ ∃ b, ∀ A ⊆ S, #A = r → c A = b := by
  intro k
  induction k with
  | zero =>
    intro s
    refine ⟨max s r, fun X c hc hX => ?_⟩
    obtain ⟨A, hAX, hA⟩ := exists_subset_card_eq (show r ≤ #X by omega)
    exact absurd (hc A hAX hA) (Nat.not_lt_zero _)
  | succ k ih =>
    intro s
    obtain ⟨Nk, hNk⟩ := ih s
    obtain ⟨N, hN⟩ := exists_arrows.{u} r s Nk
    refine ⟨N, fun X c hc hX => ?_⟩
    rcases hN X (fun A => decide (c A = k)) hX with ⟨S, hSX, hS, hm⟩ | ⟨T, hTX, hT, hm⟩
    · exact ⟨S, hSX, hS, k, fun A hA hAc => by simpa using hm A hA hAc⟩
    · obtain ⟨S, hST, hS, b, hb⟩ := hNk T c (fun A hA hAc => by
        have h1 := hc A (hA.trans hTX) hAc
        have h2 : c A ≠ k := by simpa using hm A hA hAc
        omega) (by omega)
      exact ⟨S, hST.trans hTX, hS, b, hb⟩

end GraphClassics.HypergraphRamsey

open GraphClassics.HypergraphRamsey in
/-- **Ramsey's theorem** (1930), two colours: for every `r`, `s`, `t` there is `N` such that any
2-colouring of the `r`-subsets of a set `X` with at least `N` elements has `s` elements of `X` all
of whose `r`-subsets have the first colour, or `t` elements all of whose `r`-subsets have the
second. -/
theorem Finset.exists_ramsey_hypergraph_two (r s t : ℕ) :
    ∃ N, ∀ {α : Type u} [DecidableEq α] (X : Finset α) (c : Finset α → Bool), N ≤ #X →
      (∃ S ⊆ X, #S = s ∧ ∀ A ⊆ S, #A = r → c A = true) ∨
        (∃ S ⊆ X, #S = t ∧ ∀ A ⊆ S, #A = r → c A = false) :=
  exists_arrows r s t

open GraphClassics.HypergraphRamsey in
/-- **Ramsey's theorem** (1930), `k` colours: for every `r`, `k`, `s` there is `N` such that any
colouring of the `r`-subsets of a set `X` with at least `N` elements by `k` colours has `s`
elements of `X` all of whose `r`-subsets have the same colour. -/
theorem Finset.exists_ramsey_hypergraph (r k s : ℕ) :
    ∃ N, ∀ {α : Type u} [DecidableEq α] (X : Finset α) (c : Finset α → Fin k), N ≤ #X →
      ∃ S ⊆ X, #S = s ∧ ∃ i, ∀ A ⊆ S, #A = r → c A = i := by
  obtain ⟨N, hN⟩ := exists_multi.{u} r k s
  refine ⟨N, fun X c hX => ?_⟩
  obtain ⟨S, hSX, hS, b, hb⟩ := hN X (fun A => (c A : ℕ)) (fun A _ _ => (c A).isLt) hX
  refine ⟨S, hSX, hS, ?_⟩
  by_cases hA : ∃ A ⊆ S, #A = r
  · obtain ⟨A₀, hA₀S, hA₀⟩ := hA
    exact ⟨c A₀, fun A hAS hAc => Fin.ext ((hb A hAS hAc).trans (hb A₀ hA₀S hA₀).symm)⟩
  · exact ⟨c ∅, fun A hAS hAc => absurd ⟨A, hAS, hAc⟩ hA⟩
