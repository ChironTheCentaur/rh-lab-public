import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Schnirelmann's inequality

If `0 ∈ A`, `0 ∈ B`, and for every `n` the sets `A` and `B` contain at least `α n` and `β n` of
the numbers `1, …, n`, then `A + B` contains at least `(α + β - α β) n` of them
(Schnirelmann 1930): `GraphClassics.Schnirelmann.schnirelmann`. With `α` and `β` the Schnirelmann
densities of `A` and `B` this is `σ(A + B) ≥ σ A + σ B - σ A σ B`, which Mathlib's
`Combinatorics/Schnirelmann.lean` lists under TODO ("Prove Schnirelmann's theorem"). The bounds
are stated over any linearly ordered field, since Mathlib's real numbers are not built here.

## Proof

Each `x ≤ n` outside `A` lies in the block of numbers outside `A` that follows the largest
`a ∈ A` below `x`. That block is `a + 1, …, a + m` for its size `m`, and it contains `a + b` for
each of the at least `β m` elements `b ∈ B` with `1 ≤ b ≤ m`, all in `A + B`. Summing over the
blocks, `A + B` meets `{1, …, n}` in at least `A(n) + β (n - A(n)) ≥ α n + β (n - α n)` numbers.
-/

open Finset Pointwise

namespace GraphClassics.Schnirelmann

variable {A : Set ℕ}

open Classical in
/-- The largest element of `A` below `x`. -/
noncomputable def prev (A : Set ℕ) (x : ℕ) : ℕ := ((range x).filter (· ∈ A)).sup id

lemma prev_spec (hA0 : 0 ∈ A) {x : ℕ} (hx : 1 ≤ x) : prev A x ∈ A ∧ prev A x < x := by
  classical
  have hne : ((range x).filter (· ∈ A)).Nonempty := ⟨0, by simp [hA0]; omega⟩
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_sup _ hne id
  have : prev A x = i := by unfold prev; rw [heq]; rfl
  rw [this]
  simp only [mem_filter, mem_range] at hi
  exact ⟨hi.2, hi.1⟩

lemma le_prev {a x : ℕ} (ha : a ∈ A) (hax : a < x) : a ≤ prev A x := by
  classical
  unfold prev
  exact le_sup (f := id) (mem_filter.2 ⟨mem_range.2 hax, ha⟩)

lemma prev_mono {x y : ℕ} (h : y ≤ x) : prev A y ≤ prev A x := by
  classical
  unfold prev
  convert sup_mono (f := id) (filter_subset_filter _ (range_subset_range.2 h))

open Classical in
/-- **Schnirelmann's inequality.** If `0 ∈ A ∩ B` and `A`, `B` contain at least `α n`, `β n` of
the numbers `1, …, n` for every `n`, then `A + B` contains at least `(α + β - α β) n` of them. -/
theorem schnirelmann {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : Set ℕ) (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (α β : K)
    (hA : ∀ n : ℕ, α * n ≤ #((Icc 1 n).filter (· ∈ A)))
    (hB : ∀ n : ℕ, β * n ≤ #((Icc 1 n).filter (· ∈ B))) (n : ℕ) :
    (α + β - α * β) * n ≤ #((Icc 1 n).filter (· ∈ A + B)) := by
  set S := (Icc 1 n).filter (· ∉ A)
  set T := (range (n + 1)).filter (· ∈ A)
  set F : ℕ → Finset ℕ := fun a => S.filter fun x => prev A x = a
  have hmemS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n ∧ x ∉ A := fun x hx => by
    simp only [S, mem_filter, mem_Icc] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hmapsto : ∀ x ∈ S, prev A x ∈ T := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hmemS x hx
    obtain ⟨hp1, hp2⟩ := prev_spec hA0 h1
    simp only [T, mem_filter, mem_range]
    exact ⟨by omega, hp1⟩
  -- each block is an interval `a + 1, …, a + m`
  have hblock : ∀ a, F a = Ioc a (a + #(F a)) := by
    intro a
    have hdown : ∀ x ∈ F a, Ioc a x ⊆ F a := by
      intro x hx y hy
      simp only [F, mem_filter] at hx
      obtain ⟨hxS, hpx⟩ := hx
      obtain ⟨h1, h2, h3⟩ := hmemS x hxS
      rw [mem_Ioc] at hy
      have hyA : y ∉ A := by
        intro hyA
        rcases hy.2.lt_or_eq with hlt | rfl
        · have := le_prev hyA hlt
          omega
        · exact h3 hyA
      have hpy : prev A y = a := by
        have hle := prev_mono (A := A) hy.2
        have hpa : prev A x ∈ A := (prev_spec hA0 h1).1
        rw [hpx] at hle hpa
        have := le_prev hpa hy.1
        omega
      simp only [F, S, mem_filter, mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, hyA⟩, hpy⟩
    have hgt : ∀ x ∈ F a, a < x := by
      intro x hx
      simp only [F, mem_filter] at hx
      have := (prev_spec hA0 (hmemS x hx.1).1).2
      omega
    have hsub : F a ⊆ Ioc a (a + #(F a)) := by
      intro x hx
      have := card_le_card (hdown x hx)
      rw [Nat.card_Ioc] at this
      have := hgt x hx
      rw [mem_Ioc]
      omega
    exact eq_of_subset_of_card_le hsub (by rw [Nat.card_Ioc]; omega)
  -- each block holds at least `β m` elements of `A + B`
  have hblockC : ∀ a ∈ T, β * #(F a) ≤ #((F a).filter (· ∈ A + B)) := by
    intro a ha
    simp only [T, mem_filter] at ha
    refine (hB _).trans ?_
    norm_cast
    refine card_le_card_of_injOn (a + ·) ?_ (fun _ _ _ _ h => by simpa using h)
    intro b hb
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hb
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨?_, Set.add_mem_add ha.2 hb.2⟩
    rw [hblock a, mem_Ioc]
    omega
  -- sum over the blocks
  have hsumS : #S = ∑ a ∈ T, #(F a) := card_eq_sum_card_fiberwise hmapsto
  have hsumC : #(S.filter (· ∈ A + B)) = ∑ a ∈ T, #((F a).filter (· ∈ A + B)) := by
    rw [card_eq_sum_card_fiberwise (f := prev A) (t := T)
      (fun x hx => hmapsto x (mem_filter.1 hx).1)]
    refine sum_congr rfl fun a _ => ?_
    simp only [F, filter_filter, and_comm]
  have hS : (#((Icc 1 n).filter (· ∈ A)) : K) + #S = n := by
    norm_cast
    rw [card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  -- `A ∩ {1, …, n}` and the `A + B` part of `S` are disjoint parts of `(A + B) ∩ {1, …, n}`
  have hC : #((Icc 1 n).filter (· ∈ A)) + #(S.filter (· ∈ A + B)) ≤
      #((Icc 1 n).filter (· ∈ A + B)) := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun x hx => ?_
      rw [mem_union] at hx
      simp only [S, mem_filter] at hx ⊢
      rcases hx with ⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩
      · exact ⟨h1, by simpa using Set.add_mem_add h2 hB0⟩
      · exact ⟨h1, h2⟩
    · rw [disjoint_left]
      intro x hx hx'
      simp only [S, mem_filter] at hx hx'
      exact hx'.1.2 hx.2
  have hβ : β ≤ 1 := by
    have := hB 1
    have h1 : #((Icc 1 1).filter (· ∈ B)) ≤ 1 := by
      refine (card_filter_le _ _).trans ?_
      simp
    have : (#((Icc 1 1).filter (· ∈ B)) : K) ≤ 1 := by exact_mod_cast h1
    push_cast at *
    linarith
  have hsumK : β * #S ≤ #(S.filter (· ∈ A + B)) := by
    rw [hsumS, hsumC]
    push_cast
    rw [mul_sum]
    exact sum_le_sum hblockC
  have hCK : (#((Icc 1 n).filter (· ∈ A)) : K) + #(S.filter (· ∈ A + B)) ≤
      #((Icc 1 n).filter (· ∈ A + B)) := by exact_mod_cast hC
  have hAn := hA n
  set a : K := (#((Icc 1 n).filter (· ∈ A)) : K)
  have hSK : (#S : K) = n - a := by linarith
  rw [hSK] at hsumK
  have : 0 ≤ (1 - β) * (a - α * n) := mul_nonneg (by linarith) (by linarith)
  nlinarith

end GraphClassics.Schnirelmann
