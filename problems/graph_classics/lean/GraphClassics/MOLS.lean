import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Mutually orthogonal Latin squares

A Latin square of order `n` on an `n`-element type `α` is `L : α → α → α` whose rows and columns
are all bijections; `L` and `M` are orthogonal when `(x, y) ↦ (L x y, M x y)` is injective.

* `GraphClassics.MOLS.card_le_of_pairwise_orthogonal`: a family of pairwise orthogonal Latin
  squares of order `n ≥ 2` has at most `n - 1` members (Bose 1938).
* `GraphClassics.MOLS.exists_mols`: over a finite field `F` the squares `L_a x y = a x + y`,
  `a ≠ 0`, are `|F| - 1` pairwise orthogonal Latin squares, so the bound is attained for every
  prime power (Bose 1938, Stevens 1939).

## Proof

Fix rows `r₀ ≠ r₁` and a column `c₀`. In square `i` the entry at `(r₁, c₀)` appears in row `r₀`
in a column `t_i`; `t_i ≠ c₀` because column `c₀` repeats no symbol, and `t_i ≠ t_j` for `i ≠ j`
because otherwise squares `i` and `j` would show the same pair of symbols at `(r₀, t_i)` and at
`(r₁, c₀)`. So `i ↦ t_i` is injective into the `n - 1` columns other than `c₀`.
-/

open Finset

namespace GraphClassics.MOLS

variable {α : Type*}

/-- A Latin square: every row and every column is a bijection. -/
def IsLatin (L : α → α → α) : Prop :=
  (∀ x, Function.Bijective (L x)) ∧ ∀ y, Function.Bijective fun x => L x y

/-- Orthogonal Latin squares: every ordered pair of symbols occurs at most once. -/
def Orthogonal (L M : α → α → α) : Prop :=
  Function.Injective fun p : α × α => (L p.1 p.2, M p.1 p.2)

/-- **Bose's bound.** At most `n - 1` pairwise orthogonal Latin squares of order `n ≥ 2`. -/
theorem card_le_of_pairwise_orthogonal [Fintype α] {ι : Type*} [Fintype ι]
    (hn : 2 ≤ Fintype.card α) (L : ι → α → α → α) (hL : ∀ i, IsLatin (L i))
    (horth : Pairwise fun i j => Orthogonal (L i) (L j)) :
    Fintype.card ι ≤ Fintype.card α - 1 := by
  classical
  obtain ⟨r₀, r₁, hr⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  let c₀ := r₀
  -- the column of row `r₀` holding the symbol at `(r₁, c₀)`
  have ht : ∀ i, ∃ t, L i r₀ t = L i r₁ c₀ := fun i => (hL i).1 r₀ |>.2 _
  choose t ht using ht
  have hne : ∀ i, t i ≠ c₀ := by
    intro i h
    have h1 : L i r₀ c₀ = L i r₁ c₀ := by have := ht i; rwa [h] at this
    exact hr (((hL i).2 c₀).1 h1)
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hij'
    have := horth hij' (a₁ := (r₀, t i)) (a₂ := (r₁, c₀)) (by
      simp only [Prod.mk.injEq]
      exact ⟨ht i, by rw [hij, ht j]⟩)
    exact hr (congrArg Prod.fst this)
  have : Fintype.card ι ≤ #(univ.erase c₀) := by
    rw [← card_univ]
    exact card_le_card_of_injOn t (fun i _ => by simp [hne i]) (fun i _ j _ h => hinj h)
  rwa [card_erase_of_mem (mem_univ _), card_univ] at this

/-- **Bose's construction.** Over a finite field `F` there are `|F| - 1` pairwise orthogonal
Latin squares of order `|F|`. -/
theorem exists_mols (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ L : Fin (Fintype.card F - 1) → F → F → F,
      (∀ i, IsLatin (L i)) ∧ Pairwise fun i j => Orthogonal (L i) (L j) := by
  have hcard : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype, filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _),
      card_univ]
  let e : Fin (Fintype.card F - 1) ≃ {a : F // a ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i x y => (e i : F) * x + y, fun i => ⟨fun x => ?_, fun y => ?_⟩, ?_⟩
  · exact ⟨add_right_injective _, fun z => ⟨z - (e i : F) * x, add_sub_cancel _ z⟩⟩
  · have ha : (e i : F) ≠ 0 := (e i).2
    refine ⟨fun x x' h => ?_, fun z => ⟨((e i : F))⁻¹ * (z - y), ?_⟩⟩
    · simpa [ha] using h
    · simp only
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
  · intro i j hij p q h
    simp only [Prod.mk.injEq] at h
    have hab : (e i : F) - e j ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h' => hij (e.injective (Subtype.ext h'))
    have hx : p.1 = q.1 := by
      have : ((e i : F) - e j) * (p.1 - q.1) = 0 := by
        calc ((e i : F) - e j) * (p.1 - q.1)
            = ((e i : F) * p.1 + p.2) - ((e j : F) * p.1 + p.2) -
              (((e i : F) * q.1 + q.2) - ((e j : F) * q.1 + q.2)) := by ring
          _ = 0 := by rw [h.1, h.2, sub_self]
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hab
      · exact sub_eq_zero.1 h'
    have hy : p.2 = q.2 := by
      have := h.1
      rw [hx] at this
      exact add_left_cancel this
    exact Prod.ext hx hy

end GraphClassics.MOLS
