import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Gerzon's bound on equiangular lines

A family of `n` equiangular lines in `d`-dimensional space has `n ≤ d (d + 1) / 2` (Gerzon; Lemmens
and Seidel 1973). Here the lines are spanned by vectors `v i ∈ K^d` over a linearly ordered field
`K`, with `v i · v i = r > 0` for all `i` and `(v i · v j)² = β < r²` for all `i ≠ j`; for unit
vectors in `ℝ^d` this says the lines meet at a common angle `arccos √β`, other than `0`.

* `GraphClassics.Equiangular.two_mul_card_le`: `2n ≤ d (d + 1)`.
* `GraphClassics.Equiangular.linearIndependent_sq`: the rank-one forms `v i ⊗ v i`, as functions on
  unordered pairs of coordinates, are linearly independent.
* `GraphClassics.Equiangular.cube_example`: the four diagonals of the cube in `ℚ³` are equiangular
  (`r = 3`, `β = 1`), and `2 · 4 ≤ 3 · 4`.
* `GraphClassics.Equiangular.seven_control`: seven lines in `ℚ³` exceed the bound, and are not
  equiangular.

## Proof

Write `w i (a, b) = (v i)_a (v i)_b` on unordered pairs `{a, b}`, a space of dimension
`C(d + 1, 2)`. If `∑ c_i w_i = 0`, then for each `j`, `0 = ∑_i c_i (v i · v j)² = c_j r² + β (S − c_j)`
with `S = ∑ c_i`. Summing over `j` gives `S (r² + (n − 1) β) = 0`, and `r² + (n − 1) β > 0` (when
`n ≥ 2`, `β` is a square), so `S = 0` and then `c_j (r² − β) = 0`.
-/

open Finset

namespace GraphClassics.Equiangular

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- The dot product on `K^d`. -/
def dot (x y : Fin d → K) : K := ∑ a, x a * y a

/-- The rank-one form `x ⊗ x` as a function on unordered pairs of coordinates. -/
def sq (x : Fin d → K) : Sym2 (Fin d) → K :=
  Sym2.lift ⟨fun a b => x a * x b, fun _ _ => mul_comm _ _⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_mul_dot_sq {ι : Type*} [Fintype ι] (c : ι → K) (v : ι → Fin d → K) (y : Fin d → K) :
    ∑ i, c i * dot (v i) y ^ 2 = ∑ a, ∑ b, y a * y b * ∑ i, c i * (v i a * v i b) := by
  have e : ∀ x : Fin d → K, dot x y ^ 2 = ∑ a, ∑ b, x a * y a * (x b * y b) := by
    intro x
    rw [dot, pow_two, sum_mul_sum]
  simp only [e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The forms `v i ⊗ v i` of an equiangular family are linearly independent. -/
theorem linearIndependent_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Fin d → K)
    {r β : K} (hr0 : 0 < r) (hr : ∀ i, dot (v i) (v i) = r)
    (hβ : ∀ i j, i ≠ j → dot (v i) (v j) ^ 2 = β) (hlt : β < r ^ 2) :
    LinearIndependent K fun i => sq (v i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hab : ∀ a b, ∑ i, g i * (v i a * v i b) = 0 := by
    intro a b
    have := congrFun hg s(a, b)
    simpa [sq, Finset.sum_apply] using this
  set S := ∑ i, g i
  have hj : ∀ j, g j * r ^ 2 + β * (S - g j) = 0 := by
    intro j
    have h0 := sum_mul_dot_sq g v (v j)
    simp only [hab, mul_zero, sum_const_zero] at h0
    rw [← add_sum_erase _ _ (mem_univ j), hr j] at h0
    rw [sum_congr rfl (g := fun i => g i * β) (fun i hi => by
      rw [hβ i j (mem_erase.mp hi).1]), ← sum_mul] at h0
    have : ∑ i ∈ univ.erase j, g i = S - g j := by
      show _ = (∑ i, g i) - g j
      rw [← add_sum_erase _ _ (mem_univ j)]
      ring
    rw [this] at h0
    linear_combination h0
  intro j
  have hpos : 0 < r ^ 2 + ((Fintype.card ι : K) - 1) * β := by
    by_cases h2 : ∃ i, i ≠ j
    · obtain ⟨i, hi⟩ := h2
      have hb : 0 ≤ β := by rw [← hβ i j hi]; positivity
      have hn : (1 : K) ≤ Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
      have : 0 ≤ ((Fintype.card ι : K) - 1) * β := mul_nonneg (by linarith) hb
      have : 0 < r ^ 2 := by positivity
      linarith
    · push Not at h2
      have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr ⟨j, h2⟩
      rw [hcard]
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
      positivity
  have hsum : S * (r ^ 2 + ((Fintype.card ι : K) - 1) * β) = 0 := by
    have := sum_congr rfl fun j (_ : j ∈ univ) => hj j
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, sum_const_zero] at this
    linear_combination this
  have hS : S = 0 := by
    rcases mul_eq_zero.mp hsum with h | h
    · exact h
    · exact absurd h hpos.ne'
  have := hj j
  rw [hS] at this
  have hne : r ^ 2 - β ≠ 0 := by linarith
  have : g j * (r ^ 2 - β) = 0 := by linear_combination this
  exact (mul_eq_zero.mp this).resolve_right hne

/-- **Gerzon's bound.** `n` equiangular lines in `K^d` have `2n ≤ d (d + 1)`. -/
theorem two_mul_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Fin d → K)
    {r β : K} (hr0 : 0 < r) (hr : ∀ i, dot (v i) (v i) = r)
    (hβ : ∀ i j, i ≠ j → dot (v i) (v j) ^ 2 = β) (hlt : β < r ^ 2) :
    2 * Fintype.card ι ≤ d * (d + 1) := by
  have h := (linearIndependent_sq v hr0 hr hβ hlt).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at h
  have e : 2 * (d + 1).choose 2 = d * (d + 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 1)).two_dvd]
    rw [Nat.add_sub_cancel, mul_comm]
  omega

/-- The four diagonals of the cube. -/
def cube : Fin 4 → Fin 3 → ℚ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Example: the four cube diagonals are equiangular in `ℚ³` (`r = 3`, `β = 1`), within the bound
`2 · 4 ≤ 3 · 4`. -/
theorem cube_example : (∀ i, dot (cube i) (cube i) = 3) ∧
    (∀ i j, i ≠ j → dot (cube i) (cube j) ^ 2 = 1) ∧ 2 * Fintype.card (Fin 4) ≤ 3 * (3 + 1) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, by decide⟩
  · fin_cases i <;> simp [dot, cube, Fin.sum_univ_three] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp_all [dot, cube, Fin.sum_univ_three]

/-- Seven nonzero 0-1 vectors in `ℚ³`. -/
def seven : Fin 7 → Fin 3 → ℚ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- Control: equiangularity is needed. The seven vectors `seven` span seven distinct lines in
`ℚ³`, more than the bound `3 · 4 / 2 = 6`, and indeed they are not equiangular: the squared dot
products of `e₁` with `e₂` and with `e₁ + e₂` are `0` and `1`. -/
theorem seven_control : ¬ 2 * Fintype.card (Fin 7) ≤ 3 * (3 + 1) ∧
    dot (seven 0) (seven 1) ^ 2 = 0 ∧ dot (seven 0) (seven 3) ^ 2 = 1 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [dot, seven, Fin.sum_univ_three]

end GraphClassics.Equiangular
