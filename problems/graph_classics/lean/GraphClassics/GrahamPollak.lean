import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Graham–Pollak theorem

The edges of the complete graph `Kₙ` cannot be partitioned into fewer than `n - 1` complete
bipartite graphs (Graham and Pollak 1971; this proof is Tverberg's 1982):
`card_le_of_biclique_partition`.

The bicliques are pairs `X i, Y i` of disjoint vertex sets, and "partition" means that every pair of
distinct vertices `u, v` is joined by exactly one of them (`u ∈ X i, v ∈ Y i` or the reverse).

## Proof

If `n > m + 1`, the `m + 1` linear conditions `∑_{X i} x = 0` (all `i`) and `∑ x = 0` have a
nonzero rational solution `x`. Every pair `u ≠ v` is covered once, so
`∑ᵢ (∑_{X i} x)(∑_{Y i} x) = ∑_{u < v} x_u x_v = ((∑ x)² - ∑ x²) / 2`, giving `∑ x² = 0`, a
contradiction.
-/

open Finset

/-- **Graham–Pollak**: if `m` bicliques `(X i, Y i)` partition the edges of the complete graph on
`V`, then `|V| ≤ m + 1`. -/
theorem card_le_of_biclique_partition {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (X Y : Fin m → Finset V) (hXY : ∀ i, Disjoint (X i) (Y i))
    (hcover : ∀ u v, u ≠ v →
      #(univ.filter fun i => (u ∈ X i ∧ v ∈ Y i) ∨ (u ∈ Y i ∧ v ∈ X i)) = 1) :
    Fintype.card V ≤ m + 1 := by
  by_contra hlt
  push Not at hlt
  -- one linear condition per biclique, plus `∑ x = 0`
  let w : V → Option (Fin m) → ℚ := fun u j => match j with
    | none => 1
    | some i => if u ∈ X i then 1 else 0
  have hnot : ¬ LinearIndependent ℚ w := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin] at this
    omega
  rw [linearIndependent_iff'] at hnot
  push Not at hnot
  obtain ⟨s, g, hsum, u0, hu0, hg0⟩ := hnot
  let x : V → ℚ := fun u => if u ∈ s then g u else 0
  have hx : ∀ j, ∑ u, x u * w u j = 0 := by
    intro j
    have := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    simp only [x, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, univ_inter]
  have hall : ∑ u, x u = 0 := by simpa [w] using hx none
  have hXi : ∀ i, ∑ u, x u * (if u ∈ X i then 1 else 0) = 0 := fun i => by simpa [w] using hx (some i)
  -- `c u v` counts the bicliques with `u ∈ X i`, `v ∈ Y i`
  let c : V → V → ℚ := fun u v =>
    ∑ i, (if u ∈ X i then (1 : ℚ) else 0) * (if v ∈ Y i then 1 else 0)
  have hc : ∀ u v, c u v + c v u = if u = v then 0 else 1 := by
    intro u v
    simp only [c, ← Finset.sum_add_distrib]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hd : u ∈ X i → u ∉ Y i := fun h => Finset.disjoint_left.1 (hXY i) h
      by_cases hX : u ∈ X i
      · simp [hX, hd hX]
      · simp [hX]
    · simp only [huv, ↓reduceIte]
      have h1 := hcover u v huv
      have : ∀ i, (if u ∈ X i then (1 : ℚ) else 0) * (if v ∈ Y i then 1 else 0) +
          (if v ∈ X i then 1 else 0) * (if u ∈ Y i then 1 else 0) =
          if (u ∈ X i ∧ v ∈ Y i) ∨ (u ∈ Y i ∧ v ∈ X i) then 1 else 0 := by
        intro i
        have hdu : u ∈ X i → u ∉ Y i := fun h => Finset.disjoint_left.1 (hXY i) h
        have hdv : v ∈ X i → v ∉ Y i := fun h => Finset.disjoint_left.1 (hXY i) h
        by_cases a1 : u ∈ X i <;> by_cases a2 : v ∈ Y i <;> by_cases a3 : v ∈ X i <;>
          by_cases a4 : u ∈ Y i <;> simp_all
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_boole, h1]
      simp
  -- `P = ∑ᵢ (∑_{X i} x)(∑_{Y i} x) = 0`
  have hP : ∑ u, ∑ v, x u * x v * c u v = 0 := by
    have : ∑ u, ∑ v, x u * x v * c u v =
        ∑ i, (∑ u, x u * (if u ∈ X i then 1 else 0)) * (∑ v, x v * (if v ∈ Y i then 1 else 0)) := by
      symm
      calc ∑ i, (∑ u, x u * (if u ∈ X i then (1 : ℚ) else 0)) *
              (∑ v, x v * (if v ∈ Y i then (1 : ℚ) else 0))
          = ∑ i, ∑ u, ∑ v, (x u * (if u ∈ X i then (1 : ℚ) else 0)) *
              (x v * (if v ∈ Y i then (1 : ℚ) else 0)) := by simp only [Finset.sum_mul_sum]
        _ = ∑ u, ∑ i, ∑ v, (x u * (if u ∈ X i then (1 : ℚ) else 0)) *
              (x v * (if v ∈ Y i then (1 : ℚ) else 0)) := Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ i, (x u * (if u ∈ X i then (1 : ℚ) else 0)) *
              (x v * (if v ∈ Y i then (1 : ℚ) else 0)) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u, ∑ v, x u * x v * c u v := by
            simp only [c, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun i _ => ?_
            ring
    rw [this]
    exact Finset.sum_eq_zero fun i _ => by rw [hXi i, zero_mul]
  have hP' : ∑ u, ∑ v, x u * x v * c v u = 0 := by
    rw [Finset.sum_comm, ← hP]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have hsq : ∑ u, ∑ v, x u * x v * (if u = v then (0 : ℚ) else 1) = -∑ u, x u ^ 2 := by
    have h1 : ∀ u, ∑ v, x u * x v * (if u = v then (0 : ℚ) else 1) =
        x u * ∑ v, x v - x u ^ 2 := by
      intro u
      have : ∀ v, x u * x v * (if u = v then (0 : ℚ) else 1) =
          x u * x v - if u = v then x u * x v else 0 := by
        intro v; split_ifs <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
        Finset.mul_sum]
      ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hall, zero_mul, zero_sub]
  have hzero : ∑ u, x u ^ 2 = 0 := by
    have : ∑ u, ∑ v, x u * x v * (if u = v then (0 : ℚ) else 1) =
        ∑ u, ∑ v, x u * x v * c u v + ∑ u, ∑ v, x u * x v * c v u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hc u v]
      ring
    rw [hP, hP', hsq] at this
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (x u)).1 hzero u0 (mem_univ _)
  have hx0 : x u0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simp only [x, hu0, ↓reduceIte] at hx0
  exact hg0 hx0
