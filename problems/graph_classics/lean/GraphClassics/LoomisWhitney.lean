import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discrete Loomis–Whitney inequality in three dimensions

A finite set `S` of points in `X × Y × Z` satisfies `|S|² ≤ |S_xy| |S_xz| |S_yz|`, where `S_xy`,
`S_xz`, `S_yz` are its projections to the coordinate planes (Loomis and Whitney 1949). In words:
a solid's volume squared is at most the product of the areas of its three shadows.

* `GraphClassics.LoomisWhitney.sq_sum_le`: the square-root-free Cauchy–Schwarz step: if
  `s_i² ≤ P a_i b_i` for all `i`, then `(∑ s_i)² ≤ P (∑ a_i)(∑ b_i)`.
* `GraphClassics.LoomisWhitney.loomisWhitney`: the inequality.
* `GraphClassics.LoomisWhitney.cube_example`, `two_shadow_control`: the cube `{0,1,2,3}³` attains
  equality, and two shadows do not suffice (`64² > 16 · 16`).

## Proof

Slice by the last coordinate. The slice `S_z` injects into `S_xy` and into
`A_z × B_z`, where `A_z, B_z` are the slices of `S_xz` and `S_yz`, so `s_z² ≤ |S_xy| a_z b_z`.
Summing, `∑ a_z = |S_xz|`, `∑ b_z = |S_yz|`, and the step above finishes, using
`2 s_z s_w ≤ P (a_z b_w + a_w b_z)` (squares of both sides and AM–GM).
-/

open Finset

namespace GraphClassics.LoomisWhitney

/-- Cauchy–Schwarz without square roots. -/
theorem sq_sum_le {ι : Type*} (I : Finset ι) (s a b : ι → ℕ) (P : ℕ)
    (h : ∀ i ∈ I, s i ^ 2 ≤ P * (a i * b i)) :
    (∑ i ∈ I, s i) ^ 2 ≤ P * ((∑ i ∈ I, a i) * ∑ i ∈ I, b i) := by
  have hpair : ∀ i ∈ I, ∀ j ∈ I, 2 * (s i * s j) ≤ P * (a i * b j) + P * (a j * b i) := by
    intro i hi j hj
    have h1 : (s i * s j) ^ 2 ≤ P ^ 2 * ((a i * b j) * (a j * b i)) := by
      calc (s i * s j) ^ 2 = s i ^ 2 * s j ^ 2 := by ring
        _ ≤ (P * (a i * b i)) * (P * (a j * b j)) := Nat.mul_le_mul (h i hi) (h j hj)
        _ = P ^ 2 * ((a i * b j) * (a j * b i)) := by ring
    have h2 : 4 * ((a i * b j) * (a j * b i)) ≤ (a i * b j + a j * b i) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a i * b j : ℤ) - a j * b i)]
    have h3 : (2 * (s i * s j)) ^ 2 ≤ (P * (a i * b j) + P * (a j * b i)) ^ 2 := by
      calc (2 * (s i * s j)) ^ 2 = 4 * (s i * s j) ^ 2 := by ring
        _ ≤ 4 * (P ^ 2 * ((a i * b j) * (a j * b i))) := Nat.mul_le_mul_left _ h1
        _ = P ^ 2 * (4 * ((a i * b j) * (a j * b i))) := by ring
        _ ≤ P ^ 2 * (a i * b j + a j * b i) ^ 2 := Nat.mul_le_mul_left _ h2
        _ = (P * (a i * b j) + P * (a j * b i)) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h3
  have hsum := sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj
  have E : ∀ f g : ι → ℕ, ∑ i ∈ I, ∑ j ∈ I, P * (f i * g j) = P * ((∑ i ∈ I, f i) * ∑ i ∈ I, g i) := by
    intro f g
    rw [sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  have L : ∑ i ∈ I, ∑ j ∈ I, 2 * (s i * s j) = 2 * (∑ i ∈ I, s i) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  have R : ∑ i ∈ I, ∑ j ∈ I, (P * (a i * b j) + P * (a j * b i))
      = 2 * (P * ((∑ i ∈ I, a i) * ∑ i ∈ I, b i)) := by
    simp only [sum_add_distrib]
    rw [E a b, sum_comm, show ∑ y ∈ I, ∑ x ∈ I, P * (a y * b x) = P * ((∑ i ∈ I, a i) * ∑ i ∈ I, b i)
      from E a b]
    ring
  rw [L, R] at hsum
  omega

variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- The three coordinate-plane projections. -/
def pxy (S : Finset (X × Y × Z)) : Finset (X × Y) := S.image fun p => (p.1, p.2.1)
def pxz (S : Finset (X × Y × Z)) : Finset (X × Z) := S.image fun p => (p.1, p.2.2)
def pyz (S : Finset (X × Y × Z)) : Finset (Y × Z) := S.image fun p => (p.2.1, p.2.2)

/-- **Loomis–Whitney (discrete, three dimensions).** `|S|² ≤ |S_xy| |S_xz| |S_yz|`. -/
theorem loomisWhitney (S : Finset (X × Y × Z)) :
    #S ^ 2 ≤ #(pxy S) * #(pxz S) * #(pyz S) := by
  set Zs := S.image fun p => p.2.2
  set s : Z → ℕ := fun z => #(S.filter fun p => p.2.2 = z)
  set a : Z → ℕ := fun z => #((pxz S).filter fun q => q.2 = z)
  set b : Z → ℕ := fun z => #((pyz S).filter fun q => q.2 = z)
  have hS : #S = ∑ z ∈ Zs, s z :=
    card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
  have hA : #(pxz S) = ∑ z ∈ Zs, a z := by
    refine card_eq_sum_card_fiberwise fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ hp
  have hB : #(pyz S) = ∑ z ∈ Zs, b z := by
    refine card_eq_sum_card_fiberwise fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ hp
  have hslice : ∀ z ∈ Zs, s z ^ 2 ≤ #(pxy S) * (a z * b z) := by
    intro z _
    have h1 : s z ≤ #(pxy S) := by
      refine card_le_card_of_injOn (fun p => (p.1, p.2.1)) (fun p hp => ?_) ?_
      · exact mem_image_of_mem _ (mem_filter.mp hp).1
      · intro p hp q hq hpq
        simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
        simp only [Prod.mk.injEq] at hpq
        ext <;> simp [hpq.1, hpq.2, hp.2, hq.2]
    have h2 : s z ≤ a z * b z := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun p => ((p.1, p.2.2), (p.2.1, p.2.2))) (fun p hp => ?_) ?_
      · obtain ⟨hpS, hpz⟩ := mem_filter.mp hp
        rw [mem_coe, mem_product, mem_filter, mem_filter]
        exact ⟨⟨mem_image_of_mem _ hpS, hpz⟩, mem_image_of_mem _ hpS, hpz⟩
      · intro p _ q _ hpq
        simp only [Prod.mk.injEq] at hpq
        ext <;> simp [hpq.1.1, hpq.2.1, hpq.1.2]
    calc s z ^ 2 = s z * s z := sq _
      _ ≤ #(pxy S) * (a z * b z) := Nat.mul_le_mul h1 h2
  rw [hS, hA, hB, mul_assoc]
  exact sq_sum_le Zs s a b _ hslice

/-- Sharpness: the cube `{0, 1, 2, 3}³` has `64² = 16 · 16 · 16`. -/
theorem cube_example :
    let S : Finset (Fin 4 × Fin 4 × Fin 4) := univ
    #S ^ 2 = #(pxy S) * #(pxz S) * #(pyz S) := by
  decide +kernel

/-- Control: two shadows do not bound `|S|²`; for the cube `64² > 16 · 16`. -/
theorem two_shadow_control :
    let S : Finset (Fin 4 × Fin 4 × Fin 4) := univ
    #(pxy S) * #(pxz S) < #S ^ 2 := by
  decide +kernel

end GraphClassics.LoomisWhitney
