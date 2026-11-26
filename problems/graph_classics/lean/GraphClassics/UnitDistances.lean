import GraphClassics.KST
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Erdős's `n^{3/2}` bound for unit distances

Among `n` points in the plane, at most `O(n^{3/2})` pairs are at distance 1 (Erdős 1946). Two
circles of radius 1 meet in at most two points, so the unit-distance graph contains no
`K_{2,3}`, and the Kővári–Sós–Turán bound for `K_{2,t}`-free graphs (`KST.lean`) applies.

Stated in `K × K` for any linearly ordered field `K`, with squared distances.

* `GraphClassics.UnitDistances.three_points`: if `p ≠ q`, at most two points are at squared
  distance 1 from both.
* `GraphClassics.UnitDistances.free_K23`: the unit-distance graph of a finite point set has no
  `K_{2,3}`.
* `GraphClassics.UnitDistances.four_mul_sq_le`: `4 u² ≤ 2 n² (n - 1) + 2 n u` for the number `u`
  of unit-distance pairs.
* `GraphClassics.UnitDistances.sq_le_cube`: `u² ≤ n³`, i.e. `u ≤ n^{3/2}`.
* `GraphClassics.UnitDistances.square_example`, `circle_control`: the unit square has 4 unit
  pairs; and two distinct centres at distance below 2 do have two common unit-distance points,
  so "at most two" cannot be lowered.
-/

open Finset

namespace GraphClassics.UnitDistances

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `|q - p|²`. -/
def nsq (p q : K × K) : K := (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

theorem nsq_comm (p q : K × K) : nsq p q = nsq q p := by unfold nsq; ring

theorem nsq_eq_zero {p q : K × K} (h : nsq p q = 0) : p = q := by
  unfold nsq at h
  have h1 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have h2 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  exact Prod.ext (by linarith) (by linarith)

/-- **Two unit circles meet in at most two points.** -/
theorem three_points {p q x y z : K × K} (hpq : p ≠ q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxp : nsq p x = 1) (hyp : nsq p y = 1) (hzp : nsq p z = 1)
    (hxq : nsq q x = 1) (hyq : nsq q y = 1) (hzq : nsq q z = 1) : False := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  simp only [nsq] at *
  set d1 := q1 - p1; set d2 := q2 - p2
  set u1 := y1 - x1; set u2 := y2 - x2; set v1 := z1 - x1; set v2 := z2 - x2
  -- the three points lie on the radical axis: `u ⊥ d`, `v ⊥ d`
  have hu : u1 * d1 + u2 * d2 = 0 := by simp only [u1, u2, d1, d2]; linear_combination (hyp - hxp - hyq + hxq) / 2
  have hv : v1 * d1 + v2 * d2 = 0 := by simp only [v1, v2, d1, d2]; linear_combination (hzp - hxp - hzq + hxq) / 2
  -- so `u ∥ v`
  have hd : d1 ^ 2 + d2 ^ 2 ≠ 0 := fun h => hpq (by
    have := nsq_eq_zero (p := (p1, p2)) (q := (q1, q2)) (by simp only [nsq]; exact h)
    exact this)
  have hcr : u1 * v2 - u2 * v1 = 0 := by
    have e : (u1 * v2 - u2 * v1) * (d1 ^ 2 + d2 ^ 2) = 0 := by
      linear_combination (d1 * v2 - d2 * v1) * hu - (d1 * u2 - d2 * u1) * hv
    rcases mul_eq_zero.mp e with h | h
    · exact h
    · exact absurd h hd
  -- equal distance from `p`: `|u|² + 2 u·(x - p) = 0`, same for `v`
  have hu2 : u1 ^ 2 + u2 ^ 2 + 2 * (u1 * (x1 - p1) + u2 * (x2 - p2)) = 0 := by
    simp only [u1, u2]; linear_combination hyp - hxp
  have hv2 : v1 ^ 2 + v2 ^ 2 + 2 * (v1 * (x1 - p1) + v2 * (x2 - p2)) = 0 := by
    simp only [v1, v2]; linear_combination hzp - hxp
  have hU : u1 ^ 2 + u2 ^ 2 ≠ 0 := fun h => hxy (by
    have := nsq_eq_zero (p := (x1, x2)) (q := (y1, y2)) (by simp only [nsq]; exact h)
    exact this)
  -- write `v = λ u`
  set lam := (v1 * u1 + v2 * u2) / (u1 ^ 2 + u2 ^ 2)
  have hv1 : v1 = lam * u1 := by
    simp only [lam]; field_simp; linear_combination (-u2) * hcr
  have hv2' : v2 = lam * u2 := by
    simp only [lam]; field_simp; linear_combination u1 * hcr
  have hlam : lam * (lam - 1) * (u1 ^ 2 + u2 ^ 2) = 0 := by
    rw [hv1, hv2'] at hv2
    linear_combination hv2 - lam * hu2
  rcases mul_eq_zero.mp hlam with h | h
  · rcases mul_eq_zero.mp h with h0 | h1
    · apply hxz; rw [h0, zero_mul] at hv1 hv2'
      exact Prod.ext (by simp only [v1] at hv1; linarith) (by simp only [v2] at hv2'; linarith)
    · have : lam = 1 := by linarith
      apply hyz; rw [this, one_mul] at hv1 hv2'
      exact Prod.ext (by simp only [u1, v1] at hv1; linarith) (by simp only [u2, v2] at hv2'; linarith)
  · exact hU h

/-- The unit-distance graph of a finite point set. -/
def G (P : Finset (K × K)) : SimpleGraph P where
  Adj x y := x ≠ y ∧ nsq x.1 y.1 = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [nsq_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (P : Finset (K × K)) : DecidableRel (G P).Adj := fun x y => by
  unfold G; infer_instance

/-- The unit-distance graph has no `K_{2,3}`. -/
theorem free_K23 (P : Finset (K × K)) : (completeBipartiteGraph (Fin 2) (Fin 3)).Free (G P) := by
  rintro ⟨c⟩
  have hadj : ∀ i : Fin 2, ∀ j : Fin 3, nsq (c.toHom (.inl i)).1 (c.toHom (.inr j)).1 = 1 :=
    fun i j => (c.toHom.map_adj (by simp [completeBipartiteGraph])).2
  have hne : ∀ a b : Fin 2 ⊕ Fin 3, a ≠ b → (c.toHom a).1 ≠ (c.toHom b).1 :=
    fun a b hab h => hab (c.injective (Subtype.ext h))
  exact three_points (hne (.inl 0) (.inl 1) (by simp)) (hne (.inr 0) (.inr 1) (by simp))
    (hne (.inr 0) (.inr 2) (by simp)) (hne (.inr 1) (.inr 2) (by simp))
    (hadj 0 0) (hadj 0 1) (hadj 0 2) (hadj 1 0) (hadj 1 1) (hadj 1 2)

/-- `4 u² ≤ 2 n² (n - 1) + 2 n u`, `u` the number of unit-distance pairs among `n` points. -/
theorem four_mul_sq_le (P : Finset (K × K)) :
    4 * #(G P).edgeFinset ^ 2 ≤ 2 * #P ^ 2 * (#P - 1) + 2 * #P * #(G P).edgeFinset := by
  have := (G P).four_mul_sq_card_edgeFinset_le_of_free_K2t (free_K23 P)
  simpa using this

/-- **Erdős (1946).** `n` points in the plane span at most `n^{3/2}` unit distances: `u² ≤ n³`. -/
theorem sq_le_cube (P : Finset (K × K)) : #(G P).edgeFinset ^ 2 ≤ #P ^ 3 := by
  have h := four_mul_sq_le P
  have he : #(G P).edgeFinset ≤ (#P).choose 2 := by
    simpa using (G P).card_edgeFinset_le_card_choose_two
  have hc : 2 * (#P).choose 2 = #P * (#P - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  set n := #P
  set u := #(G P).edgeFinset
  have hu : 2 * u ≤ n * (n - 1) := by omega
  have h1 : 2 * n ^ 2 * (n - 1) ≤ 2 * n ^ 3 := by
    calc 2 * n ^ 2 * (n - 1) ≤ 2 * n ^ 2 * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
      _ = 2 * n ^ 3 := by ring
  have h2 : 2 * n * u ≤ n ^ 3 := by
    calc 2 * n * u = n * (2 * u) := by ring
      _ ≤ n * (n * (n - 1)) := Nat.mul_le_mul_left _ hu
      _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
      _ = n ^ 3 := by ring
  omega

/-- Non-vacuity: the unit square has its four sides as unit distances. -/
theorem square_example :
    #(G ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℚ × ℚ))).edgeFinset = 4 := by
  decide +kernel

/-- Control: two common points do occur. `(0, 0)` and `(1, 0)` are both at unit distance from
`(1/2, ±√3/2)`; over `ℚ` we use centres `(0, 0)`, `(6/5, 0)` and the points `(3/5, ±4/5)`. -/
theorem circle_control :
    nsq ((0 : ℚ), (0 : ℚ)) (3 / 5, 4 / 5) = 1 ∧ nsq ((0 : ℚ), (0 : ℚ)) (3 / 5, -4 / 5) = 1 ∧
    nsq ((6 / 5 : ℚ), (0 : ℚ)) (3 / 5, 4 / 5) = 1 ∧ nsq ((6 / 5 : ℚ), (0 : ℚ)) (3 / 5, -4 / 5) = 1 := by
  norm_num [nsq]

end GraphClassics.UnitDistances
