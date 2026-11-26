import GraphClassics.UnitDistances

/-!
# Erdős's lower bound for distinct distances (weak form)

`n` points in the plane determine at least `√((n - 2) / 2)` distinct distances (Erdős 1946, in
the simple form by two centres): fixing two of the points `p ≠ q`, every other point is fixed, up
to two choices, by its distances to `p` and `q`, because two circles with distinct centres meet in
at most two points. Hence `n - 2 ≤ 2 d²` for the number `d` of distinct distances.

Stated in `K × K` for a linearly ordered field `K`, with squared distances (which are distinct
exactly when the distances are).

* `GraphClassics.DistinctDistances.three_points`: two circles with distinct centres (any radii)
  share at most two points.
* `GraphClassics.DistinctDistances.card_le`: `n ≤ 2 d² + 2` for `n ≥ 2` points.
* `GraphClassics.DistinctDistances.square_example`, `fiber_control`: the unit square has `d = 2`;
  and the factor 2 per pair of distances is attained.
-/

open Finset
open GraphClassics.UnitDistances (nsq nsq_comm nsq_eq_zero)

namespace GraphClassics.DistinctDistances

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem three_points {p q x y z : K × K} {r s : K} (hpq : p ≠ q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxp : nsq p x = r) (hyp : nsq p y = r) (hzp : nsq p z = r)
    (hxq : nsq q x = s) (hyq : nsq q y = s) (hzq : nsq q z = s) : False := by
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

/-- The squared distances between distinct points of `P`. -/
def dists (P : Finset (K × K)) : Finset K :=
  ((P ×ˢ P).filter fun pr => pr.1 ≠ pr.2).image fun pr => nsq pr.1 pr.2

/-- **Erdős (1946), two-centre bound.** `n` points with `d` distinct distances satisfy
`n ≤ 2 d² + 2`. -/
theorem card_le (P : Finset (K × K)) {p q : K × K} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    #P ≤ 2 * #(dists P) ^ 2 + 2 := by
  set R := (P.erase p).erase q
  have hR : #P = #R + 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp]
    have : 2 ≤ #P := by
      have : ({p, q} : Finset _) ⊆ P := by simp [insert_subset_iff, hp, hq]
      exact (card_pair hpq).symm.le.trans (card_le_card this)
    omega
  have hmaps : ∀ x ∈ R, (nsq p x, nsq q x) ∈ dists P ×ˢ dists P := by
    intro x hx
    simp only [R, mem_erase] at hx
    simp only [mem_product, dists, mem_image]
    exact ⟨⟨(p, x), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hx.2.2⟩, Ne.symm hx.2.1⟩, rfl⟩,
      ⟨(q, x), mem_filter.mpr ⟨mem_product.mpr ⟨hq, hx.2.2⟩, Ne.symm hx.1⟩, rfl⟩⟩
  have hfib : ∀ b ∈ dists P ×ˢ dists P, #(R.filter fun x => (nsq p x, nsq q x) = b) ≤ 2 := by
    intro b _
    by_contra h
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (not_le.mp h)
    simp only [mem_filter, Prod.ext_iff] at hx hy hz
    exact three_points hpq hxy hxz hyz hx.2.1 hy.2.1 hz.2.1 hx.2.2 hy.2.2 hz.2.2
  have := card_le_mul_card_image_of_maps_to hmaps 2 hfib
  rw [card_product] at this
  rw [hR, sq]
  omega

/-- Non-vacuity: the unit square has the two squared distances `1` and `2`. -/
theorem square_example : dists ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℚ × ℚ)) = {1, 2} := by
  decide +kernel

/-- Control: a fibre of size two occurs. The points `(3/5, ±4/5)` have the same squared
distances to `(0, 0)` and to `(6/5, 0)`, so the factor 2 in `n - 2 ≤ 2 d²` is needed. -/
theorem fiber_control :
    ((3 / 5 : ℚ), (4 / 5 : ℚ)) ≠ (3 / 5, -4 / 5) ∧
    nsq ((0 : ℚ), (0 : ℚ)) (3 / 5, 4 / 5) = nsq ((0 : ℚ), (0 : ℚ)) (3 / 5, -4 / 5) ∧
    nsq ((6 / 5 : ℚ), (0 : ℚ)) (3 / 5, 4 / 5) = nsq ((6 / 5 : ℚ), (0 : ℚ)) (3 / 5, -4 / 5) := by
  norm_num [nsq]

end GraphClassics.DistinctDistances
