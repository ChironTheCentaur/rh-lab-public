import GraphClassics.MoserSpindle

/-!
# The plane can be coloured with seven colours

Colour the points of `ℝ²` so that points at distance 1 get different colours. Seven colours are
enough: `GraphClassics.PlaneSeven.colorable_seven`, for the unit-distance graph
`GraphClassics.MoserSpindle.unitGraph` (with `MoserSpindle.unitGraph_not_colorable`, the least
number of colours is between 4 and 7). The bound 7 is stated in the introduction of A. D. N. J. de
Grey, "The chromatic number of the plane is at least 5", arXiv:1804.02385v3, which says it was
first observed by Isbell in 1950 (citing A. Soifer, "The Mathematical Coloring Book", 2008) with
seven colours on a tiling by regular hexagons; Isbell's observation and Soifer's book were not
checked. The colouring here is a different one, by squares, and is not claimed to be from any
source.

The plane is cut into horizontal rows of height `7/10`; row `k` is cut into squares of side
`7/10`, shifted right by `k · (123/50) · (7/10)`, and a square gets its number in its row mod 7.
Two points in one square are at distance `< 1`; two points in different squares of one colour are
at distance `> 1`.

* `GraphClassics.PlaneSeven.key`: the inequality behind this, in units of the square's side.
* `GraphClassics.PlaneSeven.colour_ne`: points at distance 1 get different colours.
* `GraphClassics.PlaneSeven.control`: without the shift between rows, `(0, 0)` and `(0, 1)` get
  the same colour.
-/

namespace GraphClassics.PlaneSeven

open GraphClassics.MoserSpindle

/-- The row of `p`: rows are horizontal strips of height `7/10`. -/
noncomputable def row (p : ℝ × ℝ) : ℤ := ⌊p.2 * (10 / 7)⌋

/-- The tile of `p` in its row: row `k` is cut into squares of side `7/10`, shifted right by
`k · (123/50) · (7/10)`. -/
noncomputable def tile (p : ℝ × ℝ) : ℤ := ⌊p.1 * (10 / 7) - 123 / 50 * row p⌋

/-- The colour of `p`: its tile number mod 7. -/
noncomputable def colour (p : ℝ × ℝ) : Fin 7 := ⟨(tile p % 7).toNat, by omega⟩

/-- In units of the square's side: if `w` lies within 1 of `7 j + (123/50) a` and `t` within 1
of `a`, then `w² + t² ≠ (10/7)²`. -/
lemma key (a j : ℤ) (w t : ℝ) (hw1 : 7 * (j : ℝ) + 123 / 50 * a - 1 < w)
    (hw2 : w < 7 * (j : ℝ) + 123 / 50 * a + 1) (ht1 : (a : ℝ) - 1 < t) (ht2 : t < a + 1) :
    w ^ 2 + t ^ 2 ≠ 100 / 49 := by
  intro h
  rcases le_or_gt a (-3) with ha | ha
  · have : (a : ℝ) ≤ -3 := by exact_mod_cast ha
    nlinarith [sq_nonneg w]
  rcases le_or_gt 3 a with ha' | ha'
  · have : (3 : ℝ) ≤ a := by exact_mod_cast ha'
    nlinarith [sq_nonneg w]
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    obtain rfl | rfl | rfl | rfl | rfl : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals push_cast at *
    all_goals nlinarith [sq_nonneg t]
  · obtain rfl | rfl | rfl | rfl | rfl : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals push_cast at *
    all_goals nlinarith [sq_nonneg t, sq_nonneg w]
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    obtain rfl | rfl | rfl | rfl | rfl : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals push_cast at *
    all_goals nlinarith [sq_nonneg t]

/-- **Points at distance 1 get different colours.** -/
theorem colour_ne {p q : ℝ × ℝ} (hd : d2 p q = 1) : colour p ≠ colour q := by
  intro hc
  have hc' : (tile p % 7).toNat = (tile q % 7).toNat := congrArg Fin.val hc
  obtain ⟨j, hj⟩ : ∃ j : ℤ, tile q - tile p = 7 * j := ⟨(tile q - tile p) / 7, by omega⟩
  have hj' : (tile q : ℝ) - tile p = 7 * j := by exact_mod_cast hj
  have hp1 := Int.floor_le (p.1 * (10 / 7) - 123 / 50 * row p)
  have hp2 := Int.lt_floor_add_one (p.1 * (10 / 7) - 123 / 50 * row p)
  have hq1 := Int.floor_le (q.1 * (10 / 7) - 123 / 50 * row q)
  have hq2 := Int.lt_floor_add_one (q.1 * (10 / 7) - 123 / 50 * row q)
  have hr1 := Int.floor_le (p.2 * (10 / 7))
  have hr2 := Int.lt_floor_add_one (p.2 * (10 / 7))
  have hs1 := Int.floor_le (q.2 * (10 / 7))
  have hs2 := Int.lt_floor_add_one (q.2 * (10 / 7))
  rw [← tile] at hp1 hp2 hq1 hq2
  rw [← row] at hr1 hr2 hs1 hs2
  refine key (row q - row p) j ((q.1 - p.1) * (10 / 7)) ((q.2 - p.2) * (10 / 7)) ?_ ?_ ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · unfold d2 at hd
    linear_combination (100 / 49) * hd

/-- **The plane can be coloured with 7 colours** so that points at distance 1 get different
colours. -/
theorem colorable_seven : unitGraph.Colorable 7 :=
  ⟨SimpleGraph.Coloring.mk colour fun h => colour_ne h⟩

/-- The same colouring without the shift between rows. -/
noncomputable def colour0 (p : ℝ × ℝ) : Fin 7 := ⟨(⌊p.1 * (10 / 7)⌋ % 7).toNat, by omega⟩

/-- Control: without the shift between rows, the points `(0, 0)` and `(0, 1)` are at distance 1
and get the same colour. -/
theorem control : d2 (0, 0) (0, 1) = 1 ∧ colour0 (0, 0) = colour0 (0, 1) := by
  refine ⟨by unfold d2; norm_num, by simp [colour0]⟩

end GraphClassics.PlaneSeven
