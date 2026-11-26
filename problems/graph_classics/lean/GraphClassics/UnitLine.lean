import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Group.Int.Even

/-!
# The chromatic number of the line is 2

The unit-distance graph of `ℝ` (`x ~ y` iff `|x − y| = 1`, written `(x − y)² = 1`) is
2-colourable, by the parity of `⌊x⌋`, and not 1-colourable, since `0 ~ 1`:
`GraphClassics.UnitLine.chromaticNumber_eq_two`. This is the one-dimensional case of the
Hadwiger–Nelson problem, whose plane case has the lower bound in `GraphClassics.MoserSpindle`.
No source was checked for an attribution of this fact; none is claimed.

* `GraphClassics.UnitLine.colorable_two` and `GraphClassics.UnitLine.not_colorable_one`.
* `GraphClassics.UnitLine.control`: colouring by the parity of `⌊2x⌋` is not proper (`0` and
  `1` get the same colour), so the floor of `x` itself is used.
-/

namespace GraphClassics.UnitLine

/-- The unit-distance graph of the line. -/
def unitLine : SimpleGraph ℝ where
  Adj x y := (x - y) ^ 2 = 1
  symm := ⟨fun x y (h : (x - y) ^ 2 = 1) => by
    show (y - x) ^ 2 = 1
    rw [← h]; ring⟩
  loopless := ⟨fun x (h : (x - x) ^ 2 = 1) => by simp at h⟩

lemma adj_iff {x y : ℝ} : unitLine.Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  change (x - y) ^ 2 = 1 ↔ _
  constructor
  · intro h
    have : (x - y - 1) * (x - y + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> ring

/-- The colour of `x`: the parity of `⌊x⌋`. -/
noncomputable def colour (x : ℝ) : Fin 2 := if Even ⌊x⌋ then 0 else 1

lemma colour_add_one (x : ℝ) : colour (x + 1) ≠ colour x := by
  unfold colour
  rw [Int.floor_add_one]
  by_cases h : Even ⌊x⌋
  · have : ¬ Even (⌊x⌋ + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (⌊x⌋ + 1) := by rw [Int.even_add_one]; exact h
    simp [h, this]

/-- **The line is 2-colourable.** -/
theorem colorable_two : unitLine.Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk colour fun {x y} h => by
    rcases adj_iff.mp h with rfl | rfl
    · exact (colour_add_one x).symm
    · exact colour_add_one y⟩

/-- **The line is not 1-colourable.** -/
theorem not_colorable_one : ¬ unitLine.Colorable 1 := by
  rintro ⟨C⟩
  have h : unitLine.Adj 0 1 := adj_iff.mpr (Or.inl (by ring))
  exact C.valid h (Subsingleton.elim _ _)

/-- **The chromatic number of the line is 2.** -/
theorem chromaticNumber_eq_two : unitLine.chromaticNumber = 2 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_two, not_colorable_one⟩

/-- Control: the parity of `⌊2x⌋` gives `0` and `1` the same colour. -/
theorem control : unitLine.Adj 0 1 ∧ Even ⌊(2 : ℝ) * 0⌋ ∧ Even ⌊(2 : ℝ) * 1⌋ := by
  refine ⟨adj_iff.mpr (Or.inl (by ring)), ?_, ?_⟩
  · simp
  · rw [mul_one, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
    exact even_two

end GraphClassics.UnitLine
