import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The plane needs four colours: the Moser spindle

Colour the points of `ℝ²` so that points at distance 1 get different colours. Three colours are not
enough: `GraphClassics.MoserSpindle.not_three_colorable`, stated with the squared distance
`d2 p q = (p.1 − q.1)² + (p.2 − q.2)²` and, as a graph, `unitGraph_not_colorable`. The witness is
the Moser spindle: two rhombi, each made of two unit equilateral triangles, with a common vertex
`0`, turned so that their far tips are at distance 1. In a 3-colouring both tips get the colour of
`0`. The construction and its attribution to L. and W. Moser (1961) are as in the Wikipedia article
"Moser spindle", read 2026-10-14; the Mosers' paper was not checked. The upper bound `7` and every
improvement of the lower bound are not proved here.

* `GraphClassics.MoserSpindle.exists_sq_eq`: every `a ≥ 0` in `ℝ` has a square root (from the
  least upper bound property; Mathlib's `Real.sqrt` module is not built here).
* `GraphClassics.MoserSpindle.rhombus`: for a unit vector `(c, s)` and `r² = 3` the five sides of
  the rhombus `0, P₁, P₂, T` have length 1.
* `GraphClassics.MoserSpindle.tip_eq`: in a proper 3-colouring the tip `T` has the colour of `0`.
* `GraphClassics.MoserSpindle.control`: with four colours the tip need not share that colour.
-/

namespace GraphClassics.MoserSpindle

/-- The squared distance in `ℝ²`. -/
def d2 (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Square roots in `ℝ`, from the least upper bound property. -/
lemma exists_sq_eq {a : ℝ} (ha : 0 ≤ a) : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = a := by
  obtain ⟨r, hr⟩ := Real.exists_isLUB (s := {x : ℝ | x ^ 2 ≤ a}) ⟨0, by simpa using ha⟩
    ⟨a + 1, fun x hx => by
      have hx : x ^ 2 ≤ a := hx
      nlinarith⟩
  have hr0 : 0 ≤ r := hr.1 (show (0 : ℝ) ^ 2 ≤ a by simpa using ha)
  refine ⟨r, hr0, le_antisymm ?_ ?_⟩
  · by_contra h
    push Not at h
    have hrpos : 0 < r := by
      rcases hr0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0] at h; nlinarith
    obtain ⟨e, he⟩ : ∃ e, e = (r ^ 2 - a) / (2 * r) := ⟨_, rfl⟩
    have he2 : 2 * r * e = r ^ 2 - a := by rw [he]; field_simp
    have hepos : 0 < e := by rw [he]; apply div_pos <;> linarith
    have hub : r - e ∈ upperBounds {x : ℝ | x ^ 2 ≤ a} := by
      intro x hx
      have hx : x ^ 2 ≤ a := hx
      by_contra hlt
      push Not at hlt
      have hre : 0 ≤ r - e := by nlinarith
      nlinarith
    have := hr.2 hub
    linarith
  · by_contra h
    push Not at h
    obtain ⟨e, he⟩ : ∃ e, e = min 1 ((a - r ^ 2) / (2 * r + 1)) := ⟨_, rfl⟩
    have hepos : 0 < e := by
      rw [he]; apply lt_min one_pos; apply div_pos <;> linarith
    have he1 : e ≤ 1 := he ▸ min_le_left _ _
    have he2 : e * (2 * r + 1) ≤ a - r ^ 2 := by
      have : e ≤ (a - r ^ 2) / (2 * r + 1) := he ▸ min_le_right _ _
      rwa [le_div_iff₀ (by linarith)] at this
    have hmem : r + e ∈ {x : ℝ | x ^ 2 ≤ a} := by
      show (r + e) ^ 2 ≤ a
      nlinarith
    have := hr.1 hmem
    linarith

/-- A middle vertex of the rhombus `0, P₁, P₂, T` along the unit vector `(c, s)`. -/
noncomputable def p1 (r c s : ℝ) : ℝ × ℝ := (r / 2 * c - s / 2, r / 2 * s + c / 2)
/-- The second middle vertex. -/
noncomputable def p2 (r c s : ℝ) : ℝ × ℝ := (r / 2 * c + s / 2, r / 2 * s - c / 2)
/-- The tip, at distance `r = √3` from `0`. -/
def tip (r c s : ℝ) : ℝ × ℝ := (r * c, r * s)

/-- **The five sides of the rhombus have length 1.** -/
theorem rhombus {r c s : ℝ} (h3 : r ^ 2 = 3) (hcs : c ^ 2 + s ^ 2 = 1) :
    d2 0 (p1 r c s) = 1 ∧ d2 0 (p2 r c s) = 1 ∧ d2 (p1 r c s) (p2 r c s) = 1 ∧
      d2 (p1 r c s) (tip r c s) = 1 ∧ d2 (p2 r c s) (tip r c s) = 1 := by
  unfold d2 p1 p2 tip
  simp only [Prod.fst_zero, Prod.snd_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ((c ^ 2 + s ^ 2) / 4) * h3 + hcs
  · linear_combination ((c ^ 2 + s ^ 2) / 4) * h3 + hcs
  · linear_combination hcs
  · linear_combination ((c ^ 2 + s ^ 2) / 4) * h3 + hcs
  · linear_combination ((c ^ 2 + s ^ 2) / 4) * h3 + hcs

/-- With three colours, a vertex adjacent to two adjacent vertices of a triangle gets the
colour of the third. -/
lemma fin_three (a b c t : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (htb : t ≠ b)
    (htc : t ≠ c) : t = a := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := t.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

/-- **In a proper 3-colouring the tip of a rhombus has the colour of `0`.** -/
theorem tip_eq {r c s : ℝ} (h3 : r ^ 2 = 3) (hcs : c ^ 2 + s ^ 2 = 1) (χ : ℝ × ℝ → Fin 3)
    (hχ : ∀ p q, d2 p q = 1 → χ p ≠ χ q) : χ (tip r c s) = χ 0 := by
  obtain ⟨h1, h2, h12, h1t, h2t⟩ := rhombus h3 hcs
  exact fin_three _ _ _ _ (hχ _ _ h1) (hχ _ _ h2) (hχ _ _ h12) (fun e => hχ _ _ h1t e.symm)
    (fun e => hχ _ _ h2t e.symm)

/-- **The plane is not 3-colourable**: every colouring of `ℝ²` with three colours gives two
points at distance 1 the same colour. -/
theorem not_three_colorable : ¬ ∃ χ : ℝ × ℝ → Fin 3, ∀ p q, d2 p q = 1 → χ p ≠ χ q := by
  rintro ⟨χ, hχ⟩
  obtain ⟨r, -, h3⟩ := exists_sq_eq (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨q, -, h33⟩ := exists_sq_eq (show (0 : ℝ) ≤ 33 by norm_num)
  have hcs1 : (q / 6) ^ 2 + (r / 6) ^ 2 = 1 := by linear_combination h33 / 36 + h3 / 36
  have hcs2 : (q / 6) ^ 2 + (-(r / 6)) ^ 2 = 1 := by linear_combination h33 / 36 + h3 / 36
  have ht1 := tip_eq h3 hcs1 χ hχ
  have ht2 := tip_eq h3 hcs2 χ hχ
  have hd : d2 (tip r (q / 6) (r / 6)) (tip r (q / 6) (-(r / 6))) = 1 := by
    unfold d2 tip
    linear_combination ((r ^ 2 + 3) / 9) * h3
  exact hχ _ _ hd (ht1.trans ht2.symm)

/-- The unit-distance graph of the plane. -/
def unitGraph : SimpleGraph (ℝ × ℝ) where
  Adj p q := d2 p q = 1
  symm := ⟨fun p q (h : d2 p q = 1) => by
    show d2 q p = 1
    unfold d2 at h ⊢
    linear_combination h⟩
  loopless := ⟨fun p (h : d2 p p = 1) => by
    unfold d2 at h
    simp at h⟩

/-- **The chromatic number of the plane is at least 4**: the unit-distance graph of `ℝ²` is not
3-colourable. -/
theorem unitGraph_not_colorable : ¬ unitGraph.Colorable 3 := by
  rintro ⟨C⟩
  exact not_three_colorable ⟨C, fun p q h => C.valid h⟩

/-- Control: with four colours `fin_three` fails, so the argument needs exactly three. -/
theorem control : ∃ a b c t : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t ≠ b ∧ t ≠ c ∧ t ≠ a :=
  ⟨0, 1, 2, 3, by decide⟩

end GraphClassics.MoserSpindle
