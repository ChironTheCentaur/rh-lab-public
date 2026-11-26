import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Sylvester–Gallai theorem

A finite set of points in the plane, not all on one line, determines an *ordinary line*: a line
through exactly two of the points (Sylvester 1893, Gallai 1944). The proof is Kelly's (1948): the
point–line pair at least positive distance has an ordinary line. It is stated here for the plane
`K × K` over any linearly ordered field `K` (so for `ℚ²` and `ℝ²`), with squared distances,
which avoids square roots.

* `GraphClassics.SylvesterGallai.cr`: the cross product `(q - p) × (r - p)`; `p, q, r` are
  collinear iff it is `0`.
* `GraphClassics.SylvesterGallai.D`: the squared distance from `r` to the line `pq`.
* `GraphClassics.SylvesterGallai.key`: Kelly's step. If `X, Y` lie on the line `ab` on the same
  side of the foot of the perpendicular from `c`, with `X` no farther from the foot than `Y`,
  then `X` is strictly closer to the line `cY` than `c` is to `ab`.
* `GraphClassics.SylvesterGallai.sylvesterGallai`: the theorem.
* `GraphClassics.SylvesterGallai.example_triangle`, `collinear_control`: a non-collinear triple
  has an ordinary line, and the hypothesis is needed (three collinear points determine none).
-/

open Finset

namespace GraphClassics.SylvesterGallai

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `(q - p) × (r - p)`; zero iff `p, q, r` are collinear. -/
def cr (p q r : K × K) : K := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- `|q - p|²`. -/
def nsq (p q : K × K) : K := (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- Squared distance from `r` to the line through `p` and `q`. -/
def D (p q r : K × K) : K := cr p q r ^ 2 / nsq p q

/-- The parameter of the foot of the perpendicular from `c` to the line `a + t (b - a)`. -/
def foot (a b c : K × K) : K :=
  ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) / nsq a b

/-- The point `a + t (b - a)`. -/
def pt (a b : K × K) (t : K) : K × K := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

theorem nsq_pos {a b c : K × K} (h : cr a b c ≠ 0) : 0 < nsq a b := by
  unfold nsq
  rcases (add_nonneg (sq_nonneg (b.1 - a.1)) (sq_nonneg (b.2 - a.2))).lt_or_eq with h' | h'
  · exact h'
  · exfalso; apply h
    have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    simp [cr, h1, h2]

/-- `x² ≤ x y` when `x, y` have the same sign and `|x| ≤ |y|`. -/
theorem sq_le_mul {x y : K} (hxy : 0 ≤ x * y) (h : x ^ 2 ≤ y ^ 2) : x ^ 2 ≤ x * y := by
  have habs : |x| ≤ |y| := sq_le_sq.mp h
  calc x ^ 2 = |x| * |x| := by rw [abs_mul_abs_self, sq]
    _ ≤ |x| * |y| := mul_le_mul_of_nonneg_left habs (abs_nonneg x)
    _ = x * y := by rw [← abs_mul, abs_of_nonneg hxy]

/-- **Kelly's step.** -/
theorem key (a b c : K × K) (α β : K) (hΔ : cr a b c ≠ 0) (hαβ : α ≠ β)
    (hside : 0 ≤ (α - foot a b c) * (β - foot a b c))
    (hcl : (α - foot a b c) ^ 2 ≤ (β - foot a b c) ^ 2) :
    cr c (pt a b β) (pt a b α) ≠ 0 ∧ D c (pt a b β) (pt a b α) < D a b c := by
  have hN := nsq_pos hΔ
  set N := nsq a b
  set Δ := cr a b c
  set s := foot a b c
  have hcr : cr c (pt a b β) (pt a b α) = (α - β) * Δ := by
    simp only [cr, pt, Δ]; ring
  refine ⟨by rw [hcr]; exact mul_ne_zero (sub_ne_zero.mpr hαβ) hΔ, ?_⟩
  set M := nsq c (pt a b β)
  have hs : s * N = (c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2) := by
    simp only [s, foot, N]; exact div_mul_cancel₀ _ hN.ne'
  -- Lagrange: `N M = N² (β - s)² + Δ²`
  have hNM : N * M = N ^ 2 * (β - s) ^ 2 + Δ ^ 2 := by
    have : N ^ 2 * (β - s) ^ 2 = N ^ 2 * β ^ 2 - 2 * β * N * (s * N) + (s * N) ^ 2 := by ring
    rw [this, hs]
    simp only [N, M, Δ, nsq, cr, pt]; ring
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hM : 0 < M := by
    have : 0 < N * M := by rw [hNM]; positivity
    exact pos_of_mul_pos_right this hN.le
  have hxy := sq_le_mul hside hcl
  have hsq : (α - β) ^ 2 ≤ (β - s) ^ 2 := by nlinarith [hxy]
  unfold D
  rw [hcr, div_lt_div_iff₀ hM hN]
  have h1 : (α - β) ^ 2 * N ^ 2 < N * M := by
    rw [hNM]; nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg N)]
  have h2 : ((α - β) * Δ) ^ 2 * N * N < Δ ^ 2 * M * N := by
    have := mul_lt_mul_of_pos_left h1 hΔ2
    linarith [this]
  exact lt_of_mul_lt_mul_right h2 hN.le

/-- A point collinear with `a ≠ b` is `pt a b t` for some `t`. -/
theorem eq_pt {a b d : K × K} (hN : 0 < nsq a b) (h : cr a b d = 0) :
    d = pt a b (((d.1 - a.1) * (b.1 - a.1) + (d.2 - a.2) * (b.2 - a.2)) / nsq a b) := by
  have hN' : nsq a b ≠ 0 := hN.ne'
  simp only [cr] at h
  have k1 : ((d.1 - a.1) * (b.1 - a.1) + (d.2 - a.2) * (b.2 - a.2)) * (b.1 - a.1)
      = (d.1 - a.1) * nsq a b := by simp only [nsq]; linear_combination (b.2 - a.2) * h
  have k2 : ((d.1 - a.1) * (b.1 - a.1) + (d.2 - a.2) * (b.2 - a.2)) * (b.2 - a.2)
      = (d.2 - a.2) * nsq a b := by simp only [nsq]; linear_combination (a.1 - b.1) * h
  ext
  · simp only [pt]
    rw [div_mul_eq_mul_div, k1, mul_div_assoc, div_self hN', mul_one]; ring
  · simp only [pt]
    rw [div_mul_eq_mul_div, k2, mul_div_assoc, div_self hN', mul_one]; ring

theorem pt_zero (a b : K × K) : pt a b 0 = a := by simp [pt]

theorem pt_one (a b : K × K) : pt a b 1 = b := by simp [pt]

/-- **Sylvester–Gallai.** A finite set of points in `K²`, not all collinear, has two points `a ≠ b`
whose line contains no third point of the set. -/
theorem sylvesterGallai (P : Finset (K × K))
    (h : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ d ∈ P, cr a b d = 0 → d = a ∨ d = b := by
  classical
  set T := (P ×ˢ P ×ˢ P).filter (fun t => cr t.1 t.2.1 t.2.2 ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨a, ha, b, hb, c, hc, h⟩ := h
    exact ⟨(a, b, c), mem_filter.mpr ⟨by simp [ha, hb, hc], h⟩⟩
  obtain ⟨⟨a, b, c⟩, hmem, hmin⟩ := exists_min_image T (fun t => D t.1 t.2.1 t.2.2) hT
  simp only [T, mem_filter, mem_product] at hmem
  obtain ⟨⟨ha, hb, hc⟩, hΔ⟩ := hmem
  have hN := nsq_pos hΔ
  have hab : a ≠ b := by
    rintro rfl; apply hΔ; simp [cr]
  refine ⟨a, ha, b, hb, hab, fun d hd hcol => ?_⟩
  by_contra hne
  simp only [not_or] at hne
  set t := ((d.1 - a.1) * (b.1 - a.1) + (d.2 - a.2) * (b.2 - a.2)) / nsq a b
  have hdt : d = pt a b t := eq_pt hN hcol
  have ht0 : t ≠ 0 := fun h0 => hne.1 (by rw [hdt, h0, pt_zero])
  have ht1 : t ≠ 1 := fun h1 => hne.2 (by rw [hdt, h1, pt_one])
  set s := foot a b c
  -- Kelly's step on a pair of the three collinear points gives a contradiction.
  have pair : ∀ α β : K, pt a b α ∈ P → pt a b β ∈ P → α ≠ β →
      0 ≤ (α - s) * (β - s) → False := by
    intro α β hα hβ hαβ hside
    have go : ∀ α β : K, pt a b α ∈ P → pt a b β ∈ P → α ≠ β → 0 ≤ (α - s) * (β - s) →
        (α - s) ^ 2 ≤ (β - s) ^ 2 → False := by
      intro α β hα hβ hαβ hside hcl
      obtain ⟨hcr, hlt⟩ := key a b c α β hΔ hαβ hside hcl
      have := hmin (c, pt a b β, pt a b α) (mem_filter.mpr ⟨by simp [hc, hα, hβ], hcr⟩)
      exact absurd this (not_le.mpr hlt)
    rcases le_total ((α - s) ^ 2) ((β - s) ^ 2) with hcl | hcl
    · exact go α β hα hβ hαβ hside hcl
    · exact go β α hβ hα hαβ.symm (by linarith [mul_comm (α - s) (β - s)]) hcl
  have hA : pt a b 0 ∈ P := by rw [pt_zero]; exact ha
  have hB : pt a b 1 ∈ P := by rw [pt_one]; exact hb
  have hD : pt a b t ∈ P := hdt ▸ hd
  by_cases h01 : 0 ≤ (0 - s) * (1 - s)
  · exact pair 0 1 hA hB zero_ne_one h01
  by_cases h0t : 0 ≤ (0 - s) * (t - s)
  · exact pair 0 t hA hD ht0.symm h0t
  by_cases h1t : 0 ≤ (1 - s) * (t - s)
  · exact pair 1 t hB hD ht1.symm h1t
  simp only [not_le] at h01 h0t h1t
  nlinarith [mul_pos_of_neg_of_neg h0t h1t, sq_nonneg (t - s), mul_self_nonneg ((0 - s) * (1 - s))]

/-- Non-vacuity: the vertices of a triangle in `ℚ²` are not collinear, so they have an ordinary
line. -/
theorem example_triangle :
    ∃ a ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (ℚ × ℚ)), ∃ b ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (ℚ × ℚ)),
      a ≠ b ∧ ∀ d ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (ℚ × ℚ)), cr a b d = 0 → d = a ∨ d = b :=
  sylvesterGallai _ ⟨(0, 0), by simp, (1, 0), by simp, (0, 1), by simp, by norm_num [cr]⟩

/-- Control: the non-collinearity hypothesis is needed. Three points on a line determine no
ordinary line: each line through two of them contains the third. -/
theorem collinear_control :
    ¬ ∃ a ∈ ({(0, 0), (1, 0), (2, 0)} : Finset (ℚ × ℚ)),
      ∃ b ∈ ({(0, 0), (1, 0), (2, 0)} : Finset (ℚ × ℚ)),
      a ≠ b ∧ ∀ d ∈ ({(0, 0), (1, 0), (2, 0)} : Finset (ℚ × ℚ)), cr a b d = 0 → d = a ∨ d = b := by
  rintro ⟨a, ha, b, hb, hab, h⟩
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact hab rfl
    | (have := h (0, 0) (by simp) (by norm_num [cr])
       have := h (1, 0) (by simp) (by norm_num [cr])
       have := h (2, 0) (by simp) (by norm_num [cr])
       simp_all [Prod.ext_iff])

end GraphClassics.SylvesterGallai
