import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Arbitrarily many points with integer distances, no three collinear

For every `n` there are `n` points of `ℚ²`, no three on a line, whose pairwise distances are all
integers: `GraphClassics.AnningErdos.anning_erdos` (distances stated through squared distances
`sqd p q = k²` with `k ∈ ℤ`, collinearity through `cross`). R. Greenfeld, M. Iliopoulou and
S. Peluse, "On integer distance sets", arXiv:2401.10821 (introduction, read 2026-10-14 in its
ar5iv rendering), say that Anning and Erdős (1945) showed that non-collinear integer distance sets
of every finite size exist, one of their families being concyclic, and that every infinite integer
distance set lies on a line; the 1945 papers were not checked, the infinite statement is not proved
here, and this family is not claimed to be theirs.

## Construction

The circle point `pt t = ((1 − t²)/(1 + t²), 2t/(1 + t²))` satisfies
`|pt s − pt t|² = 4 (s − t)² / ((1 + s²)(1 + t²))` (`sqd_pt`). For `t = (m² − 1)/(2m)`,
`1 + t² = ((m² + 1)/(2m))²` (`one_add_tm`), so the points with `m = 1, …, n` have rational
distances; scaling by the product of their denominators makes them integers. Three distinct circle
points are never collinear (`cross_pt`).

* `GraphClassics.AnningErdos.sqd_Q_int`, `cross_Q_ne`, `Q_injective`: the three properties.
* `GraphClassics.AnningErdos.control`: `(0, 0)` and `(1, 1)` are at squared distance 2, which is
  not the square of an integer.
-/

namespace GraphClassics.AnningErdos

open Finset

/-- The squared distance in `ℚ²`. -/
def sqd (p q : ℚ × ℚ) : ℚ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Twice the signed area of the triangle `a b c`; zero exactly when the points are collinear. -/
def cross (a b c : ℚ × ℚ) : ℚ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The rational point of the unit circle with parameter `t`. -/
def pt (t : ℚ) : ℚ × ℚ := ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

lemma sqd_pt (s t : ℚ) : sqd (pt s) (pt t) = 4 * (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2)) := by
  have hs : (1 + s ^ 2) ≠ 0 := by positivity
  have ht : (1 + t ^ 2) ≠ 0 := by positivity
  unfold sqd pt
  field_simp
  ring

lemma cross_pt (s t u : ℚ) : cross (pt s) (pt t) (pt u) =
    -4 * (s - t) * (s - u) * (t - u) / ((1 + s ^ 2) * (1 + t ^ 2) * (1 + u ^ 2)) := by
  have hs : (1 + s ^ 2) ≠ 0 := by positivity
  have ht : (1 + t ^ 2) ≠ 0 := by positivity
  have hu : (1 + u ^ 2) ≠ 0 := by positivity
  unfold cross pt
  field_simp
  ring

/-- The parameter `(m² − 1)/(2m)`, for which `1 + t²` is a square. -/
def tm (m : ℕ) : ℚ := ((m : ℚ) ^ 2 - 1) / (2 * m)

/-- `(m² + 1)/(2m)`, the square root of `1 + tm m ²`. -/
def sm (m : ℕ) : ℚ := ((m : ℚ) ^ 2 + 1) / (2 * m)

lemma one_add_tm {m : ℕ} (hm : 1 ≤ m) : 1 + tm m ^ 2 = sm m ^ 2 := by
  have : (m : ℚ) ≠ 0 := by positivity
  unfold tm sm
  field_simp
  ring

lemma sm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < sm m := by
  have : (0 : ℚ) < m := by exact_mod_cast hm
  unfold sm
  positivity

lemma tm_injective {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') (h : tm m = tm m') : m = m' := by
  have h0 : (0 : ℚ) < m := by exact_mod_cast hm
  have h0' : (0 : ℚ) < m' := by exact_mod_cast hm'
  unfold tm at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h2 : ((m : ℚ) - m') * (m * m' + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.mp h3
  · nlinarith

/-- The distance between the points with parameters `tm m` and `tm m'`. -/
def r (m m' : ℕ) : ℚ := 2 * (tm m - tm m') / (sm m * sm m')

lemma sqd_tm {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    sqd (pt (tm m)) (pt (tm m')) = r m m' ^ 2 := by
  have h1 := sm_pos hm
  have h2 := sm_pos hm'
  rw [sqd_pt, one_add_tm hm, one_add_tm hm', r]
  field_simp
  ring

/-- The common scale: the product of the denominators of all the distances `r (i + 1) (j + 1)`. -/
def D (n : ℕ) : ℕ := ∏ i : Fin n, ∏ j : Fin n, (r (i + 1) (j + 1)).den

lemma D_pos (n : ℕ) : 0 < D n :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

/-- The `n` points: the circle points `pt (tm (i + 1))`, scaled by `D n`. -/
def Q (n : ℕ) (i : Fin n) : ℚ × ℚ :=
  ((D n : ℚ) * (pt (tm (i + 1))).1, (D n : ℚ) * (pt (tm (i + 1))).2)

lemma sqd_Q (n : ℕ) (i j : Fin n) : sqd (Q n i) (Q n j) = (D n : ℚ) ^ 2 * r (i + 1) (j + 1) ^ 2 := by
  rw [← sqd_tm (by omega) (by omega)]
  unfold sqd Q
  ring

/-- **The distances are integers.** -/
theorem sqd_Q_int (n : ℕ) (i j : Fin n) : ∃ k : ℤ, sqd (Q n i) (Q n j) = (k : ℚ) ^ 2 := by
  obtain ⟨c, hc⟩ : (r (i + 1) (j + 1)).den ∣ D n :=
    (dvd_prod_of_mem _ (mem_univ j)).trans (dvd_prod_of_mem (fun i : Fin n =>
      ∏ j : Fin n, (r (i + 1) (j + 1)).den) (mem_univ i))
  refine ⟨(r (i + 1) (j + 1)).num * c, ?_⟩
  have hr := Rat.mul_den_eq_num (r (i + 1) (j + 1))
  rw [sqd_Q, hc]
  push_cast
  rw [← hr]
  ring

/-- **No three of the points are collinear.** -/
theorem cross_Q_ne (n : ℕ) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    cross (Q n i) (Q n j) (Q n l) ≠ 0 := by
  have hD : (D n : ℚ) ≠ 0 := by exact_mod_cast (D_pos n).ne'
  have hne : ∀ a b : Fin n, a ≠ b → tm (a + 1) - tm (b + 1) ≠ 0 := fun a b hab h =>
    hab (Fin.ext (by have := tm_injective (by omega) (by omega) (sub_eq_zero.mp h); omega))
  have he : cross (Q n i) (Q n j) (Q n l) =
      (D n : ℚ) ^ 2 * cross (pt (tm (i + 1))) (pt (tm (j + 1))) (pt (tm (l + 1))) := by
    unfold cross Q; ring
  rw [he, cross_pt]
  have h1 := hne i j hij
  have h2 := hne i l hil
  have h3 := hne j l hjl
  have : (0 : ℚ) < (1 + tm (i + 1) ^ 2) * (1 + tm (j + 1) ^ 2) * (1 + tm (l + 1) ^ 2) := by
    positivity
  exact mul_ne_zero (pow_ne_zero 2 hD)
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3) this.ne')

/-- **The points are distinct.** -/
theorem Q_injective (n : ℕ) : Function.Injective (Q n) := by
  intro i j h
  by_contra hij
  have hD : (D n : ℚ) ≠ 0 := by exact_mod_cast (D_pos n).ne'
  have h0 : sqd (Q n i) (Q n j) = 0 := by rw [h]; unfold sqd; ring
  rw [sqd_Q, ← sqd_tm (by omega) (by omega), sqd_pt] at h0
  have hne : tm (i + 1) - tm (j + 1) ≠ 0 := fun h' =>
    hij (Fin.ext (by have := tm_injective (by omega) (by omega) (sub_eq_zero.mp h'); omega))
  have : (0 : ℚ) < (1 + tm (i + 1) ^ 2) * (1 + tm (j + 1) ^ 2) := by positivity
  have : 4 * (tm (i + 1) - tm (j + 1)) ^ 2 / ((1 + tm (i + 1) ^ 2) * (1 + tm (j + 1) ^ 2)) ≠ 0 := by
    positivity
  exact this (by simpa [hD] using h0)

/-- **Anning–Erdős: for every `n` there are `n` points in the plane, no three collinear, with all
pairwise distances integers.** -/
theorem anning_erdos (n : ℕ) : ∃ P : Fin n → ℚ × ℚ, Function.Injective P ∧
    (∀ i j, ∃ k : ℤ, sqd (P i) (P j) = (k : ℚ) ^ 2) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → cross (P i) (P j) (P l) ≠ 0) :=
  ⟨Q n, Q_injective n, sqd_Q_int n, fun _ _ _ => cross_Q_ne n⟩

/-- Control: the points `(0, 0)` and `(1, 1)` are at squared distance 2, which is not the square of
an integer, so integer distances are a real restriction. -/
theorem control : sqd (0, 0) (1, 1) = 2 ∧ ∀ k : ℤ, (k : ℚ) ^ 2 ≠ 2 := by
  refine ⟨by unfold sqd; norm_num, fun k hk => ?_⟩
  have hk' : k ^ 2 = 2 := by exact_mod_cast hk
  rcases le_or_gt k 1 with h | h
  · rcases le_or_gt k (-2) with h' | h'
    · nlinarith
    · nlinarith
  · nlinarith

end GraphClassics.AnningErdos
