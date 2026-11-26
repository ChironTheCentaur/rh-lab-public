import GraphClassics.HookLength
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FinCases

/-!
# Standard Young tableaux of two-row shape: ballot and Catalan numbers

The shape `(n, m)` with `m ≤ n` has `(n + m)! (n − m + 1) / ((n + 1)! m!)` standard Young
tableaux (the ballot numbers), and the square shape `(n, n)` has the Catalan number `Cₙ` of them.
Both are read off the hook length formula of `HookLength.lean`.

* `GraphClassics.TwoRowTableaux.prod_hook`: the hook product of `(n, m)` is
  `(n + 1)! / (n − m + 1)! · (n − m)! · m!` (as a descending factorial).
* `GraphClassics.TwoRowTableaux.numSYT_twoRow`: `numSYT (n, m) · (n + 1)! · m! = (n + m)! (n − m + 1)`.
* `GraphClassics.TwoRowTableaux.numSYT_twoRow_self`: `numSYT (n, n) = catalan n` (Mathlib's
  `catalan`).
* `GraphClassics.TwoRowTableaux.four_two_example`, `three_three_example`: `9` and `5`.
* `GraphClassics.TwoRowTableaux.one_row_control`: a single row has exactly one tableau.

## Proof

Row `0` has hooks `n + 1 − j` for `j < m` and `n − j` for `m ≤ j < n`; row `1` has hooks
`m − j`. The rest is factorial arithmetic, and `(n + 1) Cₙ = C(2n, n)` from Mathlib.
-/

open Finset YoungDiagram GraphClassics.HookLength Nat

namespace GraphClassics.TwoRowTableaux

variable {n m : ℕ}

/-- The two-row shape `(n, m)`, `m ≤ n`. -/
def twoRow (n m : ℕ) (h : m ≤ n) : YoungDiagram :=
  ofRowLens [n, m] (by
    simp only [List.SortedGE]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

theorem mem_twoRow (h : m ≤ n) {x : ℕ × ℕ} :
    x ∈ twoRow n m h ↔ (x.1 = 0 ∧ x.2 < n) ∨ (x.1 = 1 ∧ x.2 < m) := by
  rw [twoRow, mem_ofRowLens]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [List.length_cons, List.length_nil] at h1
    rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with e | e
    · simp only [e, List.getElem_cons_zero] at h2; exact Or.inl ⟨e, h2⟩
    · simp only [e, List.getElem_cons_succ, List.getElem_cons_zero] at h2; exact Or.inr ⟨e, h2⟩
  · rintro (⟨e, h2⟩ | ⟨e, h2⟩)
    · exact ⟨by simp [e], by simpa [e] using h2⟩
    · exact ⟨by simp [e], by simpa [e] using h2⟩

theorem rowLen_zero (h : m ≤ n) : (twoRow n m h).rowLen 0 = n :=
  rowLen_eq (by rw [mem_twoRow]; omega) (by rw [mem_twoRow]; omega)

theorem rowLen_one (h : m ≤ n) : (twoRow n m h).rowLen 1 = m :=
  rowLen_eq (by rw [mem_twoRow]; omega) (by rw [mem_twoRow]; omega)

theorem colLen_lt (h : m ≤ n) {j : ℕ} (hj : j < m) : (twoRow n m h).colLen j = 2 :=
  colLen_eq (by rw [mem_twoRow]; omega) (by rw [mem_twoRow]; omega)

theorem colLen_ge (h : m ≤ n) {j : ℕ} (hj1 : m ≤ j) (hj2 : j < n) : (twoRow n m h).colLen j = 1 :=
  colLen_eq (by rw [mem_twoRow]; omega) (by rw [mem_twoRow]; omega)

theorem cells_twoRow (h : m ≤ n) :
    (twoRow n m h).cells = (range n).image (fun j => (0, j)) ∪ (range m).image (fun j => (1, j)) := by
  ext x
  rw [mem_cells, mem_twoRow, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨e, hx⟩ | ⟨e, hx⟩)
    · exact Or.inl ⟨x.2, mem_range.mpr hx, Prod.ext e.symm rfl⟩
    · exact Or.inr ⟨x.2, mem_range.mpr hx, Prod.ext e.symm rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨rfl, mem_range.mp hj⟩
    · exact Or.inr ⟨rfl, mem_range.mp hj⟩

theorem card_twoRow (h : m ≤ n) : (twoRow n m h).card = n + m := by
  rw [YoungDiagram.card, cells_twoRow, card_union_of_disjoint, card_image_of_injective,
    card_image_of_injective, card_range, card_range]
  · intro a b e; simpa using e
  · intro a b e; simpa using e
  · rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
    obtain ⟨_, _, e⟩ := mem_image.mp hx2
    simp at e

/-- The hook product of `(n, m)` is `(n + 1)! / (n − m + 1)! · (n − m)! · m!`. -/
theorem prod_hook (h : m ≤ n) :
    ∏ x ∈ (twoRow n m h).cells, hook (twoRow n m h) x =
      (n + 1).descFactorial m * (n - m)! * m ! := by
  rw [cells_twoRow, prod_union, prod_image, prod_image]
  · rw [← prod_range_mul_prod_Ico _ h]
    have e1 : ∏ j ∈ range m, hook (twoRow n m h) (0, j) = (n + 1).descFactorial m := by
      rw [Nat.descFactorial_eq_prod_range]
      refine prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [hook, rowLen_zero, colLen_lt h hj]
      omega
    have e2 : ∏ j ∈ Ico m n, hook (twoRow n m h) (0, j) = (n - m)! := by
      rw [prod_Ico_eq_prod_range, ← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
      refine prod_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      simp only [hook, rowLen_zero, colLen_ge h (Nat.le_add_right m k) (by omega)]
      omega
    have e3 : ∏ j ∈ range m, hook (twoRow n m h) (1, j) = m ! := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
      refine prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [hook, rowLen_one, colLen_lt h hj]
      omega
    rw [e1, e2, e3]
  · intro a _ b _ e; simpa using e
  · intro a _ b _ e; simpa using e
  · rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
    obtain ⟨_, _, e⟩ := mem_image.mp hx2
    simp at e

/-- **Standard tableaux of two-row shape** (the ballot numbers): the shape `(n, m)` with `m ≤ n`
has `(n + m)! (n − m + 1) / ((n + 1)! m!)` standard Young tableaux. -/
theorem numSYT_twoRow (h : m ≤ n) :
    numSYT (twoRow n m h) * (n + 1)! * m ! = (n + m)! * (n - m + 1) := by
  have H := hook_length_formula (twoRow n m h)
  rw [prod_hook, card_twoRow] at H
  have F := Nat.factorial_mul_descFactorial (n := n + 1) (k := m) (by omega)
  rw [← F, show n + 1 - m = (n - m) + 1 by omega, Nat.factorial_succ, ← H]
  ring

/-- **Catalan numbers**: the shape `(n, n)` has `catalan n` standard Young tableaux. -/
theorem numSYT_twoRow_self (n : ℕ) : numSYT (twoRow n n le_rfl) = catalan n := by
  have H := numSYT_twoRow (n := n) (m := n) le_rfl
  rw [Nat.sub_self, zero_add, mul_one] at H
  have C := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom] at C
  have hpos : 0 < (n + 1)! * n ! := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← mul_assoc, H, show n + n = 2 * n by ring, ← C, Nat.factorial_succ]
  ring

/-- Example: the shape `(4, 2)` has `6! · 3 / (5! · 2!) = 9` standard Young tableaux. -/
theorem four_two_example : numSYT (twoRow 4 2 (by decide)) = 9 := by
  have H := numSYT_twoRow (n := 4) (m := 2) (by decide)
  simp only [Nat.factorial, Nat.succ_eq_add_one] at H
  omega

/-- Example: the shape `(3, 3)` has `catalan 3 = 5` standard Young tableaux. -/
theorem three_three_example : numSYT (twoRow 3 3 le_rfl) = 5 := by
  rw [numSYT_twoRow_self, catalan_three]

/-- Control: a single row (`m = 0`) has exactly one standard Young tableau. -/
theorem one_row_control (n : ℕ) : numSYT (twoRow n 0 (Nat.zero_le n)) = 1 := by
  have H := numSYT_twoRow (n := n) (m := 0) (Nat.zero_le n)
  rw [Nat.factorial_zero, mul_one, Nat.sub_zero, add_zero, Nat.factorial_succ] at H
  have hpos : 0 < (n + 1) * n ! := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [H]; ring)

end GraphClassics.TwoRowTableaux
