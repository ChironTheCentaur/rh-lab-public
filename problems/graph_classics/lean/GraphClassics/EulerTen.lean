import GraphClassics.MOLS
import Mathlib.Data.Fin.VecNotation

/-!
# Euler's officer conjecture fails at order 10

Euler (1782) conjectured that there is no pair of orthogonal Latin squares of order `n` when
`n ≡ 2 (mod 4)`. It is true for `n = 2` and `n = 6` (Tarry 1900) but false for every larger such
order (Bose, Shrikhande and Parker 1959). This file proves the first counterexample, `n = 10`, by
exhibiting two orthogonal Latin squares and having the kernel check them.

* `GraphClassics.EulerTen.isLatin_L`, `GraphClassics.EulerTen.isLatin_M`: both squares are Latin
  (`GraphClassics.MOLS.IsLatin`).
* `GraphClassics.EulerTen.orthogonal_L_M`: they are orthogonal (`GraphClassics.MOLS.Orthogonal`).
* `GraphClassics.EulerTen.not_euler_conjecture`: Euler's conjecture is false.
* `GraphClassics.EulerTen.order_two_control`: the conjecture does hold at `n = 2`.

The squares were found by a search script (a random Latin square of order 10 whose 816
transversals contain 10 disjoint ones) and are checked here by `decide`, not by the script.
Order 6 (Tarry) is not proved here.
-/

namespace GraphClassics.EulerTen

open GraphClassics.MOLS

/-- A Latin square of order 10. -/
def L : Fin 10 → Fin 10 → Fin 10 :=
  ![![5, 8, 9, 3, 0, 4, 1, 6, 2, 7],
    ![8, 5, 4, 9, 6, 7, 2, 3, 1, 0],
    ![2, 1, 5, 7, 8, 3, 6, 9, 0, 4],
    ![4, 2, 8, 1, 3, 5, 7, 0, 6, 9],
    ![0, 4, 1, 5, 9, 6, 3, 7, 8, 2],
    ![6, 9, 7, 4, 2, 8, 0, 1, 5, 3],
    ![9, 0, 3, 6, 4, 1, 8, 2, 7, 5],
    ![7, 6, 2, 8, 5, 0, 9, 4, 3, 1],
    ![1, 3, 0, 2, 7, 9, 5, 8, 4, 6],
    ![3, 7, 6, 0, 1, 2, 4, 5, 9, 8]]

/-- An orthogonal mate of `L`. -/
def M : Fin 10 → Fin 10 → Fin 10 :=
  ![![5, 6, 2, 1, 7, 4, 8, 3, 9, 0],
    ![0, 3, 6, 4, 8, 9, 1, 2, 7, 5],
    ![3, 5, 1, 8, 4, 7, 9, 0, 6, 2],
    ![8, 4, 7, 0, 5, 6, 3, 9, 2, 1],
    ![2, 1, 9, 7, 3, 5, 0, 4, 8, 6],
    ![1, 7, 5, 9, 2, 3, 4, 6, 0, 8],
    ![9, 8, 3, 6, 0, 2, 5, 7, 1, 4],
    ![7, 0, 8, 2, 9, 1, 6, 5, 4, 3],
    ![4, 9, 0, 5, 6, 8, 2, 1, 3, 7],
    ![6, 2, 4, 3, 1, 0, 7, 8, 5, 9]]

theorem isLatin_L : IsLatin L := by
  unfold IsLatin
  decide

theorem isLatin_M : IsLatin M := by
  unfold IsLatin
  decide

theorem orthogonal_L_M : Orthogonal L M := by
  unfold Orthogonal
  decide

/-- **Euler's officer conjecture is false** (Bose–Shrikhande–Parker 1959): there are orthogonal
Latin squares of order `10 ≡ 2 (mod 4)`. -/
theorem not_euler_conjecture : ¬ ∀ n : ℕ, n % 4 = 2 →
    ¬ ∃ L M : Fin n → Fin n → Fin n, IsLatin L ∧ IsLatin M ∧ Orthogonal L M :=
  fun h => h 10 rfl ⟨L, M, isLatin_L, isLatin_M, orthogonal_L_M⟩

/-- Control: at order 2 there is no orthogonal pair (the conjecture's first case holds). -/
theorem order_two_control : ¬ ∃ L M : Fin 2 → Fin 2 → Fin 2, IsLatin L ∧ IsLatin M ∧ Orthogonal L M := by
  unfold IsLatin Orthogonal
  decide

/-- Control: `L` is not orthogonal to itself. -/
theorem self_control : ¬ Orthogonal L L := by
  unfold Orthogonal
  decide

end GraphClassics.EulerTen
