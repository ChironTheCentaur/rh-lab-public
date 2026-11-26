import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Bounds.Basic

/-!
# The van der Waerden number `W(3, 2) = 9` and the Schur number `S(2) = 4`

* `GraphClassics.SmallVdW.isLeast_vdW`: every 2-colouring of `{0, …, 8}` has a monochromatic
  3-term arithmetic progression, and `{0, …, 7}` has a 2-colouring without one (`RRBBRRBB`). So
  the van der Waerden number `W(3, 2)` is `9` (Chvátal 1970).
* `GraphClassics.SmallVdW.isLeast_schur`: every 2-colouring of `{1, …, 5}` has a monochromatic
  solution of `x + y = z`, and `{1, …, 4}` has a 2-colouring without one (`1, 4 | 2, 3`). So the
  Schur number `S(2)` is `4` (the largest `n` admitting such a colouring of `{1, …, n}`).

## Proof

Both upper bounds check all `2⁹` (resp. `2⁶`) colourings by `decide`; the lower bounds check the
one colouring.
-/

namespace GraphClassics.SmallVdW

set_option maxRecDepth 100000 in
/-- Every 2-colouring of `Fin 9` has a monochromatic 3-term progression (by `decide`). -/
lemma fin_nine : ∀ c : Fin 9 → Bool, ∃ a : Fin 9, ∃ d : Fin 9, 0 < d.val ∧
    a.val + 2 * d.val < 9 ∧ c a = c ⟨(a.val + d.val) % 9, Nat.mod_lt _ (by decide)⟩ ∧
    c a = c ⟨(a.val + 2 * d.val) % 9, Nat.mod_lt _ (by decide)⟩ := by
  decide

/-- `N` forces a monochromatic 3-term progression: every 2-colouring of `{0, …, N - 1}` has one. -/
def VdW3 (N : ℕ) : Prop :=
  ∀ c : ℕ → Bool, ∃ a d, 0 < d ∧ a + 2 * d < N ∧ c a = c (a + d) ∧ c a = c (a + 2 * d)

/-- `RRBBRRBB…`: no monochromatic 3-term progression inside `{0, …, 7}`. -/
lemma rrbb : ∀ a < 8, ∀ d < 8, 0 < d → a + 2 * d < 8 →
    ¬ (decide (a % 4 < 2) = decide ((a + d) % 4 < 2) ∧
      decide (a % 4 < 2) = decide ((a + 2 * d) % 4 < 2)) := by
  decide

/-- **van der Waerden number `W(3, 2) = 9`**: `9` is the least `N` such that every 2-colouring of
`{0, …, N - 1}` has a monochromatic 3-term arithmetic progression. -/
theorem isLeast_vdW : IsLeast {N | VdW3 N} 9 := by
  constructor
  · intro c
    obtain ⟨a, d, hd, had, h1, h2⟩ := fin_nine fun i => c i.val
    refine ⟨a.val, d.val, hd, had, ?_, ?_⟩
    · simpa [Nat.mod_eq_of_lt (show a.val + d.val < 9 by omega)] using h1
    · simpa [Nat.mod_eq_of_lt had] using h2
  · intro N hN
    by_contra hlt
    obtain ⟨a, d, hd, had, h1, h2⟩ := hN fun i => decide (i % 4 < 2)
    have hN8 : a + 2 * d < 8 := by omega
    exact rrbb a (by omega) d (by omega) hd hN8 ⟨h1, h2⟩

set_option maxRecDepth 100000 in
/-- Every 2-colouring of `{1, …, 5}` has a monochromatic `x + y = z` (by `decide`). -/
lemma fin_six : ∀ c : Fin 6 → Bool, ∃ x : Fin 6, ∃ y : Fin 6, 1 ≤ x.val ∧ 1 ≤ y.val ∧
    x.val + y.val < 6 ∧ c x = c y ∧ c x = c ⟨(x.val + y.val) % 6, Nat.mod_lt _ (by decide)⟩ := by
  decide

/-- `N` forces a monochromatic Schur triple: every 2-colouring of `{1, …, N}` has `x, y, x + y`
of one colour. -/
def Schur2 (N : ℕ) : Prop :=
  ∀ c : ℕ → Bool, ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ N ∧ c x = c y ∧ c x = c (x + y)

set_option synthInstance.maxSize 1000 in
/-- `1, 4 | 2, 3`: no monochromatic `x + y = z` inside `{1, …, 4}`. -/
lemma schur_four : ∀ x < 5, ∀ y < 5, 0 < x → 0 < y → x + y < 5 →
    ¬ (decide (x % 3 = 1) = decide (y % 3 = 1) ∧
      decide (x % 3 = 1) = decide ((x + y) % 3 = 1)) := by
  decide

/-- **Schur number `S(2) = 4`**: `5` is the least `N` such that every 2-colouring of
`{1, …, N}` has a monochromatic solution of `x + y = z`. -/
theorem isLeast_schur : IsLeast {N | Schur2 N} 5 := by
  constructor
  · intro c
    obtain ⟨x, y, hx, hy, hxy, h1, h2⟩ := fin_six fun i => c i.val
    refine ⟨x.val, y.val, hx, hy, by omega, h1, ?_⟩
    simpa [Nat.mod_eq_of_lt hxy] using h2
  · intro N hN
    by_contra hlt
    obtain ⟨x, y, hx, hy, hxy, h1, h2⟩ := hN fun i => decide (i % 3 = 1)
    have h4 : x + y < 5 := by omega
    exact schur_four x (by omega) y (by omega) hx hy h4 ⟨h1, h2⟩

end GraphClassics.SmallVdW
