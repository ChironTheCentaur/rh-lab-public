import GraphClassics.ChenFoxLyndon
import Mathlib.Data.List.Rotate

/-!
# Lyndon words by rotations

A nonempty word is Lyndon (smaller than each proper nonempty suffix) exactly when it is strictly
smaller than each of its nontrivial rotations (Lyndon 1954). In particular a Lyndon word is
primitive (it equals none of its nontrivial rotations, so it is not a proper power) and
unbordered.

* `GraphClassics.LyndonRotation.le_of_append_lt`: for words `a, b` of equal length,
  `a ++ c < b ++ d` forces `a ≤ b`.
* `GraphClassics.LyndonRotation.lt_rotate`: a Lyndon word is smaller than its nontrivial
  rotations.
* `GraphClassics.LyndonRotation.isLyndon_of_lt_rotate`: the converse.
* `GraphClassics.LyndonRotation.isLyndon_iff_lt_rotate`: the equivalence.
* `GraphClassics.LyndonRotation.rotate_ne`, `unbordered`: Lyndon words are primitive and
  unbordered.
* `GraphClassics.LyndonRotation.example_rotations`, `power_control`: `0011` is Lyndon; `0101`
  equals its rotation by `2`, so it is not.
-/

namespace GraphClassics.LyndonRotation

open GraphClassics.ChenFoxLyndon

variable {α : Type*} [LinearOrder α]

theorem le_of_append_lt {a b c d : List α} (hl : a.length = b.length) (h : a ++ c < b ++ d) :
    a ≤ b := by
  by_contra hba
  have hba := lt_of_not_ge hba
  rcases lt_cases b a hba with ⟨t, ht, rfl⟩ | hr
  · rw [List.length_append] at hl; exact ht (List.length_eq_zero_iff.mp (by omega))
  · exact lt_asymm h (hr d c)

/-- A Lyndon word is smaller than each nontrivial rotation. -/
theorem lt_rotate {w : List α} (hw : IsLyndon w) {k : ℕ} (hk0 : 0 < k) (hk : k < w.length) :
    w < w.rotate k := by
  rw [List.rotate_eq_drop_append_take hk.le]
  set v := w.drop k
  have hv0 : v ≠ [] := by simp [v]; omega
  have hvw : v ≠ w := fun e => by
    have := congrArg List.length e; simp [v] at this; omega
  have hlt : w < v := hw.2 v ((List.mem_tails _ _).mpr (List.drop_suffix k w)) hv0 hvw
  rcases lt_cases w v hlt with ⟨t, ht, he⟩ | hr
  · have := congrArg List.length he; simp [v] at this; omega
  · simpa using hr [] (w.take k)

/-- A word smaller than each nontrivial rotation is Lyndon. -/
theorem isLyndon_of_lt_rotate {w : List α} (hw : w ≠ [])
    (h : ∀ k, 0 < k → k < w.length → w < w.rotate k) : IsLyndon w := by
  refine ⟨hw, fun v hv hv0 hvw => ?_⟩
  obtain ⟨u, rfl⟩ := (List.mem_tails _ _).mp hv
  have hu0 : u ≠ [] := by rintro rfl; exact hvw rfl
  have hk0 : 0 < u.length := List.length_pos_iff.mpr hu0
  have hk : u.length < (u ++ v).length := by simp [List.length_pos_iff.mpr hv0]
  have hrot := h u.length hk0 hk
  rw [List.rotate_eq_drop_append_take hk.le, List.drop_left, List.take_left] at hrot
  -- `u ++ v < v ++ u`
  rcases lt_trichotomy (u ++ v) v with hlt | heq | hgt
  · exact hlt
  · exact absurd (congrArg List.length heq) (by simp; omega)
  · exfalso
    rcases lt_cases v (u ++ v) hgt with ⟨x, hx, hxe⟩ | hr
    · -- `v` is a border: `u ++ v = v ++ x`
      have hxu : x < u := by rw [hxe] at hrot; exact (cancel_lt v x u).mp hrot
      have hlx : x.length = u.length := by
        have := congrArg List.length hxe; simp at this; omega
      have hk' : v.length < (u ++ v).length := by simp [List.length_pos_iff.mpr hu0]
      have hrot' := h v.length (List.length_pos_iff.mpr hv0) hk'
      rw [hxe, List.rotate_eq_drop_append_take (by simp), List.drop_left, List.take_left,
        ← hxe] at hrot'
      have hux : u ≤ x := le_of_append_lt (hlx.symm) hrot'
      exact absurd (lt_of_le_of_lt hux hxu) (lt_irrefl _)
    · have := hr u []
      simp only [List.append_nil] at this
      exact lt_asymm hrot this

/-- **Lyndon (1954).** Lyndon words are exactly the nonempty words smaller than all their
nontrivial rotations. -/
theorem isLyndon_iff_lt_rotate (w : List α) :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < w.rotate k :=
  ⟨fun h => ⟨h.1, fun _ hk0 hk => lt_rotate h hk0 hk⟩,
    fun ⟨hw, h⟩ => isLyndon_of_lt_rotate hw h⟩

/-- Lyndon words are primitive: no nontrivial rotation fixes them. -/
theorem rotate_ne {w : List α} (hw : IsLyndon w) {k : ℕ} (hk0 : 0 < k) (hk : k < w.length) :
    w.rotate k ≠ w := fun e => by
  have := lt_rotate hw hk0 hk; rw [e] at this; exact lt_irrefl w this

/-- Lyndon words are unbordered: no nonempty proper prefix is also a suffix. -/
theorem unbordered {w : List α} (hw : IsLyndon w) {v : List α} (hv0 : v ≠ []) (hvw : v ≠ w)
    (hpre : v <+: w) (hsuf : v <:+ w) : False := by
  have hlt := hw.2 v ((List.mem_tails _ _).mpr hsuf) hv0 hvw
  obtain ⟨t, rfl⟩ := hpre
  have ht : t ≠ [] := by rintro rfl; simp at hvw
  exact lt_asymm hlt (lt_append ht)

/-- Example: `0011` is smaller than its rotations `0110, 1100, 1001`, so it is Lyndon. -/
theorem example_rotations : IsLyndon ([0, 0, 1, 1] : List ℕ) ∧
    ([0, 0, 1, 1] : List ℕ) < [0, 1, 1, 0] ∧ ([0, 0, 1, 1] : List ℕ) < [1, 0, 0, 1] := by decide

/-- Control: `0101` equals its rotation by `2`, and is not Lyndon. -/
theorem power_control : ([0, 1, 0, 1] : List ℕ).rotate 2 = [0, 1, 0, 1] ∧
    ¬ IsLyndon ([0, 1, 0, 1] : List ℕ) := by decide

end GraphClassics.LyndonRotation
