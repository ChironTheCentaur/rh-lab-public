import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Sperner's lemma for the standard triangulation of a triangle

Subdivide a triangle into `n²` small triangles by the lines parallel to its sides, and label each
grid point with one of `0, 1, 2` so that no point of the side opposite corner `c` gets label `c`
(Sperner's boundary condition). Then an odd number of small triangles carry all three labels
(Sperner 1928). In particular there is one.

Grid points are `(i, j)` with `i + j ≤ n`. The "up" triangle at `(i, j)`, for `i + j < n`, has
corners `(i, j)`, `(i + 1, j)`, `(i, j + 1)`; the "down" triangle at `(i, j)`, for
`i + j + 1 < n`, has corners `(i + 1, j)`, `(i, j + 1)`, `(i + 1, j + 1)`. The three sides are
`i = 0`, `j = 0` and `i + j = n`, opposite the corners labelled `0`, `1`, `2`.

* `GraphClassics.SpernerLemma.rainbow_eq`: in `ZMod 2`, a triangle is fully labelled iff an odd
  number of its edges are `{1, 2}`-edges ("doors").
* `GraphClassics.SpernerLemma.sum_eq_boundary`: the number of fully labelled triangles is
  congruent mod 2 to the number of doors on the side `i = 0`, using only the conditions on the
  sides `j = 0` and `i + j = n`.
* `GraphClassics.SpernerLemma.boundary_eq_one`: there is an odd number of doors on the side
  `i = 0` (Sperner's lemma in one dimension).
* `GraphClassics.SpernerLemma.sperner`: the number of fully labelled triangles is odd.
* `GraphClassics.SpernerLemma.exists_rainbow`: some small triangle is fully labelled.
* `GraphClassics.SpernerLemma.three_example`, `boundary_control`, `side_control`: a labelling
  of the size-3 grid with three fully labelled triangles; a constant labelling, and one meeting
  the condition on two sides only, each with none.

Only this triangulation is treated; Sperner's lemma for arbitrary triangulations of a simplex,
higher dimensions, and the Brouwer fixed-point theorem are not proved here.
-/

open Finset

namespace GraphClassics.SpernerLemma

/-- Three labels are pairwise distinct. -/
def Rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c

instance (a b c : Fin 3) : Decidable (Rainbow a b c) := by unfold Rainbow; infer_instance

/-- A door: an edge labelled `{1, 2}`. -/
def door (a b : Fin 3) : ZMod 2 := if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0

theorem rainbow_eq (a b c : Fin 3) :
    (if Rainbow a b c then 1 else 0 : ZMod 2) = door a b + door b c + door a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Index sets of the up and down triangles. -/
def up (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter fun p => p.1 + p.2 < n
def down (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter fun p => p.1 + p.2 + 1 < n

/-- Fully labelled up and down triangles. -/
def RainbowUp (L : ℕ → ℕ → Fin 3) (p : ℕ × ℕ) : Prop :=
  Rainbow (L p.1 p.2) (L (p.1 + 1) p.2) (L p.1 (p.2 + 1))
def RainbowDown (L : ℕ → ℕ → Fin 3) (p : ℕ × ℕ) : Prop :=
  Rainbow (L (p.1 + 1) p.2) (L p.1 (p.2 + 1)) (L (p.1 + 1) (p.2 + 1))

instance (L : ℕ → ℕ → Fin 3) : DecidablePred (RainbowUp L) := fun _ => by
  unfold RainbowUp; infer_instance
instance (L : ℕ → ℕ → Fin 3) : DecidablePred (RainbowDown L) := fun _ => by
  unfold RainbowDown; infer_instance

theorem two_eq_zero : (2 : ZMod 2) = 0 := by decide

/-- Telescoping in characteristic 2. -/
theorem tele (g : ℕ → ZMod 2) (n : ℕ) : ∑ i ∈ range n, (g i + g (i + 1)) = g 0 + g n := by
  induction n with
  | zero => simp only [sum_range_zero]; linear_combination (-g 0) * two_eq_zero
  | succ n ih => rw [sum_range_succ, ih]; linear_combination g n * two_eq_zero

theorem sum_filter_lt (n : ℕ) (k : ℕ) (f : ℕ × ℕ → ZMod 2) :
    ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 + k < n), f p
      = ∑ i ∈ range n, ∑ j ∈ range (n - i - k), f (i, j) := by
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  congr 1
  ext j; simp only [mem_filter, mem_range]; omega

variable (n : ℕ) (L : ℕ → ℕ → Fin 3)

/-- **Door counting.** Mod 2, the fully labelled triangles number as many as the doors on the
side `i = 0`. -/
theorem sum_eq_boundary (hB : ∀ i ≤ n, L i 0 ≠ 1) (hC : ∀ i ≤ n, L i (n - i) ≠ 2) :
    (#((up n).filter (RainbowUp L)) + #((down n).filter (RainbowDown L)) : ZMod 2)
      = ∑ j ∈ range n, door (L 0 j) (L 0 (j + 1)) := by
  have hdoor : ∀ a b : Fin 3, (a ≠ 2 ∧ b ≠ 2) ∨ (a ≠ 1 ∧ b ≠ 1) → door a b = 0 := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [door]
  set V : ℕ → ZMod 2 := fun i => ∑ j ∈ range (n - i), door (L i j) (L i (j + 1))
  have hrow : ∀ i ∈ range n,
      ∑ j ∈ range (n - i), (if RainbowUp L (i, j) then 1 else 0 : ZMod 2)
        + ∑ j ∈ range (n - i - 1), (if RainbowDown L (i, j) then 1 else 0 : ZMod 2)
        = V i + V (i + 1) := by
    intro i hi
    have hi : i < n := mem_range.mp hi
    obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    have hm' : n - (i + 1) = m := by omega
    simp only [V, hm', hm, Nat.add_sub_cancel, RainbowUp, RainbowDown, rainbow_eq,
      sum_add_distrib]
    have h0 : door (L i 0) (L (i + 1) 0) = 0 :=
      hdoor _ _ (Or.inr ⟨hB i (by omega), hB (i + 1) (by omega)⟩)
    have hd : door (L (i + 1) m) (L i (m + 1)) = 0 := by
      refine hdoor _ _ (Or.inl ⟨?_, ?_⟩)
      · have := hC (i + 1) (by omega); rwa [hm'] at this
      · have := hC i (by omega); rwa [hm] at this
    rw [sum_range_succ' (fun j => door (L i j) (L (i + 1) j)), h0,
      sum_range_succ (fun j => door (L (i + 1) j) (L i (j + 1))), hd]
    linear_combination (∑ j ∈ range m, door (L i (j + 1)) (L (i + 1) (j + 1))
      + ∑ j ∈ range m, door (L (i + 1) j) (L i (j + 1))) * two_eq_zero
  have hV : V n = 0 := by simp [V]
  have hu := sum_filter_lt n 0 fun p => if RainbowUp L p then 1 else 0
  simp only [add_zero, Nat.sub_zero] at hu
  rw [natCast_card_filter, natCast_card_filter, up, down, hu, sum_filter_lt,
    ← sum_add_distrib, sum_congr rfl hrow, tele, hV, add_zero]
  simp only [V, Nat.sub_zero]

/-- **Sperner's lemma in one dimension.** A `{1, 2}`-labelled path from label `2` to label `1`
has an odd number of `{1, 2}`-edges. -/
theorem boundary_eq_one (hA : ∀ j ≤ n, L 0 j ≠ 0) (h0 : L 0 0 = 2) (hn : L 0 n = 1) :
    ∑ j ∈ range n, door (L 0 j) (L 0 (j + 1)) = 1 := by
  set g : ℕ → ZMod 2 := fun j => if L 0 j = 1 then 1 else 0
  have h : ∀ j ∈ range n, door (L 0 j) (L 0 (j + 1)) = g j + g (j + 1) := by
    intro j hj
    have hj := mem_range.mp hj
    have ha := hA j (by omega); have hb := hA (j + 1) (by omega)
    simp only [g]
    generalize L 0 j = a at ha; generalize L 0 (j + 1) = b at hb
    fin_cases a <;> fin_cases b <;> simp_all [door] <;> decide
  rw [sum_congr rfl h, tele]
  simp [g, h0, hn]

/-- **Sperner's lemma (1928)** for the standard triangulation: under the boundary condition, the
number of fully labelled small triangles is odd. -/
theorem sperner (hA : ∀ j ≤ n, L 0 j ≠ 0) (hB : ∀ i ≤ n, L i 0 ≠ 1)
    (hC : ∀ i ≤ n, L i (n - i) ≠ 2) :
    Odd (#((up n).filter (RainbowUp L)) + #((down n).filter (RainbowDown L))) := by
  have h0 : L 0 0 = 2 := by
    have a := hA 0 (Nat.zero_le _); have b := hB 0 (Nat.zero_le _)
    generalize L 0 0 = x at a b; fin_cases x <;> simp_all
  have hn : L 0 n = 1 := by
    have a := hA n le_rfl; have c := hC 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at c
    generalize L 0 n = x at a c; fin_cases x <;> simp_all
  rw [← ZMod.natCast_eq_one_iff_odd, ← boundary_eq_one n L hA h0 hn, ← sum_eq_boundary n L hB hC]
  push_cast; rfl

/-- In particular some small triangle is fully labelled. -/
theorem exists_rainbow (hA : ∀ j ≤ n, L 0 j ≠ 0) (hB : ∀ i ≤ n, L i 0 ≠ 1)
    (hC : ∀ i ≤ n, L i (n - i) ≠ 2) :
    (∃ p ∈ up n, RainbowUp L p) ∨ ∃ p ∈ down n, RainbowDown L p := by
  by_contra h
  simp only [not_or, not_exists, not_and] at h
  have e1 : (up n).filter (RainbowUp L) = ∅ := filter_eq_empty_iff.mpr fun p hp => h.1 p hp
  have e2 : (down n).filter (RainbowDown L) = ∅ := filter_eq_empty_iff.mpr fun p hp => h.2 p hp
  have := sperner n L hA hB hC
  rw [e1, e2] at this
  simp at this

/-- Example: a Sperner labelling of the size-3 grid with three fully labelled triangles, so
"odd" cannot be strengthened to "exactly one". -/
def L3 : ℕ → ℕ → Fin 3 := fun i j =>
  if i = 0 ∨ i = 2 then (if j = 0 then 2 else 1) else 0

theorem three_example :
    (∀ j ≤ 3, L3 0 j ≠ 0) ∧ (∀ i ≤ 3, L3 i 0 ≠ 1) ∧ (∀ i ≤ 3, L3 i (3 - i) ≠ 2) ∧
    #((up 3).filter (RainbowUp L3)) + #((down 3).filter (RainbowDown L3)) = 3 := by
  decide +kernel

/-- Control: without the boundary condition there may be no fully labelled triangle; the
constant labelling `0` breaks the condition on the side `i = 0` and has none. -/
theorem boundary_control :
    ¬ (∀ j ≤ 2, (fun _ _ => (0 : Fin 3)) 0 j ≠ 0) ∧
    #((up 2).filter (RainbowUp fun _ _ => 0)) + #((down 2).filter (RainbowDown fun _ _ => 0)) = 0 := by
  decide +kernel

/-- Control: the conditions on two sides do not suffice. `L i j = if j = 0 then 2 else 1` meets
the conditions on `i = 0` and `j = 0`, breaks the one on `i + j = 2`, and has no fully labelled
triangle. -/
theorem side_control :
    (∀ j ≤ 2, (fun _ j => if j = 0 then (2 : Fin 3) else 1) 0 j ≠ 0) ∧
    (∀ i ≤ 2, (fun _ j => if j = 0 then (2 : Fin 3) else 1) i 0 ≠ 1) ∧
    ¬ (∀ i ≤ 2, (fun _ j => if j = 0 then (2 : Fin 3) else 1) i (2 - i) ≠ 2) ∧
    #((up 2).filter (RainbowUp fun _ j => if j = 0 then 2 else 1))
      + #((down 2).filter (RainbowDown fun _ j => if j = 0 then 2 else 1)) = 0 := by
  decide +kernel

end GraphClassics.SpernerLemma
