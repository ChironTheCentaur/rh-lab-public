import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Bouton's theorem on Nim

In Nim, a position is a list of heap sizes and a move lowers one heap. Under normal play (the
player unable to move loses), the positions from which the player to move loses (P-positions) are
exactly those whose nim-sum, the bitwise XOR of the heap sizes, is `0` (Bouton 1901).

P-positions are characterised without reference to strategies: a predicate `P` on positions is
the set of P-positions when `P l ↔ ∀ l', Move l l' → ¬ P l'` for all `l`. Moves lower the total,
so exactly one such predicate exists, and Bouton's theorem says it is `nimSum l = 0`.

* `GraphClassics.Bouton.nimSum_set`: changing heap `i` from `h` to `m` XORs the nim-sum with
  `h ^^^ m`.
* `GraphClassics.Bouton.move_of_zero`: from nim-sum `0` every move leads to nonzero nim-sum.
* `GraphClassics.Bouton.exists_move_to_zero`: from nonzero nim-sum some move leads to nim-sum `0`
  (lower a heap with a `1` at the leading bit of the nim-sum).
* `GraphClassics.Bouton.bouton`: `nimSum l = 0 ↔ ∀ l', Move l l' → nimSum l' ≠ 0`.
* `GraphClassics.Bouton.kernel_unique`, `isP_iff`: any predicate with the P-position property is
  `nimSum = 0`.
* `GraphClassics.Bouton.example_move`, `parity_control`: from heaps `3, 4, 5` the winning move is
  to `1, 4, 5`; and "total is even" is not the P-position set (`[2]` has a move to `[0]`).
-/

namespace GraphClassics.Bouton

/-- The nim-sum of the heaps. -/
def nimSum (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

/-- A move lowers one heap. -/
def Move (l l' : List ℕ) : Prop := ∃ i, ∃ hi : i < l.length, ∃ m < l[i], l' = l.set i m

theorem nimSum_set : ∀ (l : List ℕ) (i m : ℕ) (hi : i < l.length),
    nimSum (l.set i m) = nimSum l ^^^ l[i] ^^^ m
  | [], _, _, hi => absurd hi (by simp)
  | h :: l, 0, m, _ => by
    simp only [nimSum, List.set_cons_zero, List.foldr_cons, List.getElem_cons_zero]
    rw [Nat.xor_comm h, Nat.xor_assoc, Nat.xor_assoc, ← Nat.xor_assoc h h m, Nat.xor_self,
      Nat.zero_xor, Nat.xor_comm]
  | h :: l, i + 1, m, hi => by
    have ih := nimSum_set l i m (by simpa using hi)
    simp only [nimSum] at ih ⊢
    simp only [List.set_cons_succ, List.foldr_cons, List.getElem_cons_succ, ih, Nat.xor_assoc]

theorem sum_set_lt : ∀ (l : List ℕ) (i m : ℕ) (hi : i < l.length), m < l[i] →
    (l.set i m).sum < l.sum
  | [], _, _, hi, _ => absurd hi (by simp)
  | h :: l, 0, m, _, hm => by simp only [List.set_cons_zero, List.sum_cons]; simp at hm; omega
  | h :: l, i + 1, m, hi, hm => by
    simp only [List.set_cons_succ, List.sum_cons]
    have := sum_set_lt l i m (by simpa using hi) (by simpa using hm)
    omega

theorem move_sum_lt {l l' : List ℕ} (h : Move l l') : l'.sum < l.sum := by
  obtain ⟨i, hi, m, hm, rfl⟩ := h
  exact sum_set_lt l i m hi hm

/-- From nim-sum `0` every move gives a nonzero nim-sum. -/
theorem move_of_zero {l l' : List ℕ} (h0 : nimSum l = 0) (h : Move l l') : nimSum l' ≠ 0 := by
  obtain ⟨i, hi, m, hm, rfl⟩ := h
  rw [nimSum_set l i m hi, h0, Nat.zero_xor]
  intro e
  have : l[i] = m := by
    have := congrArg (· ^^^ m) e
    simpa [Nat.xor_assoc] using this
  omega

theorem testBit_nimSum (l : List ℕ) (k : ℕ) (h : ∀ x ∈ l, x.testBit k = false) :
    (nimSum l).testBit k = false := by
  induction l with
  | nil => simp [nimSum]
  | cons x l ih =>
    simp only [nimSum, List.foldr_cons, Nat.testBit_xor] at ih ⊢
    rw [h x (by simp), ih fun y hy => h y (by simp [hy])]; rfl

/-- From nonzero nim-sum some move reaches nim-sum `0`. -/
theorem exists_move_to_zero {l : List ℕ} (h : nimSum l ≠ 0) :
    ∃ l', Move l l' ∧ nimSum l' = 0 := by
  set X := nimSum l
  set k := X.log2
  have hk : X.testBit k = true := Nat.testBit_log2 h
  have hhi : ∀ j, k < j → X.testBit j = false := fun j hj =>
    Nat.testBit_eq_false_of_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨x, hx, hxk⟩ : ∃ x ∈ l, x.testBit k = true := by
    by_contra hc
    simp only [not_exists, not_and, Bool.not_eq_true] at hc
    rw [testBit_nimSum l k hc] at hk; exact absurd hk (by simp)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨l.set i (l[i] ^^^ X), ⟨i, hi, l[i] ^^^ X, ?_, rfl⟩, ?_⟩
  · refine Nat.lt_of_testBit k (by simp [Nat.testBit_xor, hxk, hk]) hxk fun j hj => ?_
    simp [Nat.testBit_xor, hhi j hj]
  · rw [nimSum_set l i _ hi, Nat.xor_assoc, ← Nat.xor_assoc l[i], Nat.xor_self, Nat.zero_xor,
      Nat.xor_self]

/-- **Bouton (1901).** A Nim position has nim-sum `0` exactly when every move leads to a
position with nonzero nim-sum. -/
theorem bouton (l : List ℕ) : nimSum l = 0 ↔ ∀ l', Move l l' → nimSum l' ≠ 0 := by
  refine ⟨fun h l' hm => move_of_zero h hm, fun h => ?_⟩
  by_contra hne
  obtain ⟨l', hm, h0⟩ := exists_move_to_zero hne
  exact h l' hm h0

/-- Any predicate with the P-position property is `nimSum = 0`. -/
theorem kernel_unique (P : List ℕ → Prop) (hP : ∀ l, P l ↔ ∀ l', Move l l' → ¬ P l') (l : List ℕ) :
    P l ↔ nimSum l = 0 := by
  induction h : l.sum using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    have step : ∀ l', Move l l' → (P l' ↔ nimSum l' = 0) := fun l' hm =>
      ih _ (h ▸ move_sum_lt hm) l' rfl
    rw [hP, bouton]
    exact forall_congr' fun l' => forall_congr' fun hm => by rw [step l' hm]

/-- The P-positions, defined by the property, are those of nim-sum `0`. -/
theorem isP_iff (P : List ℕ → Prop) (hP : ∀ l, P l ↔ ∀ l', Move l l' → ¬ P l') :
    ∀ l, P l ↔ nimSum l = 0 := kernel_unique P hP

/-- Example: from `3, 4, 5` (nim-sum `2`) the move to `1, 4, 5` reaches nim-sum `0`. -/
theorem example_move : nimSum [3, 4, 5] = 2 ∧ Move [3, 4, 5] [1, 4, 5] ∧ nimSum [1, 4, 5] = 0 :=
  ⟨by decide, ⟨0, by decide, 1, by decide, rfl⟩, by decide⟩

/-- Control: "the total is even" is not the P-position set: `[2]` has even total but the move
to `[0]` wins. -/
theorem parity_control : [2].sum % 2 = 0 ∧ Move [2] [0] ∧ nimSum [2] ≠ 0 ∧ nimSum [0] = 0 :=
  ⟨by decide, ⟨0, by decide, 0, by decide, rfl⟩, by decide, by decide⟩

end GraphClassics.Bouton
