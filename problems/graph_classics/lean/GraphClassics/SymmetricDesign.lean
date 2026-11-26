import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Symmetric designs: the dual of a symmetric 2-design

A finite incidence structure (points `P`, blocks `B`, incidence `inc`) is a 2-`(v, k, λ)` design when
every block has `k` points and every two distinct points lie together in exactly `λ` blocks. It is
symmetric when it has as many blocks as points.

* `GraphClassics.SymmetricDesign.card_blks` (Fisher; the replication number): in a 2-design with
  `k ≥ 2`, every point lies in `r` blocks with `r (k − 1) = λ (v − 1)`, and in a symmetric design
  `r = k`;
* `GraphClassics.SymmetricDesign.card_inter_blocks` (Ryser 1950; Bose 1949): in a symmetric 2-design
  with `k ≥ 2`, every two distinct blocks meet in exactly `λ` points, so the dual structure (blocks as
  points) is again a symmetric 2-`(v, k, λ)` design (`dual`).

## Proof

Counting the pairs `(q, b)` with `q ≠ p` and `p, q ∈ b` gives `r_p (k − 1) = λ (v − 1)`, so `r_p` is
the same `r` for all `p`, and counting incidences gives `v r = b k = v k`. Fix a block `b₀` and let
`x_c = |b₀ ∩ c|` for the `v − 1` other blocks `c`. Counting incidences and ordered pairs of points
of `b₀` gives `∑ x_c = k (k − 1) = λ (v − 1)` and `∑ x_c² = k (k − 1) λ = λ² (v − 1)`, so
`∑ (x_c − λ)² = 0` (the variance argument), and every `x_c` equals `λ`.
-/

namespace GraphClassics.SymmetricDesign

open Finset

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
  (inc : P → B → Prop) [DecidableRel inc]

/-- The points of block `b`. -/
def pts (b : B) : Finset P := univ.filter fun p => inc p b

/-- The blocks through point `p`. -/
def blks (p : P) : Finset B := univ.filter fun b => inc p b

/-- The blocks through both `p` and `q`. -/
def blks2 (p q : P) : Finset B := univ.filter fun b => inc p b ∧ inc q b

variable {inc}

omit [DecidableEq P] [DecidableEq B] in
theorem sum_card_pts : ∑ b, #(pts inc b) = ∑ p, #(blks inc p) := by
  simp only [pts, blks, card_filter]
  exact sum_comm

omit [DecidableEq B] in
/-- **Replication**: `r_p (k − 1) = λ (v − 1)`. -/
theorem replication {k lam : ℕ} (hk : ∀ b, #(pts inc b) = k)
    (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam) (p : P) :
    #(blks inc p) * (k - 1) = lam * (Fintype.card P - 1) := by
  have h1 : ∑ q ∈ univ.erase p, #(blks2 inc p q) = lam * (Fintype.card P - 1) := by
    rw [sum_congr rfl (fun q hq => hl p q (ne_of_mem_erase hq).symm), sum_const,
      card_erase_of_mem (mem_univ p), card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ q ∈ univ.erase p, #(blks2 inc p q) =
      ∑ b ∈ blks inc p, #((univ.erase p).filter fun q => inc q b) := by
    simp only [blks2, card_filter]
    rw [sum_comm, blks, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hpb : inc p b
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpb h)]
      exact sum_congr rfl fun q _ => by simp [hpb]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpb)]
      exact sum_eq_zero fun q _ => by simp [hpb]
  have h3 : ∀ b ∈ blks inc p, #((univ.erase p).filter fun q => inc q b) = k - 1 := by
    intro b hb
    have hp : p ∈ pts inc b := by simpa [pts, blks] using hb
    rw [filter_erase, card_erase_of_mem (show p ∈ univ.filter fun q => inc q b from hp), ← hk b]
    rfl
  rw [← h1, h2, sum_congr rfl h3, sum_const, smul_eq_mul]

/-- **In a symmetric 2-design with `k ≥ 2`, every point lies in `k` blocks.** -/
theorem card_blks (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam) (p : P) :
    #(blks inc p) = k := by
  have heq : ∀ q, #(blks inc q) = #(blks inc p) := fun q =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1)
      ((replication hk hl q).trans (replication hk hl p).symm)
  have hsum := sum_card_pts (inc := inc)
  rw [sum_congr rfl (fun b _ => hk b), sum_congr rfl (fun q _ => heq q), sum_const, sum_const,
    card_univ, card_univ, smul_eq_mul, smul_eq_mul, ← hcard] at hsum
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨p⟩
  exact (Nat.eq_of_mul_eq_mul_left hpos hsum).symm

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem card_blks2_self (p : P) : blks2 inc p p = blks inc p := by
  ext b
  simp [blks2, blks]

/-- **Ryser's theorem**: in a symmetric 2-`(v, k, λ)` design with `k ≥ 2`, two distinct blocks meet
in exactly `λ` points. -/
theorem card_inter_blocks (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam) {b₀ c : B}
    (hbc : b₀ ≠ c) : #(univ.filter fun p => inc p b₀ ∧ inc p c) = lam := by
  classical
  have hr := card_blks hcard hk2 hk hl
  set E := univ.erase b₀ with hE
  -- `λ (v − 1) = k (k − 1)`
  obtain ⟨p₀, hp₀⟩ : (pts inc b₀).Nonempty := by
    rw [← card_pos, hk]
    omega
  have hrep := replication hk hl p₀
  rw [hr] at hrep
  have hv : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hEcard : (#E : ℤ) = Fintype.card B - 1 := by
    rw [hE, card_erase_of_mem (mem_univ _), card_univ]
    push_cast [Nat.cast_sub hv]
    ring
  have hrepZ : (lam : ℤ) * (Fintype.card B - 1) = k * (k - 1) := by
    have : ((k * (k - 1) : ℕ) : ℤ) = ((lam * (Fintype.card P - 1) : ℕ) : ℤ) := by
      exact_mod_cast hrep
    rw [← hcard]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨p₀⟩ : 1 ≤ Fintype.card P)] at this
    linarith
  -- the intersection sizes `x c`
  let x : B → ℤ := fun c => (#(univ.filter fun p => inc p b₀ ∧ inc p c) : ℤ)
  have hx : ∀ c, x c = ∑ p ∈ pts inc b₀, if inc p c then (1 : ℤ) else 0 := by
    intro c
    simp only [x, natCast_card_filter, pts, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : inc p b₀ <;> by_cases h2 : inc p c <;> simp [h1, h2]
  -- for points of `b₀`, the other blocks through `p` and `q`
  have hpair : ∀ p ∈ pts inc b₀, ∀ q ∈ pts inc b₀,
      (#(E.filter fun c => inc p c ∧ inc q c) : ℤ) = (if p = q then (k : ℤ) else lam) - 1 := by
    intro p hp q hq
    have hp' : inc p b₀ := (mem_filter.mp hp).2
    have hq' : inc q b₀ := (mem_filter.mp hq).2
    rw [hE, filter_erase, card_erase_of_mem (by simp [hp', hq'])]
    have hb2 : #(univ.filter fun c => inc p c ∧ inc q c) = if p = q then k else lam := by
      split_ifs with h
      · subst h
        have := card_blks2_self (inc := inc) p
        rw [blks2] at this
        rw [this, hr]
      · exact hl p q h
    have hpos : 1 ≤ #(univ.filter fun c => inc p c ∧ inc q c) := by
      rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, card_pos]
      exact ⟨b₀, by simp [hp', hq']⟩
    rw [Nat.cast_sub hpos, hb2]
    split_ifs <;> simp
  -- first moment
  have hS1 : ∑ c ∈ E, x c = k * (k - 1) := by
    simp_rw [hx]
    rw [sum_comm]
    have : ∀ p ∈ pts inc b₀, ∑ c ∈ E, (if inc p c then (1 : ℤ) else 0) = k - 1 := by
      intro p hp
      have := hpair p hp p hp
      simp only [and_self, ite_true] at this
      rw [← this, natCast_card_filter]
    rw [sum_congr rfl this, sum_const, hk, nsmul_eq_mul]
  -- second moment
  have hS2 : ∑ c ∈ E, x c * x c = k * (k - 1) * lam := by
    simp_rw [hx, sum_mul_sum]
    rw [sum_comm]
    have step : ∀ p ∈ pts inc b₀, ∑ c ∈ E, ∑ q ∈ pts inc b₀,
        (if inc p c then (1 : ℤ) else 0) * (if inc q c then 1 else 0) =
          ∑ q ∈ pts inc b₀, ((if p = q then (k : ℤ) else lam) - 1) := by
      intro p hp
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [← hpair p hp q hq, natCast_card_filter]
      refine sum_congr rfl fun c _ => ?_
      by_cases h1 : inc p c <;> by_cases h2 : inc q c <;> simp [h1, h2]
    rw [sum_congr rfl step]
    have : ∀ p ∈ pts inc b₀, ∑ q ∈ pts inc b₀, ((if p = q then (k : ℤ) else lam) - 1) =
        (k - 1) * lam := by
      intro p hp
      have e : ∀ q, ((if p = q then (k : ℤ) else lam) - 1) =
          (lam - 1) + (if p = q then (k : ℤ) - lam else 0) := by
        intro q; split_ifs <;> ring
      rw [sum_congr rfl fun q _ => e q, sum_add_distrib, sum_const, sum_ite_eq, ite_eq_left hp, hk,
        nsmul_eq_mul]
      ring
    rw [sum_congr rfl this, sum_const, hk, nsmul_eq_mul]
    ring
  -- the variance vanishes
  have hvar : ∑ c ∈ E, (x c - lam) ^ 2 = 0 := by
    have e : ∀ c, (x c - lam) ^ 2 = x c * x c - 2 * lam * x c + lam * lam := fun c => by ring
    rw [sum_congr rfl fun c _ => e c, sum_add_distrib, sum_sub_distrib, ← mul_sum, hS1, hS2,
      sum_const, nsmul_eq_mul, hEcard]
    linear_combination (lam : ℤ) * hrepZ
  have hzero := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (x c - lam)).mp hvar c
    (mem_erase.mpr ⟨hbc.symm, mem_univ c⟩)
  have : x c = lam := by nlinarith [hzero]
  have h' : ((#(univ.filter fun p => inc p b₀ ∧ inc p c) : ℕ) : ℤ) = lam := this
  exact_mod_cast h'

/-- **The dual of a symmetric 2-design is a symmetric 2-design** with the same parameters: every
point lies in `k` blocks and every two distinct blocks share `λ` points. -/
theorem dual (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam) :
    (∀ p, #(blks inc p) = k) ∧
      ∀ b c, b ≠ c → #(univ.filter fun p => inc p b ∧ inc p c) = lam :=
  ⟨card_blks hcard hk2 hk hl, fun _ _ h => card_inter_blocks hcard hk2 hk hl h⟩

/-- Example: the Fano plane (lines `{i, i + 1, i + 3}` mod 7) is a symmetric 2-(7, 3, 1) design, so
any two of its lines meet in exactly one point. -/
theorem fano_lines_meet : ∀ b c : Fin 7, b ≠ c →
    #(univ.filter fun p : Fin 7 => (p - b ∈ ({0, 1, 3} : Finset (Fin 7))) ∧
      (p - c ∈ ({0, 1, 3} : Finset (Fin 7)))) = 1 := by
  decide

/-- Control: without symmetry the conclusion fails. The 2-(4, 2, 1) design of all six pairs of
`Fin 4` has two disjoint blocks, `{0, 1}` and `{2, 3}`. -/
theorem pairs_disjoint_blocks :
    #(univ.filter fun p : Fin 4 => p ∈ ({0, 1} : Finset (Fin 4)) ∧
      p ∈ ({2, 3} : Finset (Fin 4))) = 0 := by
  decide

end GraphClassics.SymmetricDesign
