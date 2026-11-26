import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


/-!
# The no-three-in-line problem: `2n` points at most, and Erdős's parabola

A set of points of the `n × n` grid with no three on a line has at most `2n` points
(`GraphClassics.NoThreeInLine.card_le`), and for a prime `p` the `p` points `(i, i² mod p)` of the
`p × p` grid have no three on a line (`GraphClassics.NoThreeInLine.erdos`). Both are as stated in
D. T. Nagy, Z. L. Nagy and R. Woodroofe, "The extensible No-Three-In-Line problem",
arXiv:2209.01447 (introduction, read 2026-10-14), which credits the parabola to Erdős, appearing in
K. F. Roth, "On a problem of Heilbronn", J. London Math. Soc. 26 (1951); Roth's paper was not
checked. Points are in `ℤ²`, the grid is `[0, n)²` (only the first coordinate is used for the bound),
and collinearity is `cross a b c = 0`.

The parabola works because `cross` of three of its points is `(j − i)(k − i)(k − j)` modulo `p`
(`cross_pt`), the Vandermonde determinant, and `p` divides none of the factors.

* `GraphClassics.NoThreeInLine.control`: for the composite `9`, the points `(0, 0)`, `(3, 0)`,
  `(6, 0)` of the parabola mod 9 are collinear.
-/

namespace GraphClassics.NoThreeInLine

open Finset

/-- Twice the signed area of the triangle `a b c` of lattice points; zero exactly when they are
collinear. -/
def cross (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- **At most `2n` points of the `n × n` grid with no three on a line**: each column holds at most
two of them. -/
theorem card_le (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 < n)
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → cross a b c ≠ 0) :
    #S ≤ 2 * n := by
  have hmap : ∀ q ∈ S, q.1 ∈ (range n).image (fun i : ℕ => (i : ℤ)) := by
    intro q hq
    obtain ⟨h0, h1⟩ := hS q hq
    exact mem_image.mpr ⟨q.1.toNat, mem_range.mpr (by omega), by omega⟩
  have hfib : ∀ x ∈ (range n).image (fun i : ℕ => (i : ℤ)), #(S.filter (fun q => q.1 = x)) ≤ 2 := by
    intro x _
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp h)
    rw [mem_filter] at ha hb hc
    apply h3 a ha.1 b hb.1 c hc.1 hab hac hbc
    unfold cross
    rw [ha.2, hb.2, hc.2]
    ring
  calc #S ≤ 2 * #((range n).image (fun i : ℕ => (i : ℤ))) :=
        card_le_mul_card_image_of_maps_to hmap 2 hfib
    _ ≤ 2 * n := by
        have := card_image_le (s := range n) (f := fun i : ℕ => (i : ℤ))
        rw [card_range] at this
        omega

/-- The point `(i, i² mod p)` of the modular parabola. -/
def pt (p : ℕ) (i : ℕ) : ℤ × ℤ := (i, (i : ℤ) ^ 2 % p)

lemma cross_pt (p i j k : ℕ) :
    ∃ c : ℤ, cross (pt p i) (pt p j) (pt p k) =
      ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) + p * c := by
  refine ⟨((i : ℤ) ^ 2 / p - (k : ℤ) ^ 2 / p) * ((j : ℤ) - i) -
    ((i : ℤ) ^ 2 / p - (j : ℤ) ^ 2 / p) * ((k : ℤ) - i), ?_⟩
  unfold cross pt
  simp only
  rw [Int.emod_def ((i : ℤ) ^ 2), Int.emod_def ((j : ℤ) ^ 2), Int.emod_def ((k : ℤ) ^ 2)]
  ring

/-- **Erdős: the modular parabola has no three points on a line**: for a prime `p`, no three of the
points `(i, i² mod p)`, `0 ≤ i < p`, are collinear. -/
theorem cross_pt_ne {p : ℕ} (hp : p.Prime) {i j k : ℕ} (hi : i < p) (hj : j < p) (hk : k < p)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : cross (pt p i) (pt p j) (pt p k) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := cross_pt p i j k
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ ((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) :=
    ⟨-c, by linarith⟩
  have small : ∀ a b : ℕ, a < p → b < p → a ≠ b → ¬ (p : ℤ) ∣ (a : ℤ) - b := by
    intro a b ha hb hab hd
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  rcases hpz.dvd_or_dvd hdvd with h | h
  · rcases hpz.dvd_or_dvd h with h | h
    · exact small j i hj hi (Ne.symm hij) h
    · exact small k i hk hi (Ne.symm hik) h
  · exact small k j hk hj (Ne.symm hjk) h

/-- **The modular parabola fills the bound up to a factor 2**: for a prime `p` there are `p` points
of the `p × p` grid, no three on a line. -/
theorem erdos (p : ℕ) (hp : p.Prime) : ∃ S : Finset (ℤ × ℤ), #S = p ∧
    (∀ q ∈ S, 0 ≤ q.1 ∧ q.1 < p ∧ 0 ≤ q.2 ∧ q.2 < p) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → cross a b c ≠ 0) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  refine ⟨(range p).image (pt p), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun i j h => by
      have := congrArg Prod.fst h
      simpa [pt] using this), card_range]
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    have := mem_range.mp hi
    refine ⟨by simp [pt], by simp [pt]; omega, Int.emod_nonneg _ hp0.ne', Int.emod_lt_of_pos _ hp0⟩
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hc
    exact cross_pt_ne hp (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)
      (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl)) (fun h => hbc (h ▸ rfl))

/-- Control: for the composite `9` the points `(0, 0)`, `(3, 0)`, `(6, 0)` of the parabola mod 9
are collinear, so `cross_pt_ne` needs `p` prime. -/
theorem control : pt 9 3 = (3, 0) ∧ pt 9 6 = (6, 0) ∧ cross (pt 9 0) (pt 9 3) (pt 9 6) = 0 := by
  refine ⟨by simp [pt], by simp [pt], by simp [cross, pt]⟩

end GraphClassics.NoThreeInLine
