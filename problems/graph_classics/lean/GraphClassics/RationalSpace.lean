import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The rational plane and rational 3-space need two colours

Join two points of `ℚ²` (or `ℚ³`) when their distance is 1, i.e. their squared distance is 1. The
resulting graph has chromatic number 2: `GraphClassics.RationalSpace.chromaticNumber_two` for `ℚ²`
and `GraphClassics.RationalSpace.chromaticNumber_three` for `ℚ³`. D. A. Madore, "The
Hadwiger-Nelson problem over certain fields", arXiv:1509.07023, Section 1.6, read 2026-10-14,
credits `χ(ℚ²) = 2` to Woodall (1973, Theorem 1) and `χ(ℚ³) = 2` to Benda and Perles (2000), both
also via Soifer's "The Mathematical Coloring Book"; none of those three was checked. The value
`χ(ℚ⁴) = 4` from the same sentence is not proved here.

## Proof

If `x² + y² + z² = 1` in `ℚ`, every coordinate has an odd denominator (`odd_den`): clearing
denominators gives `A² + B² + C² = N²` in `ℤ`, and when `N` is even all of `A, B, C` are even,
since squares are `0` or `1 (mod 4)` (`two_pow_dvd`). Modulo 2 the unit vector then has
`x + y + z ≡ x² + y² + z² = 1` (`par_unit`). So in the group `H` of points with odd denominators,
which contains every unit vector, the parity `x + y + z mod 2` is additive and odd on unit
vectors; colouring each point by the parity of its difference from a fixed point of its coset of
`H` is proper. `ℚ²` sits inside `ℚ³` as `z = 0`.

* `GraphClassics.RationalSpace.colour_ne`: points of `ℚ³` at distance 1 get different colours.
* `GraphClassics.RationalSpace.control`: in `ℚ⁴` the unit vector `(1/2, 1/2, 1/2, 1/2)` has even
  denominators, so `odd_den` fails with four coordinates.
-/

namespace GraphClassics.RationalSpace

/-- Three squares summing to a square: if `2^k ∣ N` then `2^k` divides `A`, `B` and `C`. -/
lemma two_pow_dvd (k : ℕ) : ∀ A B C N : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = N ^ 2 → 2 ^ k ∣ N →
    2 ^ k ∣ A ∧ 2 ^ k ∣ B ∧ 2 ^ k ∣ C := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro A B C N h hN
    obtain ⟨N₁, rfl⟩ : 2 ∣ N := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hN
    have hev : ∀ X : ℤ, ∃ a, X = 2 * a ∨ X = 2 * a + 1 := fun X =>
      ⟨X / 2, by omega⟩
    obtain ⟨a, ha⟩ := hev A
    obtain ⟨b, hb⟩ := hev B
    obtain ⟨c, hc⟩ := hev C
    have hA : A = 2 * a ∧ B = 2 * b ∧ C = 2 * c := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | (ring_nf at h; omega)
    obtain ⟨rfl, rfl, rfl⟩ := hA
    have h' : a ^ 2 + b ^ 2 + c ^ 2 = N₁ ^ 2 := by linarith
    have hN' : 2 ^ k ∣ N₁ := by
      rw [pow_succ'] at hN
      exact (mul_dvd_mul_iff_left two_ne_zero).mp hN
    obtain ⟨h1, h2, h3⟩ := ih a b c N₁ h' hN'
    exact ⟨by rw [pow_succ']; exact mul_dvd_mul_left 2 h1,
      by rw [pow_succ']; exact mul_dvd_mul_left 2 h2,
      by rw [pow_succ']; exact mul_dvd_mul_left 2 h3⟩

/-- On the unit sphere of `ℚ³` the first coordinate has an odd denominator. -/
lemma odd_den {x y z : ℚ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Odd x.den := by
  obtain ⟨s, d, hd, hdx⟩ := Nat.exists_eq_two_pow_mul_odd x.den_nz
  obtain ⟨t, e, he, hey⟩ := Nat.exists_eq_two_pow_mul_odd y.den_nz
  obtain ⟨u, f, hf, hfz⟩ := Nat.exists_eq_two_pow_mul_odd z.den_nz
  have hx := Rat.mul_den_eq_num x
  have hy := Rat.mul_den_eq_num y
  have hz := Rat.mul_den_eq_num z
  have hQ : ((x.num * y.den * z.den : ℤ) : ℚ) ^ 2 + ((y.num * x.den * z.den : ℤ) : ℚ) ^ 2 +
      ((z.num * x.den * y.den : ℤ) : ℚ) ^ 2 = ((x.den * y.den * z.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [← hx, ← hy, ← hz]
    linear_combination ((x.den : ℚ) * y.den * z.den) ^ 2 * h
  have hZ' : (x.num * y.den * z.den) ^ 2 + (y.num * x.den * z.den) ^ 2 +
      (z.num * x.den * y.den) ^ 2 = ((x.den : ℤ) * y.den * z.den) ^ 2 := by exact_mod_cast hQ
  have hN : (2 : ℤ) ^ (s + t + u) ∣ (x.den : ℤ) * y.den * z.den :=
    ⟨d * e * f, by rw [hdx, hey, hfz]; push_cast; ring⟩
  have hZ := two_pow_dvd (s + t + u) _ _ _ _ hZ' hN
  by_contra hodd
  have hs : s ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hdx
    exact hodd (hdx ▸ hd)
  obtain ⟨c, hc⟩ := hZ.1
  rw [hey, hfz] at hc
  push_cast at hc
  have h2 : (2 : ℤ) ∣ x.num * e * f := by
    have hc' : (2 : ℤ) ^ (t + u) * (x.num * e * f) = 2 ^ (t + u) * (2 ^ s * c) := by
      linear_combination hc
    have := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hc'
    rw [this]
    exact (dvd_pow_self 2 hs).mul_right c
  have he' : ¬ (2 : ℤ) ∣ e := by
    rintro ⟨k, hk⟩; obtain ⟨k', hk'⟩ := he; omega
  have hf' : ¬ (2 : ℤ) ∣ f := by
    rintro ⟨k, hk⟩; obtain ⟨k', hk'⟩ := hf; omega
  have hnum : (2 : ℤ) ∣ x.num := by
    rcases Int.even_mul.mp (even_iff_two_dvd.mpr h2) with h3 | h3
    · rcases Int.even_mul.mp h3 with h4 | h4
      · exact even_iff_two_dvd.mp h4
      · exact absurd (even_iff_two_dvd.mp h4) he'
    · exact absurd (even_iff_two_dvd.mp h3) hf'
  have hden : 2 ∣ x.den := by
    rw [hdx]; exact (dvd_pow_self 2 hs).mul_right d
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
    (Int.ofNat_dvd_left.mp hnum) x.reduced) hden
  exact absurd this (by norm_num)

lemma odd_den_add {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a + b).den :=
  (ha.mul hb).of_dvd_nat (Rat.add_den_dvd a b)

lemma odd_den_mul {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a * b).den :=
  (ha.mul hb).of_dvd_nat (Rat.mul_den_dvd a b)

lemma cast_den_ne {a : ℚ} (ha : Odd a.den) : (a.den : ZMod 2) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff_even]
  exact Nat.not_even_iff_odd.mpr ha

/-- The points of `ℚ³` whose coordinates have odd denominators. -/
def H : AddSubgroup (ℚ × ℚ × ℚ) where
  carrier := {p | Odd p.1.den ∧ Odd p.2.1.den ∧ Odd p.2.2.den}
  add_mem' := fun ha hb =>
    ⟨odd_den_add ha.1 hb.1, odd_den_add ha.2.1 hb.2.1, odd_den_add ha.2.2 hb.2.2⟩
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    show Odd (-a).1.den ∧ Odd (-a).2.1.den ∧ Odd (-a).2.2.den
    simp only [Prod.fst_neg, Prod.snd_neg, Rat.den_neg_eq_den]
    exact ha

/-- The parity `x + y + z mod 2`, meaningful on `H`. -/
def par (p : ℚ × ℚ × ℚ) : ZMod 2 := (p.1 : ZMod 2) + (p.2.1 : ZMod 2) + (p.2.2 : ZMod 2)

lemma par_add {p q : ℚ × ℚ × ℚ} (hp : p ∈ H) (hq : q ∈ H) : par (p + q) = par p + par q := by
  simp only [par, Prod.fst_add, Prod.snd_add]
  rw [Rat.cast_add_of_ne_zero (cast_den_ne hp.1) (cast_den_ne hq.1),
    Rat.cast_add_of_ne_zero (cast_den_ne hp.2.1) (cast_den_ne hq.2.1),
    Rat.cast_add_of_ne_zero (cast_den_ne hp.2.2) (cast_den_ne hq.2.2)]
  ring

/-- A unit vector of `ℚ³` lies in `H`. -/
lemma mem_H {p : ℚ × ℚ × ℚ} (h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) : p ∈ H :=
  ⟨odd_den h, odd_den (y := p.1) (z := p.2.2) (by linear_combination h),
    odd_den (y := p.1) (z := p.2.1) (by linear_combination h)⟩

/-- **A unit vector of `ℚ³` has odd parity.** -/
lemma par_unit {p : ℚ × ℚ × ℚ} (h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) : par p = 1 := by
  obtain ⟨hx, hy, hz⟩ := mem_H h
  have hc : ((p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 : ℚ) : ZMod 2) = 1 := by
    rw [← sq, ← sq, ← sq, h, Rat.cast_one]
  rw [Rat.cast_add_of_ne_zero (cast_den_ne (odd_den_add (odd_den_mul hx hx) (odd_den_mul hy hy)))
      (cast_den_ne (odd_den_mul hz hz)),
    Rat.cast_add_of_ne_zero (cast_den_ne (odd_den_mul hx hx)) (cast_den_ne (odd_den_mul hy hy)),
    Rat.cast_mul_of_ne_zero (cast_den_ne hx) (cast_den_ne hx),
    Rat.cast_mul_of_ne_zero (cast_den_ne hy) (cast_den_ne hy),
    Rat.cast_mul_of_ne_zero (cast_den_ne hz) (cast_den_ne hz)] at hc
  unfold par
  generalize (p.1 : ZMod 2) = a at hc ⊢
  generalize (p.2.1 : ZMod 2) = b at hc ⊢
  generalize (p.2.2 : ZMod 2) = c at hc ⊢
  revert a b c
  decide

/-- The unit-distance graph of `ℚ³`. -/
def unitGraph3 : SimpleGraph (ℚ × ℚ × ℚ) where
  Adj p q := (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 = 1
  symm := ⟨fun p q (h : (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 = 1) => by
    show (q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2 = 1
    linear_combination h⟩
  loopless := ⟨fun p (h : (p.1 - p.1) ^ 2 + (p.2.1 - p.2.1) ^ 2 + (p.2.2 - p.2.2) ^ 2 = 1) => by
    simp at h⟩

/-- A representative of the coset `p + H`. -/
noncomputable def rep (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  Quotient.out (QuotientAddGroup.mk p : (ℚ × ℚ × ℚ) ⧸ H)

lemma sub_rep_mem (p : ℚ × ℚ × ℚ) : p - rep p ∈ H := by
  have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk p : _ ⧸ H))
  rwa [neg_add_eq_sub] at this

/-- The colouring: the parity of `p` minus the representative of its coset. -/
noncomputable def colour (p : ℚ × ℚ × ℚ) : ZMod 2 := par (p - rep p)

/-- **Points of `ℚ³` at distance 1 get different colours.** -/
theorem colour_ne {p q : ℚ × ℚ × ℚ} (h : unitGraph3.Adj p q) : colour p ≠ colour q := by
  have h0 : (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 = 1 := h
  have h' : (q - p).1 ^ 2 + (q - p).2.1 ^ 2 + (q - p).2.2 ^ 2 = 1 := by
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination h0
  have hu := mem_H h'
  have hrep : rep q = rep p := by
    unfold rep
    congr 1
    exact QuotientAddGroup.eq.mpr (by rw [neg_add_eq_sub, ← neg_sub]; exact neg_mem hu)
  have hq : colour q = colour p + 1 := by
    unfold colour
    rw [hrep, (sub_add_sub_cancel' p (rep p) q).symm, par_add (sub_rep_mem p) hu,
      par_unit h']
  rw [hq]
  generalize colour p = a
  revert a
  decide

/-- **`ℚ³` is 2-colourable.** -/
theorem colorable_three : unitGraph3.Colorable 2 := by
  have := (SimpleGraph.Coloring.mk colour fun h => colour_ne h).colorable
  rwa [ZMod.card] at this

/-- **`ℚ³` is not 1-colourable.** -/
theorem not_colorable_three : ¬ unitGraph3.Colorable 1 := by
  rintro ⟨C⟩
  have h : unitGraph3.Adj (0, 0, 0) (1, 0, 0) := by
    show ((0 : ℚ) - 1) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 1
    norm_num
  exact C.valid h (Subsingleton.elim _ _)

/-- **Benda–Perles: the chromatic number of `ℚ³` is 2.** -/
theorem chromaticNumber_three : unitGraph3.chromaticNumber = 2 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_three, not_colorable_three⟩

/-- The unit-distance graph of `ℚ²`. -/
def unitGraph2 : SimpleGraph (ℚ × ℚ) where
  Adj p q := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1
  symm := ⟨fun p q (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1) => by
    show (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = 1
    linear_combination h⟩
  loopless := ⟨fun p (h : (p.1 - p.1) ^ 2 + (p.2 - p.2) ^ 2 = 1) => by simp at h⟩

/-- **`ℚ²` is 2-colourable.** -/
theorem colorable_two : unitGraph2.Colorable 2 := by
  have := (SimpleGraph.Coloring.mk (G := unitGraph2) (fun p : ℚ × ℚ => colour (p.1, p.2, 0))
    fun {p q} h =>
    colour_ne (by
      show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 + (0 - 0) ^ 2 = 1
      have h0 : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := h
      linear_combination h0)).colorable
  rwa [ZMod.card] at this

/-- **`ℚ²` is not 1-colourable.** -/
theorem not_colorable_two : ¬ unitGraph2.Colorable 1 := by
  rintro ⟨C⟩
  have h : unitGraph2.Adj (0, 0) (1, 0) := by
    show ((0 : ℚ) - 1) ^ 2 + (0 - 0) ^ 2 = 1
    norm_num
  exact C.valid h (Subsingleton.elim _ _)

/-- **Woodall: the chromatic number of `ℚ²` is 2.** -/
theorem chromaticNumber_two : unitGraph2.chromaticNumber = 2 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_two, not_colorable_two⟩

/-- Control: in `ℚ⁴` the unit vector `(1/2, 1/2, 1/2, 1/2)` has even denominators, so `odd_den`
fails with four coordinates. -/
theorem control : 4 * (1 / 2 : ℚ) ^ 2 = 1 ∧ (1 / 2 : ℚ).den = 2 := by
  refine ⟨by norm_num, by simp⟩

end GraphClassics.RationalSpace
