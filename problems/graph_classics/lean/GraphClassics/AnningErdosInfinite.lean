import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


/-!
# Infinite integer distance sets are collinear

If infinitely many points of the plane have all pairwise distances integers, they lie on one line:
`GraphClassics.AnningErdosInfinite.anning_erdos`, stated over any ordered field `K` with squared
distances (`sqd p q = k²`, `k ∈ ℕ`) and collinearity through `cross`. R. Greenfeld,
M. Iliopoulou and S. Peluse, "On integer distance sets", arXiv:2401.10821 (introduction, read
2026-10-14 in its ar5iv rendering), credit this to Anning and Erdős (1945); the 1945 papers were not
checked. The finite counterpart is `GraphClassics.AnningErdos.anning_erdos`.

## Proof

Take `A, B, C` in the set, not collinear. For any other point `P` of the set the integers
`|PA| − |PB|` and `|PA| − |PC|` lie in `[−|AB|, |AB|]` and `[−|AC|, |AC|]` (`sub_sq_le`), so the set
is covered by finitely many classes with fixed differences `d₁, d₂`. In one class,
`|PA|² − |PB|²` is affine in `|PA|`, so `P` moves along a line `P₁ + s V` as `|PA| = r₁ + s` varies
(`dot_eq`, `eq_zero_of_dot`). Three distinct points of a class would give `|V| = 1` and put `A`
on that line (`on_line`), and likewise `B` and `C`, against the choice of `A, B, C`
(`three_points`). So each class has at most two points and the set is finite.

* `GraphClassics.AnningErdosInfinite.control`: `(0, 0)`, `(3, 0)`, `(0, 4)` have integer distances
  and are not collinear, so the set must be infinite.
-/

namespace GraphClassics.AnningErdosInfinite

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The squared distance in `K²`. -/
def sqd (p q : K × K) : K := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Twice the signed area of the triangle `a b c`; zero exactly when the points are collinear. -/
def cross (a b c : K × K) : K := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The reverse triangle inequality, squared: `(|PA| − |PB|)² ≤ |AB|²`. -/
lemma sub_sq_le {P A B : K × K} {ka kb kab : K} (hka : 0 ≤ ka) (hkb : 0 ≤ kb)
    (hA : sqd P A = ka ^ 2) (hB : sqd P B = kb ^ 2) (hAB : sqd A B = kab ^ 2) :
    (ka - kb) ^ 2 ≤ kab ^ 2 := by
  unfold sqd at hA hB hAB
  set a1 := P.1 - A.1
  set a2 := P.2 - A.2
  set b1 := P.1 - B.1
  set b2 := P.2 - B.2
  have hAB' : kab ^ 2 = ka ^ 2 + kb ^ 2 - 2 * (a1 * b1 + a2 * b2) := by
    rw [← hA, ← hB, ← hAB]; ring
  have hlag : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = ka ^ 2 * kb ^ 2 := by
    rw [← hA, ← hB]; ring
  have hdot : a1 * b1 + a2 * b2 ≤ ka * kb := by
    by_contra h
    replace h := not_le.mp h
    have h0 : 0 ≤ ka * kb := mul_nonneg hka hkb
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  nlinarith

/-- If `Z · u = Z · w = 0` and `u, w` are independent, then `Z = 0`. -/
lemma eq_zero_of_dot {Z1 Z2 u1 u2 w1 w2 : K} (hu : Z1 * u1 + Z2 * u2 = 0)
    (hw : Z1 * w1 + Z2 * w2 = 0) (hd : u1 * w2 - u2 * w1 ≠ 0) : Z1 = 0 ∧ Z2 = 0 := by
  constructor
  · have : Z1 * (u1 * w2 - u2 * w1) = 0 := by linear_combination w2 * hu - u2 * hw
    exact (mul_eq_zero.mp this).resolve_right hd
  · have : Z2 * (u1 * w2 - u2 * w1) = 0 := by linear_combination u1 * hw - w1 * hu
    exact (mul_eq_zero.mp this).resolve_right hd

/-- Three points `q + s V` (`s = 0, s₂, s₃` distinct) at distances `ρ + s` from a fixed point force
`|V| = 1` and `q ∥ V`. -/
lemma on_line {q1 q2 V1 V2 ρ s2 s3 : K} (h0 : q1 ^ 2 + q2 ^ 2 = ρ ^ 2)
    (h2 : (q1 + s2 * V1) ^ 2 + (q2 + s2 * V2) ^ 2 = (ρ + s2) ^ 2)
    (h3 : (q1 + s3 * V1) ^ 2 + (q2 + s3 * V2) ^ 2 = (ρ + s3) ^ 2)
    (hs2 : s2 ≠ 0) (hs3 : s3 ≠ 0) (hs : s2 ≠ s3) :
    V1 ^ 2 + V2 ^ 2 = 1 ∧ q1 * V2 - q2 * V1 = 0 := by
  have e2 : 2 * (q1 * V1 + q2 * V2) + s2 * (V1 ^ 2 + V2 ^ 2) = 2 * ρ + s2 := by
    have : s2 * (2 * (q1 * V1 + q2 * V2) + s2 * (V1 ^ 2 + V2 ^ 2)) = s2 * (2 * ρ + s2) := by
      linear_combination h2 - h0
    exact mul_left_cancel₀ hs2 this
  have e3 : 2 * (q1 * V1 + q2 * V2) + s3 * (V1 ^ 2 + V2 ^ 2) = 2 * ρ + s3 := by
    have : s3 * (2 * (q1 * V1 + q2 * V2) + s3 * (V1 ^ 2 + V2 ^ 2)) = s3 * (2 * ρ + s3) := by
      linear_combination h3 - h0
    exact mul_left_cancel₀ hs3 this
  have hV : V1 ^ 2 + V2 ^ 2 = 1 := by
    have : (s2 - s3) * (V1 ^ 2 + V2 ^ 2) = (s2 - s3) * 1 := by linear_combination e2 - e3
    exact mul_left_cancel₀ (sub_ne_zero.mpr hs) this
  refine ⟨hV, ?_⟩
  have hdot : q1 * V1 + q2 * V2 = ρ := by linear_combination (e2 - s2 * hV) / 2
  have : (q1 * V2 - q2 * V1) ^ 2 = 0 := by
    linear_combination (q1 ^ 2 + q2 ^ 2) * hV + h0 - (q1 * V1 + q2 * V2 + ρ) * hdot
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- Moving from `Q` to `P` changes `|·A|² − |·B|²` linearly: if `|PA| = r`, `|PB| = r − d`,
`|QA| = r'`, `|QB| = r' − d`, then `(P − Q) · (B − A) = d (r − r')`. -/
lemma dot_eq {P Q A B : K × K} {r r' d : K} (hPA : sqd P A = r ^ 2) (hPB : sqd P B = (r - d) ^ 2)
    (hQA : sqd Q A = r' ^ 2) (hQB : sqd Q B = (r' - d) ^ 2) :
    (P.1 - Q.1) * (B.1 - A.1) + (P.2 - Q.2) * (B.2 - A.2) = d * (r - r') := by
  unfold sqd at *
  linear_combination (-1 / 2 : K) * (hPB - hPA - hQB + hQA)

/-- **Three points with the same differences of distances to a non-collinear triple cannot all be
distinct**: if `|P_i A| = r_i`, `|P_i B| = r_i − d₁`, `|P_i C| = r_i − d₂` for `i = 1, 2, 3`, then
two of the `P_i` coincide. -/
theorem three_points {A B C P1 P2 P3 : K × K} {r1 r2 r3 d1 d2 : K} (hABC : cross A B C ≠ 0)
    (hA1 : sqd P1 A = r1 ^ 2) (hB1 : sqd P1 B = (r1 - d1) ^ 2) (hC1 : sqd P1 C = (r1 - d2) ^ 2)
    (hA2 : sqd P2 A = r2 ^ 2) (hB2 : sqd P2 B = (r2 - d1) ^ 2) (hC2 : sqd P2 C = (r2 - d2) ^ 2)
    (hA3 : sqd P3 A = r3 ^ 2) (hB3 : sqd P3 B = (r3 - d1) ^ 2) (hC3 : sqd P3 C = (r3 - d2) ^ 2)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) : False := by
  have hd : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 := hABC
  -- the differences of the points are determined by the differences of the `r_i`
  have key : ∀ {P Q : K × K} {r r' : K}, sqd P A = r ^ 2 → sqd P B = (r - d1) ^ 2 →
      sqd P C = (r - d2) ^ 2 → sqd Q A = r' ^ 2 → sqd Q B = (r' - d1) ^ 2 →
      sqd Q C = (r' - d2) ^ 2 → ∀ c : K, r - r' = c * (r2 - r1) →
      (P.1 - Q.1 - c * (P2.1 - P1.1)) * (B.1 - A.1) + (P.2 - Q.2 - c * (P2.2 - P1.2)) * (B.2 - A.2)
        = 0 ∧
      (P.1 - Q.1 - c * (P2.1 - P1.1)) * (C.1 - A.1) + (P.2 - Q.2 - c * (P2.2 - P1.2)) * (C.2 - A.2)
        = 0 := by
    intro P Q r r' hPA hPB hPC hQA hQB hQC c hc
    have e1 := dot_eq hPA hPB hQA hQB
    have e2 := dot_eq hPA hPC hQA hQC
    have f1 := dot_eq hA2 hB2 hA1 hB1
    have f2 := dot_eq hA2 hC2 hA1 hC1
    constructor
    · linear_combination e1 - c * f1 + d1 * hc
    · linear_combination e2 - c * f2 + d2 * hc
  have ne_of : ∀ {P Q : K × K}, P ≠ Q →
      (P.1 - Q.1) * (B.1 - A.1) + (P.2 - Q.2) * (B.2 - A.2) = 0 →
      (P.1 - Q.1) * (C.1 - A.1) + (P.2 - Q.2) * (C.2 - A.2) = 0 → False := by
    intro P Q hPQ hu hw
    obtain ⟨z1, z2⟩ := eq_zero_of_dot hu hw hd
    exact hPQ (Prod.ext (sub_eq_zero.mp z1) (sub_eq_zero.mp z2))
  -- `r2 ≠ r1`, `r3 ≠ r1`, `r3 ≠ r2`
  have hs2 : r2 - r1 ≠ 0 := by
    intro h
    obtain ⟨u, w⟩ := key hA2 hB2 hC2 hA1 hB1 hC1 0 (by rw [h]; ring)
    exact ne_of (Ne.symm h12) (by linear_combination u) (by linear_combination w)
  have hs3 : r3 - r1 ≠ 0 := by
    intro h
    obtain ⟨u, w⟩ := key hA3 hB3 hC3 hA1 hB1 hC1 0 (by rw [h]; ring)
    exact ne_of (Ne.symm h13) (by linear_combination u) (by linear_combination w)
  have hs : r2 - r1 ≠ r3 - r1 := by
    intro h
    obtain ⟨u, w⟩ := key hA3 hB3 hC3 hA2 hB2 hC2 0 (by linear_combination -h)
    exact ne_of (Ne.symm h23) (by linear_combination u) (by linear_combination w)
  -- `P3 − P1 = ((r3 − r1)/(r2 − r1)) (P2 − P1)`
  set s2 := r2 - r1
  set s3 := r3 - r1
  obtain ⟨u, w⟩ := key hA3 hB3 hC3 hA1 hB1 hC1 (s3 / s2) (div_mul_cancel₀ s3 hs2).symm
  obtain ⟨z1, z2⟩ := eq_zero_of_dot u w hd
  set V1 := (P2.1 - P1.1) / s2
  set V2 := (P2.2 - P1.2) / s2
  have p21 : P2.1 = P1.1 + s2 * V1 := by simp only [V1]; field_simp; ring
  have p22 : P2.2 = P1.2 + s2 * V2 := by simp only [V2]; field_simp; ring
  have p31 : P3.1 = P1.1 + s3 * V1 := by
    simp only [V1]; linear_combination z1
  have p32 : P3.2 = P1.2 + s3 * V2 := by
    simp only [V2]; linear_combination z2
  -- each of `A`, `B`, `C` lies on the line `P1 + t V`
  have line : ∀ {X : K × K} {ρ : K}, sqd P1 X = ρ ^ 2 → sqd P2 X = (ρ + s2) ^ 2 →
      sqd P3 X = (ρ + s3) ^ 2 → V1 ^ 2 + V2 ^ 2 = 1 ∧ (P1.1 - X.1) * V2 - (P1.2 - X.2) * V1 = 0 := by
    intro X ρ h1 h2 h3
    unfold sqd at h1 h2 h3
    rw [p21, p22] at h2
    rw [p31, p32] at h3
    exact on_line h1 (by linear_combination h2) (by linear_combination h3) hs2 hs3 hs
  obtain ⟨hV, la⟩ := line hA1 (by rw [hA2]; ring) (by rw [hA3]; ring)
  obtain ⟨-, lb⟩ := line (ρ := r1 - d1) hB1 (by rw [hB2]; ring) (by rw [hB3]; ring)
  obtain ⟨-, lc⟩ := line (ρ := r1 - d2) hC1 (by rw [hC2]; ring) (by rw [hC3]; ring)
  apply hd
  -- `u = B − A` and `w = C − A` are both parallel to `V`
  have hu : (B.1 - A.1) * V2 - (B.2 - A.2) * V1 = 0 := by linear_combination la - lb
  have hw : (C.1 - A.1) * V2 - (C.2 - A.2) * V1 = 0 := by linear_combination la - lc
  linear_combination (-(B.1 - A.1) * V1 - (B.2 - A.2) * V2) * hw +
    ((C.1 - A.1) * V1 + (C.2 - A.2) * V2) * hu -
    ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) * hV

lemma finite_int_interval (m : ℕ) : {d : ℤ | -(m : ℤ) ≤ d ∧ d ≤ m}.Finite :=
  ((Finset.range (2 * m + 1)).finite_toSet.image (fun n : ℕ => (n : ℤ) - m)).subset
    fun d hd => ⟨(d + m).toNat, by
      simp only [Finset.coe_range, Set.mem_Iio, Set.mem_ofPred_eq] at hd ⊢; omega, by
      simp only [Set.mem_ofPred_eq] at hd; show ((d + m).toNat : ℤ) - m = d; omega⟩

/-- **Anning–Erdős: an infinite set of points with integer pairwise distances lies on a line.** -/
theorem anning_erdos (S : Set (K × K)) (hS : ∀ p ∈ S, ∀ q ∈ S, ∃ k : ℕ, sqd p q = (k : K) ^ 2)
    (hinf : S.Infinite) {a b c : K × K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    cross a b c = 0 := by
  by_contra habc
  obtain ⟨kab, hab⟩ := hS a ha b hb
  obtain ⟨kac, hac⟩ := hS a ha c hc
  let F : ℤ → ℤ → Set (K × K) := fun d1 d2 => {P | P ∈ S ∧ ∃ ka kb kc : ℕ,
    sqd P a = (ka : K) ^ 2 ∧ sqd P b = (kb : K) ^ 2 ∧ sqd P c = (kc : K) ^ 2 ∧
    (ka : ℤ) - kb = d1 ∧ (ka : ℤ) - kc = d2}
  have hF : ∀ d1 d2, (F d1 d2).Finite := by
    intro d1 d2
    by_contra hf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hf 3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have mem : ∀ P ∈ ({x, y, z} : Finset (K × K)), ∃ r : K, sqd P a = r ^ 2 ∧
        sqd P b = (r - d1) ^ 2 ∧ sqd P c = (r - d2) ^ 2 := by
      intro P hP
      obtain ⟨-, ka, kb, kc, h1, h2, h3, e1, e2⟩ := ht hP
      have e1' : (kb : K) = ka - d1 := by rw [← e1]; push_cast; ring
      have e2' : (kc : K) = ka - d2 := by rw [← e2]; push_cast; ring
      exact ⟨ka, h1, e1' ▸ h2, e2' ▸ h3⟩
    obtain ⟨r1, hA1, hB1, hC1⟩ := mem x (by simp)
    obtain ⟨r2, hA2, hB2, hC2⟩ := mem y (by simp)
    obtain ⟨r3, hA3, hB3, hC3⟩ := mem z (by simp)
    exact three_points habc hA1 hB1 hC1 hA2 hB2 hC2 hA3 hB3 hC3 hxy hxz hyz
  have hsub : S ⊆ ⋃ d1 ∈ {d : ℤ | -(kab : ℤ) ≤ d ∧ d ≤ kab},
      ⋃ d2 ∈ {d : ℤ | -(kac : ℤ) ≤ d ∧ d ≤ kac}, F d1 d2 := by
    intro P hP
    obtain ⟨ka, h1⟩ := hS P hP a ha
    obtain ⟨kb, h2⟩ := hS P hP b hb
    obtain ⟨kc, h3⟩ := hS P hP c hc
    have b1 := sub_sq_le (Nat.cast_nonneg ka) (Nat.cast_nonneg kb) h1 h2 hab
    have b2 := sub_sq_le (Nat.cast_nonneg ka) (Nat.cast_nonneg kc) h1 h3 hac
    have b1' : ((ka : ℤ) - kb) ^ 2 ≤ (kab : ℤ) ^ 2 := by exact_mod_cast b1
    have b2' : ((ka : ℤ) - kc) ^ 2 ≤ (kac : ℤ) ^ 2 := by exact_mod_cast b2
    simp only [Set.mem_iUnion]
    refine ⟨(ka : ℤ) - kb, ⟨by nlinarith, by nlinarith⟩, (ka : ℤ) - kc, ⟨by nlinarith, by nlinarith⟩,
      hP, ka, kb, kc, h1, h2, h3, rfl, rfl⟩
  exact hinf (((finite_int_interval kab).biUnion fun d1 _ =>
    (finite_int_interval kac).biUnion fun d2 _ => hF d1 d2).subset hsub)

/-- Control: the points `(0, 0)`, `(3, 0)`, `(0, 4)` have integer distances `3, 4, 5` and are not
collinear, so the theorem needs the set to be infinite. -/
theorem control : sqd ((0 : K), (0 : K)) (3, 0) = (3 : ℕ) ^ 2 ∧
    sqd ((0 : K), (0 : K)) (0, 4) = (4 : ℕ) ^ 2 ∧ sqd ((3 : K), (0 : K)) (0, 4) = (5 : ℕ) ^ 2 ∧
    cross ((0 : K), (0 : K)) (3, 0) (0, 4) ≠ 0 := by
  refine ⟨by unfold sqd; push_cast; ring, by unfold sqd; push_cast; ring,
    by unfold sqd; push_cast; ring, by unfold cross; norm_num⟩

end GraphClassics.AnningErdosInfinite
