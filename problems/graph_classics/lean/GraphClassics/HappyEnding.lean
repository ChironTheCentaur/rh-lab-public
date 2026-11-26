import GraphClassics.CupsCaps
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.Rat


/-!
# The happy ending theorem

Among more than `C(2k - 4, k - 2)` points of the plane with distinct `x`-coordinates and no three
collinear, some `k` are in convex position (Erdős and Szekeres, 1935).

* `GraphClassics.HappyEnding.happy_ending`: the theorem, over any linearly ordered field.
* `GraphClassics.HappyEnding.ConvexPosition`: no chosen point is a convex combination of the
  other chosen points.
* `GraphClassics.HappyEnding.triangle_control`: a point inside a triangle is not in convex
  position with its corners, so the definition is not vacuous.

## Proof

`CupsCaps.erdos_szekeres_cups_caps` gives a `k`-cup or a `k`-cap. Along a cup the slopes of
consecutive segments increase, so the slope from the `i`-th to the `j`-th point lies between the
first and last consecutive slopes (a mediant argument). Hence each point of the cup has a line
through it of slope strictly between its two neighbouring slopes with every other point strictly
above, and a linear functional separating one point from the others shows it is not a convex
combination of them. A cap becomes a cup after reflecting `y ↦ -y`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.HappyEnding

open Finset GraphClassics.CupsCaps

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The slope of the segment from `a` to `b`. -/
def sl (a b : K × K) : K := (b.2 - a.2) / (b.1 - a.1)

lemma mediant {a b c d : K} (hb : 0 < b) (hd : 0 < d) (h : a / b ≤ c / d) :
    a / b ≤ (a + c) / (b + d) ∧ (a + c) / (b + d) ≤ c / d := by
  have hbd : 0 < b + d := by linarith
  rw [div_le_div_iff₀ hb hd] at h
  constructor
  · rw [div_le_div_iff₀ hb hbd]; nlinarith
  · rw [div_le_div_iff₀ hbd hd]; nlinarith

variable (q : ℕ → K × K) (k : ℕ)

lemma x_lt (hx : ∀ t, t + 1 < k → (q t).1 < (q (t + 1)).1) :
    ∀ i j, i < j → j < k → (q i).1 < (q j).1 := by
  intro i j hij hjk
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · exact (ih h (by omega)).trans (hx j hjk)
    · exact hx i hjk

lemma sl_lt (hx : ∀ t, t + 1 < k → (q t).1 < (q (t + 1)).1)
    (hc : ∀ t, t + 2 < k → slopeLt (q t) (q (t + 1)) (q (t + 2))) {t : ℕ} (ht : t + 2 < k) :
    sl (q t) (q (t + 1)) < sl (q (t + 1)) (q (t + 2)) := by
  have h1 : 0 < (q (t + 1)).1 - (q t).1 := sub_pos.mpr (hx t (by omega))
  have h2 : 0 < (q (t + 2)).1 - (q (t + 1)).1 := sub_pos.mpr (hx (t + 1) ht)
  unfold sl
  rw [div_lt_div_iff₀ h1 h2]
  exact hc t ht

lemma sl_bounds (hx : ∀ t, t + 1 < k → (q t).1 < (q (t + 1)).1)
    (hc : ∀ t, t + 2 < k → slopeLt (q t) (q (t + 1)) (q (t + 2))) :
    ∀ i j, i < j → j < k →
      sl (q i) (q (i + 1)) ≤ sl (q i) (q j) ∧ sl (q i) (q j) ≤ sl (q (j - 1)) (q j) := by
  intro i j hij hjk
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · obtain ⟨ih1, ih2⟩ := ih h (by omega)
      have hσ : sl (q (j - 1)) (q j) < sl (q j) (q (j + 1)) := by
        have := sl_lt q k hx hc (t := j - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ j), show j - 1 + 2 = j + 1 by omega] at this
      have hb : 0 < (q j).1 - (q i).1 := sub_pos.mpr (x_lt q k hx i j h (by omega))
      have hd : 0 < (q (j + 1)).1 - (q j).1 := sub_pos.mpr (hx j hjk)
      have hm := mediant hb hd (ih2.trans hσ.le)
      have he : sl (q i) (q (j + 1)) = ((q j).2 - (q i).2 + ((q (j + 1)).2 - (q j).2)) /
          ((q j).1 - (q i).1 + ((q (j + 1)).1 - (q j).1)) := by
        unfold sl; congr 1 <;> ring
      rw [he, Nat.add_sub_cancel]
      exact ⟨ih1.trans hm.1, hm.2⟩
    · simp

/-- Each point of a cup lies strictly below a line that has every other point of the cup strictly
above it. -/
lemma exists_sep (hx : ∀ t, t + 1 < k → (q t).1 < (q (t + 1)).1)
    (hc : ∀ t, t + 2 < k → slopeLt (q t) (q (t + 1)) (q (t + 2))) {r : ℕ} (hr : r < k) :
    ∃ m : K, ∀ j < k, j ≠ r → (q r).2 - m * (q r).1 < (q j).2 - m * (q j).1 := by
  obtain ⟨m, hR, hL⟩ : ∃ m : K, (r + 1 < k → m < sl (q r) (q (r + 1))) ∧
      (0 < r → sl (q (r - 1)) (q r) < m) := by
    by_cases h1 : r + 1 < k
    · by_cases h0 : 0 < r
      · have := sl_lt q k hx hc (t := r - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r), show r - 1 + 2 = r + 1 by omega] at this
        exact ⟨(sl (q (r - 1)) (q r) + sl (q r) (q (r + 1))) / 2,
          fun _ => by linarith, fun _ => by linarith⟩
      · exact ⟨sl (q r) (q (r + 1)) - 1, fun _ => by linarith, fun h => absurd h h0⟩
    · exact ⟨sl (q (r - 1)) (q r) + 1, fun h => absurd h h1, fun _ => by linarith⟩
  refine ⟨m, fun j hj hjr => ?_⟩
  rcases lt_or_gt_of_ne hjr with h | h
  · have hd : 0 < (q r).1 - (q j).1 := sub_pos.mpr (x_lt q k hx j r h hr)
    have hb := (sl_bounds q k hx hc j r h hr).2
    have : sl (q j) (q r) < m := hb.trans_lt (hL (by omega))
    unfold sl at this
    rw [div_lt_iff₀ hd] at this
    linarith
  · have hd : 0 < (q j).1 - (q r).1 := sub_pos.mpr (x_lt q k hx r j h hj)
    have hb := (sl_bounds q k hx hc r j h hj).1
    have : m < sl (q r) (q j) := (hR (by omega)).trans_le hb
    unfold sl at this
    rw [lt_div_iff₀ hd] at this
    linarith

/-- `s` is in convex position: no point `q r`, `r ∈ s`, is a convex combination of the points
`q j`, `j ∈ s`, `j ≠ r`. -/
def ConvexPosition {ι : Type*} [DecidableEq ι] (q : ι → K × K) (s : Finset ι) : Prop :=
  ∀ r ∈ s, ∀ w : ι → K, (∀ j ∈ s.erase r, 0 ≤ w j) → ∑ j ∈ s.erase r, w j = 1 →
    ∑ j ∈ s.erase r, w j • q j ≠ q r

/-- A point strictly separated from the others by a linear functional is not a convex
combination of them. -/
lemma convexPosition_of_sep {ι : Type*} [DecidableEq ι] (q : ι → K × K) (s : Finset ι)
    (h : ∀ r ∈ s, ∃ a b : K, ∀ j ∈ s, j ≠ r → a * (q r).1 + b * (q r).2 < a * (q j).1 + b * (q j).2) :
    ConvexPosition q s := by
  intro r hr w hw hsum heq
  obtain ⟨a, b, hab⟩ := h r hr
  obtain ⟨j₀, hj₀, hpos⟩ : ∃ j ∈ s.erase r, 0 < w j := by
    by_contra hc
    push Not at hc
    have : ∑ j ∈ s.erase r, w j ≤ 0 := sum_nonpos hc
    linarith
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have hlt : ∑ j ∈ s.erase r, w j * (a * (q r).1 + b * (q r).2) <
      ∑ j ∈ s.erase r, w j * (a * (q j).1 + b * (q j).2) := by
    apply sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left
        (hab j (mem_of_mem_erase hj) (ne_of_mem_erase hj)).le (hw j hj)
    · exact ⟨j₀, hj₀, mul_lt_mul_of_pos_left
        (hab j₀ (mem_of_mem_erase hj₀) (ne_of_mem_erase hj₀)) hpos⟩
  rw [← sum_mul, hsum, one_mul] at hlt
  have e : ∑ j ∈ s.erase r, w j * (a * (q j).1 + b * (q j).2) =
      a * ∑ j ∈ s.erase r, w j * (q j).1 + b * ∑ j ∈ s.erase r, w j * (q j).2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, h1, h2] at hlt
  exact lt_irrefl _ hlt

end Field

/-- `Tri` read by index: every consecutive triple of positions satisfies `P`. -/
lemma tri_getElem {α : Type*} {P : α → α → α → Prop} :
    ∀ (l : List α), Tri P l → ∀ t (h : t + 2 < l.length), P l[t] l[t + 1] l[t + 2]
  | a :: b :: c :: l, hT, t, h => by
    obtain ⟨h0, hT⟩ := hT
    rcases t with _ | t
    · exact h0
    · have := tri_getElem (b :: c :: l) hT t (by simp at h ⊢; omega)
      simpa using this
  | [], _, t, h => by simp at h
  | [_], _, t, h => by simp at h
  | [_, _], _, t, h => by simp at h

section Main

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma slopeLt_neg (a b c : K × K) :
    slopeLt (a.1, -a.2) (b.1, -b.2) (c.1, -c.2) ↔ slopeGt a b c := by
  unfold slopeLt slopeGt
  constructor <;> intro h <;> linarith

/-- **Erdős–Szekeres (1935), the happy ending theorem.** Among more than `C(2k - 4, k - 2)` points
of the plane with distinct `x`-coordinates (listed in increasing order of `x`) and no three
collinear, some `k` are in convex position. -/
theorem happy_ending {N k : ℕ} (p : Fin N → K × K) (hk : 2 ≤ k)
    (hx : StrictMono fun i => (p i).1)
    (hgen : ∀ i j m : Fin N, i < j → j < m →
      ((p j).2 - (p i).2) * ((p m).1 - (p j).1) ≠ ((p m).2 - (p j).2) * ((p j).1 - (p i).1))
    (hN : (2 * k - 4).choose (k - 2) < N) :
    ∃ s : Finset (Fin N), #s = k ∧ ConvexPosition p s := by
  have hN' : (k + k - 4).choose (k - 2) < N := by rwa [show k + k - 4 = 2 * k - 4 by omega]
  rcases erdos_szekeres_cups_caps p hk hk hgen hN' with ⟨c, hc, ht, hl⟩ | ⟨c, hc, ht, hl⟩
  · let q : ℕ → K × K := fun t => if h : t < c.length then p c[t] else 0
    have hq : ∀ t (h : t < c.length), q t = p c[t] := fun t h => by simp [q, h]
    have hxq : ∀ t, t + 1 < k → (q t).1 < (q (t + 1)).1 := by
      intro t ht1
      rw [hq t (by omega), hq (t + 1) (by omega)]
      exact hx (List.pairwise_iff_getElem.mp hc t (t + 1) (by omega) (by omega) (by omega))
    have hcq : ∀ t, t + 2 < k → slopeLt (q t) (q (t + 1)) (q (t + 2)) := by
      intro t ht2
      rw [hq t (by omega), hq (t + 1) (by omega), hq (t + 2) (by omega)]
      exact tri_getElem c ht t (by omega)
    refine ⟨c.toFinset, ?_, convexPosition_of_sep p _ ?_⟩
    · rw [List.toFinset_card_of_nodup (hc.imp ne_of_lt), hl]
    · intro r hr
      obtain ⟨t0, ht0, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
      obtain ⟨m, hm⟩ := exists_sep q k hxq hcq (r := t0) (by omega)
      refine ⟨-m, 1, fun j hj hjr => ?_⟩
      obtain ⟨t, ht', rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hj)
      have htt : t ≠ t0 := by rintro rfl; exact hjr rfl
      have := hm t (by omega) htt
      rw [hq t0 ht0, hq t ht'] at this
      linarith
  · let q : ℕ → K × K := fun t =>
      if h : t < c.length then ((p c[c.length - 1 - t]).1, -(p c[c.length - 1 - t]).2) else 0
    have hq : ∀ t (h : t < c.length),
        q t = ((p c[c.length - 1 - t]).1, -(p c[c.length - 1 - t]).2) :=
      fun t h => by simp [q, h]
    have hxq : ∀ t, t + 1 < k → (q t).1 < (q (t + 1)).1 := by
      intro t ht1
      rw [hq t (by omega), hq (t + 1) (by omega)]
      exact hx (List.pairwise_iff_getElem.mp hc (c.length - 1 - (t + 1)) (c.length - 1 - t)
        (by omega) (by omega) (by omega))
    have hcq : ∀ t, t + 2 < k → slopeLt (q t) (q (t + 1)) (q (t + 2)) := by
      intro t ht2
      rw [hq t (by omega), hq (t + 1) (by omega), hq (t + 2) (by omega), slopeLt_neg]
      have h3 := tri_getElem c ht (c.length - 1 - (t + 2)) (by omega)
      have e1 : c.length - 1 - (t + 2) + 1 = c.length - 1 - (t + 1) := by omega
      have e2 : c.length - 1 - (t + 2) + 2 = c.length - 1 - t := by omega
      simp only [e1, e2] at h3
      exact h3
    refine ⟨c.toFinset, ?_, convexPosition_of_sep p _ ?_⟩
    · rw [List.toFinset_card_of_nodup (hc.imp ne_of_gt), hl]
    · intro r hr
      obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
      obtain ⟨m, hm⟩ := exists_sep q k hxq hcq (r := c.length - 1 - i0) (by omega)
      refine ⟨-m, -1, fun j hj hjr => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hj)
      have hii : c.length - 1 - i ≠ c.length - 1 - i0 := by
        intro h
        apply hjr
        congr 1
        omega
      have := hm (c.length - 1 - i) (by omega) hii
      rw [hq _ (by omega), hq _ (by omega)] at this
      have e1 : c.length - 1 - (c.length - 1 - i) = i := by omega
      have e2 : c.length - 1 - (c.length - 1 - i0) = i0 := by omega
      simp only [e1, e2] at this
      linarith

end Main

/-- Control: the definition is not vacuous. `(1, 1)` is a convex combination of `(0, 0)`,
`(4, 0)` and `(0, 4)` (weights `1/2, 1/4, 1/4`), so these four points are not in convex
position. -/
theorem triangle_control :
    ¬ ConvexPosition (![(0, 0), (4, 0), (0, 4), (1, 1)] : Fin 4 → ℚ × ℚ) univ := by
  intro h
  have he : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  apply h 3 (mem_univ _) ![1 / 2, 1 / 4, 1 / 4, 0]
  · intro j _
    fin_cases j <;> norm_num
  · rw [he]
    norm_num [Finset.sum_insert]
  · rw [he]
    norm_num [Finset.sum_insert]

end GraphClassics.HappyEnding
