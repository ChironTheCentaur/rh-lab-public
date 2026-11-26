import Mathlib

/-!
# The quadratic step of "Ihara RH ⇔ Ramanujan"

For a `(q+1)`-regular graph each adjacency eigenvalue `λ` contributes the factor
`1 − λ u + q u²` to `det(I − uA + q u² I)`. This file is the one-eigenvalue statement:

* `quad_root_norm_of_not_real`: a non-real root `u` of `1 − λ u + q u²` (`λ` real) has
  `q ‖u‖² = 1`.
* `ihara_quad_iff`: for `q ≥ 1` and `|λ| ≤ q + 1`, every root `u` of `1 − λ u + q u²` with
  `1/q < ‖u‖ < 1` has `‖u‖ = 1/√q` if and only if `|λ| ≠ q + 1 → |λ| ≤ 2√q`.

Proof. A non-real root and its conjugate are the two roots, so `q (u + ū) = λ` and
`q u ū = 1`. A real root of a real quadratic exists only when `λ² ≥ 4q`; at `λ² = 4q` it is the
double root `λ/(2q)` of norm `1/√q`. For `2√q < |λ| < q + 1` the smaller root
`(|λ| − √(λ² − 4q))/(2q)` (with the sign of `λ`) lies strictly between `1/q` and `1/√q`, and
`λ = ±(q + 1)` gives the roots `±1, ±1/q`, outside the open annulus.
-/

open Complex

noncomputable section

namespace LeanClassics.IharaQuadratic

/-- A non-real root of `1 − λ u + q u²` with real `λ` and `q` has `q ‖u‖² = 1`. -/
lemma quad_root_norm_of_not_real {lam q : ℝ} {u : ℂ} (hu : 1 - lam * u + q * u ^ 2 = 0)
    (him : u.im ≠ 0) : q * ‖u‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re hu
  have himm := congrArg Complex.im hu
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, pow_two,
    sub_im, one_im, mul_im, add_im, zero_re, zero_im] at hre himm
  -- `him`: the imaginary part gives `λ = 2 q Re u`
  have h1 : lam = 2 * q * u.re := by
    have : u.im * (lam - 2 * q * u.re) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h him
    · linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  subst h1
  nlinarith

/-- The quadratic step: for `q ≥ 1` and `|λ| ≤ q + 1`, the roots of `1 − λ u + q u²` in the open
annulus `1/q < ‖u‖ < 1` all lie on `‖u‖ = 1/√q` iff `|λ| = q + 1` or `|λ| ≤ 2√q`. -/
theorem ihara_quad_iff {lam q : ℝ} (hq : 1 ≤ q) (hlam : |lam| ≤ q + 1) :
    (∀ u : ℂ, 1 - lam * u + q * u ^ 2 = 0 → 1 / q < ‖u‖ → ‖u‖ < 1 → ‖u‖ = 1 / Real.sqrt q) ↔
      (|lam| ≠ q + 1 → |lam| ≤ 2 * Real.sqrt q) := by
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hs1 : 1 ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq
  constructor
  · intro hRH hne
    by_contra hgt
    push Not at hgt
    have hlt : |lam| < q + 1 := lt_of_le_of_ne hlam hne
    -- the smaller root `t = (|λ| − √(λ² − 4q)) / (2q)`, signed like `λ`
    set D := lam ^ 2 - 4 * q with hD
    have hD0 : 0 < D := by
      have : (2 * Real.sqrt q) ^ 2 < |lam| ^ 2 := by
        exact pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      rw [sq_abs] at this
      nlinarith
    set r := Real.sqrt D with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hD0
    have hrr : r * r = D := Real.mul_self_sqrt hD0.le
    set t := (|lam| - r) / (2 * q) with ht
    have habs : |lam| ^ 2 = lam ^ 2 := sq_abs lam
    -- bounds `1/q < t < 1/√q`
    have hlam2 : 2 < |lam| := lt_of_le_of_lt (by linarith) hgt
    have ht_lo : 1 / q < t := by
      rw [ht, div_lt_div_iff₀ hq0 (by positivity)]
      -- `2 < |λ| − r` since `(|λ| − 2)² > D`
      have h2 : r < |lam| - 2 := by
        have hsq : r ^ 2 < (|lam| - 2) ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
      nlinarith
    have ht_hi : t < 1 / Real.sqrt q := by
      rw [ht, div_lt_div_iff₀ (by positivity) hs0]
      have h2 : |lam| - 2 * Real.sqrt q < r := by
        have hsq : (|lam| - 2 * Real.sqrt q) ^ 2 < r ^ 2 := by
          have : r ^ 2 = D := by rw [pow_two]; exact hrr
          rw [this]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 hr0.le hsq
      nlinarith
    have ht0 : 0 < t := lt_trans (by positivity) ht_lo
    have ht1 : t < 1 := lt_of_lt_of_le ht_hi (by rw [div_le_one hs0]; exact hs1)
    -- `t` is a root of `1 − |λ| t + q t²`
    have hroot : 1 - |lam| * t + q * t ^ 2 = 0 := by
      rw [ht]; field_simp; nlinarith
    -- `u = sign(λ) t` is a root of `1 − λ u + q u²`
    have hsign : ∃ u : ℝ, |u| = t ∧ 1 - lam * u + q * u ^ 2 = 0 := by
      rcases le_or_gt 0 lam with h | h
      · refine ⟨t, abs_of_pos ht0, ?_⟩; rwa [abs_of_nonneg h] at hroot
      · refine ⟨-t, by rw [abs_neg, abs_of_pos ht0], ?_⟩
        rw [abs_of_neg h] at hroot; nlinarith
    obtain ⟨u, hut, hu⟩ := hsign
    have hu' : 1 - lam * (u : ℂ) + q * (u : ℂ) ^ 2 = 0 := by exact_mod_cast hu
    have hn : ‖(u : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, hut]
    have := hRH u hu' (by rw [hn]; exact ht_lo) (by rw [hn]; exact ht1)
    rw [hn] at this
    exact absurd this (ne_of_lt ht_hi)
  · intro hRam u hu hlo hhi
    by_cases him : u.im = 0
    · -- a real root: `u = x`
      have hux : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [him])
      set x := u.re
      have hx : 1 - lam * x + q * x ^ 2 = 0 := by
        have := hu; rw [hux] at this; exact_mod_cast this
      have hnx : ‖u‖ = |x| := by rw [hux, Complex.norm_real, Real.norm_eq_abs]
      rw [hnx] at hlo hhi ⊢
      by_cases hne : |lam| = q + 1
      · -- `λ = ±(q+1)`: roots `±1, ±1/q`
        exfalso
        have hfac : (1 - |x|) * (1 - q * |x|) = 0 := by
          rcases le_or_gt 0 lam with h | h
          · rw [abs_of_nonneg h] at hne
            rcases le_or_gt 0 x with hx0 | hx0
            · rw [abs_of_nonneg hx0]; subst hne; nlinarith
            · -- a negative root of `1 − λ x + q x²` with `λ > 0` is impossible
              nlinarith [sq_nonneg x]
          · rw [abs_of_neg h] at hne
            rcases le_or_gt 0 x with hx0 | hx0
            · nlinarith [sq_nonneg x]
            · rw [abs_of_neg hx0]; nlinarith
        rcases mul_eq_zero.mp hfac with h | h
        · linarith
        · have : |x| = 1 / q := by field_simp; linarith
          linarith
      · have hle := hRam hne
        -- discriminant: `λ² ≥ 4 q` from the real root, so `λ² = 4q`
        have hdisc : (2 * q * x - lam) ^ 2 = lam ^ 2 - 4 * q := by nlinarith
        have hle2 : lam ^ 2 ≤ 4 * q := by
          have : |lam| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
          rw [sq_abs, mul_pow, Real.sq_sqrt hq0.le] at this; linarith
        have h0 : 2 * q * x - lam = 0 := by nlinarith [sq_nonneg (2 * q * x - lam)]
        -- `x = λ/(2q)` and `q x² = 1` (from `1 − λx + qx² = 0` with `λ = 2qx`)
        have hqx : q * x ^ 2 = 1 := by
          have : lam = 2 * q * x := by linarith
          subst this; nlinarith
        have hx2 : |x| ^ 2 = (1 / Real.sqrt q) ^ 2 := by
          rw [sq_abs, div_pow, Real.sq_sqrt hq0.le]; field_simp; linarith
        exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp hx2
    · have h := quad_root_norm_of_not_real hu him
      have h2 : ‖u‖ ^ 2 = (1 / Real.sqrt q) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hq0.le]; field_simp; linarith
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end LeanClassics.IharaQuadratic
