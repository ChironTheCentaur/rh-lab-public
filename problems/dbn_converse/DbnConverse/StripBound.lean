/- rh-lab attribution notice: this file contains text from another repository.
* the statement text of openai/math's quasi-Riemann hypothesis (via `LeanClassics.QuasiRH`): from openai/math (https://github.com/openai/math), commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb,
  file `lean/ComparatorChallenges/QuasiRiemannHypothesis.lean`.
  Copyright its authors (openai/math). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
/-
**De Bruijn's bound from a zero-free half-plane** (a corollary, not a record).

De Bruijn (1950, Thm 13): if every zero of `H_0` lies in the strip `|Im z| ≤ Δ`, then `H_t` has only real
zeros for `t ≥ Δ²/2`. `Bound.lean` proves the case `Δ = 1` (the critical strip, `Λ ≤ 1/2`); this file runs the
same argument for any strip `(Im z)² ≤ D`, `D > 0`:

* `G_zeros_of_strip`: the strip lemma `strip_step`, applied `k` times, shrinks `D` to `D − k a²`;
* with `a² = D/n` and `k = n`, `G (√(D/n)) n` has only real zeros (`G_real_zeros_of_strip`);
* `cosh(√(D/n) u)^n → e^{D u²/2}`, squeezed between `(1 + (D/2)u²/n)^n` and `e^{D u²/2}`, so
  `G (√(D/n)) n → H_{D/2}` pointwise (`tendsto_G_of_nonneg`), and `NormMonoIm` passes to the limit:
  `D/2 ∈ deBruijnNewmanSet` (`mem_deBruijnNewmanSet_of_strip`).

With `H_0(z) = ξ((1 + iz)/2)/8` (`DeBruijnNewman.H_zero_eq`), a zero `w` of `H_0` gives a zero `s = (1 + iw)/2`
of `ξ`, hence of `ζ`, and so does `1 − s` (`ξ(1 − s) = ξ(s)`); `Re s = (1 − Im w)/2`. If `ζ` has no zero with
`Re s > b` then `|Im w| ≤ 2b − 1`, so `D = (2b − 1)²` and

  `Λ ≤ (2b − 1)²/2`                       (`deBruijnNewmanConstant_le_of_zeroFreeRight`, any `b ≥ 1/2`).

Instances (hypotheses are Prop arguments, never `sorry`):
* `b = 7/8`: `Λ ≤ 9/32` (`deBruijnNewmanConstant_le_nine_div_thirtyTwo`), from `OAIQuasiRH`, whose body is
  copied verbatim from `LeanClassics.QuasiRH.OAIQuasiRH` (problems/lean_classics/LeanClassics/QuasiRH.lean). It is
  discharged by `LeanClassics.QuasiRHUncond.oaiQuasiRH` in problems/qrh1_uncond, a package on other pins (Lean
  v4.34.1, Mathlib d13f23b7) that this package (Lean v4.35.0, PNT+ 127b50e) cannot import; the two are joined only
  by the identical statement text, not by a Lean term.
* Liu: `Λ ≤ (2 bLiu − 1)²/2` with `bLiu = 874957019420098947/10^18`
  (`deBruijnNewmanConstant_le_of_liu`), from `LiuHalfPlane`, copied verbatim from
  `LeanClassics.QuasiRH.LiuHalfPlane` (Liu arXiv:2610.12234, not yet refereed; discharged by
  `LeanClassics.QuasiRHLiuUncond` in problems/qrh1_liu_uncond, same caveat on pins).

NOT A RECORD. Platt and Trudgian (2021) published `Λ ≤ 0.2`; Polymath15 (2019) `Λ ≤ 0.22`. `9/32 = 0.28125`.
-/
import DbnConverse.Bound

open Complex Filter Topology Set MeasureTheory DeBruijnNewman
open scoped ComplexConjugate

noncomputable section

namespace DbnConverse

/-! ### A general strip -/

/-- **The strip shrinks**: if every zero of `H_0` has `(Im w)² ≤ D`, every non-real zero of `G a k` has
`(Im z)² ≤ D − k a²`. -/
lemma G_zeros_of_strip {D a : ℝ} (ha : 0 < a) (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) (k : ℕ) :
    ∀ w, G a k w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - k * a ^ 2 := by
  induction k with
  | zero => intro w h; rw [G_zero_eq] at h; right; simpa using hH w h
  | succ k ih =>
    intro w h
    obtain ⟨K, hK, hb⟩ := norm_G_le a k
    rw [G_succ, div_eq_zero_iff] at h
    have h' := h.resolve_right two_ne_zero
    rcases strip_step (differentiable_G a k) (G_neg a k) (G_conj a k) hK (by norm_num)
      (by norm_num) hb (G_zero_ne a k) ha ih w h' with h1 | h1
    · exact Or.inl h1
    · right; push_cast; linarith

lemma G_real_zeros_of_strip {D : ℝ} (hD : 0 < D) (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D)
    {n : ℕ} (hn : 1 ≤ n) : ∀ w, G (Real.sqrt (D / n)) n w = 0 → w.im = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hDn : 0 < D / n := div_pos hD hn0
  intro w h
  rcases G_zeros_of_strip (Real.sqrt_pos.mpr hDn) hH n w h with h1 | h1
  · exact h1
  · have e : (n : ℝ) * Real.sqrt (D / n) ^ 2 = D := by
      rw [Real.sq_sqrt hDn.le]; field_simp
    rw [e, sub_self] at h1
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))

lemma isLaguerrePolya_G_of_strip {D : ℝ} (hD : 0 < D) (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D)
    {n : ℕ} (hn : 1 ≤ n) : LaguerrePolya.IsLaguerrePolya (G (Real.sqrt (D / n)) n) := by
  obtain ⟨K, hK, hb⟩ := norm_G_le (Real.sqrt (D / n)) n
  exact LaguerrePolya.isLaguerrePolya_of_even (differentiable_G _ n) (G_neg _ n) hK
    (by norm_num) (by norm_num) hb (G_zero_ne _ n) (G_zero_im _ n) (G_real_zeros_of_strip hD hH hn)

lemma cosh_pow_le_of_nonneg {D : ℝ} (hD : 0 ≤ D) (n : ℕ) (u : ℝ) :
    Real.cosh (Real.sqrt (D / n) * u) ^ n ≤ Real.exp (D / 2 * u ^ 2) := by
  calc Real.cosh (Real.sqrt (D / n) * u) ^ n
      ≤ Real.exp ((Real.sqrt (D / n) * u) ^ 2 / 2) ^ n :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
    _ = Real.exp (n * (D / n) * u ^ 2 / 2) := by
        rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (div_nonneg hD (Nat.cast_nonneg n))]; ring_nf
    _ ≤ Real.exp (D / 2 * u ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have : (n : ℝ) * (D / n) ≤ D := by
          rcases eq_or_ne n 0 with h | h
          · simp [h, hD]
          · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
            exact le_of_eq (by field_simp)
        nlinarith [mul_nonneg (sub_nonneg.mpr this) (sq_nonneg u)]

lemma tendsto_cosh_pow_of_nonneg {D : ℝ} (hD : 0 ≤ D) (u : ℝ) :
    Tendsto (fun n : ℕ => Real.cosh (Real.sqrt (D / n) * u) ^ n) atTop
      (𝓝 (Real.exp (D / 2 * u ^ 2))) := by
  have hlow := Real.tendsto_one_add_div_pow_exp (D / 2 * u ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => cosh_pow_le_of_nonneg hD n u)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ D / 2 * u ^ 2 := mul_nonneg (div_nonneg hD two_pos.le) (sq_nonneg u)
  refine pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hc hn0.le)) ?_ n
  have := one_add_sq_div_two_le_cosh (Real.sqrt (D / n) * u)
  rw [mul_pow, Real.sq_sqrt (div_nonneg hD hn0.le)] at this
  rw [show D / 2 * u ^ 2 / (n : ℝ) = D / n * u ^ 2 / 2 by ring]
  exact this

/-- `G (√(D/n)) n → H_{D/2}` pointwise. -/
lemma tendsto_G_of_nonneg {D : ℝ} (hD : 0 ≤ D) (z : ℂ) :
    Tendsto (fun n : ℕ => G (Real.sqrt (D / n)) n z) atTop (𝓝 (H (D / 2) z)) := by
  unfold G H
  refine tendsto_integral_of_dominated_convergence
    (fun u => ‖((Real.exp (D / 2 * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖)
    (fun n => (integrable_G _ n z).aestronglyMeasurable.restrict)
    (integrable_H (D / 2) z).norm.integrableOn ?_ ?_
  · intro n
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cosh_pow_le_of_nonneg hD n u) (abs_nonneg _)) (norm_nonneg _)
  · refine Eventually.of_forall fun u => ?_
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_cosh_pow_of_nonneg hD u).mul_const (Φ u))).mul_const (Complex.cos (z * u))
    exact h

/-- **De Bruijn's strip theorem**: if every zero of `H_0` has `(Im w)² ≤ D` with `D > 0`, then
`H_{D/2}` has only real zeros. -/
theorem mem_deBruijnNewmanSet_of_strip {D : ℝ} (hD : 0 < D)
    (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : D / 2 ∈ deBruijnNewmanSet := by
  have hmono : LaguerrePolya.NormMonoIm (H (D / 2)) :=
    LaguerrePolya.NormMonoIm.of_tendsto (l := atTop)
      (F := fun n : ℕ => G (Real.sqrt (D / n)) n)
      ((eventually_ge_atTop 1).mono fun n hn => (isLaguerrePolya_G_of_strip hD hH hn).normMonoIm)
      (tendsto_G_of_nonneg hD.le)
  intro z hz
  exact hmono.im_eq_zero (differentiable_H _) ⟨0, H_zero_ne_zero _⟩ hz

/-- The same with `D ≥ 0` (at `D = 0` every zero of `H_0` is real). -/
theorem mem_deBruijnNewmanSet_of_strip' {D : ℝ} (hD : 0 ≤ D)
    (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : D / 2 ∈ deBruijnNewmanSet := by
  rcases hD.lt_or_eq with hD | rfl
  · exact mem_deBruijnNewmanSet_of_strip hD hH
  · intro z hz
    rw [zero_div] at hz
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm (hH z hz) (sq_nonneg _))

/-- **`Λ ≤ D/2`** when every zero of `H_0` has `(Im w)² ≤ D`. -/
theorem deBruijnNewmanConstant_le_of_strip {D : ℝ} (hD : 0 ≤ D)
    (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : deBruijnNewmanConstant ≤ ((D / 2 : ℝ) : EReal) :=
  sInf_le ⟨D / 2, mem_deBruijnNewmanSet_of_strip' hD hH, rfl⟩

/-! ### From a zero-free half-plane -/

/-- `ζ` has no zero with `Re s > b`. The body is `LeanClassics.SBMGen.ZeroFreeRight` verbatim. -/
def ZetaZeroFreeRight (b : ℝ) : Prop := ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b

/-- A zero of `ξ` is a zero of `ζ`. -/
lemma riemannZeta_eq_zero_of_xi_eq_zero {s : ℂ} (h : xi s = 0) : riemannZeta s = 0 := by
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_xi_eq_zero h
  have hs0 : s ≠ 0 := fun e => by rw [e] at h0; simp at h0
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; simp at h1
  rw [riemannZeta_def_of_ne_zero hs0]
  have hc : completedRiemannZeta s = 0 := by
    rw [← xi_eq_completed hs0 hs1] at h
    have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have : s * (s - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs0 h2) two_ne_zero
    exact (mul_eq_zero.mp h).resolve_left this
  rw [hc, zero_div]

/-- If `ζ` is zero-free to the right of `b`, every zero of `H_0` has `|Im w| ≤ 2b − 1`. -/
lemma H_zero_im_sq_le_of_zeroFreeRight {b : ℝ} (hb : ZetaZeroFreeRight b) {w : ℂ} (h : H 0 w = 0) :
    w.im ^ 2 ≤ (2 * b - 1) ^ 2 := by
  rw [H_zero_eq, div_eq_zero_iff] at h
  have hx := h.resolve_right (by norm_num)
  have h1 := hb _ (riemannZeta_eq_zero_of_xi_eq_zero hx)
  have h2 := hb _ (riemannZeta_eq_zero_of_xi_eq_zero ((xi_one_sub _).trans hx))
  have e1 : ((1 + I * w) / 2).re = (1 - w.im) / 2 := by simp; ring
  have e2 : (1 - (1 + I * w) / 2).re = (1 + w.im) / 2 := by simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have hl : w.im ≤ 2 * b - 1 := by linarith
  have hu : 1 - 2 * b ≤ w.im := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- **`Λ ≤ (2b − 1)²/2`** when `ζ` has no zero with `Re s > b`, `b ≥ 1/2` (de Bruijn's strip theorem with
the strip of half-width `2b − 1`). -/
theorem deBruijnNewmanConstant_le_of_zeroFreeRight {b : ℝ} (hb1 : 1 / 2 ≤ b)
    (hb : ZetaZeroFreeRight b) :
    deBruijnNewmanConstant ≤ (((2 * b - 1) ^ 2 / 2 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_of_strip (sq_nonneg _) fun _ h => H_zero_im_sq_le_of_zeroFreeRight hb h

/-! ### Instances -/

/-- openai/math's quasi-Riemann hypothesis; the body is `LeanClassics.QuasiRH.OAIQuasiRH` verbatim. -/
def OAIQuasiRH : Prop :=
  ∀ {s : ℂ} (hs : (7 / 8 : ℝ) < s.re), riemannZeta s ≠ 0

/-- The statement of `liu_zeta_halfplane`; the body is `LeanClassics.QuasiRH.LiuHalfPlane` verbatim. -/
def LiuHalfPlane : Prop :=
  ∃ x : ℝ, 38858/100000 ≤ x ∧ x ≤ 38859/100000 ∧
      1188*x^3 - 2160*x^2 + 171*x + 190 = 0 ∧
      (∀ y : ℝ, 38858/100000 ≤ y → y ≤ 38859/100000 →
          1188*y^3 - 2160*y^2 + 171*y + 190 = 0 → y = x) ∧
      (874957019420098946/10^18 : ℝ) < (18*x+7)/(18*x+9) ∧
      (18*x+7)/(18*x+9) < 874957019420098947/10^18 ∧
      (18*x+7)/(18*x+9) < 7/8 ∧
      ∀ s : ℂ, (18*x+7)/(18*x+9) < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- Liu's exponent rounded up to 18 decimals; `LeanClassics.QuasiRH.bLiu` verbatim. -/
def bLiu : ℝ := 874957019420098947 / 10 ^ 18

lemma zetaZeroFreeRight_of_oai (H : OAIQuasiRH) : ZetaZeroFreeRight (7 / 8) := fun s hs =>
  not_lt.mp fun hlt => H hlt hs

lemma zetaZeroFreeRight_of_liu (H : LiuHalfPlane) : ZetaZeroFreeRight bLiu := by
  obtain ⟨x, -, -, -, -, -, hup, -, hz⟩ := H
  intro s hs
  by_contra hlt
  push_neg at hlt
  have hlt' : (18 * x + 7) / (18 * x + 9) < s.re := lt_trans (by simpa [bLiu] using hup) hlt
  rcases eq_or_ne s 1 with rfl | h1
  · exact riemannZeta_one_ne_zero hs
  · exact hz s hlt' h1 hs

/-- **`Λ ≤ 9/32`** from the half-plane `Re s > 7/8`. Not a record: Platt–Trudgian have `Λ ≤ 0.2`. -/
theorem deBruijnNewmanConstant_le_nine_div_thirtyTwo (H : OAIQuasiRH) :
    deBruijnNewmanConstant ≤ ((9 / 32 : ℝ) : EReal) := by
  have h := deBruijnNewmanConstant_le_of_zeroFreeRight (by norm_num) (zetaZeroFreeRight_of_oai H)
  rw [show (2 * (7 / 8 : ℝ) - 1) ^ 2 / 2 = 9 / 32 by norm_num] at h
  exact h

/-- **`Λ ≤ (2 bLiu − 1)²/2`** from Liu's half-plane; the exact rational is
`140592766412404458880801111270508809/500000000000000000000000000000000000 ≈ 0.28119`. -/
theorem deBruijnNewmanConstant_le_of_liu (H : LiuHalfPlane) :
    deBruijnNewmanConstant ≤
      ((140592766412404458880801111270508809 / 500000000000000000000000000000000000 : ℝ) : EReal) := by
  have h := deBruijnNewmanConstant_le_of_zeroFreeRight
    (by unfold bLiu; norm_num) (zetaZeroFreeRight_of_liu H)
  rw [show (2 * bLiu - 1) ^ 2 / 2 =
      (140592766412404458880801111270508809 / 500000000000000000000000000000000000 : ℝ) by
    unfold bLiu; norm_num] at h
  exact h

end DbnConverse
