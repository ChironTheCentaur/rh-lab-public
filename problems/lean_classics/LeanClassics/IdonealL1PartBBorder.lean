/-
**idoneal route C, Part B, step 3: Λ_sym′/Λ_sym on the border of the square contour.**

The χ-analogues of `Zeta23.XiPrime.ZeroFree.norm_logDeriv_xi_le_goodHeight` and `norm_logDeriv_xi_le_border`, for
Λ_sym = `Zeta23.ThmE.completedLSym χ`, χ primitive and odd mod q > 1. Given a height R ≥ 2 at which L(·, χ) ≠ 0 and
‖L′/L‖ ≤ B on the horizontal segments Im p = ±R, 1/2 ≤ Re p ≤ 2 (what `Zeta23.ThmE.good_heights_chi` supplies), the
bound ‖Λ_sym′/Λ_sym‖ ≤ C (B + log(2 + R)) holds on the whole border of [1 − R, R] × [−R, R]:

* `logDeriv_completedLSym_eq_odd`: Λ_sym′/Λ_sym(w) = L′/L(w) + ½ log q − ½ log π + ½ ψ((w+1)/2) on Re w > 0, L(w) ≠ 0;
* `norm_logDeriv_completedLSym_le_goodHeight`: the bound on Im = ±R, −1/2 ≤ Re ≤ 3/2. The left half 1/2 > Re w uses
  the fold Λ_sym′/Λ_sym(1 − s̄) = −conj Λ_sym′/Λ_sym(s) (`logDeriv_completedLSym_one_sub_conj`) with s = 1 − w̄;
* `norm_logDeriv_completedLSym_le_border`: the whole border; Re ≥ 3/2 from `norm_logDeriv_completedLSym_le_far`,
  Re ≤ −1/2 by the fold.
-/
import LeanClassics.IdonealL1PartBFar
import Zeta23.ThmE.FoldChi

open Complex
open scoped ComplexConjugate

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

open Zeta23.ThmE Zeta23.XiPrime.ZeroFree

/-- Λ_sym′/Λ_sym = L′/L + ½ log q − ½ log π + ½ ψ((w+1)/2) for odd χ ≠ 1, Re w > 0, L(w) ≠ 0. -/
theorem logDeriv_completedLSym_eq_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ1 : χ ≠ 1) (hodd : χ.Odd) {w : ℂ} (hw0 : 0 < w.re) (hL : DirichletCharacter.LFunction χ w ≠ 0) :
    logDeriv (completedLSym χ) w = logDeriv (DirichletCharacter.LFunction χ) w
      + ((Real.log q : ℂ) / 2 + (-(Real.log Real.pi : ℂ) / 2
        + (1 / 2 : ℂ) * Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2))) := by
  rw [logDeriv_completedLSym_split hq hχ1 hw0 hL]
  have harch : (fun z : ℂ => (q : ℂ) ^ (z / 2) * DirichletCharacter.gammaFactor χ z) = archChi q 1 := by
    funext z
    rw [hodd.gammaFactor_def, archChi, Nat.cast_one]
  rw [harch, logDeriv_archChi q 1 hw0]

/-- The fold, in the form used below: ‖Λ_sym′/Λ_sym(w)‖ = ‖Λ_sym′/Λ_sym(1 − w̄)‖. -/
theorem norm_logDeriv_completedLSym_fold {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hprim : χ.IsPrimitive) (w : ℂ) :
    ‖logDeriv (completedLSym χ) w‖ = ‖logDeriv (completedLSym χ) (1 - conj w)‖ := by
  have h := logDeriv_completedLSym_one_sub_conj hq hprim (1 - conj w)
  have e : 1 - conj (1 - conj w) = w := by simp
  rw [e] at h
  rw [h, norm_neg, Complex.norm_conj]

/-- **Good-height bound**: on Im w = ±R, −1/2 ≤ Re w ≤ 3/2, ‖Λ_sym′/Λ_sym(w)‖ ≤ C (B + log(2 + R)) whenever
L ≠ 0 and ‖L′/L‖ ≤ B on Im = ±R, 1/2 ≤ Re ≤ 2. -/
theorem norm_logDeriv_completedLSym_le_goodHeight {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 1 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ w : ℂ, (w.im = R ∨ w.im = -R) → -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
        ‖logDeriv (completedLSym χ) w‖ ≤ C * (B + Real.log (2 + R)) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  obtain ⟨Cψ, hCψ, hψ⟩ := Zeta23.XiPrime.ZeroFree.norm_digamma_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (NeZero.pos q))
  set K : ℝ := Real.log q / 2 + Real.log Real.pi / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Cψ + K / Real.log 2 + 1, by positivity, fun B R hB hR hgood => ?_⟩
  have hlogR : Real.log 2 ≤ Real.log (2 + R) := Real.log_le_log two_pos (by linarith)
  have hlogR0 : 0 ≤ Real.log (2 + R) := hlog2.le.trans hlogR
  -- the right half 1/2 ≤ Re w ≤ 3/2
  have aux : ∀ w : ℂ, (w.im = R ∨ w.im = -R) → 1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖logDeriv (completedLSym χ) w‖ ≤ (Cψ + K / Real.log 2 + 1) * (B + Real.log (2 + R)) := by
    intro w him h1 h2
    have habs : |w.im| = R := by
      rcases him with h | h
      · rw [h, abs_of_pos (by linarith)]
      · rw [h, abs_neg, abs_of_pos (by linarith)]
    have hw0 : 0 < w.re := by linarith
    obtain ⟨hLne, hLb⟩ := hgood w him h1 (by linarith)
    rw [logDeriv_completedLSym_eq_odd hq hχ1 hodd hw0 hLne]
    -- ψ((w+1)/2)
    have hz : 1 / 2 ≤ ((w + ((1 : ℕ) : ℂ)) / 2).re := by
      simp only [Complex.div_re, Complex.add_re, Nat.cast_one, Complex.one_re, Complex.re_ofNat,
        Complex.normSq_ofNat, Complex.add_im, Complex.one_im, Complex.im_ofNat, mul_zero, add_zero]
      ring_nf
      nlinarith
    have hnw : ‖w‖ ≤ 3 / 2 + R := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 3 / 2 + R := by rw [habs, abs_of_pos hw0]; linarith
    have hnz : 2 + ‖(w + ((1 : ℕ) : ℂ)) / 2‖ ≤ (2 + R) ^ 2 := by
      rw [norm_div, Complex.norm_ofNat, Nat.cast_one]
      have := norm_add_le w 1
      rw [norm_one] at this
      nlinarith
    have hψw : ‖Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)‖ ≤ Cψ * (2 * Real.log (2 + R)) := by
      refine (hψ _ hz).trans (mul_le_mul_of_nonneg_left ?_ hCψ.le)
      rw [show (2 : ℝ) * Real.log (2 + R) = Real.log ((2 + R) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) hnz
    have e1 : ‖(Real.log q : ℂ) / 2‖ = Real.log q / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogq, Complex.norm_ofNat]
    have e2 : ‖-(Real.log Real.pi : ℂ) / 2‖ = Real.log Real.pi / 2 := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogπ, Complex.norm_ofNat]
    have e3 : ‖(1 / 2 : ℂ) * Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)‖
        = 1 / 2 * ‖Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)‖ := by
      rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hs1 := norm_add_le (logDeriv (DirichletCharacter.LFunction χ) w)
      ((Real.log q : ℂ) / 2 + (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) *
        Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2)))
    have hs2 := norm_add_le ((Real.log q : ℂ) / 2) (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) *
        Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2))
    have hs3 := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) *
        Complex.digamma ((w + ((1 : ℕ) : ℂ)) / 2))
    rw [e3, e2] at hs3
    rw [e1] at hs2
    have hKlog : K ≤ K / Real.log 2 * Real.log (2 + R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogR hK0
    have hCB : 0 ≤ (Cψ + K / Real.log 2) * B := by positivity
    have hKB : 0 ≤ (K / Real.log 2) * B := by positivity
    have hψB : 0 ≤ Cψ * B := by positivity
    nlinarith
  intro w him h1 h2
  rcases le_or_gt (1 / 2 : ℝ) w.re with hre | hre
  · exact aux w him hre h2
  · rw [norm_logDeriv_completedLSym_fold hq hprim w]
    apply aux (1 - conj w)
    · simpa using him
    · simp; linarith
    · simp; linarith

/-- **Border bound**: ‖Λ_sym′/Λ_sym‖ ≤ C (B + log(2 + R)) on the whole border of [1 − R, R] × [−R, R], for a good
height R ≥ 2 in the sense of `norm_logDeriv_completedLSym_le_goodHeight`. -/
theorem norm_logDeriv_completedLSym_le_border {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 2 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ p ∈ RectangleBorder (zc R) (wc R),
        ‖logDeriv (completedLSym χ) p‖ ≤ C * (B + Real.log (2 + R)) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  obtain ⟨C₁, hC₁, hmid⟩ := norm_logDeriv_completedLSym_le_goodHeight hq hprim hodd
  obtain ⟨C₂, hC₂, hfar⟩ := norm_logDeriv_completedLSym_le_far hq hχ1 hodd
  refine ⟨C₁ + 2 * C₂, by positivity, fun B R hB hR hgood p hp => ?_⟩
  have hlog0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hLl : Real.log (2 + R) ≤ B + Real.log (2 + R) := by linarith
  have hpR : p ∈ Rectangle (zc R) (wc R) := rectangleBorder_subset_rectangle _ _ hp
  have hmem : (1 - R ≤ p.re ∧ p.re ≤ R) ∧ (-R ≤ p.im ∧ p.im ≤ R) := by
    simpa only [Rectangle, Complex.mem_reProdIm, zc_re, zc_im, wc_re, wc_im,
      Set.uIcc_of_le (show (1 - R : ℝ) ≤ R by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc] using hpR
  have hpn : ‖p‖ ≤ 2 * R := by
    calc ‖p‖ ≤ |p.re| + |p.im| := Complex.norm_le_abs_re_add_abs_im p
      _ ≤ R + R := add_le_add (abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩)
          (abs_le.mpr ⟨hmem.2.1, hmem.2.2⟩)
      _ = 2 * R := by ring
  have hlogq : ∀ z : ℂ, ‖z‖ ≤ 2 * R + 2 → Real.log (2 + ‖z‖) ≤ 2 * Real.log (2 + R) := by
    intro z hz
    have e : 2 * Real.log (2 + R) = Real.log ((2 + R) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    nlinarith [norm_nonneg z]
  have hR' : ∀ z : ℂ, ‖z‖ ≤ 2 * R + 2 → 3 / 2 ≤ z.re →
      ‖logDeriv (completedLSym χ) z‖ ≤ 2 * C₂ * Real.log (2 + R) := by
    intro z hz hre
    calc ‖logDeriv (completedLSym χ) z‖ ≤ C₂ * Real.log (2 + ‖z‖) := hfar z hre
      _ ≤ C₂ * (2 * Real.log (2 + R)) := mul_le_mul_of_nonneg_left (hlogq z hz) hC₂.le
      _ = 2 * C₂ * Real.log (2 + R) := by ring
  have hL' : ∀ z : ℂ, ‖z‖ ≤ 2 * R + 1 → z.re ≤ -1 / 2 →
      ‖logDeriv (completedLSym χ) z‖ ≤ 2 * C₂ * Real.log (2 + R) := by
    intro z hz hre
    rw [norm_logDeriv_completedLSym_fold hq hprim z]
    apply hR' (1 - conj z)
    · calc ‖1 - conj z‖ ≤ ‖(1 : ℂ)‖ + ‖conj z‖ := norm_sub_le _ _
        _ ≤ 2 * R + 2 := by rw [norm_one, Complex.norm_conj]; linarith
    · simp; linarith
  have htot : ‖logDeriv (completedLSym χ) p‖ ≤ 2 * C₂ * Real.log (2 + R) ∨
      ‖logDeriv (completedLSym χ) p‖ ≤ C₁ * (B + Real.log (2 + R)) := by
    rcases le_or_gt (3 / 2 : ℝ) p.re with h1 | h1
    · exact Or.inl (hR' p (by linarith) h1)
    rcases le_or_gt p.re (-1 / 2 : ℝ) with h2 | h2
    · exact Or.inl (hL' p (by linarith) h2)
    right
    have him : p.im = R ∨ p.im = -R := by
      simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
        zc_re, zc_im, wc_re, wc_im] at hp
      rcases hp with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
      · exact Or.inr h'
      · exfalso; linarith
      · exact Or.inl h'
      · exfalso; linarith
    exact hmid B R hB (by linarith) hgood p him (by linarith) (by linarith)
  rcases htot with h | h
  · calc ‖logDeriv (completedLSym χ) p‖ ≤ 2 * C₂ * Real.log (2 + R) := h
      _ ≤ 2 * C₂ * (B + Real.log (2 + R)) := mul_le_mul_of_nonneg_left hLl (by positivity)
      _ ≤ (C₁ + 2 * C₂) * (B + Real.log (2 + R)) := by nlinarith
  · calc ‖logDeriv (completedLSym χ) p‖ ≤ C₁ * (B + Real.log (2 + R)) := h
      _ ≤ (C₁ + 2 * C₂) * (B + Real.log (2 + R)) := by nlinarith

end LeanClassics.IdonealL1
