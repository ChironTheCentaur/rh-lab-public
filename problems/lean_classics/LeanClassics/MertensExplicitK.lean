/-
Explicit-constant M(x), rungs 1–2.

Rung 1. `RHLindelof.norm_zeta_le_lin` gives `∃ K, 1 ≤ K ∧ |ζ(s)| ≤ K |Im s|` on Re s ≥ 1/2, |Im s| ≥ 4, with K
taken from PNT+'s `ZetaUpperBnd` (unnamed). Here K = 5: PNT+'s Euler–Maclaurin formula with N = 1 gives
|ζ(s)| ≤ 2 + 2|t|/σ ≤ 2 + 4|t| on 1/2 ≤ σ ≤ 2, |t| ≥ 2 (the same argument as `Lindelof.norm_zeta_le_right`, which
stops at σ ≤ 1), and |ζ(s)| ≤ π²/6 on σ ≥ 2.

Rung 2. `MertensB.inv_bound_at_b` takes K as a hypothesis and contains Z(5/4) = ζ(5/4). With K = 5 and
Z(5/4) ≤ 13/2 (Euler–Maclaurin at s = 5/4: 1 + 4 + 1/2 + 1) the 1/ζ bound has only named constants:

  |ζ(2 − r + it)|⁻¹ ≤ 3 exp(4 log(45/2) + (4 log(45/2))^{1−θ} (6 log(30 t)/δ)^θ),   θ = thetaB b δ.

Nothing in `RHLindelof` or `MertensB` is changed.
-/
import LeanClassics.MertensB

open Complex Real Set Filter Topology
open LeanClassics.RHLindelof LeanClassics.MertensB LeanClassics.SBMGen

noncomputable section

namespace LeanClassics.MertensExplicitK

/-- Euler–Maclaurin (N = 1) on the whole strip 1/2 ≤ Re s ≤ 2: |ζ(s)| ≤ 2 + 4|Im s| for |Im s| ≥ 2. -/
lemma norm_zeta_le_strip {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 4 * |s.im| := by
  set σ := s.re with hσ
  set t := s.im with ht'
  have hs : s = σ + t * I := (Complex.re_add_im s).symm
  have hσ0 : 0 < σ := by linarith
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hs1 : s ≠ 1 := by intro h; apply ht0; rw [ht', h]; simp
  have hs0 : s ≠ 0 := by intro h; apply ht0; rw [ht', h]; simp
  rw [← Zeta0EqZeta (N := 1) one_pos (by rw [← hσ]; exact hσ0) hs1, riemannZeta0_apply]
  have hD := ZetaBnd_aux1 1 le_rfl ⟨hσ0, h2⟩ ht
  simp only [div_cpow_eq_cpow_neg, Nat.cast_one, Real.one_rpow, mul_one] at hD
  rw [← hs] at hD
  have hA : ∑ n ∈ Finset.range (1 + 1), 1 / (n : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  have h1s : ‖(1 : ℂ) - s‖ ≥ 2 := by
    calc ‖(1 : ℂ) - s‖ ≥ |((1 : ℂ) - s).im| := Complex.abs_im_le_norm _
      _ = |t| := by simp [ht']
      _ ≥ 2 := ht
  have hB : ‖-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)‖ ≤ 1 / 2 := by
    rw [Nat.cast_one, Complex.one_cpow, norm_div, norm_neg, norm_one]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hC : ‖-((1 : ℕ) : ℂ) ^ (-s) / 2‖ = 1 / 2 := by
    rw [Nat.cast_one, Complex.one_cpow]; simp
  rw [hA]
  calc ‖1 + (-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) + -((1 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))‖
      ≤ ‖(1 : ℂ)‖ + (‖-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)‖ + ‖-((1 : ℕ) : ℂ) ^ (-s) / 2‖ +
        ‖s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ 1 + (1 / 2 + 1 / 2 + 2 * |t| / σ) := by
        rw [norm_one, hC]
        gcongr
        simpa using hD
    _ ≤ 2 + 4 * |s.im| := by
        rw [← ht']
        have : 2 * |t| / σ ≤ 4 * |t| := by
          rw [div_le_iff₀ hσ0]; nlinarith [abs_nonneg t]
        linarith

/-- **Rung 1.** The ζ growth constant of `RHLindelof.norm_zeta_le_lin`, named: K = 5. -/
theorem norm_zeta_le_five {s : ℂ} (h0 : 1 / 2 ≤ s.re) (ht : 4 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * |s.im| := by
  rcases le_or_gt s.re 2 with h2 | h2
  · have := norm_zeta_le_strip h0 h2 (by linarith)
    linarith
  · have h := norm_zeta_sub_one_le h2.le
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h3 := norm_le_norm_sub_add (riemannZeta s) 1
    rw [norm_one] at h3
    nlinarith

/-- `norm_zeta_le_lin` with its witness exhibited (K = 5). -/
theorem norm_zeta_le_lin_five : 1 ≤ (5 : ℝ) ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ 5 * |s.im| :=
  ⟨by norm_num, fun _ h0 ht => norm_zeta_le_five h0 ht⟩

/-- ζ(5/4) as the real series `Z (5/4)`. -/
lemma zeta_five_quarters_eq : riemannZeta ((5 / 4 : ℝ) : ℂ) = ((Z (5 / 4) : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), Z, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  beta_reduce
  push_cast [Complex.ofReal_cpow hn]
  rfl

/-- Z(5/4) = ζ(5/4) ≤ 13/2 (Euler–Maclaurin, N = 1: 1 + 4 + 1/2 + 1). -/
theorem Z_five_quarters_le : Z (5 / 4) ≤ 13 / 2 := by
  set s : ℂ := ((5 / 4 : ℝ) : ℂ) with hsdef
  have hsre : s.re = 5 / 4 := by simp [hsdef]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  have hs0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  have hZ : Z (5 / 4) = ‖riemannZeta s‖ := by
    rw [hsdef, zeta_five_quarters_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Z_nonneg _)]
  rw [hZ, ← Zeta0EqZeta (N := 1) one_pos (by rw [hsre]; norm_num) hs1, riemannZeta0_apply]
  have hD := ZetaBnd_aux1b 1 le_rfl (σ := 5 / 4) (t := 0) (by norm_num)
  have hs' : ((5 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = s := by simp [hsdef]
  rw [hs'] at hD
  simp only [div_cpow_eq_cpow_neg, Nat.cast_one, Real.one_rpow] at hD
  have hA : ∑ n ∈ Finset.range (1 + 1), 1 / (n : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  have hB : ‖-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)‖ = 4 := by
    rw [Nat.cast_one, Complex.one_cpow, norm_div, norm_neg, norm_one, hsdef]
    have : (1 : ℂ) - ((5 / 4 : ℝ) : ℂ) = ((-1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hC : ‖-((1 : ℕ) : ℂ) ^ (-s) / 2‖ = 1 / 2 := by
    rw [Nat.cast_one, Complex.one_cpow]; simp
  have hsn : ‖s‖ = 5 / 4 := by
    rw [hsdef, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hE : ‖s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤ 1 := by
    rw [norm_mul, hsn]
    have : ‖∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤ 4 / 5 := by
      have h45 : (1 : ℝ) / (5 / 4) = 4 / 5 := by norm_num
      simpa [h45] using hD
    nlinarith [norm_nonneg (∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))]
  rw [hA]
  calc ‖1 + (-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) + -((1 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))‖
      ≤ ‖(1 : ℂ)‖ + (‖-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s)‖ + ‖-((1 : ℕ) : ℂ) ^ (-s) / 2‖ +
        ‖s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ 1 + (4 + 1 / 2 + 1) := by
        rw [norm_one, hB, hC]; linarith
    _ = 13 / 2 := by norm_num

/-- The constant `4 log(3 (Z(5/4) + 1))` of `inv_bound_at_b`, bounded by the named `4 log(45/2)`. -/
lemma M1_le : 4 * Real.log (3 * (Z (5 / 4) + 1)) ≤ 4 * Real.log (45 / 2) := by
  have h := Z_five_quarters_le
  have h0 := Z_nonneg (5 / 4)
  have h3 : 3 * (Z (5 / 4) + 1) ≤ 45 / 2 := by linarith
  have := Real.log_le_log (by positivity) h3
  linarith

/-- **Rung 2.** `inv_bound_at_b` with K = 5 and Z(5/4) ≤ 13/2: given no zeros right of b, for t ≥ 6 and
0 ≤ r ≤ 2 − b − 2δ,
|ζ(2 − r + it)|⁻¹ ≤ 3 exp(4 log(45/2) + (4 log(45/2))^{1−θ} (6 log(30 t)/δ)^θ), θ = thetaB b δ. -/
theorem inv_bound_explicit {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4) {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (2 - b) - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤
      3 * Real.exp (4 * Real.log (45 / 2) +
        (4 * Real.log (45 / 2)) ^ (1 - thetaB b δ) *
        (6 * Real.log (30 * t) / δ) ^ (thetaB b δ)) := by
  have h := inv_bound_at_b hH hb₀ hb₁ hδ0 hδ (K := 5) (by norm_num)
    (fun s h0 ht => norm_zeta_le_five h0 ht) ht hr0 hr
  refine h.trans ?_
  have hθ0 : 0 ≤ thetaB b δ := thetaB_nonneg hb₀ hb₁ hδ
  have hθ1 : thetaB b δ < 1 := thetaB_lt_one hb₀ hb₁ hδ0 hδ
  have hM := M1_le
  have hM0 : 0 ≤ 4 * Real.log (3 * (Z (5 / 4) + 1)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Z_nonneg (5 / 4)]))
  have h30 : (6 : ℝ) * 5 * t = 30 * t := by ring
  rw [h30]
  have hL : 0 ≤ 6 * Real.log (30 * t) / δ := by
    have : 0 ≤ Real.log (30 * t) := Real.log_nonneg (by linarith)
    positivity
  gcongr
