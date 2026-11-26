/-
de la Vallée Poussin's zero-free region with explicit constants:

* `riemannZeta_ne_zero_of_explicit_region`: ζ(s) ≠ 0 whenever |t| ≥ 1 and σ ≥ 1 − 1/(150 log(|t| + 2));
* `riemannZeta_ne_zero_of_explicit_region_large`: ζ(s) ≠ 0 whenever |t| ≥ e¹⁶ and σ ≥ 1 − 1/(40 log |t|);
* `four_div_le`: the explicit 3-4-1 inequality behind both, for a nontrivial zero β + iγ with |γ| ≥ 1
  and 1 < σ ≤ 1 + 1/20,  4/(σ − β) ≤ 3/(σ − 1) + 2 log(|γ| + 6) + (1/2) log(2|γ| + 6) + 19/4.

`LeanClassics.DVP` proves the region with a constant that is not explicit, because it takes zeta23's
non-explicit bound ‖Γℝ'/Γℝ(w)‖ ≤ C log(2 + ‖w‖). Here that bound is replaced by the explicit one-sided
estimate Re Γℝ'/Γℝ(s) ≤ (1/2) log(‖s‖ + 4) − 1/2 for Re s ≥ 1 (`re_logDeriv_Gammaℝ_le`), from
ψ(z) = ψ(z + 2) − 1/z − 1/(z + 1) and the Binet-type bound ‖ψ(w) − log w‖ ≤ 1/(Re w − 1) for Re w ≥ 2
(Arda's `ZeroFreeBridge.norm_digamma_sub_log_le`, vendored in `LeanClassics.ArdaDigamma`). The rest is
`LeanClassics.DVP`'s argument (3 + 4 cos θ + cos 2θ ≥ 0 and zeta23's
Re ξ'/ξ(s) = ∑_ρ m_ρ (σ − β)/|s − ρ|²) with every constant written out:
σ = 1 + (1/22)/log(|γ| + 2) for the first form and σ = 1 + 0.16/log |γ| for the second.
-/
import LeanClassics.DVP
import LeanClassics.ArdaDigamma

open Complex
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

noncomputable section

namespace LeanClassics.DVPExplicit

open LeanClassics.DVP

/-- Re ψ(z) ≤ log ‖z + 2‖ + 1/(Re z + 1) for Re z > 0. -/
lemma re_digamma_le {z : ℂ} (hz : 0 < z.re) :
    (Complex.digamma z).re ≤ Real.log ‖z + 2‖ + 1 / (z.re + 1) := by
  have hsh := ZeroFreeBridge.digamma_eq_shift_sub hz 2
  have h2 : (z + ((2 : ℕ) : ℂ)) = z + 2 := by norm_num
  rw [h2] at hsh
  have hre2 : (2 : ℝ) ≤ (z + 2).re := by simp; linarith
  have hB := ZeroFreeBridge.norm_digamma_sub_log_le hre2
  have hre2' : (z + 2).re - 1 = z.re + 1 := by simp; ring
  rw [hre2'] at hB
  have hlog : (Complex.log (z + 2)).re = Real.log ‖z + 2‖ := Complex.log_re _
  have hψ : (Complex.digamma (z + 2)).re ≤ Real.log ‖z + 2‖ + 1 / (z.re + 1) := by
    have := (Complex.re_le_norm (Complex.digamma (z + 2) - Complex.log (z + 2))).trans hB
    rw [Complex.sub_re, hlog] at this
    linarith
  have hinv : ∀ k ∈ Finset.range 2, 0 ≤ ((z + (k : ℂ))⁻¹).re := by
    intro k _
    rw [Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.add_re, Complex.natCast_re]
    positivity
  have hsum : 0 ≤ (∑ k ∈ Finset.range 2, (z + (k : ℂ))⁻¹).re := by
    rw [Complex.re_sum]; exact Finset.sum_nonneg hinv
  rw [hsh, Complex.sub_re]
  linarith

lemma log_two_pi_gt : (5 : ℝ) / 3 < Real.log (2 * Real.pi) := by
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h2 := Real.log_two_gt_d9
  have h6 : Real.log 6 < Real.log (2 * Real.pi) :=
    Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_three])
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

/-- **Explicit digamma input.** Re Γℝ'/Γℝ(s) ≤ (1/2) log(‖s‖ + 4) − 1/2 for Re s ≥ 1. -/
theorem re_logDeriv_Gammaℝ_le {s : ℂ} (hs : 1 ≤ s.re) :
    (logDeriv Complex.Gammaℝ s).re ≤ Real.log (‖s‖ + 4) / 2 - 1 / 2 := by
  rw [Zeta23.RvM.logDeriv_Gammaℝ (by linarith)]
  have hz : 0 < (s / 2).re := by simp; linarith
  have hψ := re_digamma_le hz
  have hzre : (s / 2).re = s.re / 2 := by simp
  have hfrac : 1 / ((s / 2).re + 1) ≤ 2 / 3 := by
    rw [hzre, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hnorm : ‖s / 2 + 2‖ = ‖s + 4‖ / 2 := by
    rw [show s / 2 + 2 = (s + 4) / 2 by ring, norm_div, Complex.norm_ofNat]
  have hpos : 0 < ‖s + 4‖ := by
    rw [norm_pos_iff]; intro h
    have := congrArg Complex.re h; simp at this; linarith
  have hlog : Real.log ‖s / 2 + 2‖ ≤ Real.log (‖s‖ + 4) - Real.log 2 := by
    rw [hnorm, Real.log_div hpos.ne' (by norm_num)]
    have : ‖s + 4‖ ≤ ‖s‖ + 4 := by
      calc ‖s + 4‖ ≤ ‖s‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ + 4 := by rw [Complex.norm_ofNat]
    linarith [Real.log_le_log hpos this]
  have hre : (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2)).re
      = -Real.log Real.pi / 2 + (Complex.digamma (s / 2)).re / 2 := by
    simp [Complex.add_re, Complex.mul_re]; ring
  rw [hre]
  have h2π : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have := log_two_pi_gt
  linarith

/-- Re L(σ + it) ≤ (1/2) log(|t| + 6) − 1/2 + σ/(σ² + t²) + (σ − 1)/((σ − 1)² + t²) for 1 < σ ≤ 2,
where L = Γℝ'/Γℝ + 1/s + 1/(s − 1). -/
lemma Lfn_re_le_explicit {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (Lfn ((σ : ℂ) + t * I)).re ≤ Real.log (|t| + 6) / 2 - 1 / 2 + σ / (σ ^ 2 + t ^ 2)
      + (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  unfold Lfn
  rw [Complex.add_re, Complex.add_re]
  have hG := re_logDeriv_Gammaℝ_le (s := s) (by rw [hre]; linarith)
  have hnorm : ‖s‖ ≤ σ + |t| := by
    calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = σ + |t| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hlog : Real.log (‖s‖ + 4) ≤ Real.log (|t| + 6) :=
    Real.log_le_log (by positivity) (by linarith)
  have h1 : ((1 : ℂ) / s).re = σ / (σ ^ 2 + t ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]; ring_nf
  have h2 : ((1 : ℂ) / (s - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him, sub_zero]
    ring_nf
  rw [h1, h2]
  linarith

lemma log_six_lt_two : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

/-- **The explicit 3-4-1 inequality.** For a nontrivial zero β + iγ of ζ with |γ| ≥ 1 and
1 < σ ≤ 1 + 1/20:  4/(σ − β) ≤ 3/(σ − 1) + 2 log(|γ| + 6) + (1/2) log(2|γ| + 6) + 19/4. -/
theorem four_div_le (ρ₀ : ℂ) (hρ₀ : IsNontrivialZero ρ₀) (hγ : 1 ≤ |ρ₀.im|) {σ : ℝ} (hσ1 : 1 < σ)
    (hσ2 : σ ≤ 1 + 1 / 20) :
    4 / (σ - ρ₀.re) ≤ 3 / (σ - 1) + 2 * Real.log (|ρ₀.im| + 6)
      + Real.log (2 * |ρ₀.im| + 6) / 2 + 19 / 4 := by
  set γ : ℝ := ρ₀.im with hγdef
  set β : ℝ := ρ₀.re with hβdef
  have hβ1 : β < 1 := hρ₀.2.2
  have hσβ : 0 < σ - β := by linarith
  have hσ1' : 0 < σ - 1 := by linarith
  have hγ2 : 1 ≤ γ ^ 2 := by nlinarith [sq_abs γ, abs_nonneg γ]
  -- E0 at σ
  have E0 : -ell σ ≤ 3 / 2 + 1 / (σ - 1) := by
    have h := neg_ell_le_Lfn (s := (σ : ℂ)) (by simpa using hσ1)
    have hL := Lfn_re_le_explicit hσ1 (by linarith) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hL
    have hl6 := log_six_lt_two
    have a1 : σ / (σ ^ 2 + 0 ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have a2 : (σ - 1) / ((σ - 1) ^ 2 + 0 ^ 2) = 1 / (σ - 1) := by
      rw [show (σ - 1) ^ 2 + (0 : ℝ) ^ 2 = (σ - 1) ^ 2 by ring]
      field_simp
    linarith
  -- E1 at σ + iγ, keeping ρ₀
  have E1 : -ell ((σ : ℂ) + γ * I) ≤ Real.log (|γ| + 6) / 2 + 1 / 20 - 1 / (σ - β) := by
    set s₁ : ℂ := (σ : ℂ) + γ * I
    have hre : s₁.re = σ := by simp [s₁]
    have h := neg_ell_le (s := s₁) (by rw [hre]; exact hσ1) ρ₀ hρ₀
    have hL := Lfn_re_le_explicit hσ1 (by linarith) γ
    have hm : (1 : ℝ) ≤ zeroMult ρ₀ := by exact_mod_cast zetaSeam.one_le_mult ρ₀ hρ₀
    have hd : Complex.normSq (s₁ - ρ₀) = (σ - β) ^ 2 := by
      have : s₁ - ρ₀ = ((σ - β : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₁, hβdef, hγdef]
      rw [this, Complex.normSq_ofReal]; ring
    rw [hd, hre] at h
    have hterm : 1 / (σ - β) ≤ (zeroMult ρ₀ : ℝ) * ((σ - β) / (σ - β) ^ 2) := by
      rw [show (σ - β) / (σ - β) ^ 2 = 1 / (σ - β) by field_simp]
      have : 0 < 1 / (σ - β) := by positivity
      nlinarith
    have a1 : σ / (σ ^ 2 + γ ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (σ - 1)]
    have a2 : (σ - 1) / ((σ - 1) ^ 2 + γ ^ 2) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (σ - 1)]
    linarith
  -- E2 at σ + 2iγ
  have E2 : -ell ((σ : ℂ) + 2 * γ * I) ≤ Real.log (2 * |γ| + 6) / 2 + 1 / 80 := by
    have hs₂ : (σ : ℂ) + 2 * γ * I = (σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I := by push_cast; ring
    have h := neg_ell_le_Lfn (s := (σ : ℂ) + 2 * γ * I) (by simpa using hσ1)
    have hL := Lfn_re_le_explicit hσ1 (by linarith) (2 * γ)
    rw [← hs₂] at hL
    have habs : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_two]
    rw [habs] at hL
    have a1 : σ / (σ ^ 2 + (2 * γ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (σ - 1)]
    have a2 : (σ - 1) / ((σ - 1) ^ 2 + (2 * γ) ^ 2) ≤ 1 / 80 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (σ - 1)]
    linarith
  have h341 := three_four_one_ell hσ1 γ
  have e : 4 / (σ - β) = 4 * (1 / (σ - β)) := by ring
  have e' : 3 / (σ - 1) = 3 * (1 / (σ - 1)) := by ring
  rw [e, e']
  linarith

lemma log_three_le : Real.log 3 ≤ 5 / 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (1 / 4 : ℝ) + 1 ≤ Real.exp (1 / 4) := Real.add_one_le_exp _
  have : Real.exp (5 / 4) = Real.exp 1 * Real.exp (1 / 4) := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

/-- **de la Vallée Poussin's zero-free region, explicit constant.** ζ(s) ≠ 0 whenever |Im s| ≥ 1 and
Re s ≥ 1 − 1/(150 log(|Im s| + 2)). -/
theorem riemannZeta_ne_zero_of_explicit_region (s : ℂ) (hγ : 1 ≤ |s.im|)
    (hσ : 1 - 1 / (150 * Real.log (|s.im| + 2)) ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  set L : ℝ := Real.log (|s.im| + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLpos : 0 < L := by linarith
  have hsmall : 1 / (150 * L) ≤ 1 / 150 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h0 : 0 < s.re := by linarith
  set σ : ℝ := 1 + 1 / 22 / L with hσdef
  have hd : 0 < 1 / 22 / L := by positivity
  have hd' : 1 / 22 / L ≤ 1 / 20 := by
    rw [div_le_iff₀ hLpos]; nlinarith
  have hcore := four_div_le s ⟨hz, h0, h1⟩ hγ (σ := σ) (by linarith) (by linarith)
  have hs1 : σ - 1 = 1 / 22 / L := by rw [hσdef]; ring
  rw [hs1] at hcore
  have h3 : 3 / (1 / 22 / L) = 66 * L := by field_simp; ring
  rw [h3] at hcore
  have hl3 := log_three_le
  have hA : Real.log (|s.im| + 6) ≤ Real.log 3 + L := by
    rw [hL, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  have hB : Real.log (2 * |s.im| + 6) ≤ Real.log 3 + L := by
    rw [hL, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  set x : ℝ := σ - s.re with hx
  have hxpos : 0 < x := by rw [hx]; linarith
  have hxle : L * x ≤ 1 / 22 + 1 / 150 := by
    have : x ≤ 1 / 22 / L + 1 / (150 * L) := by rw [hx, hσdef]; linarith
    calc L * x ≤ L * (1 / 22 / L + 1 / (150 * L)) := mul_le_mul_of_nonneg_left this hLpos.le
      _ = 1 / 22 + 1 / 150 := by field_simp
  have hRHS : 4 / x ≤ 611 / 8 * L := by linarith
  rw [div_le_iff₀ hxpos] at hRHS
  nlinarith

lemma exp_sixteen_ge : (6561 : ℝ) ≤ Real.exp 16 := by
  have h2 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp _
  have : Real.exp 16 = Real.exp 2 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (6561 : ℝ) = 3 ^ 8 := by norm_num
    _ ≤ Real.exp 2 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8

/-- **de la Vallée Poussin's zero-free region for large |t|, explicit constant.** ζ(s) ≠ 0 whenever
|Im s| ≥ e¹⁶ and Re s ≥ 1 − 1/(40 log |Im s|). -/
theorem riemannZeta_ne_zero_of_explicit_region_large (s : ℂ) (hγ : Real.exp 16 ≤ |s.im|)
    (hσ : 1 - 1 / (40 * Real.log |s.im|) ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hg0 : 0 < |s.im| := lt_of_lt_of_le (Real.exp_pos 16) hγ
  have hg1 : (6561 : ℝ) ≤ |s.im| := exp_sixteen_ge.trans hγ
  set L : ℝ := Real.log |s.im| with hL
  have hL16 : 16 ≤ L := by
    rw [hL, ← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hγ
  have hLpos : 0 < L := by linarith
  have hsmall : 1 / (40 * L) ≤ 1 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h0 : 0 < s.re := by linarith
  set σ : ℝ := 1 + 4 / 25 / L with hσdef
  have hd : 0 < 4 / 25 / L := by positivity
  have hd' : 4 / 25 / L ≤ 1 / 20 := by
    rw [div_le_iff₀ hLpos]; nlinarith
  have hcore := four_div_le s ⟨hz, h0, h1⟩ (le_trans (by linarith) hg1) (σ := σ) (by linarith)
    (by linarith)
  have hs1 : σ - 1 = 4 / 25 / L := by rw [hσdef]; ring
  rw [hs1] at hcore
  have h3 : 3 / (4 / 25 / L) = 75 / 4 * L := by field_simp; ring
  rw [h3] at hcore
  -- log(|γ| + c) ≤ L + c/|γ|
  have hshift : ∀ c : ℝ, 0 ≤ c → Real.log (|s.im| + c) ≤ L + c / |s.im| := by
    intro c hc
    have hy : 0 < (|s.im| + c) / |s.im| := by positivity
    have h := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (by positivity) hg0.ne'] at h
    have : (|s.im| + c) / |s.im| - 1 = c / |s.im| := by field_simp; ring
    rw [hL]; linarith
  have hA : Real.log (|s.im| + 6) ≤ L + 1 / 1000 := by
    have h := hshift 6 (by norm_num)
    have : 6 / |s.im| ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hg0 (by norm_num)]; linarith
    linarith
  have hB : Real.log (2 * |s.im| + 6) ≤ 6932 / 10000 + L + 1 / 2000 := by
    have e : 2 * |s.im| + 6 = 2 * (|s.im| + 3) := by ring
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    have h := hshift 3 (by norm_num)
    have : 3 / |s.im| ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hg0 (by norm_num)]; linarith
    have := Real.log_two_lt_d9
    linarith
  set x : ℝ := σ - s.re with hx
  have hxpos : 0 < x := by rw [hx]; linarith
  have hxle : L * x ≤ 4 / 25 + 1 / 40 := by
    have : x ≤ 4 / 25 / L + 1 / (40 * L) := by rw [hx, hσdef]; linarith
    calc L * x ≤ L * (4 / 25 / L + 1 / (40 * L)) := mul_le_mul_of_nonneg_left this hLpos.le
      _ = 4 / 25 + 1 / 40 := by field_simp
  have hx16 : 16 * x ≤ 4 / 25 + 1 / 40 := by nlinarith
  have hRHS : 4 / x ≤ 85 / 4 * L + 51 / 10 := by linarith
  rw [div_le_iff₀ hxpos] at hRHS
  nlinarith

end LeanClassics.DVPExplicit
