/-
de la Vallée Poussin's zero-free region (1899): ζ(s) ≠ 0 for |t| ≥ 1, σ ≥ 1 − c / log(|t| + 2).

Classical proof via 3 + 4 cos θ + cos 2θ ≥ 0, with the local input supplied by zeta23's unconditional
identity Re ξ'/ξ(s) = ∑_ρ m_ρ (σ − β)/|s − ρ|² (`Zeta23.XiPrime.re_logDeriv_xi_eq_tsum`, proved there
without the Hadamard product) and its bound ‖Γℝ'/Γℝ(w)‖ ≤ C log(2 + ‖w‖) on Re w ≥ 1:
  −Re ζ'/ζ(s) = Re L(s) − ∑ m_ρ (σ − β)/|s − ρ|²,  L = Γℝ'/Γℝ + 1/s + 1/(s − 1),
so dropping all zeros (or all but one) gives the three one-sided bounds at σ, σ + iγ, σ + 2iγ.
With K = 8C + 13 and σ = 1 + 1/(2K log(4 + 2|γ|)) this yields β ≤ 1 − 1/(14 K log(4 + 2|γ|)).
-/
import Zeta23.XiPrime.ExplicitFormula.ZeroFree

open Complex
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

noncomputable section

namespace LeanClassics.DVP

lemma three_four_one {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ 3 + 4 * (z⁻¹).re + ((z⁻¹) ^ 2).re := by
  have hinv : z⁻¹ = (starRingEnd ℂ) z := by
    rw [Complex.inv_def, ← Complex.sq_norm, hz]; simp
  rw [hinv]
  have hn : (z.re) ^ 2 + (z.im) ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this; nlinarith
  simp only [sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (1 + z.re)]

/-- The LSeries term of Λ at n ≥ 1, real part, combined over σ, σ+it, σ+2it, is ≥ 0. -/
lemma term_nonneg (n : ℕ) (σ t : ℝ) :
    0 ≤ 3 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + t * I) n).re
      + (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + 2 * t * I) n).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [LSeries.term_of_ne_zero hn.ne']
  set u : ℂ := (n : ℂ) ^ ((t : ℂ) * I) with hu
  set r : ℝ := (n : ℝ) ^ σ with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hr' : (n : ℂ) ^ (σ : ℂ) = (r : ℂ) := by
    rw [hr, Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
  have h1 : (n : ℂ) ^ ((σ : ℂ) + t * I) = r * u := by
    rw [Complex.cpow_add _ _ hn0, hr']
  have h2 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I) = r * u ^ 2 := by
    rw [Complex.cpow_add _ _ hn0, hr', hu, ← Complex.cpow_nat_mul]; congr 2; push_cast; ring
  have hu1 : ‖u‖ = 1 := by
    rw [hu, Complex.norm_natCast_cpow_of_pos hn]; simp
  rw [hr', h1, h2]
  set L : ℝ := ArithmeticFunction.vonMangoldt n
  have hL : 0 ≤ L := ArithmeticFunction.vonMangoldt_nonneg
  have e0 : ((L : ℂ) / (r : ℂ)).re = L / r := by
    rw [← Complex.ofReal_div]; rfl
  have e1 : ((L : ℂ) / ((r : ℂ) * u)).re = L / r * (u⁻¹).re := by
    rw [div_mul_eq_div_div, div_eq_mul_inv ((L : ℂ) / r), ← Complex.ofReal_div, Complex.re_ofReal_mul]
  have e2 : ((L : ℂ) / ((r : ℂ) * u ^ 2)).re = L / r * ((u⁻¹) ^ 2).re := by
    rw [div_mul_eq_div_div, div_eq_mul_inv ((L : ℂ) / r), ← Complex.ofReal_div, Complex.re_ofReal_mul,
      inv_pow]
  rw [e0, e1, e2]
  have := three_four_one hu1
  have hLr : 0 ≤ L / r := div_nonneg hL hrpos.le
  nlinarith

/-- ℓ(s) := Re ζ'/ζ(s). -/
def ell (s : ℂ) : ℝ := (logDeriv riemannZeta s).re

lemma neg_ell_eq {s : ℂ} (hs : 1 < s.re) :
    -ell s = ∑' n, (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [← Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)]
  change -ell s = (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s).re
  rw [h, ell, logDeriv_apply, neg_div, Complex.neg_re]

/-- **3 + 4 cos θ + cos 2θ ≥ 0**, at the level of −Re ζ'/ζ. -/
lemma three_four_one_ell {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ -3 * ell σ - 4 * ell ((σ : ℂ) + t * I) - ell ((σ : ℂ) + 2 * t * I) := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have e0 := neg_ell_eq h0
  have e1 := neg_ell_eq h1
  have e2 := neg_ell_eq h2
  have S0 := Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt h0)
  have S1 := Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt h1)
  have S2 := Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt h2)
  simp only [Complex.reCLM_apply] at S0 S1 S2
  have hsum := ((S0.mul_left 3).add (S1.mul_left 4)).add S2
  have hnn : 0 ≤ ∑' n : ℕ,
      (3 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + t * I) n).re
      + (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + 2 * t * I) n).re) :=
    tsum_nonneg (fun n => term_nonneg n σ t)
  rw [(S0.mul_left 3).add (S1.mul_left 4) |>.tsum_add S2, (S0.mul_left 3).tsum_add (S1.mul_left 4),
    S0.tsum_mul_left, S1.tsum_mul_left, ← e0, ← e1, ← e2] at hnn
  linarith

/-- From the Hadamard-type identity Re ξ'/ξ(s) = ∑ m_ρ (σ − β)/|s − ρ|² (zeta23): for Re s > 1 and
any nontrivial zero ρ₀, −Re ζ'/ζ(s) ≤ Re L(s) − m_{ρ₀} (σ − β₀)/|s − ρ₀|². -/
lemma neg_ell_le {s : ℂ} (hs : 1 < s.re) (ρ₀ : ℂ) (hρ₀ : IsNontrivialZero ρ₀) :
    -ell s ≤ (Lfn s).re - (zeroMult ρ₀ : ℝ) * ((s.re - ρ₀.re) / Complex.normSq (s - ρ₀)) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hxi := xi_ne_zero_of_one_le_re hs.le
  have hsplit := congrArg Complex.re (logDeriv_xi_eq hs0 hs1 hζ)
  rw [re_logDeriv_xi_eq_tsum hxi, Complex.add_re] at hsplit
  have hS := summable_re_one_div hxi
  have hnn : ∀ ρ : zetaZeroConfig.carrier,
      0 ≤ (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    intro ρ
    have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
    have h1 : 0 ≤ s.re - (ρ : ℂ).re := by linarith [hρ.2.2]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg h1 (Complex.normSq_nonneg _))
  have hle := hS.le_tsum (⟨ρ₀, hρ₀⟩ : zetaZeroConfig.carrier) (fun ρ _ => hnn ρ)
  simp only at hle
  unfold ell
  linarith

lemma neg_ell_le_Lfn {s : ℂ} (hs : 1 < s.re) : -ell s ≤ (Lfn s).re := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hxi := xi_ne_zero_of_one_le_re hs.le
  have hsplit := congrArg Complex.re (logDeriv_xi_eq hs0 hs1 hζ)
  rw [re_logDeriv_xi_eq_tsum hxi, Complex.add_re] at hsplit
  have hnn : 0 ≤ ∑' ρ : zetaZeroConfig.carrier,
      (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    refine tsum_nonneg (fun ρ => ?_)
    have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
    have h1 : 0 ≤ s.re - (ρ : ℂ).re := by linarith [hρ.2.2]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg h1 (Complex.normSq_nonneg _))
  unfold ell
  linarith

/-- Re L(s) ≤ C log(2 + ‖s‖) + 1 + Re 1/(s − 1) for Re s ≥ 1. -/
lemma Lfn_re_le {C : ℝ} (hC : ∀ w : ℂ, 1 ≤ w.re → ‖logDeriv Complex.Gammaℝ w‖ ≤ C * Real.log (2 + ‖w‖))
    {s : ℂ} (hs : 1 ≤ s.re) :
    (Lfn s).re ≤ C * Real.log (2 + ‖s‖) + 1 + (s.re - 1) / Complex.normSq (s - 1) := by
  unfold Lfn
  rw [Complex.add_re, Complex.add_re]
  have hG : (logDeriv Complex.Gammaℝ s).re ≤ C * Real.log (2 + ‖s‖) :=
    (Complex.re_le_norm _).trans (hC s hs)
  have h1 : ((1 : ℂ) / s).re ≤ 1 := by
    have := re_one_div s 0
    simp only [sub_zero, Complex.zero_re] at this
    rw [this]
    have hn : s.re * s.re ≤ Complex.normSq s := by
      rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg s.im]
    rw [div_le_one (by nlinarith)]
    nlinarith
  have h2 : ((1 : ℂ) / (s - 1)).re = (s.re - 1) / Complex.normSq (s - 1) := by
    simp
  linarith

/-- **de la Vallée Poussin's zero-free region**, core form: with K = 8C + 13, every nontrivial zero
β + iγ with |γ| ≥ 1 has β ≤ 1 − 1/(14 K log(4 + 2|γ|)). -/
lemma dvp_core {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ w : ℂ, 1 ≤ w.re → ‖logDeriv Complex.Gammaℝ w‖ ≤ C * Real.log (2 + ‖w‖))
    (ρ₀ : ℂ) (hρ₀ : IsNontrivialZero ρ₀) (hγ : 1 ≤ |ρ₀.im|) :
    ρ₀.re ≤ 1 - 1 / (14 * (8 * C + 13) * Real.log (4 + 2 * |ρ₀.im|)) := by
  set K : ℝ := 8 * C + 13 with hK
  set γ : ℝ := ρ₀.im with hγdef
  set β : ℝ := ρ₀.re with hβdef
  set L : ℝ := Real.log (4 + 2 * |γ|) with hL
  have hKpos : 0 < K := by positivity
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg γ])
  have hLpos : 0 < L := by linarith
  set δ : ℝ := 1 / (2 * K) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  set σ : ℝ := 1 + δ / L with hσdef
  have hσ1 : 1 < σ := by have : 0 < δ / L := by positivity
                         linarith
  have hσ2 : σ ≤ 2 := by
    have : δ / L ≤ 1 := by rw [div_le_one hLpos]; linarith
    linarith
  have hβ1 : β < 1 := hρ₀.2.2
  -- the three bounds
  have hlog_mono : ∀ x : ℝ, 0 < x → x ≤ 4 + 2 * |γ| → Real.log x ≤ L := fun x hx hxL =>
    Real.log_le_log hx hxL
  -- E0 at σ
  have E0 : -ell σ ≤ C * L + 1 + L / δ := by
    have h := (neg_ell_le_Lfn (s := (σ : ℂ)) (by simpa using hσ1)).trans
      (Lfn_re_le hC (s := (σ : ℂ)) (by simp; linarith))
    have hn : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hq : ((σ : ℂ).re - 1) / Complex.normSq ((σ : ℂ) - 1) = 1 / (σ - 1) := by
      have : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.normSq_ofReal]; simp
    rw [hn, hq] at h
    have hl : Real.log (2 + σ) ≤ L := hlog_mono _ (by linarith) (by linarith [abs_nonneg γ])
    have hσL : 1 / (σ - 1) = L / δ := by rw [hσdef, show (1 + δ / L) - 1 = δ / L by ring, one_div_div]
    nlinarith
  -- E1 at σ + iγ, dropping all zeros but ρ₀
  have E1 : -ell ((σ : ℂ) + γ * I) ≤ C * L + 2 - 1 / (σ - β) := by
    set s₁ : ℂ := (σ : ℂ) + γ * I
    have hre : s₁.re = σ := by simp [s₁]
    have hs₁ : 1 < s₁.re := by rw [hre]; exact hσ1
    have h := neg_ell_le hs₁ ρ₀ hρ₀
    have hL' := Lfn_re_le hC (s := s₁) hs₁.le
    have hnorm : ‖s₁‖ ≤ σ + |γ| := by
      calc ‖s₁‖ ≤ ‖(σ : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_add_le _ _
        _ = σ + |γ| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hl : Real.log (2 + ‖s₁‖) ≤ L :=
      hlog_mono _ (by positivity) (by linarith)
    have hq : (s₁.re - 1) / Complex.normSq (s₁ - 1) ≤ 1 := by
      rw [hre]
      have : Complex.normSq (s₁ - 1) = (σ - 1) ^ 2 + γ ^ 2 := by
        simp [s₁, Complex.normSq_apply]; ring
      rw [this, div_le_one (by nlinarith [sq_abs γ])]
      have hγ2 : 1 ≤ γ ^ 2 := by nlinarith [sq_abs γ, abs_nonneg γ]
      nlinarith
    have hm : (1 : ℝ) ≤ zeroMult ρ₀ := by exact_mod_cast zetaSeam.one_le_mult ρ₀ hρ₀
    have hd : Complex.normSq (s₁ - ρ₀) = (σ - β) ^ 2 := by
      have : s₁ - ρ₀ = ((σ - β : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₁, hβdef, hγdef]
      rw [this, Complex.normSq_ofReal]; ring
    have hσβ : 0 < σ - β := by linarith
    rw [hd, hre] at h
    have hterm : 1 / (σ - β) ≤ (zeroMult ρ₀ : ℝ) * ((σ - β) / (σ - β) ^ 2) := by
      rw [show (σ - β) / (σ - β) ^ 2 = 1 / (σ - β) by field_simp]
      have : 0 < 1 / (σ - β) := by positivity
      nlinarith
    have hCl : C * Real.log (2 + ‖s₁‖) ≤ C * L := mul_le_mul_of_nonneg_left hl hC0.le
    linarith
  -- E2 at σ + 2iγ
  have E2 : -ell ((σ : ℂ) + 2 * γ * I) ≤ C * L + 2 := by
    set s₂ : ℂ := (σ : ℂ) + 2 * γ * I
    have hre : s₂.re = σ := by simp [s₂]
    have hs₂ : 1 < s₂.re := by rw [hre]; exact hσ1
    have h := (neg_ell_le_Lfn hs₂).trans (Lfn_re_le hC (s := s₂) hs₂.le)
    have hnorm : ‖s₂‖ ≤ σ + 2 * |γ| := by
      calc ‖s₂‖ ≤ ‖(σ : ℂ)‖ + ‖(2 * γ : ℂ) * I‖ := norm_add_le _ _
        _ = σ + 2 * |γ| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
          simp
    have hl : Real.log (2 + ‖s₂‖) ≤ L := hlog_mono _ (by positivity) (by linarith)
    have hq : (s₂.re - 1) / Complex.normSq (s₂ - 1) ≤ 1 := by
      rw [hre]
      have : Complex.normSq (s₂ - 1) = (σ - 1) ^ 2 + (2 * γ) ^ 2 := by
        simp [s₂, Complex.normSq_apply]; ring
      rw [this, div_le_one (by nlinarith [sq_abs γ])]
      have hγ2 : 1 ≤ γ ^ 2 := by nlinarith [sq_abs γ, abs_nonneg γ]
      nlinarith
    have hCl : C * Real.log (2 + ‖s₂‖) ≤ C * L := mul_le_mul_of_nonneg_left hl hC0.le
    linarith
  -- combine with 3-4-1
  have h341 := three_four_one_ell hσ1 γ
  have hσβ : 0 < σ - β := by linarith
  have key : 4 / (σ - β) ≤ 7 * K * L := by
    have hLδ : L / δ = 2 * K * L := by rw [hδ]; field_simp
    have : 4 * (1 / (σ - β)) ≤ 8 * C * L + 13 + 3 * (L / δ) := by nlinarith
    rw [hLδ] at this
    have h13 : (13 : ℝ) ≤ 13 * L := by linarith
    have e : 4 / (σ - β) = 4 * (1 / (σ - β)) := by ring
    rw [e]; nlinarith
  have hlow : 4 / (7 * K * L) ≤ σ - β := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hσβ] at key
    linarith
  have hfin : 1 / (14 * K * L) = 4 / (7 * K * L) - δ / L := by
    rw [hδ]; field_simp; ring
  rw [show 14 * (8 * C + 13) * Real.log (4 + 2 * |ρ₀.im|) = 14 * K * L from rfl, hfin]
  linarith

/-- **de la Vallée Poussin's zero-free region (1899).** There is c > 0 such that ζ(s) ≠ 0 whenever
|Im s| ≥ 1 and Re s ≥ 1 − c / log(|Im s| + 2). -/
theorem riemannZeta_ne_zero_of_dvp_region : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 ≤ |s.im| →
    1 - c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := norm_logDeriv_Gammaℝ_le_far
  set K : ℝ := 8 * C + 13 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨1 / (56 * K), by positivity, fun s hγ hσ hz => ?_⟩
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  set ℓ : ℝ := Real.log (|s.im| + 2) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hℓpos : 0 < ℓ := by linarith
  have hsmall : 1 / (56 * K) / ℓ < 1 := by
    rw [div_lt_one hℓpos, div_lt_iff₀ (by positivity)]; nlinarith
  have h0 : 0 < s.re := by linarith
  have hcore := dvp_core hC0 hC s ⟨hz, h0, h1⟩ hγ
  set L : ℝ := Real.log (4 + 2 * |s.im|) with hL
  have hLℓ : L ≤ 2 * ℓ := by
    rw [hL, hℓ, ← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((|s.im| + 2) ^ (2 : ℝ)) = (|s.im| + 2) ^ 2 by norm_cast]
    nlinarith [abs_nonneg s.im]
  have hLpos : 0 < L := by
    rw [hL, ← Real.log_one]; exact Real.log_lt_log one_pos (by linarith [abs_nonneg s.im])
  have hcmp : 1 / (56 * K) / ℓ < 1 / (14 * K * L) := by
    rw [div_div, one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith
  rw [show 14 * (8 * C + 13) * Real.log (4 + 2 * |s.im|) = 14 * K * L from rfl] at hcore
  linarith

end LeanClassics.DVP
