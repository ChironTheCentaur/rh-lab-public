/-
**idoneal route C, Part B, step 5: Re Λ_sym′/Λ_sym(s) = Σ_ρ m_ρ (σ − β)/|s − ρ|², hence (H) outright.**

The χ-analogue of §E-§F of `Zeta23.XiPrime.ZeroFree` (`tendsto_rectangleIntegral` … `re_logDeriv_xi_eq_tsum`) for
Λ_sym = `completedLSym χ`, χ primitive and odd mod q > 1, over the zero configuration `LZeros (LSeam_of hq hprim)`:

* `good_heights_chi_seq`: heights R_j ∈ [j+7, j+8] with L ≠ 0 and ‖L′/L‖ ≤ C_g log²(j+10) on Im = ±R_j,
  1/2 ≤ Re ≤ 2, re-indexed from `good_heights_chi` (whose bound is C log²(q(j+3))).
* `tendsto_rectangleIntegral_chi`: the border integral of wt s · Λ_sym′/Λ_sym tends to 0 along R_j (border bound of
  step 3 times ‖wt s‖ ≤ 4|s − s′|/R² of ZeroFree's `norm_wt_le_border`).
* `zero_sum_inv_sq_chi`: Σ m_ρ/(1 + |γ_ρ|²) < ∞ (`WeilEF.zero_sum_inv_sq_gen` + `localCountChi`).
* `logDeriv_completedLSym_sub_reflect`: Λ_sym′/Λ_sym(s) − Λ_sym′/Λ_sym(1 − s̄) = Σ'_ρ m_ρ wt s ρ (square identity of
  step 4 in the limit).
* `re_logDeriv_completedLSym_eq_tsum` + `reLogDerivLSymTsum_holds`: the named hypothesis `ReLogDerivLSymTsum` of
  step 1, proved; the fold Λ_sym′/Λ_sym(1 − s̄) = −conj Λ_sym′/Λ_sym(s) turns the left side into 2 Re Λ_sym′/Λ_sym(s).
* `hadamardReChi_of_primitive_odd`: `HadamardReChi χ` for every primitive odd χ mod q > 1, with no hypothesis left.
* `log_L_one_ge_of_primitive_odd`, `log_L_one_ge_of_oai_primitive_odd`: Part A's bound for primitive odd real χ with
  only the zero-free hypothesis (resp. openai/math's 7/8 half-plane).
-/
import LeanClassics.IdonealL1PartBSquare
import Zeta23.ThmE.FullLineChi
import Zeta23.ThmE.LocalCountChi

open Complex Set Filter Topology Asymptotics
open scoped ComplexConjugate

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

open Zeta23 Zeta23.ThmE Zeta23.XiPrime.ZeroFree

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Good heights indexed from 0: R_j ∈ [j+7, j+8], L ≠ 0 and ‖L′/L‖ ≤ C_g log²(j+10) on Im = ±R_j, 1/2 ≤ Re ≤ 2. -/
theorem good_heights_chi_seq (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ R : ℕ → ℝ, ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 ∧
      ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧
          ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := good_heights_chi hq hprim
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  refine ⟨C * (Real.log q + 1) ^ 2, by positivity, ?_⟩
  have hex := fun j : ℕ => h (j + 7) (by omega)
  choose R hR using hex
  refine ⟨R, fun j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR j
  have hc : (((j + 7 : ℕ) : ℝ)) = (j : ℝ) + 7 := by push_cast; ring
  have e : (j : ℝ) + 7 + 3 = (j : ℝ) + 10 := by ring
  rw [hc] at h1 h2 h3
  rw [e] at h3
  refine ⟨h1, by linarith, fun p hp hp1 hp2 => ⟨(h3 p hp hp1 hp2).1, ?_⟩⟩
  have hb := (h3 p hp hp1 hp2).2
  have hj10 : (1 : ℝ) ≤ (j : ℝ) + 10 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hl10 : 1 ≤ Real.log ((j : ℝ) + 10) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hsplit : Real.log ((q : ℝ) * ((j : ℝ) + 10)) ≤ (Real.log q + 1) * Real.log ((j : ℝ) + 10) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have hpos : 0 ≤ Real.log ((q : ℝ) * ((j : ℝ) + 10)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hj10)
  calc ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ C * Real.log ((q : ℝ) * ((j : ℝ) + 10)) ^ 2 := hb
    _ ≤ C * ((Real.log q + 1) * Real.log ((j : ℝ) + 10)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hsplit 2) hC.le
    _ = C * (Real.log q + 1) ^ 2 * Real.log ((j : ℝ) + 10) ^ 2 := by ring

/-- The border integral tends to 0 along good heights. -/
theorem tendsto_rectangleIntegral_chi (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) (s : ℂ) {Cg : ℝ}
    (hCg : 0 < Cg) {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8)
    (hgood : ∀ j : ℕ, ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      DirichletCharacter.LFunction χ p ≠ 0 ∧
        ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2) :
    Tendsto (fun j : ℕ =>
        RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc (R j)) (wc (R j)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := norm_logDeriv_completedLSym_le_border hq hprim hodd
  set K : ℝ := 32 * ‖s - reflect s‖ * C * (Cg + 2) with hK
  have hlim : Tendsto (fun j : ℕ => K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 2 one_ne_zero
    have h2 : Tendsto (fun j : ℕ => (j : ℝ) + 10) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h3 := (h1.comp h2).const_mul K
    rw [mul_zero] at h3
    refine h3.congr (fun j => ?_)
    simp only [Function.comp_apply]
    ring_nf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * ‖s‖))] with j hj
  have hRj := hR j
  have hj' : 2 * ‖s‖ ≤ j := le_trans (Nat.le_ceil _) (by exact_mod_cast hj)
  have hR4 : 2 * ‖s‖ + 4 ≤ R j := by linarith
  have hR2 : 2 ≤ R j := by linarith [norm_nonneg s]
  have hR0 : 0 < R j := by linarith
  set Lb : ℝ := Cg * Real.log ((j : ℝ) + 10) ^ 2 + 1 with hLb
  have hlog10 : 1 ≤ Real.log ((j : ℝ) + 10) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hlogsq : Real.log ((j : ℝ) + 10) ≤ Real.log ((j : ℝ) + 10) ^ 2 := by nlinarith
  have hL1 : 1 ≤ Lb := by
    have : 0 ≤ Cg * Real.log ((j : ℝ) + 10) ^ 2 := by positivity
    rw [hLb]; linarith
  have hgoodL : ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ Lb :=
    fun p hp h1 h2 => ⟨(hgood j p hp h1 h2).1, by rw [hLb]; linarith [(hgood j p hp h1 h2).2]⟩
  have hM : ∀ p ∈ RectangleBorder (zc (R j)) (wc (R j)),
      ‖wt s p * logDeriv (completedLSym χ) p‖
        ≤ (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (Lb + Real.log (2 + R j))) := by
    intro p hp
    rw [norm_mul]
    exact mul_le_mul (norm_wt_le_border hR4 p hp) (hb Lb (R j) hL1 hR2 hgoodL p hp)
      (norm_nonneg _) (by positivity)
  have hI := norm_rectangleIntegral_le (f := fun p => wt s p * logDeriv (completedLSym χ) p)
    (by simp; linarith) (by simp; linarith) hM
  simp only [zc_re, wc_re, zc_im, wc_im] at hI
  have hA : Lb + Real.log (2 + R j) ≤ (Cg + 2) * Real.log ((j : ℝ) + 10) ^ 2 := by
    have h1 : Real.log (2 + R j) ≤ Real.log ((j : ℝ) + 10) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [hLb]; nlinarith
  have hB : (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (Lb + Real.log (2 + R j)))
      * (2 * (R j - (1 - R j)) + 2 * (R j - -R j))
      ≤ K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by
    calc (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (Lb + Real.log (2 + R j)))
          * (2 * (R j - (1 - R j)) + 2 * (R j - -R j))
        ≤ (4 * ‖s - reflect s‖ / R j ^ 2) * (C * ((Cg + 2) * Real.log ((j : ℝ) + 10) ^ 2))
          * (8 * R j) := by
          apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hC.le) (by positivity)
      _ = K * Real.log ((j : ℝ) + 10) ^ 2 / R j := by
          rw [hK]; field_simp; ring
      _ ≤ K * Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hRj.1
      _ = K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by ring
  have h2π : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  calc ‖RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc (R j)) (wc (R j))‖
      = ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖
        * ‖RectangleIntegral (fun p => wt s p * logDeriv (completedLSym χ) p) (zc (R j)) (wc (R j))‖ := by
        rw [RectangleIntegral', norm_smul]
    _ ≤ 1 * ‖RectangleIntegral (fun p => wt s p * logDeriv (completedLSym χ) p) (zc (R j)) (wc (R j))‖ :=
        mul_le_mul_of_nonneg_right h2π (norm_nonneg _)
    _ ≤ K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by rw [one_mul]; exact hI.trans hB

/-- Σ_ρ m_ρ/(1 + |γ_ρ|²) < ∞ over the nontrivial zeros of L(s, χ). -/
theorem zero_sum_inv_sq_chi (hq : 1 < q) (hprim : χ.IsPrimitive) :
    Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
      (zeroMultL χ ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi hq hprim
  exact Zeta23.WeilEF.zero_sum_inv_sq_gen _ hA₀ (fun t => by rw [LZeros_N]; exact hloc t)

/-- A point off the zero set is at distance ≫_s (1 + |γ_ρ|²)^{1/2} from every zero ρ. -/
theorem exists_normSq_sub_ge_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
    (hΛs : completedLSym χ s ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ,
    IsNontrivialZeroL χ ρ → c * (1 + Complex.normSq (gammaOf ρ)) ≤ Complex.normSq (s - ρ) := by
  classical
  set t : ℝ := s.im with ht
  have hfin := (LSeam_of hq hprim).finite_window (t - 1) (t + 1)
  set F : Finset ℂ := hfin.toFinset with hF
  have hmemF : ∀ ρ : ℂ, ρ ∈ F ↔ IsNontrivialZeroL χ ρ ∧ t - 1 < ρ.im ∧ ρ.im ≤ t + 1 := by
    intro ρ; rw [hF, Set.Finite.mem_toFinset]; rfl
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ ρ ∈ F, d ≤ Complex.normSq (s - ρ) := by
    by_cases hne : F.Nonempty
    · refine ⟨F.inf' hne (fun ρ => Complex.normSq (s - ρ)), ?_, fun ρ hρ => Finset.inf'_le _ hρ⟩
      obtain ⟨ρ₀, hρ₀, heq⟩ := Finset.exists_mem_eq_inf' hne (fun ρ => Complex.normSq (s - ρ))
      rw [heq]
      refine Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => hΛs ?_))
      rw [h]
      exact (completedLSym_eq_zero_iff hq hprim).mpr ((hmemF ρ₀).mp hρ₀).1
    · exact ⟨1, one_pos, fun ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩
  refine ⟨min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)), lt_min (by positivity)
    (by positivity), fun ρ hρ => ?_⟩
  have hN : Complex.normSq (gammaOf ρ) = ρ.im ^ 2 + (1 / 2 - ρ.re) ^ 2 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]; ring
  have hβ1 := hρ.2.1
  have hβ2 := hρ.2.2
  have hNle : Complex.normSq (gammaOf ρ) ≤ ρ.im ^ 2 + 1 / 4 := by
    rw [hN]; nlinarith
  have hns : Complex.normSq (s - ρ) = (s.re - ρ.re) ^ 2 + (t - ρ.im) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ht]; ring
  by_cases hwin : t - 1 < ρ.im ∧ ρ.im ≤ t + 1
  · have hρF : ρ ∈ F := (hmemF ρ).mpr ⟨hρ, hwin⟩
    have h1 : 1 + Complex.normSq (gammaOf ρ) ≤ 5 / 4 + (|t| + 1) ^ 2 := by
      have : ρ.im ^ 2 ≤ (|t| + 1) ^ 2 := by
        have h : |ρ.im| ≤ |t| + 1 :=
          abs_le.mpr ⟨by linarith [hwin.1, neg_abs_le t], by linarith [hwin.2, le_abs_self t]⟩
        calc ρ.im ^ 2 = |ρ.im| ^ 2 := (sq_abs _).symm
          _ ≤ (|t| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith
    calc min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)) * (1 + Complex.normSq (gammaOf ρ))
        ≤ (d / (5 / 4 + (|t| + 1) ^ 2)) * (5 / 4 + (|t| + 1) ^ 2) := by
          apply mul_le_mul (min_le_left _ _) h1
            (by linarith [Complex.normSq_nonneg (gammaOf ρ)]) (by positivity)
      _ = d := by field_simp
      _ ≤ Complex.normSq (s - ρ) := hd ρ hρF
  · have hfar : 1 ≤ (t - ρ.im) ^ 2 := by
      rcases not_and_or.mp hwin with h | h
      · push Not at h; nlinarith
      · push Not at h; nlinarith
    have h1 : 1 + Complex.normSq (gammaOf ρ) ≤ (13 / 4 + 2 * t ^ 2) * (t - ρ.im) ^ 2 := by
      have : ρ.im ^ 2 ≤ 2 * (ρ.im - t) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (ρ.im - 2 * t)]
      nlinarith
    calc min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)) * (1 + Complex.normSq (gammaOf ρ))
        ≤ (1 / (13 / 4 + 2 * t ^ 2)) * ((13 / 4 + 2 * t ^ 2) * (t - ρ.im) ^ 2) := by
          apply mul_le_mul (min_le_right _ _) h1
            (by linarith [Complex.normSq_nonneg (gammaOf ρ)]) (by positivity)
      _ = (t - ρ.im) ^ 2 := by field_simp
      _ ≤ Complex.normSq (s - ρ) := by rw [hns]; nlinarith

/-- Λ_sym(1 − s̄) ≠ 0 when Λ_sym(s) ≠ 0. -/
theorem completedLSym_reflect_ne_zero (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
    (hΛs : completedLSym χ s ≠ 0) : completedLSym χ (reflect s) ≠ 0 := by
  intro h
  have h2 := L_reflect_zero hq hprim _ ((completedLSym_eq_zero_iff hq hprim).mp h)
  have e : reflect (reflect s) = s := by simp [reflect]
  rw [e] at h2
  exact hΛs ((completedLSym_eq_zero_iff hq hprim).mpr h2)

/-- |wt s ρ| ≤ C_s/(1 + |γ_ρ|²) on the zero set. -/
theorem norm_wt_le_zero_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hΛs : completedLSym χ s ≠ 0) :
    ∃ C : ℝ, ∀ ρ : ℂ, IsNontrivialZeroL χ ρ → ‖wt s ρ‖ ≤ C / (1 + Complex.normSq (gammaOf ρ)) := by
  have hΛ' := completedLSym_reflect_ne_zero hq hprim hΛs
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge_chi hq hprim hΛs
  obtain ⟨c', hc', h'⟩ := exists_normSq_sub_ge_chi hq hprim hΛ'
  refine ⟨‖reflect s - s‖ / 2 * (1 / c + 1 / c'), fun ρ hρ => ?_⟩
  have hz : completedLSym χ ρ = 0 := (completedLSym_eq_zero_iff hq hprim).mpr hρ
  have h1 : s - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hΛs (e ▸ hz))
  have h2 : reflect s - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hΛ' (e ▸ hz))
  set N : ℝ := 1 + Complex.normSq (gammaOf ρ) with hNdef
  have hN : 0 < N := by rw [hNdef]; linarith [Complex.normSq_nonneg (gammaOf ρ)]
  have ha : c * N ≤ ‖s - ρ‖ ^ 2 := by rw [Complex.sq_norm]; exact h ρ hρ
  have hb : c' * N ≤ ‖reflect s - ρ‖ ^ 2 := by rw [Complex.sq_norm]; exact h' ρ hρ
  have ha0 : 0 < ‖s - ρ‖ := norm_pos_iff.mpr h1
  have hb0 : 0 < ‖reflect s - ρ‖ := norm_pos_iff.mpr h2
  rw [wt_eq s ρ h1 h2, norm_div, norm_mul]
  have key : 1 / (‖s - ρ‖ * ‖reflect s - ρ‖) ≤ (1 / (c * N) + 1 / (c' * N)) / 2 := by
    have hab : 1 / (‖s - ρ‖ * ‖reflect s - ρ‖) ≤ (1 / ‖s - ρ‖ ^ 2 + 1 / ‖reflect s - ρ‖ ^ 2) / 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (‖s - ρ‖ - ‖reflect s - ρ‖), mul_pos ha0 hb0]
    have h3 : 1 / ‖s - ρ‖ ^ 2 ≤ 1 / (c * N) :=
      one_div_le_one_div_of_le (by positivity) ha
    have h4 : 1 / ‖reflect s - ρ‖ ^ 2 ≤ 1 / (c' * N) :=
      one_div_le_one_div_of_le (by positivity) hb
    linarith
  calc ‖reflect s - s‖ / (‖s - ρ‖ * ‖reflect s - ρ‖)
      = ‖reflect s - s‖ * (1 / (‖s - ρ‖ * ‖reflect s - ρ‖)) := by ring
    _ ≤ ‖reflect s - s‖ * ((1 / (c * N) + 1 / (c' * N)) / 2) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = ‖reflect s - s‖ / 2 * (1 / c + 1 / c') / N := by
        field_simp

theorem summable_mult_mul_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {φ : ℂ → ℂ} {C : ℝ}
    (hφ : ∀ ρ : ℂ, IsNontrivialZeroL χ ρ → ‖φ ρ‖ ≤ C / (1 + Complex.normSq (gammaOf ρ))) :
    Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier => (zeroMultL χ ρ : ℂ) * φ ρ) := by
  have hS := (zero_sum_inv_sq_chi hq hprim).mul_left C
  refine Summable.of_norm_bounded hS (fun ρ => ?_)
  have hρ : IsNontrivialZeroL χ (ρ : ℂ) := ρ.2
  rw [norm_mul, Complex.norm_natCast]
  have hN : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
    linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  calc (zeroMultL χ (ρ : ℂ) : ℝ) * ‖φ ρ‖
      ≤ (zeroMultL χ (ρ : ℂ) : ℝ) * (C / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) :=
        mul_le_mul_of_nonneg_left (hφ ρ hρ) (Nat.cast_nonneg _)
    _ = C * ((zeroMultL χ (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by
        field_simp

/-- The finite zero sums over {|Im ρ| < R_j} converge to the tsum. -/
theorem zero_sum_limit_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {φ : ℂ → ℂ}
    (hφ : Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier => (zeroMultL χ ρ : ℂ) * φ ρ))
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8) {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, (zeroMultL χ ρ : ℂ) * φ ρ) atTop
      (𝓝 (∑' ρ : (LZeros (LSeam_of hq hprim)).carrier, (zeroMultL χ ρ : ℂ) * φ ρ)) := by
  classical
  set C := (LZeros (LSeam_of hq hprim)).carrier with hCdef
  set g : C → ℂ := fun ρ => (zeroMultL χ ρ : ℂ) * φ ρ with hg
  have hsum : Summable g := hφ
  have hmemZ : ∀ j ρ, ρ ∈ Z j ↔ IsNontrivialZeroL χ ρ ∧ -R j < ρ.im ∧ ρ.im < R j := by
    intro j ρ
    rw [← Finset.mem_coe, hZ j]
    rfl
  set sF : ℕ → Finset C := fun j => (Z j).subtype (· ∈ C) with hsdef
  have hsum_eq : ∀ j, ∑ x ∈ sF j, g x = ∑ ρ ∈ Z j, (zeroMultL χ ρ : ℂ) * φ ρ := by
    intro j
    have h1 := Finset.sum_subtype_eq_sum_filter (s := Z j)
      (p := (· ∈ C)) (fun ρ : ℂ => (zeroMultL χ ρ : ℂ) * φ ρ)
    have h2 : (Z j).filter (· ∈ C) = Z j := by
      apply Finset.filter_true_of_mem
      intro ρ hρ
      exact ((hmemZ j ρ).mp hρ).1
    rw [h2] at h1
    rw [← h1]
  have hRmono : ∀ i j : ℕ, i ≤ j → R i ≤ R j := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [(hR i).2, (hR j).1]
  have hmono : Monotone sF := by
    intro i j hij x hx
    rw [Finset.mem_subtype, hmemZ] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    have := hRmono i j hij
    exact ⟨h1, by linarith, by linarith⟩
  have hexh : ∀ b : Finset C, ∃ j, b ≤ sF j := by
    intro b
    set M : ℝ := ∑ x ∈ b, |((x : ℂ)).im| with hM
    have hMle : ∀ x ∈ b, |((x : ℂ)).im| ≤ M := fun x hx =>
      Finset.single_le_sum (f := fun x : C => |((x : ℂ)).im|) (fun _ _ => abs_nonneg _) hx
    obtain ⟨j, hj⟩ := exists_nat_gt M
    refine ⟨j, fun x hx => ?_⟩
    rw [Finset.mem_subtype, hmemZ]
    have hx0 : IsNontrivialZeroL χ (x : ℂ) := x.2
    have habs := abs_le.mp (hMle x hx)
    have hRj := (hR j).1
    exact ⟨hx0, by linarith [habs.1], by linarith [habs.2]⟩
  have hs_tend : Tendsto sF atTop atTop := tendsto_atTop_atTop_of_monotone hmono hexh
  have hT : Tendsto (fun S : Finset C => ∑ x ∈ S, g x) atTop (𝓝 (∑' x, g x)) := by
    have hHas := hsum.hasSum
    simp only [HasSum, SummationFilter.unconditional_filter] at hHas
    exact hHas
  have := hT.comp hs_tend
  refine this.congr (fun j => ?_)
  simp only [Function.comp_apply, hsum_eq]

theorem summable_wt_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ} (hΛs : completedLSym χ s ≠ 0) :
    Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier => (zeroMultL χ ρ : ℂ) * wt s ρ) := by
  obtain ⟨C, hC⟩ := norm_wt_le_zero_chi hq hprim hΛs
  exact summable_mult_mul_chi hq hprim hC

/-- **Λ_sym′/Λ_sym(s) − Λ_sym′/Λ_sym(1 − s̄) = Σ'_ρ m_ρ [1/(s−ρ) − 1/(1 − s̄ − ρ)]** (Λ_sym(s) ≠ 0). -/
theorem logDeriv_completedLSym_sub_reflect (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) {s : ℂ}
    (hΛs : completedLSym χ s ≠ 0) :
    logDeriv (completedLSym χ) s - logDeriv (completedLSym χ) (reflect s)
      = ∑' ρ : (LZeros (LSeam_of hq hprim)).carrier, (zeroMultL χ ρ : ℂ) * wt s ρ := by
  by_cases hs : s.re = 1 / 2
  · have hsr : reflect s = s := by
      apply Complex.ext <;> norm_num [reflect, hs]
    have hwt : ∀ w, wt s w = 0 := fun w => by simp [wt, hsr]
    simp [hsr, hwt]
  obtain ⟨Cg, hCg, R, hR⟩ := good_heights_chi_seq hq hprim
  have hRb : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 := fun j => ⟨(hR j).1, (hR j).2.1⟩
  have hgood := fun j => (hR j).2.2
  have hZex : ∀ j : ℕ, ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R j < ρ.im ∧ ρ.im < R j}) := by
    intro j
    have hfin : {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R j < ρ.im ∧ ρ.im < R j}.Finite :=
      ((LSeam_of hq hprim).finite_window (-R j) (R j)).subset (fun ρ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩)
    exact ⟨hfin.toFinset, hfin.coe_toFinset⟩
  choose Z hZ using hZex
  have hlim := zero_sum_limit_chi hq hprim (summable_wt_chi hq hprim hΛs) hRb hZ
  have hI := tendsto_rectangleIntegral_chi hq hprim hodd s hCg hRb hgood
  have hev : ∀ᶠ j : ℕ in atTop,
      RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc (R j)) (wc (R j))
        = (∑ ρ ∈ Z j, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
          + logDeriv (completedLSym χ) (reflect s) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖s‖)] with j hj
    have hRj : ‖s‖ + 2 ≤ R j := by
      have h1 := (hRb j).1
      have h2 : (⌈‖s‖⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
      linarith [Nat.le_ceil ‖s‖]
    obtain ⟨Z', hZ', hid⟩ := square_identity_chi hq hprim hΛs hs hRj
      (fun p hp h1 h2 => (hgood j p hp h1 h2).1)
    have : Z' = Z j := Finset.coe_injective (hZ'.trans (hZ j).symm)
    rw [← this]
    exact hid
  have h2 : Tendsto (fun j => (∑ ρ ∈ Z j, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
      + logDeriv (completedLSym χ) (reflect s)) atTop (𝓝 0) := hI.congr' hev
  have h3 : Tendsto (fun j => (∑ ρ ∈ Z j, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
      + logDeriv (completedLSym χ) (reflect s)) atTop
      (𝓝 ((∑' ρ : (LZeros (LSeam_of hq hprim)).carrier, (zeroMultL χ ρ : ℂ) * wt s ρ)
        - logDeriv (completedLSym χ) s + logDeriv (completedLSym χ) (reflect s))) :=
    (hlim.sub_const _).add_const _
  have := tendsto_nhds_unique h2 h3
  linear_combination this

theorem summable_re_one_div_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
    (hΛs : completedLSym χ s ≠ 0) :
    Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
      (zeroMultL χ ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ))) := by
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge_chi hq hprim hΛs
  have hS := (zero_sum_inv_sq_chi hq hprim).mul_left ((|s.re| + 1) / c)
  refine Summable.of_norm_bounded hS (fun ρ => ?_)
  have hρ : IsNontrivialZeroL χ (ρ : ℂ) := ρ.2
  set N : ℝ := 1 + Complex.normSq (gammaOf (ρ : ℂ)) with hNdef
  have hN : 0 < N := by rw [hNdef]; linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  have hcN : c * N ≤ Complex.normSq (s - ρ) := h ρ hρ
  have hpos : 0 < Complex.normSq (s - ρ) := lt_of_lt_of_le (by positivity) hcN
  have hnum : |s.re - (ρ : ℂ).re| ≤ |s.re| + 1 := by
    have := hρ.2.1; have := hρ.2.2
    calc |s.re - (ρ : ℂ).re| ≤ |s.re| + |(ρ : ℂ).re| := abs_sub _ _
      _ ≤ |s.re| + 1 := by rw [abs_of_pos (a := (ρ : ℂ).re) (by assumption)]; linarith
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_div, abs_of_pos hpos]
  calc (zeroMultL χ (ρ : ℂ) : ℝ) * (|s.re - (ρ : ℂ).re| / Complex.normSq (s - ρ))
      ≤ (zeroMultL χ (ρ : ℂ) : ℝ) * ((|s.re| + 1) / (c * N)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact div_le_div₀ (by positivity) hnum (by positivity) hcN
    _ = (|s.re| + 1) / c * ((zeroMultL χ (ρ : ℂ) : ℝ) / N) := by
        field_simp

/-- The involution ρ ↦ 1 − ρ̄ of the zero set of L(s, χ). -/
def reflectEquivL (hs : LSeam χ) : (LZeros hs).carrier ≃ (LZeros hs).carrier where
  toFun ρ := ⟨reflect ρ, (LZeros hs).reflect_mem ρ ρ.2⟩
  invFun ρ := ⟨reflect ρ, (LZeros hs).reflect_mem ρ ρ.2⟩
  left_inv ρ := by ext; simp [reflect]
  right_inv ρ := by ext; simp [reflect]

theorem tsum_re_one_div_reflect_chi (hs : LSeam χ) (s : ℂ) :
    ∑' ρ : (LZeros hs).carrier, (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re
      = ∑' ρ : (LZeros hs).carrier, (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re := by
  rw [← Equiv.tsum_eq (reflectEquivL hs)
    (fun ρ : (LZeros hs).carrier => (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re)]
  refine tsum_congr (fun ρ => ?_)
  have hm : zeroMultL χ (reflect (ρ : ℂ)) = zeroMultL χ ρ := (LZeros hs).mult_reflect ρ ρ.2
  simp only [reflectEquivL, Equiv.coe_fn_mk, hm]

/-- **Re Λ_sym′/Λ_sym(s) = Σ'_ρ m_ρ (σ − β)/|s − ρ|²** for every s with Λ_sym(s) ≠ 0 (χ primitive, odd). -/
theorem re_logDeriv_completedLSym_eq_tsum (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) {s : ℂ}
    (hΛs : completedLSym χ s ≠ 0) :
    (logDeriv (completedLSym χ) s).re = ∑' ρ : (LZeros (LSeam_of hq hprim)).carrier,
      (zeroMultL χ ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
  have hmain := congrArg Complex.re (logDeriv_completedLSym_sub_reflect hq hprim hodd hΛs)
  have hfold : logDeriv (completedLSym χ) (reflect s) = -conj (logDeriv (completedLSym χ) s) :=
    logDeriv_completedLSym_one_sub_conj hq hprim s
  rw [hfold, Complex.sub_re, Complex.neg_re, Complex.conj_re, sub_neg_eq_add,
    Complex.re_tsum (summable_wt_chi hq hprim hΛs)] at hmain
  have hterm : ∀ ρ : (LZeros (LSeam_of hq hprim)).carrier, ((zeroMultL χ ρ : ℂ) * wt s ρ).re
      = (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re
        + (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re := by
    intro ρ
    rw [show (zeroMultL χ (ρ : ℂ) : ℂ) = ((zeroMultL χ (ρ : ℂ) : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, re_wt]
    ring
  simp_rw [hterm] at hmain
  have hS1 : Summable fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
      (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re :=
    (summable_re_one_div_chi hq hprim hΛs).congr (fun ρ => by rw [re_one_div])
  have hS2 : Summable fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
      (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re := by
    have := (Equiv.summable_iff (reflectEquivL (LSeam_of hq hprim))
      (f := fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
        (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re)).mpr hS1
    refine this.congr (fun ρ => ?_)
    have hm : zeroMultL χ (reflect (ρ : ℂ)) = zeroMultL χ ρ :=
      (LZeros (LSeam_of hq hprim)).mult_reflect ρ ρ.2
    simp only [Function.comp_apply, reflectEquivL, Equiv.coe_fn_mk, hm]
  rw [hS1.tsum_add hS2, tsum_re_one_div_reflect_chi, ← two_mul] at hmain
  have : (logDeriv (completedLSym χ) s).re
      = ∑' ρ : (LZeros (LSeam_of hq hprim)).carrier, (zeroMultL χ ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re := by
    linarith
  rw [this]
  exact tsum_congr (fun ρ => by rw [re_one_div])

/-- The named hypothesis of step 1, proved. -/
theorem reLogDerivLSymTsum_holds (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ReLogDerivLSymTsum χ (LSeam_of hq hprim) := fun s hΛs =>
  ⟨summable_re_one_div_chi hq hprim hΛs, re_logDeriv_completedLSym_eq_tsum hq hprim hodd hΛs⟩

/-- **(H) for every primitive odd χ mod q > 1.** -/
theorem hadamardReChi_of_primitive_odd (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    HadamardReChi χ :=
  hadamardReChi_of_tsum hq hprim hodd (reLogDerivLSymTsum_holds hq hprim hodd)

/-- **Part A's bound for primitive odd real χ, with only the zero-free hypothesis.** -/
theorem log_L_one_ge_of_primitive_odd (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
    (hχ2 : χ ^ 2 = 1) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hzf : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re ≤ 1 - g)
    {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ :=
  log_L_one_ge_of_tsum hq hprim hodd hχ2 (reLogDerivLSymTsum_holds hq hprim hodd) hg hg1 hzf hδ

/-- The instance g = 1/8 from openai/math's Dirichlet 7/8 half-plane, for primitive odd real χ. -/
theorem log_L_one_ge_of_oai_primitive_odd (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hχ2 : χ ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8))
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ :=
  log_L_one_ge_of_oai H χ (ne_one_of_primitive hq hprim) hχ2 (hadamardReChi_of_primitive_odd hq hprim hodd) hδ

end LeanClassics.IdonealL1
