/- rh-lab attribution notice: this file contains text from another repository.
* the proof of `localCountChi_uniform_proof`, copied with its constant named: from anthropics/zeta-23-lean (https://github.com/anthropics/zeta-23-lean), commit e1a4e6508154ea59f030480661590a9fe3018011,
  file `zeta23/Zeta23/ThmE/LocalCountChi.lean`.
  Copyright (c) 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
/-
**Named constants for the explicit Siegel-Walfisz chain (Siegel–Walfisz from a Dirichlet half-plane).** The ∃-constants of
`SiegelWalfiszUniform.psiChi_le_uniform` (rung 2) and `SiegelWalfiszAP.psiAP_le` (rung 3) as numerals.

Rung 2 had three existential inputs, each now explicit:

* the q-uniform local zero count for L(s, χ) (`Zeta23.ThmE.localCountChi_uniform_proof`): its witness is written
  in its proof, `max 1 (2·(1/log(0.95/0.84)·5))`; `localCountChi_named` restates that proof (copied verbatim,
  same zeta23 lemmas) with the witness named `A0chi`, and `A0chi_le` gives `A0chi ≤ 87`;
* the digamma bracket (`SiegelWalfiszUniform.digammaBracket_bound`, from zeta23's existential
  `digamma_growth_strip`): `digammaBracket_named`, `Cdchi = 13`, by the shift ψ(s) = ψ(s+2) − 1/s − 1/(s+1) and
  `ZeroFreeBridge.norm_digamma_sub_log_le`, the route of `PsiExplicit.gammaBracket_le` for both parities;
* the ramp: `RampExplicit.ramp_bound_explicit`, c = 960.

Rung 3 adds the ψ(x) − x constant: `PsiExplicit.Cpsi` (only ZeroFreeRight b) or `PsiSharpConst.Cpsi2` (also
`NoLowZeros`, a Prop hypothesis here).

    C0named = 168 · 960² · (64·13 + 448·87 + 16 + 72·87) + 6
    CAPnamed = Cpsi + C0named + 2,   CAPnamed2 = Cpsi2 + C0named + 2.

The constants are not meant to be good; they make the bounds checkable.
-/
import LeanClassics.SiegelWalfiszAP
import LeanClassics.PsiExplicit
import LeanClassics.PsiSharpConst
import LeanClassics.RampExplicit

open Complex Set DirichletCharacter

noncomputable section

namespace LeanClassics.SiegelWalfiszNamed

open Zeta23 Zeta23.ThmE

/-! ### The χ local zero count with its constant named -/

/-- The witness of `Zeta23.ThmE.localCountChi_uniform_proof`, as written in its proof. -/
def A0chi : ℝ := max 1 (2 * (1 / Real.log (0.95 / 0.84) * 5))

set_option maxHeartbeats 1600000 in
/-- `Zeta23.ThmE.localCountChi_uniform_proof` with its constant named: N_χ(t, t+1] ≤ A0chi · log(q(|t|+3)) for
every primitive χ mod q > 1. The proof is zeta23's, copied verbatim. -/
theorem localCountChi_named : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ t : ℝ, (NcountL χ t (t + 1) : ℝ) ≤ A0chi * Real.log (q * (|t| + 3)) := by
  set r : ℝ := 0.84 with hr
  set R : ℝ := 0.95 with hR
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  intro q _ χ hq1 hprim t
  unfold A0chi
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq1 hprim
  have hs : LSeam χ := LSeam_of hq1 hprim
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq2 : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq1
  -- the absolute log quantity
  set L : ℝ := Real.log ((q:ℝ) * (|t| + 3)) with hLdef
  have hqt6 : (6:ℝ) ≤ (q:ℝ) * (|t| + 3) := by nlinarith [abs_nonneg t]
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  -- halving
  have hhalf : (NcountL χ t (t + 1) : ℝ) ≤
      2 * ∑ᶠ ρ ∈ (LZeros hs).window t (t + 1) ∩ {ρ : ℂ | 1/2 ≤ ρ.re}, ((LZeros hs).mult ρ : ℝ) := by
    have := (LZeros hs).N_le_two_mul_half t (t + 1)
    rwa [LZeros_N] at this
  set c₀ : ℂ := 2 + (t + 1/2 : ℝ) * I with hc₀
  set κ : ℂ := ((19/10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hLc₀ : (1/3 : ℝ) ≤ ‖χ.LFunction c₀‖ := LFunction_lower_bound_two (by simp [hc₀])
  have hLc₀ne : χ.LFunction c₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hLc₀; norm_num at hLc₀
  set u : ℂ := (χ.LFunction c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hLc₀ne
  have hnu : ‖u‖ ≤ 3 := by
    rw [hu, norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  set G : ℂ → ℂ := gfunL χ c₀ κ u with hG
  have hfAnalytic : AnalyticOnNhd ℂ G (Metric.closedBall (0:ℂ) 1) :=
    fun z _ => gfunL_analyticAt hχ1 c₀ κ u z
  have hG0 : G 0 = 1 := by
    simp only [hG, gfunL, mul_zero, add_zero, hu]
    exact mul_inv_cancel₀ hLc₀ne
  have hfin : (SetOfZeros 1 G).Finite := by
    have h := RvM.finite_zeros_closedBall (f := G) (R := 1.05) (r := 1) (by norm_num)
      (fun z _ => gfunL_analyticAt hχ1 c₀ κ u z) (z₀ := 0) (by simp; norm_num)
      (by rw [hG0]; exact one_ne_zero)
    exact h.subset (by intro z hz; exact hz)
  set B : ℝ := 24 * (q:ℝ) * (|t| + 6) with hB
  have hBpos : 0 < B := by positivity
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖G z‖ ≤ B := by
    intro z hz
    set s : ℂ := c₀ + κ * z with hs'
    have hκre : κ.re = 1.9 := by rw [hκ]; norm_num [Complex.ofReal_re]
    have hκim : κ.im = 0 := by rw [hκ]; simp
    have hzre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
    have hzim := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
    rw [hR] at hzre hzim
    have hsre : s.re = 2 + 1.9 * z.re := by
      rw [hs', hc₀]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, hκre, hκim]
      ring
    have hsim : s.im = (t + 1/2) + 1.9 * z.im := by
      rw [hs', hc₀]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.im_ofNat, hκre, hκim]
      ring
    have h1 : (0.15:ℝ) ≤ s.re := by rw [hsre]; nlinarith
    have h3 := LFunction_growth_right_uniform hχ1 h1
    have hbase : |s.im| + 3 ≤ |t| + 6 := by
      rw [hsim]
      have h4 := abs_add_le (t + 1/2) (1.9 * z.im)
      have h5 : |1.9 * z.im| ≤ 1.9 * 0.95 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.9)]
        have : |z.im| ≤ 0.95 := abs_le.mpr ⟨hzim.1, hzim.2⟩
        nlinarith
      have h6 : |t + 1/2| ≤ |t| + 1/2 := by simpa using abs_add_le t (1/2)
      linarith
    calc ‖G z‖ = ‖χ.LFunction s‖ * ‖u‖ := by rw [hG]; exact norm_mul _ _
      _ ≤ (8 * q * (|s.im| + 3)) * 3 := by
          apply mul_le_mul h3 hnu (norm_nonneg _) (by positivity)
      _ ≤ (8 * q * (|t| + 6)) * 3 := by nlinarith
      _ = B := by rw [hB]; ring
  have hrlt1 : r < 1 := by norm_num [hr]
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) hrlt1
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hG0 hfin hfz
  set Z : Finset ℂ := (finiteSetOfZeros_mono hrlt1 hfin).toFinset with hZdef
  set W : Set ℂ := (LZeros hs).window t (t + 1) ∩ {ρ : ℂ | 1/2 ≤ ρ.re} with hW
  have hWfin : W.Finite := ((LZeros hs).window_finite t (t + 1)).subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀) / κ with hφ
  have hφinj : Function.Injective φ := by
    intro a b h; simp only [hφ] at h
    have := congrArg (fun w => c₀ + κ * w) h
    simpa [mul_div_cancel₀ _ hκ0] using this
  have hφinv : ∀ ρ, c₀ + κ * φ ρ = ρ := by intro ρ; simp only [hφ]; field_simp; ring
  have hmemS : ∀ ρ ∈ W, φ ρ ∈ Z := by
    rintro ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩
    have hρ : IsNontrivialZeroL χ ρ := by rwa [LZeros_carrier] at hρZ
    rw [hZdef, Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · show ‖φ ρ‖ ≤ r
      simp only [hφ, norm_div, hnormκ]
      rw [div_le_iff₀ (by norm_num), hr]
      have hre : (ρ - c₀).re = ρ.re - 2 := by simp [hc₀]
      have him : (ρ - c₀).im = ρ.im - (t + 1/2) := by simp [hc₀]
      have hsq : ‖ρ - c₀‖ ^ 2 ≤ (0.84 * 1.9) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have := hρ.2.2; have := hρre.out
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
    · show G (φ ρ) = 0
      simp only [hG, gfunL, hφinv]
      rw [hρ.1, zero_mul]
  have hmult : ∀ ρ ∈ W, ((LZeros hs).mult ρ : ℝ) = (analyticOrderNatAt G (φ ρ) : ℝ) := by
    rintro ρ ⟨⟨hρZ, -, -⟩, -⟩
    rw [LZeros_mult, hG, analyticOrderNatAt_gfunL hχ1 hκ0 hu0, hφinv]
  have hsum : (∑ᶠ ρ ∈ W, ((LZeros hs).mult ρ : ℝ)) ≤
      ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt G w : ℝ))
        (fun a _ b _ h => hφinj h)]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      exact hmemS ρ (hWfin.mem_toFinset.mp hρ)
    · intros; positivity
  -- log B ≤ 5 L, by monotonicity alone
  have hsq : (q:ℝ) * (|t| + 3) * ((q:ℝ) * (|t| + 3)) = ((q:ℝ) * (|t| + 3))^2 := by ring
  have hL6 : Real.log 6 ≤ L := by rw [hLdef]; exact Real.log_le_log (by norm_num) hqt6
  have hlog24 : Real.log 24 ≤ 2 * L := by
    have h36 : Real.log 24 ≤ Real.log 36 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 36 = 2 * Real.log 6 := by
      rw [show (36:ℝ) = 6^2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hlogq : Real.log (q:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_le_log hq0
    nlinarith [abs_nonneg t]
  have hlogt6 : Real.log (|t| + 6) ≤ 2 * L := by
    have h1 : Real.log (|t| + 6) ≤ Real.log (((q:ℝ) * (|t| + 3))^2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg t]
    have h2 : Real.log (((q:ℝ) * (|t| + 3))^2) = 2 * L := by
      rw [hLdef, Real.log_pow]; push_cast; ring
    linarith
  have hlogB : Real.log B ≤ 5 * L := by
    rw [hB, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    linarith
  calc (NcountL χ t (t + 1) : ℝ)
      ≤ 2 * ∑ᶠ ρ ∈ W, ((LZeros hs).mult ρ : ℝ) := hhalf
    _ ≤ 2 * ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) := by linarith [hsum]
    _ ≤ 2 * (1 / Real.log (R / r) * Real.log B) := by
        have h : ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) ≤
            1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
        linarith
    _ ≤ 2 * (1 / Real.log (R / r) * (5 * L)) := by
        have := mul_le_mul_of_nonneg_left hlogB (by positivity : (0:ℝ) ≤ 1 / Real.log (R / r))
        linarith
    _ = (2 * (1 / Real.log (R / r) * 5)) * L := by ring
    _ ≤ max 1 (2 * (1 / Real.log (R / r) * 5)) * L := by
        apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- `A0chi ≤ 87`, from log x ≥ 1 − 1/x at x = 0.95/0.84. -/
lemma A0chi_le : A0chi ≤ 87 := by
  have hlog : (11 / 95 : ℝ) ≤ Real.log (0.95 / 0.84) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (0.95 / 0.84 : ℝ)) (by norm_num)
    have e : (1 : ℝ) - (0.95 / 0.84)⁻¹ = 11 / 95 := by norm_num
    linarith
  have hpos : (0 : ℝ) < Real.log (0.95 / 0.84) := by linarith
  unfold A0chi
  refine max_le (by norm_num) ?_
  rw [one_div, ← div_eq_inv_mul, mul_comm, div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

theorem localCountChi_87 : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ t : ℝ, (NcountL χ t (t + 1) : ℝ) ≤ 87 * Real.log (q * (|t| + 3)) := by
  intro q _ χ hq hprim t
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hL : 0 ≤ Real.log (q * (|t| + 3)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
  exact (localCountChi_named q χ hq hprim t).trans (mul_le_mul_of_nonneg_right A0chi_le hL)

/-! ### The χ digamma bracket with its constant named -/

/-- The explicit digamma constant for both parities. -/
def Cdchi : ℝ := 13

lemma digammaBracket_named (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) :
    |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re| ≤ Cdchi * Real.log (2 + |r|) := by
  have hκ0 : (0 : ℝ) ≤ κ := κ.cast_nonneg
  have hκ1 : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  set s : ℂ := 1 / 4 + (κ : ℂ) / 2 + I * r / 2 with hs
  have hsre : s.re = 1 / 4 + (κ : ℝ) / 2 := by simp [hs]
  have hsim : s.im = r / 2 := by simp [hs]
  have hs0 : 0 < s.re := by rw [hsre]; linarith
  have hshift := ZeroFreeBridge.digamma_eq_shift_sub hs0 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, add_zero, zero_add,
    Nat.cast_one, Nat.cast_ofNat] at hshift
  set w : ℂ := s + 2 with hw
  have hwre : w.re = 9 / 4 + (κ : ℝ) / 2 := by simp [hw, hsre]; ring
  have hwim : w.im = r / 2 := by simp [hw, hsim]
  have hstir := ZeroFreeBridge.norm_digamma_sub_log_le (s := w) (by rw [hwre]; linarith)
  have hstir' : ‖Complex.digamma w - Complex.log w‖ ≤ 4 / 5 := by
    refine hstir.trans ?_
    rw [hwre, div_le_iff₀ (by linarith)]; linarith
  set L := Real.log (2 + |r|) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg r])
  have hL7 : (0.69 : ℝ) ≤ L := by have := Real.log_two_gt_d9; linarith
  have hwge : 1 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [hwre] at this; rw [abs_of_pos (by linarith)] at this
    linarith
  have hwle : ‖w‖ ≤ (2 + |r|) ^ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hwre, hwim, abs_of_pos (by linarith : (0 : ℝ) < 9 / 4 + (κ : ℝ) / 2), abs_div, abs_two] at h
    nlinarith [abs_nonneg r]
  have hlogw : Real.log ‖w‖ ≤ 2 * L := by
    have := Real.log_le_log (by linarith) hwle
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogw0 : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hwge
  have hlogre : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
  have hψw : |(Complex.digamma w).re| ≤ 2 * L + 4 / 5 := by
    have h1 : |(Complex.digamma w - Complex.log w).re| ≤ 4 / 5 :=
      (Complex.abs_re_le_norm _).trans hstir'
    rw [Complex.sub_re, hlogre] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hsn : 1 / 4 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s; rw [hsre, abs_of_pos (by linarith)] at this; linarith
  have hs1n : 5 / 4 ≤ ‖s + 1‖ := by
    have := Complex.abs_re_le_norm (s + 1)
    rw [Complex.add_re, hsre, Complex.one_re, abs_of_pos (by linarith)] at this
    linarith
  have hinv1 : |(s⁻¹).re| ≤ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv2 : |((s + 1)⁻¹).re| ≤ 4 / 5 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hψs : |(Complex.digamma s).re| ≤ 2 * L + 4 / 5 + 4 + 4 / 5 := by
    rw [hshift, Complex.sub_re, Complex.add_re]
    rw [abs_le] at hψw hinv1 hinv2 ⊢
    constructor <;> linarith [hψw.1, hψw.2, hinv1.1, hinv1.2, hinv2.1, hinv2.2]
  unfold Cdchi
  rw [abs_le] at hψs ⊢
  constructor <;> linarith [hψs.1, hψs.2]

/-! ### Rung 2 with a named constant -/

/-- C₀ = 168 · 960² · (64·13 + 448·87 + 16 + 72·87) + 6. -/
def C0named : ℝ := 168 * RampExplicit.rampC ^ 2 * (64 * Cdchi + 448 * 87 + 16 + 72 * 87) + 6

lemma C0named_eq : C0named = 7135749734406 := by
  norm_num [C0named, RampExplicit.rampC, Cdchi]

/-- **Rung 2 with C₀ named**: ‖ψ(x, χ)‖ ≤ C0named · x^b (log(q x))² for every primitive χ mod q > 1, every
b ∈ [1/2, 1] with L(s, χ) ≠ 0 on Re s > b, and every x ≥ 16. -/
theorem psiChi_le_named : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
    χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 →
    (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ x : ℝ, 16 ≤ x → ‖LeanClassics.SiegelWalfiszB.psiChi χ x‖ ≤
      C0named * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) :=
  LeanClassics.SiegelWalfiszUniform.psiChi_le_uniform_of (by norm_num) localCountChi_87
    (by norm_num [Cdchi]) digammaBracket_named RampExplicit.ramp_bound_explicit.1
    RampExplicit.ramp_bound_explicit.2

/-! ### Rung 3 with a named constant -/

open LeanClassics.SiegelWalfiszAP

/-- C = Cpsi + C0named + 2 (Cpsi = `PsiExplicit.Cpsi`, needs only ZeroFreeRight b). -/
def CAPnamed : ℝ := LeanClassics.PsiExplicit.Cpsi + C0named + 2

/-- C = Cpsi2 + C0named + 2 (Cpsi2 = `PsiSharpConst.Cpsi2`, needs also `NoLowZeros`). -/
def CAPnamed2 : ℝ := LeanClassics.PsiSharpConst.Cpsi2 + C0named + 2

lemma C0named_nonneg : 0 ≤ C0named := by rw [C0named_eq]; norm_num

lemma CAPnamed_eq : CAPnamed = 6019751008567296012 := by
  norm_num [CAPnamed, C0named_eq, LeanClassics.PsiExplicit.Cpsi, LeanClassics.PsiExplicit.Kg,
    LeanClassics.PsiExplicit.K₀e, LeanClassics.PsiExplicit.A₀, LeanClassics.PsiExplicit.Cd, RampExplicit.rampC]

lemma CAPnamed2_eq : CAPnamed2 = 7308848332812 := by
  norm_num [CAPnamed2, C0named_eq, LeanClassics.PsiSharpConst.Cpsi2, LeanClassics.PsiExplicit.Kg,
    LeanClassics.PsiSharpConst.K₀s, LeanClassics.PsiExplicit.Cd, RampExplicit.rampC]

/-- **Primes in progressions with C named**: |ψ(x; q, a) − x/φ(q)| ≤ CAPnamed · x^b (log(q x))². -/
theorem psiAP_le_named {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤ CAPnamed * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := by
  have h := psiAP_le_of hb2 hb1 hz (LeanClassics.PsiExplicit.psi_explicit (zeroFreeRight_of hz) hb1)
    psiChi_le_named
  have hp : max LeanClassics.PsiExplicit.Cpsi 0 = LeanClassics.PsiExplicit.Cpsi :=
    max_eq_left (by norm_num [LeanClassics.PsiExplicit.Cpsi, LeanClassics.PsiExplicit.Kg,
      LeanClassics.PsiExplicit.K₀e, LeanClassics.PsiExplicit.A₀, LeanClassics.PsiExplicit.Cd,
      RampExplicit.rampC])
  rw [hp, max_eq_left C0named_nonneg] at h
  exact h

/-- **The sharper constant**, given also `PsiSharpConst.NoLowZeros`. -/
theorem psiAP_le_named2 {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b)
    (hlow : LeanClassics.PsiSharpConst.NoLowZeros) :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤ CAPnamed2 * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := by
  have h := psiAP_le_of hb2 hb1 hz
    (LeanClassics.PsiSharpConst.psi_explicit_sharp (zeroFreeRight_of hz) hb1 hlow) psiChi_le_named
  have hp : max LeanClassics.PsiSharpConst.Cpsi2 0 = LeanClassics.PsiSharpConst.Cpsi2 :=
    max_eq_left (by norm_num [LeanClassics.PsiSharpConst.Cpsi2, LeanClassics.PsiExplicit.Kg,
      LeanClassics.PsiSharpConst.K₀s, LeanClassics.PsiExplicit.Cd, RampExplicit.rampC])
  rw [hp, max_eq_left C0named_nonneg] at h
  exact h

/-- **At Liu's exponent**. -/
theorem psiAP_le_named_liu (H : LeanClassics.SiegelExplicit.LiuDirichletHalfPlane) :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤
        CAPnamed * (x ^ LeanClassics.SiegelExplicit.bLiuD * Real.log ((q : ℝ) * x) ^ 2) :=
  psiAP_le_named (by norm_num [LeanClassics.SiegelExplicit.bLiuD])
    (by norm_num [LeanClassics.SiegelExplicit.bLiuD]) (LeanClassics.SiegelExplicit.halfPlane_of_liu H)

/-- **At 7/8**. -/
theorem psiAP_le_named_oai (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤ CAPnamed * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) :=
  psiAP_le_named (by norm_num) (by norm_num) (LeanClassics.SiegelExplicit.halfPlane_of_oai H)

end LeanClassics.SiegelWalfiszNamed
