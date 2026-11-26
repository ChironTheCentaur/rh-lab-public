import LeanClassics.PartialLiSharpLoss
import LeanClassics.PartialLiZeta

/-!
Partial Li, rung L5 assembly: the sharp loss summed over the zeros and the resulting criterion.

* `sum_phi_le` / `tsum_phi_le`: Σ_{h>T} m·φ(N/(2h²)) ≤ φ(N/(2T²))·4E(T) + B, given the upper count bound and
  any B bounding ∫_T^R φ(N/(2t²))·u(t) dt for all large R (the numeric file supplies B by cells + tail).
* `liCoeff_pos_of_RH_upTo_sharp`: RH(T), the count hypothesis `hN`, B as above and the criterion
  φ(N/(2T²))·4E(T) + B < N²·(4/π²)(Y²/(1 + Y²))·S2two(Y) give λ_n > 0 for 1 ≤ n ≤ N.
-/

open Real MeasureTheory intervalIntegral Set Filter

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

lemma hasDerivAt_xN (N : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => N / (2 * t ^ 2)) (-N * (t ^ 3)⁻¹) t := by
  have h := (d_inv_pow ht 1).const_mul (N / 2)
  have e : (fun t : ℝ => N / (2 * t ^ 2)) = fun t => N / 2 * (t ^ (1 + 1))⁻¹ := by
    funext t; norm_num; ring
  rw [e]
  refine h.congr_deriv ?_
  norm_num; ring

lemma hasDerivAt_phi (y : ℝ) : HasDerivAt phi (Real.exp y - Real.exp (-y)) y := by
  have h := ((Real.hasDerivAt_exp y).add ((hasDerivAt_neg y).exp)).sub_const 2
  refine h.congr_deriv ?_
  ring

/-- Finite family in (T, R]: Σ m·φ(N/(2h²)) ≤ φ(N/(2T²))·4E(T) + ∫_T^R φ(N/(2t²))·u(t). -/
theorem sum_phi_le {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {N T R : ℝ} (hN : 0 ≤ N)
    (hT : 2 * π ≤ T) (hTR : T ≤ R) (hs : ∀ i ∈ s, T < h i ∧ h i ≤ R)
    (hC : ∀ t ∈ Icc T R, cnt s m h t ≤ 2 * (Mf t - Mf T + Ef t + Ef T)) :
    ∑ i ∈ s, m i * phi (N / (2 * h i ^ 2)) ≤
      phi (N / (2 * T ^ 2)) * (4 * Ef T) + ∫ t in T..R, phi (N / (2 * t ^ 2)) * uf t := by
  have hpi := Real.pi_pos
  have hpos : ∀ t ∈ Icc T R, 0 < t := fun t ht => by linarith [ht.1]
  set U : ℝ → ℝ := fun t => 2 * (Mf t - Mf T + Ef t + Ef T) with hUdef
  have hU : ∀ t ∈ Icc T R, HasDerivAt U (uf t) t := fun t ht => by
    have := ((((hasDerivAt_Mf (hpos t ht)).sub_const (Mf T)).add (hasDerivAt_Ef (hpos t ht))).add_const
      (Ef T)).const_mul 2
    refine this.congr_deriv ?_
    unfold uf; ring
  set g : ℝ → ℝ := fun t =>
    (Real.exp (N / (2 * t ^ 2)) - Real.exp (-(N / (2 * t ^ 2)))) * (-N * (t ^ 3)⁻¹)
  have hG : ∀ t ∈ Icc T R, HasDerivAt (fun t : ℝ => phi (N / (2 * t ^ 2))) (g t) t := fun t ht =>
    (hasDerivAt_phi _).comp t (hasDerivAt_xN N (hpos t ht).ne')
  have hxc : ContinuousOn (fun t : ℝ => N / (2 * t ^ 2)) (Icc T R) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2))
      fun t ht => by have := hpos t ht; positivity
  have hg : ContinuousOn g (Icc T R) :=
    ((Real.continuous_exp.comp_continuousOn hxc).sub (Real.continuous_exp.comp_continuousOn hxc.neg)).mul
      (continuousOn_const.mul (((continuous_pow 3).continuousOn).inv₀
        fun t ht => pow_ne_zero _ (hpos t ht).ne'))
  have hgn : ∀ t ∈ Icc T R, g t ≤ 0 := fun t ht => by
    have ht0 := hpos t ht
    have hx : 0 ≤ N / (2 * t ^ 2) := by positivity
    have h1 : Real.exp (-(N / (2 * t ^ 2))) ≤ Real.exp (N / (2 * t ^ 2)) := Real.exp_le_exp.2 (by linarith)
    have h2 : 0 ≤ N * (t ^ 3)⁻¹ := by positivity
    simp only [g]
    nlinarith
  have hle := abel_le_int s m h (G := fun t => phi (N / (2 * t ^ 2))) (g := g) (U := U) (u := uf) hTR hs hG hg
    hgn (phi_nonneg _) hU (continuousOn_uf (hpos T ⟨le_rfl, hTR⟩)) hC
  have hUT : U T = 4 * Ef T := by simp only [U]; ring
  rw [hUT] at hle
  exact hle

/-- The tsum version: Σ_{h>T} m·φ(N/(2h²)) ≤ φ(N/(2T²))·4E(T) + B. -/
theorem tsum_phi_le {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite) (hm : ∀ i, 0 ≤ m i)
    {N T c B : ℝ} (hN : 0 ≤ N) (hT : 2 * π ≤ T) (hTc : T ≤ c)
    (hup : ∀ t, T ≤ t → Nf m h hfin t - Nf m h hfin T ≤ 2 * (Mf t - Mf T + Ef t + Ef T))
    (hB : ∀ R, c ≤ R → ∫ t in T..R, phi (N / (2 * t ^ 2)) * uf t ≤ B) :
    Summable (fun i => if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) ∧
      ∑' i, (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) ≤ phi (N / (2 * T ^ 2)) * (4 * Ef T) + B := by
  have hf0 : ∀ i, 0 ≤ (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) := fun i => by
    split_ifs
    · exact mul_nonneg (hm i) (phi_nonneg _)
    · exact le_rfl
  have hF : ∀ F : Finset ι, ∑ i ∈ F, (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) ≤
      phi (N / (2 * T ^ 2)) * (4 * Ef T) + B := by
    intro F
    obtain ⟨R0, hTR0, hR0⟩ := exists_shell h hfin F T
    set R := max R0 c
    have hR : ∀ i ∈ F, T < h i → i ∈ shell h hfin T R := fun i hi hTi => by
      have := (mem_shell h hfin).1 (hR0 i hi hTi)
      exact (mem_shell h hfin).2 ⟨this.1, this.2.trans (le_max_left _ _)⟩
    have hTR : T ≤ R := hTR0.trans (le_max_left _ _)
    calc ∑ i ∈ F, (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0)
        ≤ ∑ i ∈ shell h hfin T R, (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i hi _ => ?_)
          · have hi' := Finset.mem_filter.1 hi
            exact Finset.mem_filter.2 ⟨hR i hi'.1 hi'.2, hi'.2⟩
          · exact mul_nonneg (hm i) (phi_nonneg _)
      _ = ∑ i ∈ shell h hfin T R, m i * phi (N / (2 * h i ^ 2)) :=
          Finset.sum_congr rfl fun i hi => if_pos ((mem_shell h hfin).1 hi).1
      _ ≤ phi (N / (2 * T ^ 2)) * (4 * Ef T) + ∫ t in T..R, phi (N / (2 * t ^ 2)) * uf t :=
          sum_phi_le _ m h hN hT hTR (fun i hi => (mem_shell h hfin).1 hi)
            fun t ht => by rw [cnt_shell m h hfin ht.1 ht.2]; exact hup t ht.1
      _ ≤ phi (N / (2 * T ^ 2)) * (4 * Ef T) + B := by
          have := hB R (le_max_right _ _); linarith
  have hs : Summable (fun i => if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) :=
    summable_of_sum_le hf0 hF
  exact ⟨hs, hs.tsum_le_of_sum_le hF⟩

/-- **Partial Li with the sharp loss (Lean form of BROWN_FIX.md Theorem 2′ under RH(T)).** -/
theorem liCoeff_pos_of_RH_upTo_sharp {N : ℕ} {Y T c B : ℝ} (hNpos : 0 < N) (hY : Real.exp 1 ≤ Y)
    (hYn : N * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 2 * Real.pi ≤ T) (hTc : T ≤ c)
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t)
    (hB : ∀ R, c ≤ R → ∫ t in T..R, phi (N / (2 * t ^ 2)) * uf t ≤ B)
    (hcrit : phi (N / (2 * T ^ 2)) * (4 * Ef T) + B <
      (N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y))
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) : 0 < liCoeff n := by
  have hpi := Real.pi_pos
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden : 0 < Y ^ 2 - 1 / 4 := by nlinarith
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hYn' : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by linarith)) hden.le) hYn
  have he : Real.exp 1 ≤ 2 * Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  have hT0 : 0 < T := by linarith
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  have hup : ∀ t, T ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T ≤
      2 * (Mf t - Mf T + Ef t + Ef T) := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hN t (he.trans (hT.trans ht)))
    have h2 := abs_le.1 (hN T (he.trans hT))
    linarith [h1.2, h2.1]
  have hlo : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤
      Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le Y := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hN t (hY.trans ht))
    have h2 := abs_le.1 (hN Y hY)
    linarith [h1.1, h2.2]
  -- the positivity sum (as in two_liCoeff_ge)
  set f2 : StripZero → ℝ := fun ρ => if Y < h ρ then mult ρ * (h ρ ^ 2)⁻¹ else 0
  have hs2 : Summable f2 := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_div_normSq.mul_left 2)
    · simp only [f2]; split_ifs
      · have := mult_nonneg ρ; positivity
      · exact le_rfl
    · simp only [f2, h]; split_ifs with hγ
      · have hm := mult_nonneg ρ
        have hg : 1 ≤ ρ.1.im ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (hY1.trans hγ.le) 2
          rwa [one_pow, sq_abs] at this
        have hn' : Complex.normSq ρ.1 ≤ 2 * ρ.1.im ^ 2 := by
          rw [Complex.normSq_apply]
          have := ρ.2.2.1; have := ρ.2.2.2
          nlinarith
        have hn0 : 0 < Complex.normSq ρ.1 := Complex.normSq_pos.2 (ne_zero ρ)
        rw [sq_abs, mul_div_assoc', le_div_iff₀ hn0]
        calc mult ρ * (ρ.1.im ^ 2)⁻¹ * Complex.normSq ρ.1
            ≤ mult ρ * (ρ.1.im ^ 2)⁻¹ * (2 * ρ.1.im ^ 2) :=
              mul_le_mul_of_nonneg_left hn' (by positivity)
          _ = 2 * mult ρ := by
              have : ρ.1.im ≠ 0 := by intro h0; rw [h0] at hg; norm_num at hg
              field_simp
      · have := mult_nonneg ρ; have := Complex.normSq_nonneg ρ.1; positivity
  have hS2 := tsum_inv_sq_ge mult h finite_absIm_le mult_nonneg (by linarith : (0 : ℝ) < Y) hlo hs2
  -- the sharp loss sum
  set fL : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * phi ((N : ℝ) / (2 * h ρ ^ 2)) else 0
  obtain ⟨hsL, hSL⟩ := tsum_phi_le mult h finite_absIm_le mult_nonneg (N := (N : ℝ)) hNR.le hT hTc hup hB
  set c2 := 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2))
  set d := ((n : ℝ) / N) ^ 2
  have hterm : ∀ ρ : StripZero, c2 * f2 ρ - d * fL ρ ≤ mult ρ * pair n ρ.1 := fun ρ => by
    have hp := pair_ge_sharp ρ.2.2.1 ρ.2.2.2 hn hNpos hY1 hYn' hT0 (hRH ρ)
    have hm := mult_nonneg ρ
    have e2 : c2 * f2 ρ = mult ρ * posT n Y ρ.1 := by
      simp only [f2, posT, h, c2]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    have e4 : d * fL ρ = mult ρ * (((n : ℝ) / N) ^ 2 * lossS N T ρ.1) := by
      simp only [fL, lossS, h, d]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    rw [e2, e4, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hp hm
  have hsum := (hs2.mul_left c2).sub (hsL.mul_left d)
  have hle := Summable.tsum_le_tsum hterm hsum (hasSum_pair n).summable
  rw [(hasSum_pair n).tsum_eq, (hs2.mul_left c2).tsum_sub (hsL.mul_left d), tsum_mul_left,
    tsum_mul_left] at hle
  have hc2 : 0 ≤ c2 := by positivity
  have hd : 0 ≤ d := by positivity
  have h2 := mul_le_mul_of_nonneg_left hS2 hc2
  have h4 := mul_le_mul_of_nonneg_left hSL hd
  -- d·(loss) < d·N²·P = n²·P
  have hdN : d * (N : ℝ) ^ 2 = (n : ℝ) ^ 2 := by simp only [d]; field_simp
  have hdpos : 0 < d := by simp only [d]; positivity
  have hlt := mul_lt_mul_of_pos_left hcrit hdpos
  have e : d * ((N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y)) = c2 * S2two Y := by
    rw [← mul_assoc, hdN]; simp only [c2]; ring
  rw [e] at hlt
  linarith

end LeanClassics.PartialLi
