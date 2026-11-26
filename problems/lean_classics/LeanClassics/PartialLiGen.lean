import LeanClassics.PartialLiSharpZeta

/-!
# Partial Li with any explicit error `E(t) = A log t + B`, count hypothesis in difference form

`liCoeff_pos_of_RH_upTo_gen` is `liCoeff_pos_of_RH_upTo_sharp` with two changes:
* the error `E = Ef = 0.4 log t + 11` becomes `EG A B t = A log t + B` for any `A, B`;
* the count hypothesis is the difference form actually used: for `T ≤ t₁ ≤ t₂`,
  `|zcount t₂ − zcount t₁ − 2(M(t₂) − M(t₁))| ≤ 2(E(t₁) + E(t₂))`.
The second change makes the hypothesis provable without counting the low zeros
(`PartialLiCount.zcount_sub_le`). The density of the upper count bound is
`ufG A t = 2(M′(t) + A/t) = uf t + 2(A − 2/5)/t` (`ufG_eq`).
-/

open Real MeasureTheory intervalIntegral Set Filter Topology

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

/-- E(t) = A log t + B. -/
def EG (A B t : ℝ) : ℝ := A * log t + B

lemma hasDerivAt_EG (A B : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (EG A B) (A / t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').const_mul A).add_const B
  refine h.congr_deriv ?_
  field_simp

/-- u(t) = 2(M′(t) + E′(t)) for E = EG A B. -/
def ufG (A t : ℝ) : ℝ := 2 * ((Real.log t - Real.log (2 * π)) / (2 * π) + A / t)

lemma ufG_eq (A t : ℝ) : ufG A t = uf t + 2 * (A - 2 / 5) * t⁻¹ := by
  unfold ufG uf; ring

lemma continuousOn_ufG (A : ℝ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (ufG A) (Icc a b) := by
  have h : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  unfold ufG
  have hl : ContinuousOn Real.log (Icc a b) := continuousOn_log.mono fun t ht => by simpa using h t ht
  exact continuousOn_const.mul (((hl.sub continuousOn_const).div_const _).add
    (continuousOn_const.div continuousOn_id h))

/-- Twice PROOF.md's S2lo for E = EG A B: (log(Y/2π) + 1)/(πY) − (4A log Y + 4B + A)/Y². -/
def S2G (A B Y : ℝ) : ℝ := (log Y - log (2 * π) + 1) / (π * Y) - (4 * A * log Y + 4 * B + A) / Y ^ 2

/-- The finite-R correction in `sum_inv_sq_geG`. -/
def tailG (A R : ℝ) : ℝ := -(1 / π) * R⁻¹ * (log R - log (2 * π) + 1) + A * (R ^ 2)⁻¹

theorem tendsto_tailG (A : ℝ) : Tendsto (tailG A) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => log R / R) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := ((h1.sub (h2.mul_const (log (2 * π) - 1))).const_mul (-(1 / π))).add (h3.const_mul A)
  simp only [mul_zero, sub_zero, zero_mul, add_zero] at this
  refine this.congr' (Eventually.of_forall fun R => ?_)
  simp only [tailG]
  ring

theorem sum_inv_sq_geG {ι : Type*} (s : Finset ι) (m h : ι → ℝ) (A B : ℝ) {Y R : ℝ}
    (hY : 0 < Y) (hYR : Y ≤ R) (hs : ∀ i ∈ s, Y < h i ∧ h i ≤ R)
    (hC : ∀ t ∈ Icc Y R, 2 * (Mf t - Mf Y - EG A B t - EG A B Y) ≤ cnt s m h t) :
    S2G A B Y + tailG A R ≤ ∑ i ∈ s, m i * (h i ^ 2)⁻¹ := by
  have hpi := Real.pi_pos
  have hpos : ∀ t ∈ Icc Y R, 0 < t := fun t ht => by linarith [ht.1]
  set L : ℝ → ℝ := fun t => 2 * (Mf t - Mf Y - EG A B t - EG A B Y) with hLdef
  have hL : ∀ t ∈ Icc Y R,
      HasDerivAt L (2 * ((log t - log (2 * π)) / (2 * π) - A / t)) t := fun t ht => by
    have := ((((hasDerivAt_Mf (hpos t ht)).sub_const (Mf Y)).sub (hasDerivAt_EG A B (hpos t ht))).sub_const
      (EG A B Y)).const_mul 2
    simpa [L] using this
  have hK : ∀ t ∈ Icc Y R,
      HasDerivAt (tailG A) ((t ^ 2)⁻¹ * (2 * ((log t - log (2 * π)) / (2 * π) - A / t))) t := fun t ht => by
    have ht0 := (hpos t ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h2 := d_inv_pow ht0 1
    have hl := ((Real.hasDerivAt_log ht0).sub_const (log (2 * π))).add_const 1
    have := ((h1.const_mul (-(1 / π))).mul hl).add (h2.const_mul A)
    refine this.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hG2 : ∀ t ∈ Icc Y R, HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := fun t ht => by
    have := d_inv_pow (hpos t ht).ne' 1; norm_num at this ⊢; exact this
  have hge := abel_ge s m h (G := fun t => (t ^ 2)⁻¹) (g := fun t => -2 * (t ^ 3)⁻¹) (L := L)
    (P := fun t => (t ^ 2)⁻¹ * L t - tailG A t) hYR hs hG2
    (by
      apply ContinuousOn.mul continuousOn_const
      exact ((continuous_pow 3).continuousOn).inv₀ fun t ht => pow_ne_zero _ (hpos t ht).ne')
    (fun t ht => by
      have : 0 < (t ^ 3)⁻¹ := by have := hpos t ht; positivity
      linarith)
    (by have := hpos R ⟨hYR, le_rfl⟩; positivity)
    (fun t ht => (hL t ht).continuousAt.continuousWithinAt)
    (fun t ht => (((hG2 t ht).mul (hL t ht)).sub (hK t ht)).congr_deriv (by ring))
    hC
  have heq : (Y ^ 2)⁻¹ * L Y - tailG A Y = S2G A B Y := by
    rw [hLdef]; simp only [tailG, S2G, EG]; field_simp; ring
  linarith

/-- Finite family in (T, R]: Σ m·φ(N/(2h²)) ≤ φ(N/(2T²))·4E(T) + ∫_T^R φ(N/(2t²))·u(t). -/
theorem sum_phi_leG {ι : Type*} (s : Finset ι) (m h : ι → ℝ) (A B : ℝ) {N T R : ℝ} (hN : 0 ≤ N)
    (hT : 2 * π ≤ T) (hTR : T ≤ R) (hs : ∀ i ∈ s, T < h i ∧ h i ≤ R)
    (hC : ∀ t ∈ Icc T R, cnt s m h t ≤ 2 * (Mf t - Mf T + EG A B t + EG A B T)) :
    ∑ i ∈ s, m i * phi (N / (2 * h i ^ 2)) ≤
      phi (N / (2 * T ^ 2)) * (4 * EG A B T) + ∫ t in T..R, phi (N / (2 * t ^ 2)) * ufG A t := by
  have hpi := Real.pi_pos
  have hpos : ∀ t ∈ Icc T R, 0 < t := fun t ht => by linarith [ht.1]
  set U : ℝ → ℝ := fun t => 2 * (Mf t - Mf T + EG A B t + EG A B T) with hUdef
  have hU : ∀ t ∈ Icc T R, HasDerivAt U (ufG A t) t := fun t ht => by
    have := ((((hasDerivAt_Mf (hpos t ht)).sub_const (Mf T)).add (hasDerivAt_EG A B (hpos t ht))).add_const
      (EG A B T)).const_mul 2
    refine this.congr_deriv ?_
    unfold ufG; ring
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
  have hle := abel_le_int s m h (G := fun t => phi (N / (2 * t ^ 2))) (g := g) (U := U) (u := ufG A) hTR hs
    hG hg hgn (phi_nonneg _) hU (continuousOn_ufG A (hpos T ⟨le_rfl, hTR⟩)) hC
  have hUT : U T = 4 * EG A B T := by simp only [U]; ring
  rw [hUT] at hle
  exact hle

section Family

variable {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite)

/-- The tsum version: Σ_{h>T} m·φ(N/(2h²)) ≤ φ(N/(2T²))·4E(T) + B'. -/
theorem tsum_phi_leG (hm : ∀ i, 0 ≤ m i) (A B : ℝ) {N T c B' : ℝ} (hN : 0 ≤ N) (hT : 2 * π ≤ T)
    (hTc : T ≤ c)
    (hup : ∀ t, T ≤ t → Nf m h hfin t - Nf m h hfin T ≤ 2 * (Mf t - Mf T + EG A B t + EG A B T))
    (hB : ∀ R, c ≤ R → ∫ t in T..R, phi (N / (2 * t ^ 2)) * ufG A t ≤ B') :
    Summable (fun i => if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) ∧
      ∑' i, (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) ≤
        phi (N / (2 * T ^ 2)) * (4 * EG A B T) + B' := by
  have hf0 : ∀ i, 0 ≤ (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) := fun i => by
    split_ifs
    · exact mul_nonneg (hm i) (phi_nonneg _)
    · exact le_rfl
  have hF : ∀ F : Finset ι, ∑ i ∈ F, (if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) ≤
      phi (N / (2 * T ^ 2)) * (4 * EG A B T) + B' := by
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
      _ ≤ phi (N / (2 * T ^ 2)) * (4 * EG A B T) + ∫ t in T..R, phi (N / (2 * t ^ 2)) * ufG A t :=
          sum_phi_leG _ m h A B hN hT hTR (fun i hi => (mem_shell h hfin).1 hi)
            fun t ht => by rw [cnt_shell m h hfin ht.1 ht.2]; exact hup t ht.1
      _ ≤ phi (N / (2 * T ^ 2)) * (4 * EG A B T) + B' := by
          have := hB R (le_max_right _ _); linarith
  have hs : Summable (fun i => if T < h i then m i * phi (N / (2 * h i ^ 2)) else 0) :=
    summable_of_sum_le hf0 hF
  exact ⟨hs, hs.tsum_le_of_sum_le hF⟩

/-- Σ_{h > Y} m h⁻² ≥ S2G A B Y, given the lower count bound for t ≥ Y and summability. -/
theorem tsum_inv_sq_geG (hm : ∀ i, 0 ≤ m i) (A B : ℝ) {Y : ℝ} (hY : 0 < Y)
    (hN : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - EG A B t - EG A B Y) ≤ Nf m h hfin t - Nf m h hfin Y)
    (hsum : Summable (fun i => if Y < h i then m i * (h i ^ 2)⁻¹ else 0)) :
    S2G A B Y ≤ ∑' i, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := by
  have hf0 : ∀ i, 0 ≤ (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := fun i => by
    split_ifs with hi
    · have := hm i; positivity
    · exact le_rfl
  have hR : ∀ R, Y ≤ R →
      S2G A B Y + tailG A R ≤ ∑' i, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := by
    intro R hYR
    calc S2G A B Y + tailG A R ≤ ∑ i ∈ shell h hfin Y R, m i * (h i ^ 2)⁻¹ :=
          sum_inv_sq_geG _ m h A B hY hYR (fun i hi => (mem_shell h hfin).1 hi)
            fun t ht => by rw [cnt_shell m h hfin ht.1 ht.2]; exact hN t ht.1
      _ = ∑ i ∈ shell h hfin Y R, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) :=
          (Finset.sum_congr rfl fun i hi => if_pos ((mem_shell h hfin).1 hi).1).symm
      _ ≤ _ := hsum.sum_le_tsum _ fun i _ => hf0 i
  have hlim : Tendsto (fun R => S2G A B Y + tailG A R) atTop (𝓝 (S2G A B Y)) := by
    simpa using (tendsto_tailG A).const_add (S2G A B Y)
  exact le_of_tendsto hlim ((eventually_ge_atTop Y).mono hR)

end Family

/-- **Partial Li with an explicit count in difference form.** RH(T), the count bound
`|zcount t₂ − zcount t₁ − 2(M t₂ − M t₁)| ≤ 2(E t₁ + E t₂)` for `T ≤ t₁ ≤ t₂` with `E = EG A B`,
a bound B' on the loss integral, and the criterion give λ_n > 0 for 1 ≤ n ≤ N. -/
theorem liCoeff_pos_of_RH_upTo_gen {N : ℕ} {Y T c B' : ℝ} (A B : ℝ) (hNpos : 0 < N)
    (hY : Real.exp 1 ≤ Y) (hYn : N * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 2 * Real.pi ≤ T)
    (hTY : T ≤ Y) (hTc : T ≤ c)
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hD : ∀ t₁ t₂, T ≤ t₁ → t₁ ≤ t₂ →
      |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (EG A B t₁ + EG A B t₂))
    (hB : ∀ R, c ≤ R → ∫ t in T..R, phi (N / (2 * t ^ 2)) * ufG A t ≤ B')
    (hcrit : phi (N / (2 * T ^ 2)) * (4 * EG A B T) + B' <
      (N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2G A B Y))
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) : 0 < liCoeff n := by
  have hpi := Real.pi_pos
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden : 0 < Y ^ 2 - 1 / 4 := by nlinarith
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hYn' : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by linarith)) hden.le) hYn
  have hT0 : 0 < T := by linarith
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  have hup : ∀ t, T ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T ≤
      2 * (Mf t - Mf T + EG A B t + EG A B T) := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD T t le_rfl ht)
    linarith [h1.2]
  have hlo : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - EG A B t - EG A B Y) ≤
      Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le Y := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD Y t hTY ht)
    linarith [h1.1]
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
  have hS2 := tsum_inv_sq_geG mult h finite_absIm_le mult_nonneg A B (by linarith : (0 : ℝ) < Y) hlo hs2
  -- the sharp loss sum
  set fL : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * phi ((N : ℝ) / (2 * h ρ ^ 2)) else 0
  obtain ⟨hsL, hSL⟩ := tsum_phi_leG mult h finite_absIm_le mult_nonneg A B (N := (N : ℝ)) hNR.le hT hTc
    hup hB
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
  have hdN : d * (N : ℝ) ^ 2 = (n : ℝ) ^ 2 := by simp only [d]; field_simp
  have hdpos : 0 < d := by simp only [d]; positivity
  have hlt := mul_lt_mul_of_pos_left hcrit hdpos
  have e : d * ((N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2G A B Y)) = c2 * S2G A B Y := by
    rw [← mul_assoc, hdN]; simp only [c2]; ring
  rw [e] at hlt
  linarith

end LeanClassics.PartialLi
