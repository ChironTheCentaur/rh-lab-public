import LeanClassics.LiCriterion

/-
Weak form of Li's criterion (Bombieri–Lagarias, J. Number Theory 77 (1999) 274–287, Theorem 1 specialised
to ζ; the paper's own wording was not reachable, see `LiCriterion.lean`):

  RH  ⇔  for every ε > 0 there is C with λ_n ≥ −C·e^{εn} for every n ≥ 1,

with λ_n = `liCoeff n` = ∑_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ) as in `LiCriterion.lean`. So the exact criterion
λ_n ≥ 0 can be relaxed to a subexponential lower bound.

Proof. (⇒) Under RH λ_n ≥ 0 (`liCoeff_nonneg_of_RH`); take C = 0.
(⇐) `exists_liCoeff_le_neg_pow` is the argument of `exists_liCoeff_neg` with the threshold 1/2 replaced
by 1/4: a zero with Re ρ < 1/2 gives M > 1 with λ_n ≤ −Mⁿ/4 for infinitely many n. With ε = (log M)/2
and x = e^{εn}, Mⁿ = x², so −C·x ≤ λ_n ≤ −x²/4 forces x ≤ 4C, false for n large.
-/

open Complex Filter Topology

noncomputable section

namespace LeanClassics.Li

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum

/-- A zero with Re ρ < 1/2 gives M > 1 with λ_n ≤ −Mⁿ/4 for arbitrarily large n (exponentially
negative Li coefficients). The proof is `exists_liCoeff_neg`'s with the threshold 1/2 → 1/4. -/
theorem exists_liCoeff_le_neg_pow_ge {ρ₀ : StripZero} (h₀ : ρ₀.1.re < 1 / 2) :
    ∃ M : ℝ, 1 < M ∧ ‖1 - 1 / ρ₀.1‖ ≤ M ∧ ∀ L : ℕ, ∃ n ≥ L, liCoeff n ≤ -(M ^ n / 4) := by
  set w : StripZero → ℂ := fun ρ => 1 - 1 / ρ.1 with hwdef
  have hw₀ : 1 < ‖w ρ₀‖ := one_lt_norm_w h₀
  set δ : ℝ := (‖w ρ₀‖ - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- the finitely many zeros with |1/ρ| ≥ δ
  set F : Finset StripZero := (finite_norm_lt (1 / δ + 1)).toFinset with hF
  have hmemF : ∀ ρ : StripZero, δ ≤ ‖1 / ρ.1‖ → ρ ∈ F := by
    intro ρ hρ
    rw [hF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hpos : 0 < ‖ρ.1‖ := norm_pos_iff.2 (ne_zero ρ)
    rw [norm_div, norm_one, le_div_iff₀ hpos] at hρ
    have : ‖ρ.1‖ ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hu_w : ∀ ρ : StripZero, ‖w ρ‖ - 1 ≤ ‖1 / ρ.1‖ := by
    intro ρ
    have h := norm_sub_norm_le (w ρ) 1
    rw [norm_one] at h
    have e : w ρ - 1 = -(1 / ρ.1) := by simp [w]
    rw [e, norm_neg] at h
    exact h
  have hρ₀F : ρ₀ ∈ F := hmemF ρ₀ (by linarith [hu_w ρ₀])
  obtain ⟨ρm, hρmF, hmax⟩ := F.exists_max_image (fun ρ => ‖w ρ‖) ⟨ρ₀, hρ₀F⟩
  set M : ℝ := ‖w ρm‖ with hM
  have hM₀ : ‖w ρ₀‖ ≤ M := hmax ρ₀ hρ₀F
  have hM1 : 1 < M := lt_of_lt_of_le hw₀ hM₀
  have hMpos : 0 < M := by linarith
  refine ⟨M, hM1, hM₀, fun L => ?_⟩
  set S : Finset StripZero := F.filter (fun ρ => ‖w ρ‖ = M) with hS
  have hρmS : ρm ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨hρmF, rfl⟩
  obtain ⟨r₂, hr₂0, hr₂M, hr₂lt⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < M ∧ ∀ ρ ∈ F, ‖w ρ‖ < M → ‖w ρ‖ ≤ r := by
    rcases (F.filter (fun ρ => ‖w ρ‖ < M)).eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, hMpos, fun ρ hρ hlt => ?_⟩
      have : ρ ∈ F.filter (fun ρ => ‖w ρ‖ < M) := Finset.mem_filter.2 ⟨hρ, hlt⟩
      rw [h] at this; simp at this
    · obtain ⟨ρ', hρ', hm'⟩ := Finset.exists_max_image _ (fun ρ => ‖w ρ‖) h
      exact ⟨‖w ρ'‖, norm_nonneg _, (Finset.mem_filter.1 hρ').2,
        fun ρ hρ hlt => hm' ρ (Finset.mem_filter.2 ⟨hρ, hlt⟩)⟩
  have hr₂le : ∀ ρ ∈ F, ρ ∉ S → ‖w ρ‖ ≤ r₂ := by
    intro ρ hρF hρS
    have hlt : ‖w ρ‖ < M := by
      rcases (hmax ρ hρF).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hS, Finset.mem_filter]; exact ⟨hρF, h⟩) hρS
    exact hr₂lt ρ hρF hlt
  set ρ₁ : ℝ := 1 + δ with hρ₁
  have hρ₁M : ρ₁ < M := by rw [hρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := by linarith
  set A : ℝ := ∑' ρ : StripZero, mult ρ / Complex.normSq ρ.1 with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun ρ => div_nonneg (mult_nonneg ρ) (Complex.normSq_nonneg _)
  set mF : ℝ := ∑ ρ ∈ F, mult ρ with hmF
  have hmF0 : 0 ≤ mF := Finset.sum_nonneg fun ρ _ => mult_nonneg ρ
  -- eventually the S-terms win
  have hlim : Tendsto (fun d : ℕ => A * ((d : ℝ) ^ 1 * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
      + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) atTop (𝓝 0) := by
    have a1 : |1 / M| < 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_lt_one hMpos).2 hM1
    have a2 : |ρ₁ / M| < 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_lt_one hMpos).2 hρ₁M
    have a3 : |r₂ / M| < 1 := by
      rw [abs_of_nonneg (by positivity)]; exact (div_lt_one hMpos).2 hr₂M
    have t1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 a1
    have t2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 a2
    have t3 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one a1
    have t4 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one a3
    simpa using (((t1.const_mul A).add (t2.const_mul A)).add (t3.const_mul mF)).add
      (t4.const_mul mF)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  -- a common power where every S-term has Re((w/M)^d) ≥ 1/2
  obtain ⟨d, hdL, hd⟩ := exists_pow_re_ge (ι := S) (fun ρ => w ρ.1 / M)
    (fun ρ => by
      have := (Finset.mem_filter.1 ρ.2).2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos, this, div_self hMpos.ne'])
    (max L L₁)
  refine ⟨d, le_trans (le_max_left _ _) hdL, ?_⟩
  have hdL₁ := hL₁ d (le_trans (le_max_right _ _) hdL)
  -- pointwise bound
  set c : ℝ := (d : ℝ) + (d : ℝ) ^ 2 * ρ₁ ^ d with hc
  have hc0 : 0 ≤ c := by positivity
  let g : StripZero → ℝ := fun ρ => c * (mult ρ / Complex.normSq ρ.1)
      + ((if ρ ∈ F then mult ρ * (1 + r₂ ^ d) else 0)
      - (if ρ ∈ S then mult ρ * (M ^ d / 2 + r₂ ^ d) else 0))
  have hg : ∀ ρ, mult ρ * term d ρ.1 ≤ g ρ := by
    intro ρ
    have hm := mult_nonneg ρ
    have hfirst : 0 ≤ c * (mult ρ / Complex.normSq ρ.1) :=
      mul_nonneg hc0 (div_nonneg hm (Complex.normSq_nonneg _))
    have hgen : term d ρ.1 ≤ 1 + ‖w ρ‖ ^ d := by
      have := neg_norm_le_re ((1 - 1 / ρ.1) ^ d)
      rw [norm_pow] at this
      simp only [term, Complex.sub_re, Complex.one_re]
      simp only [w] at this ⊢
      linarith
    by_cases hF' : ρ ∈ F
    · by_cases hS' : ρ ∈ S
      · have hre := hd ⟨ρ, hS'⟩
        simp only at hre
        have hwd : (w ρ ^ d).re = M ^ d * ((w ρ / M) ^ d).re := by
          rw [div_pow, ← Complex.ofReal_pow]
          rw [Complex.div_ofReal_re]
          field_simp
        have ht : term d ρ.1 ≤ 1 - M ^ d / 2 := by
          simp only [term, Complex.sub_re, Complex.one_re]
          have : (1 / 2 : ℝ) * M ^ d ≤ M ^ d * ((w ρ / M) ^ d).re := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hre (by positivity)
          simp only [w] at hwd
          linarith
        simp only [g, if_pos hF', if_pos hS']
        have : mult ρ * term d ρ.1 ≤ mult ρ * (1 - M ^ d / 2) := mul_le_mul_of_nonneg_left ht hm
        nlinarith
      · have ht : term d ρ.1 ≤ 1 + r₂ ^ d := by
          refine hgen.trans ?_
          gcongr
          exact hr₂le ρ hF' hS'
        simp only [g, if_pos hF', if_neg hS']
        have : mult ρ * term d ρ.1 ≤ mult ρ * (1 + r₂ ^ d) := mul_le_mul_of_nonneg_left ht hm
        linarith
    · have hS' : ρ ∉ S := fun h => hF' (Finset.mem_filter.1 h).1
      have hu : ‖1 / ρ.1‖ < δ := by
        by_contra hcon; exact hF' (hmemF ρ (not_lt.mp hcon))
      have hb := re_one_sub_pow_le (1 / ρ.1) d
      rw [norm_inv_sq] at hb
      have hN : 0 ≤ 1 / Complex.normSq ρ.1 := by have := Complex.normSq_nonneg ρ.1; positivity
      have hpow : (1 + ‖1 / ρ.1‖) ^ d ≤ ρ₁ ^ d :=
        pow_le_pow_left₀ (by positivity) (by rw [hρ₁]; linarith) d
      have ht : term d ρ.1 ≤ c * (1 / Complex.normSq ρ.1) := by
        refine hb.trans ?_
        rw [hc]
        have := re_inv_le ρ
        have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
        have h1 : (d : ℝ) * (1 / ρ.1).re ≤ d * (1 / Complex.normSq ρ.1) :=
          mul_le_mul_of_nonneg_left this hd0
        have h2 : (d : ℝ) ^ 2 * (1 / Complex.normSq ρ.1) * (1 + ‖1 / ρ.1‖) ^ d
            ≤ (d : ℝ) ^ 2 * (1 / Complex.normSq ρ.1) * ρ₁ ^ d :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        nlinarith
      simp only [g, if_neg hF', if_neg hS', sub_zero, add_zero]
      calc mult ρ * term d ρ.1 ≤ mult ρ * (c * (1 / Complex.normSq ρ.1)) :=
            mul_le_mul_of_nonneg_left ht hm
        _ = c * (mult ρ / Complex.normSq ρ.1) := by ring
  -- the sum of the bound
  have hgsum : HasSum g (c * A + (∑ ρ ∈ F, mult ρ * (1 + r₂ ^ d)
      - ∑ ρ ∈ S, mult ρ * (M ^ d / 2 + r₂ ^ d))) := by
    have hF' : HasSum (fun ρ : StripZero => if ρ ∈ F then mult ρ * (1 + r₂ ^ d) else 0)
        (∑ ρ ∈ F, mult ρ * (1 + r₂ ^ d)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional StripZero) (s := F)
        (f := fun ρ => if ρ ∈ F then mult ρ * (1 + r₂ ^ d) else 0) (fun ρ hρ => by simp [hρ])
      rw [Finset.sum_ite_mem, Finset.inter_self] at h
      exact h
    have hS' : HasSum (fun ρ : StripZero => if ρ ∈ S then mult ρ * (M ^ d / 2 + r₂ ^ d) else 0)
        (∑ ρ ∈ S, mult ρ * (M ^ d / 2 + r₂ ^ d)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional StripZero) (s := S)
        (f := fun ρ => if ρ ∈ S then mult ρ * (M ^ d / 2 + r₂ ^ d) else 0) (fun ρ hρ => by simp [hρ])
      rw [Finset.sum_ite_mem, Finset.inter_self] at h
      exact h
    exact (summable_mult_div_normSq.hasSum.mul_left c).add (hF'.sub hS')
  have hle := hasSum_le hg (hasSum_li d) hgsum
  have hFsum : ∑ ρ ∈ F, mult ρ * (1 + r₂ ^ d) = mF * (1 + r₂ ^ d) := by
    rw [hmF, Finset.sum_mul]
  have hSsum : M ^ d / 2 + r₂ ^ d ≤ ∑ ρ ∈ S, mult ρ * (M ^ d / 2 + r₂ ^ d) := by
    have hpos : 0 ≤ M ^ d / 2 + r₂ ^ d := by positivity
    calc M ^ d / 2 + r₂ ^ d ≤ mult ρm * (M ^ d / 2 + r₂ ^ d) :=
          le_mul_of_one_le_left hpos (one_le_mult ρm)
      _ ≤ _ := Finset.single_le_sum (f := fun ρ => mult ρ * (M ^ d / 2 + r₂ ^ d))
          (fun ρ _ => mul_nonneg (mult_nonneg ρ) hpos) hρmS
  -- multiply the eventual bound by M^d
  have hMd : 0 < M ^ d := by positivity
  have key : c * A + mF * (1 + r₂ ^ d) < M ^ d / 4 := by
    have e1 : (1 / M) ^ d * M ^ d = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ hMpos.ne', one_pow]
    have e2 : (ρ₁ / M) ^ d * M ^ d = ρ₁ ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hMpos.ne']
    have e3 : (r₂ / M) ^ d * M ^ d = r₂ ^ d := by rw [← mul_pow, div_mul_cancel₀ _ hMpos.ne']
    have := mul_lt_mul_of_pos_right hdL₁ hMd
    rw [hc]
    simp only [pow_one] at this
    have expand : (A * ((d : ℝ) * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
        + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) * M ^ d
        = ((d : ℝ) + (d : ℝ) ^ 2 * ρ₁ ^ d) * A + mF * (1 + r₂ ^ d) := by
      rw [show (A * ((d : ℝ) * (1 / M) ^ d) + A * ((d : ℝ) ^ 2 * (ρ₁ / M) ^ d)
        + mF * (1 / M) ^ d + mF * (r₂ / M) ^ d) * M ^ d
        = A * d * ((1 / M) ^ d * M ^ d) + A * d ^ 2 * ((ρ₁ / M) ^ d * M ^ d)
          + mF * ((1 / M) ^ d * M ^ d) + mF * ((r₂ / M) ^ d * M ^ d) by ring, e1, e2, e3]
      ring
    rw [expand] at this
    linarith
  have hr₂d : 0 ≤ r₂ ^ d := by positivity
  linarith

/-- A zero with Re ρ < 1/2 gives M > 1 with λ_n ≤ −Mⁿ/4 for arbitrarily large n
(`exists_liCoeff_le_neg_pow_ge` without the rate). -/
theorem exists_liCoeff_le_neg_pow {ρ₀ : StripZero} (h₀ : ρ₀.1.re < 1 / 2) :
    ∃ M : ℝ, 1 < M ∧ ∀ L : ℕ, ∃ n ≥ L, liCoeff n ≤ -(M ^ n / 4) :=
  let ⟨M, hM1, _, hM⟩ := exists_liCoeff_le_neg_pow_ge h₀
  ⟨M, hM1, hM⟩

/-- **Weak form of Li's criterion** (Bombieri–Lagarias 1999): RH holds iff for every ε > 0 there is C
with λ_n ≥ −C·e^{εn} for every n ≥ 1. -/
theorem riemannHypothesis_iff_liCoeff_ge_neg_exp :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → -(C * Real.exp (ε * n)) ≤ liCoeff n := by
  refine ⟨fun hRH ε _ => ⟨0, fun n _ => by simpa using liCoeff_nonneg_of_RH hRH n⟩, fun hli => ?_⟩
  intro s hs htriv hs1
  have hstrip : 0 < s.re ∧ s.re < 1 := by
    rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h | h
    · exact absurd h htriv
    · exact ⟨h.1, h.2.1⟩
  by_contra hne
  have hneg : ∃ ρ : StripZero, ρ.1.re < 1 / 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨s, hs, hstrip⟩, h⟩
    · have hmem := zetaZeroConfig.reflect_mem s ⟨hs, hstrip⟩
      refine ⟨⟨reflect s, hmem⟩, ?_⟩
      show (1 - (starRingEnd ℂ) s).re < 1 / 2
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  obtain ⟨ρ, hρ⟩ := hneg
  obtain ⟨M, hM1, hM⟩ := exists_liCoeff_le_neg_pow hρ
  have hMpos : 0 < M := by linarith
  have hε : 0 < Real.log M / 2 := by have := Real.log_pos hM1; linarith
  obtain ⟨C, hC⟩ := hli (Real.log M / 2) hε
  have hlim : Tendsto (fun n : ℕ => Real.exp (Real.log M / 2 * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop (4 * C)))
  obtain ⟨n, hn, hneg⟩ := hM (max L 1)
  have hx : 4 * C < Real.exp (Real.log M / 2 * n) := hL n (le_trans (le_max_left _ _) hn)
  have hsq : M ^ n = Real.exp (Real.log M / 2 * n) ^ 2 := by
    have h1 : M ^ n = Real.exp (n * Real.log M) := by rw [Real.exp_nat_mul, Real.exp_log hMpos]
    rw [h1, sq, ← Real.exp_add]
    congr 1; ring
  have hlow := hC n (le_trans (le_max_right _ _) hn)
  have hxpos := Real.exp_pos (Real.log M / 2 * n)
  rw [hsq] at hneg
  nlinarith

end LeanClassics.Li
