import ConnesCvS.WeilBilinear

/-!
# Chain step L3c, part 1: the prime term vanishes at x = 2, and the pole term in closed form

At `L = log 2` the basis test function `kb L n m` (supported in `[−L, L]`) vanishes at `±log 2` (support edge) and at
`±log k`, `k ≥ 3`, so the prime sum in `literatureRHS` is `0` and `Bent (log 2) n m` is the pole term plus the
archimedean integral. The pole term is `2 (−1)^(n+m) sinh(L/4)² / ((c_n² + 1/4)(c_m² + 1/4))`, from
`Transform.cos_exp_identity` at `z = ±i/2`.
-/

open Real MeasureTheory Set Finset Complex

namespace ConnesCvS.WeilEntries

open SineForm TestFn Transform WeilBilinear

lemma conv_edge {L : ℝ} (hL : 0 < L) (p q : ℝ → ℝ) : conv L p q L = 0 ∧ conv L p q (-L) = 0 := by
  constructor
  · rw [conv_eq]
    have h1 : max (-(L / 2)) (L - L / 2) = L / 2 := by rw [max_eq_right (by linarith)]; ring
    have h2 : min (L / 2) (L + L / 2) = L / 2 := min_eq_left (by linarith)
    rw [h1, h2, max_self, intervalIntegral.integral_same]
  · rw [conv_eq]
    have h1 : max (-(L / 2)) (-L - L / 2) = -(L / 2) := max_eq_left (by linarith)
    have h2 : min (L / 2) (-L + L / 2) = -(L / 2) := by rw [min_eq_right (by linarith)]; ring
    rw [h1, h2, max_self, intervalIntegral.integral_same]

/-- The prime sum of `literatureRHS` vanishes for the basis test functions at `L = log 2`. -/
theorem prime_sum_log2 (n m : ℕ) :
    (∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k / Real.sqrt k : ℝ) : ℂ) *
      (kb (Real.log 2) n m (Real.log k) + kb (Real.log 2) n m (-Real.log k))) = 0 := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  refine (tsum_congr fun k => ?_).trans tsum_zero
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp
  rcases Nat.eq_or_lt_of_le hk with hk | hk
  · subst hk
    obtain ⟨e1, e2⟩ := conv_edge hL (cb L n) (cb L m)
    simp only [kb, Nat.cast_ofNat, ← hLdef, e1, e2]; simp
  · have hlog : L < Real.log k := Real.log_lt_log (by norm_num) (by exact_mod_cast hk)
    have hout : ∀ x : ℝ, L < |x| → kb L n m x = 0 := fun x hx => by
      unfold kb
      rw [conv_eq_zero _ _ (fun h => by rw [Set.mem_Icc] at h; exact absurd (abs_le.mpr h) (not_le.mpr hx))]
      simp
    have h0 : 0 ≤ Real.log k := le_of_lt (lt_trans hL hlog)
    rw [hout _ (by rwa [abs_of_nonneg h0]), hout _ (by rwa [abs_neg, abs_of_nonneg h0])]
    simp

/-- At `L = log 2`, `Bent` is the pole term plus the archimedean integral. -/
theorem Bent_log2 (n m : ℕ) :
    Bent (Real.log 2) n m = Zeta23.paperFT (kb (Real.log 2) n m) (I / 2) + Zeta23.paperFT (kb (Real.log 2) n m) (-I / 2)
      + (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kb (Real.log 2) n m) r * (Zeta23.EF.gammaBracket r : ℂ) := by
  unfold Bent Zeta23.EF.literatureRHS
  rw [prime_sum_log2]; ring

/-- `E_n(±i/2) = (−1)^n sinh(L/4) / (c_n² + 1/4)`. -/
theorem En_pole {L : ℝ} (hL : 0 < L) (n : ℕ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    En L n (s * I / 2) = (-1) ^ n * (Real.sinh (L / 4) : ℂ) / ((cc L n : ℂ) ^ 2 + 1 / 4) := by
  have h := cos_exp_identity hL n (s * I / 2)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hden : ((cc L n : ℂ) ^ 2 + 1 / 4) ≠ 0 := by
    have : (0 : ℝ) < cc L n ^ 2 + 1 / 4 := by positivity
    have h' : ((cc L n ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
    push_cast at h'; exact h'
  have hsin : 2 * (s * I / 2) * Complex.sin (s * I / 2 * (L / 2 : ℝ)) = -(Real.sinh (L / 4) : ℂ) := by
    have e : s * I / 2 * ((L / 2 : ℝ) : ℂ) = s * (((L / 4 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [e]
    rcases hs with rfl | rfl
    · simp only [one_mul]; rw [Complex.sin_mul_I, Complex.ofReal_sinh]; ring_nf; rw [Complex.I_sq]; ring
    · rw [show (-1 : ℂ) * (((L / 4 : ℝ) : ℂ) * I) = -(((L / 4 : ℝ) : ℂ) * I) by ring, Complex.sin_neg,
        Complex.sin_mul_I, Complex.ofReal_sinh]
      ring_nf; rw [Complex.I_sq]; ring
  have hz2 : (s * I / 2) ^ 2 = -1 / 4 := by
    rw [div_pow, mul_pow, hs2, Complex.I_sq]; ring
  rw [hz2, mul_assoc (2 * (s * I / 2)), mul_comm ((-1 : ℂ) ^ n), ← mul_assoc, hsin] at h
  unfold En
  rw [eq_div_iff hden]
  linear_combination -h

end ConnesCvS.WeilEntries
