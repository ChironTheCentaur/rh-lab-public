import LeanClassics.ArdaDigamma
import Zeta23.ExplicitFormula

/-!
# The digamma function is Lipschitz on vertical lines

For `Re s = Re s' = a > 0`, `‖ψ(s) − ψ(s')‖ ≤ (1/a² + 1/a) ‖s − s'‖` (`norm_digamma_sub_le`), from the shift
`ψ(s) = ψ(s + N) − Σ_{k<N} 1/(s + k)` and `ψ(s + N) − log(s + N) → 0`. Hence the Γ-factor bracket
`G(r) = Re ψ(1/4 + ir/2) − log π` of the explicit formula is `10`-Lipschitz (`abs_gammaBracket_sub_le`).
-/

open Complex Filter Topology

noncomputable section

namespace LeanClassics.DigammaLip

lemma sum_inv_sq_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (a + k) ^ 2 ≤ 1 / a ^ 2 + 1 / a := by
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n =>
    rw [Finset.sum_range_succ']
    have h := ZeroFreeBridge.sum_one_div_sq_le (x := a + 1) (by linarith) n
    have h2 : ∑ k ∈ Finset.range n, 1 / (a + ((k + 1 : ℕ) : ℝ)) ^ 2 =
        ∑ k ∈ Finset.range n, 1 / (a + 1 + (k : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
    simp only [Nat.cast_zero, add_zero]
    rw [h2]
    have : a + 1 - 1 = a := by ring
    rw [this] at h
    have h3 : 0 ≤ 1 / (a + n) := by positivity
    linarith

lemma norm_inv_sub_inv_le {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s.re = a) (hs' : s'.re = a) (k : ℕ) :
    ‖(s + k)⁻¹ - (s' + k)⁻¹‖ ≤ ‖s - s'‖ * (1 / (a + k) ^ 2) := by
  have h1 : a + k ≤ ‖s + k‖ := by
    have := Complex.re_le_norm (s + k); simp [hs] at this; linarith
  have h2 : a + k ≤ ‖s' + k‖ := by
    have := Complex.re_le_norm (s' + k); simp [hs'] at this; linarith
  have hak : 0 < a + k := by positivity
  have hn1 : s + k ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  have hn2 : s' + k ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith
  rw [inv_sub_inv hn1 hn2, norm_div, norm_mul, show s' + k - (s + k) = -(s - s') by ring, norm_neg,
    div_le_iff₀ (by positivity)]
  have : (a + k) ^ 2 ≤ ‖s + k‖ * ‖s' + k‖ := by nlinarith
  calc ‖s - s'‖ = ‖s - s'‖ * (1 / (a + k) ^ 2) * (a + k) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

lemma tendsto_log_sub (s s' : ℂ) :
    Tendsto (fun N : ℕ => Complex.log (s + N) - Complex.log (s' + N)) atTop (𝓝 0) := by
  have key : ∀ z : ℂ, Tendsto (fun N : ℕ => Complex.log (1 + z / N)) atTop (𝓝 0) := by
    intro z
    have h1 : Tendsto (fun N : ℕ => 1 + z / (N : ℂ)) atTop (𝓝 1) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat z)
      simpa using tendsto_const_nhds.add this
    have h2 := (continuousAt_clog (x := 1) (by simp [slitPlane])).tendsto.comp h1
    simpa [Function.comp_def] using h2
  have e : ∀ z : ℂ, ∀ᶠ N : ℕ in atTop, Complex.log (z + N) = Real.log N + Complex.log (1 + z / N) := by
    intro z
    have hz := (key z).eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
    filter_upwards [eventually_ge_atTop 1, (tendsto_const_div_atTop_nhds_zero_nat z).eventually
      (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with N hN hzN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hne : (1 + z / N : ℂ) ≠ 0 := by
      intro h
      have : z / N = -1 := by linear_combination h
      rw [dist_zero_right, this] at hzN; simp at hzN
    rw [← Complex.log_ofReal_mul hN0 hne]
    congr 1
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    push_cast; field_simp; ring
  refine ((key s).sub (key s')).congr' ?_ |>.trans (by simp)
  filter_upwards [e s, e s'] with N h1 h2
  rw [h1, h2]; ring

/-- **Digamma is Lipschitz on vertical lines.** -/
theorem norm_digamma_sub_le {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s.re = a) (hs' : s'.re = a) :
    ‖Complex.digamma s - Complex.digamma s'‖ ≤ (1 / a ^ 2 + 1 / a) * ‖s - s'‖ := by
  set L := (1 / a ^ 2 + 1 / a) * ‖s - s'‖
  have hb : ∀ N : ℕ, 2 ≤ N → ‖Complex.digamma s - Complex.digamma s'‖ ≤
      1 / (a + N - 1) + 1 / (a + N - 1) + ‖Complex.log (s + N) - Complex.log (s' + N)‖ + L := by
    intro N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hre : ∀ z : ℂ, z.re = a → 2 ≤ (z + N).re := fun z hz => by simp [hz]; linarith
    have hd1 := ZeroFreeBridge.norm_digamma_sub_log_le (hre s hs)
    have hd2 := ZeroFreeBridge.norm_digamma_sub_log_le (hre s' hs')
    have er : ∀ z : ℂ, z.re = a → (z + N).re - 1 = a + N - 1 := fun z hz => by simp [hz]
    rw [er s hs] at hd1; rw [er s' hs'] at hd2
    rw [ZeroFreeBridge.digamma_eq_shift_sub (by rw [hs]; exact ha) N,
      ZeroFreeBridge.digamma_eq_shift_sub (s := s') (by rw [hs']; exact ha) N]
    have hsum : ‖∑ k ∈ Finset.range N, (s + k)⁻¹ - ∑ k ∈ Finset.range N, (s' + k)⁻¹‖ ≤ L := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => norm_inv_sub_inv_le ha hs hs' k).trans ?_
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_inv_sq_le ha N) (norm_nonneg _)
    have e : Complex.digamma (s + N) - ∑ k ∈ Finset.range N, (s + k)⁻¹ -
        (Complex.digamma (s' + N) - ∑ k ∈ Finset.range N, (s' + k)⁻¹) =
        (Complex.digamma (s + N) - Complex.log (s + N)) - (Complex.digamma (s' + N) - Complex.log (s' + N))
          + (Complex.log (s + N) - Complex.log (s' + N))
          - (∑ k ∈ Finset.range N, (s + k)⁻¹ - ∑ k ∈ Finset.range N, (s' + k)⁻¹) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le ((Complex.digamma (s + N) - Complex.log (s + N)) -
      (Complex.digamma (s' + N) - Complex.log (s' + N))) (Complex.log (s + N) - Complex.log (s' + N))
    have := norm_sub_le (Complex.digamma (s + N) - Complex.log (s + N))
      (Complex.digamma (s' + N) - Complex.log (s' + N))
    linarith
  have ht : Tendsto (fun N : ℕ => 1 / (a + N - 1) + 1 / (a + N - 1) +
      ‖Complex.log (s + N) - Complex.log (s' + N)‖ + L) atTop (𝓝 (0 + 0 + 0 + L)) := by
    have h0 : Tendsto (fun N : ℕ => 1 / (a + N - 1)) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => a + (N : ℝ) - 1) atTop atTop := by
        have := tendsto_natCast_atTop_atTop (R := ℝ)
        exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ this)
      refine this.inv_tendsto_atTop.congr fun N => ?_
      simp [one_div]
    have hl := (tendsto_log_sub s s').norm
    rw [norm_zero] at hl
    exact ((h0.add h0).add hl).add tendsto_const_nhds
  simp only [zero_add] at ht
  exact ge_of_tendsto ht ((eventually_ge_atTop 2).mono hb)

/-- `G(r) = Re ψ(1/4 + ir/2) − log π` is `10`-Lipschitz. -/
theorem abs_gammaBracket_sub_le (r r' : ℝ) :
    |Zeta23.EF.gammaBracket r - Zeta23.EF.gammaBracket r'| ≤ 10 * |r - r'| := by
  have h := norm_digamma_sub_le (a := 1 / 4) (by norm_num) (s := 1 / 4 + I * r / 2)
    (s' := 1 / 4 + I * r' / 2) (by simp) (by simp)
  have e : (1 / 4 + I * (r : ℂ) / 2) - (1 / 4 + I * (r' : ℂ) / 2) = I * (((r - r') / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_two] at h
  unfold Zeta23.EF.gammaBracket
  rw [show (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi -
      ((Complex.digamma (1 / 4 + I * r' / 2)).re - Real.log Real.pi) =
      (Complex.digamma (1 / 4 + I * r / 2) - Complex.digamma (1 / 4 + I * r' / 2)).re by simp]
  refine (Complex.abs_re_le_norm _).trans (h.trans (le_of_eq ?_))
  norm_num; ring

end LeanClassics.DigammaLip
