/-
**De Bruijn's bound `Λ ≤ 1/2`** (de Bruijn 1950).

`G a k z = ∫_0^∞ cosh(au)^k Φ(u) cos(zu) du`, so `G a 0 = H_0` and, since
`cos((z+ia)u) + cos((z−ia)u) = 2 cos(zu) cosh(au)`, `G a (k+1) z = (G a k (z+ia) + G a k (z−ia))/2`.
The zeros of `H_0` have `|Im z| < 1` (they are the zeros of ξ, in the critical strip), so by de Bruijn's
strip lemma (`strip_step`, applied `k` times) every non-real zero of `G a k` has `(Im z)² ≤ 1 − k a²`.
With `a² = 1/n` and `k = n`, `G a n` has only real zeros and is in the Laguerre–Pólya class. As
`cosh(u/√n)^n → e^{u²/2}` (squeezed between `(1 + u²/2n)^n` and `e^{u²/2}`), `G (1/√n) n → H_{1/2}`
pointwise; `NormMonoIm` passes to the limit, so `H_{1/2}` has only real zeros: `1/2 ∈ deBruijnNewmanSet`
and `Λ ≤ 1/2`.
-/
import DbnConverse.Strip

open Complex Filter Topology Set MeasureTheory DeBruijnNewman
open scoped ComplexConjugate

noncomputable section

namespace DbnConverse

/-- `G a k z = ∫_0^∞ cosh(au)^k Φ(u) cos(zu) du`. -/
def G (a : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.cosh (a * u) ^ k * Φ u : ℝ) : ℂ) * Complex.cos (z * u)

lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; have := Real.exp_le_exp.mpr (show -x ≤ x by linarith); linarith
  · rw [abs_of_nonpos h]; have := Real.exp_le_exp.mpr (show x ≤ -x by linarith); linarith

lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_sq'] at h
  have hs : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 x with hx | hx
    · have := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith); nlinarith
    · have := Real.self_le_sinh_iff.mpr (show 0 ≤ -(x / 2) by linarith)
      rw [Real.sinh_neg] at this; nlinarith
  nlinarith

lemma continuous_integrand_G (a : ℝ) (k : ℕ) (z : ℂ) :
    Continuous fun u : ℝ => ((Real.cosh (a * u) ^ k * Φ u : ℝ) : ℂ) * Complex.cos (z * u) := by
  have := continuous_Φ; fun_prop

lemma integrand_G_bound (a : ℝ) (k : ℕ) (z : ℂ) (u : ℝ) :
    ‖((Real.cosh (a * u) ^ k * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
      480 * Real.exp ((0 + 2) ^ 2 / 64 + (k * |a| + |z.im|) ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
  have hm := master_bound 0 (k * |a| + |z.im|) u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _)]
  have hc := norm_cos_le (z * u)
  rw [abs_im_mul_ofReal] at hc
  have hch : Real.cosh (a * u) ^ k ≤ Real.exp (k * |a| * |u|) := by
    calc Real.cosh (a * u) ^ k ≤ Real.exp |a * u| ^ k :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_abs _) k
      _ = Real.exp (k * |a| * |u|) := by rw [← Real.exp_nat_mul, abs_mul]; ring_nf
  calc Real.cosh (a * u) ^ k * |Φ u| * ‖Complex.cos (z * u)‖
      ≤ Real.exp (k * |a| * |u|) * |Φ u| * Real.exp (|z.im| * |u|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hch (abs_nonneg _)) hc (norm_nonneg _)
          (by positivity)
    _ = Real.exp (0 * u ^ 2) * Real.exp ((k * |a| + |z.im|) * |u|) * |Φ u| := by
        rw [zero_mul, Real.exp_zero, one_mul, add_mul, Real.exp_add]; ring
    _ ≤ _ := hm

lemma integrable_G (a : ℝ) (k : ℕ) (z : ℂ) :
    Integrable fun u : ℝ => ((Real.cosh (a * u) ^ k * Φ u : ℝ) : ℂ) * Complex.cos (z * u) :=
  (integrable_gauss _).mono' (continuous_integrand_G a k z).aestronglyMeasurable
    (Eventually.of_forall (integrand_G_bound a k z))

lemma G_zero_eq (a : ℝ) : G a 0 = H 0 := by
  funext z; unfold G H; simp

/-- **The averaging step**: `G a (k+1) z = (G a k (z + ia) + G a k (z − ia))/2`. -/
lemma G_succ (a : ℝ) (k : ℕ) (z : ℂ) :
    G a (k + 1) z = (G a k (z + a * I) + G a k (z - a * I)) / 2 := by
  unfold G
  rw [← integral_add (integrable_G a k _).integrableOn (integrable_G a k _).integrableOn,
    ← integral_div]
  congr 1 with u
  have e : Complex.cos ((z + a * I) * u) + Complex.cos ((z - a * I) * u) =
      2 * Complex.cos (z * u) * Complex.cosh (a * u) := by
    rw [show (z + a * I) * u = z * u + (a * u) * I by ring,
      show (z - a * I) * u = z * u - (a * u) * I by ring, Complex.cos_add, Complex.cos_sub,
      Complex.cos_mul_I]
    ring
  simp only [ofReal_mul, ofReal_pow, ofReal_cosh]
  linear_combination (-(Complex.cosh (a * u)) ^ k * (Φ u : ℂ) / 2) * e

lemma G_neg (a : ℝ) (k : ℕ) (z : ℂ) : G a k (-z) = G a k z := by
  unfold G; congr 1 with u; rw [neg_mul, Complex.cos_neg]

lemma G_conj (a : ℝ) (k : ℕ) (z : ℂ) : G a k (conj z) = conj (G a k z) := by
  unfold G
  rw [← integral_conj]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

lemma differentiable_G (a : ℝ) (k : ℕ) : Differentiable ℂ (G a k) := by
  induction k with
  | zero => rw [G_zero_eq]; exact differentiable_H 0
  | succ k ih =>
    rw [show G a (k + 1) = fun z => (G a k (z + a * I) + G a k (z - a * I)) / 2 from
      funext (G_succ a k)]
    exact ((ih.comp (differentiable_id.add_const _)).add
      (ih.comp (differentiable_id.sub_const _))).div_const 2

lemma G_zero_eq_ofReal (a : ℝ) (k : ℕ) :
    G a k 0 = ((∫ u in Ioi (0 : ℝ), Real.cosh (a * u) ^ k * Φ u : ℝ) : ℂ) := by
  unfold G
  simp only [zero_mul, Complex.cos_zero, mul_one]
  exact integral_ofReal

lemma integral_G_zero_pos (a : ℝ) (k : ℕ) :
    0 < ∫ u in Ioi (0 : ℝ), Real.cosh (a * u) ^ k * Φ u := by
  have hint : IntegrableOn (fun u : ℝ => Real.cosh (a * u) ^ k * Φ u) (Ioi 0) := by
    have h := (integrable_G a k 0).re
    simp only [zero_mul, Complex.cos_zero, mul_one] at h
    exact h.integrableOn
  have hpos : ∀ u : ℝ, 0 < u → 0 < Real.cosh (a * u) ^ k * Φ u := fun u hu =>
    mul_pos (pow_pos (Real.cosh_pos _) _) (DeBruijnNewman.Φ_pos hu.le)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u : ℝ => Real.cosh (a * u) ^ k * Φ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hpos u hu).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ => Real.cosh (a * u) ^ k * Φ u) ∩ Ioi 0 :=
    fun u hu => ⟨(hpos u hu).ne', hu⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma G_zero_ne (a : ℝ) (k : ℕ) : G a k 0 ≠ 0 := by
  rw [G_zero_eq_ofReal]; exact_mod_cast (integral_G_zero_pos a k).ne'

lemma G_zero_im (a : ℝ) (k : ℕ) : (G a k 0).im = 0 := by
  rw [G_zero_eq_ofReal, Complex.ofReal_im]

/-- Growth: each `G a k` has order `< 2`. -/
lemma norm_G_le (a : ℝ) (k : ℕ) :
    ∃ K > 0, ∀ z : ℂ, ‖G a k z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ (3 / 4 : ℝ)) := by
  induction k with
  | zero => rw [G_zero_eq]; exact LaguerrePolya.norm_H_le 0
  | succ k ih =>
    obtain ⟨K, hK, hb⟩ := ih
    refine ⟨K * (2 + 2 * a ^ 2) ^ (3 / 4 : ℝ), by positivity, fun z => ?_⟩
    have hs : ∀ c : ℂ, ‖c‖ = |a| → ‖G a k (z + c)‖ ≤
        Real.exp (K * (2 + 2 * a ^ 2) ^ (3 / 4 : ℝ) * (1 + ‖z‖ ^ 2) ^ (3 / 4 : ℝ)) := by
      intro c hc
      refine (hb _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : 1 + ‖z + c‖ ^ 2 ≤ (2 + 2 * a ^ 2) * (1 + ‖z‖ ^ 2) := by
        have h := norm_add_le z c
        rw [hc] at h
        have h2 : ‖z + c‖ ^ 2 ≤ (‖z‖ + |a|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith [sq_abs a, norm_nonneg z, abs_nonneg a, sq_nonneg (‖z‖ - |a|)]
      calc K * (1 + ‖z + c‖ ^ 2) ^ (3 / 4 : ℝ)
          ≤ K * ((2 + 2 * a ^ 2) * (1 + ‖z‖ ^ 2)) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) hK.le
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    have hnorm : ‖(a : ℂ) * I‖ = |a| := by simp
    have hnorm' : ‖-((a : ℂ) * I)‖ = |a| := by rw [norm_neg, hnorm]
    rw [G_succ, norm_div, Complex.norm_ofNat, sub_eq_add_neg]
    have := norm_add_le (G a k (z + a * I)) (G a k (z + -(a * I)))
    have h1 := hs _ hnorm
    have h2 := hs _ hnorm'
    linarith

/-- The zeros of `H_0` lie in `|Im z| < 1`. -/
lemma H_zero_zeros {w : ℂ} (h : H 0 w = 0) : w.im ^ 2 ≤ 1 := by
  rw [H_zero_eq, div_eq_zero_iff] at h
  have hx := re_mem_Ioo_of_xi_eq_zero (h.resolve_right (by norm_num))
  simp at hx
  obtain ⟨h1, h2⟩ := hx
  nlinarith

/-- **The strip shrinks**: every non-real zero of `G a k` has `(Im z)² ≤ 1 − k a²`. -/
lemma G_zeros {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ w, G a k w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ 1 - k * a ^ 2 := by
  induction k with
  | zero => intro w h; rw [G_zero_eq] at h; right; simpa using H_zero_zeros h
  | succ k ih =>
    intro w h
    obtain ⟨K, hK, hb⟩ := norm_G_le a k
    rw [G_succ, div_eq_zero_iff] at h
    have h' := h.resolve_right two_ne_zero
    rcases strip_step (differentiable_G a k) (G_neg a k) (G_conj a k) hK (by norm_num)
      (by norm_num) hb (G_zero_ne a k) ha ih w h' with h1 | h1
    · exact Or.inl h1
    · right; push_cast; linarith

lemma G_real_zeros {n : ℕ} (hn : 1 ≤ n) :
    ∀ w, G (Real.sqrt (1 / n)) n w = 0 → w.im = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro w h
  rcases G_zeros (Real.sqrt_pos.mpr (by positivity)) n w h with h1 | h1
  · exact h1
  · rw [Real.sq_sqrt (by positivity), mul_one_div_cancel hn0.ne', sub_self] at h1
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))

lemma isLaguerrePolya_G {n : ℕ} (hn : 1 ≤ n) :
    LaguerrePolya.IsLaguerrePolya (G (Real.sqrt (1 / n)) n) := by
  obtain ⟨K, hK, hb⟩ := norm_G_le (Real.sqrt (1 / n)) n
  exact LaguerrePolya.isLaguerrePolya_of_even (differentiable_G _ n) (G_neg _ n) hK
    (by norm_num) (by norm_num) hb (G_zero_ne _ n) (G_zero_im _ n) (G_real_zeros hn)

lemma cosh_pow_le (n : ℕ) (u : ℝ) :
    Real.cosh (Real.sqrt (1 / n) * u) ^ n ≤ Real.exp (1 / 2 * u ^ 2) := by
  calc Real.cosh (Real.sqrt (1 / n) * u) ^ n
      ≤ Real.exp ((Real.sqrt (1 / n) * u) ^ 2 / 2) ^ n :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
    _ = Real.exp (n * (1 / n) * u ^ 2 / 2) := by
        rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring_nf
    _ ≤ Real.exp (1 / 2 * u ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have : (n : ℝ) * (1 / n) ≤ 1 := by
          rcases eq_or_ne n 0 with h | h
          · simp [h]
          · rw [mul_one_div_cancel (by exact_mod_cast h)]
        nlinarith [sq_nonneg u]

lemma tendsto_cosh_pow (u : ℝ) :
    Tendsto (fun n : ℕ => Real.cosh (Real.sqrt (1 / n) * u) ^ n) atTop
      (𝓝 (Real.exp (1 / 2 * u ^ 2))) := by
  have hlow := Real.tendsto_one_add_div_pow_exp (1 / 2 * u ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => cosh_pow_le n u)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have := one_add_sq_div_two_le_cosh (Real.sqrt (1 / n) * u)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at this
  convert this using 2
  field_simp

/-- `G (1/√n) n → H_{1/2}` pointwise. -/
lemma tendsto_G (z : ℂ) :
    Tendsto (fun n : ℕ => G (Real.sqrt (1 / n)) n z) atTop (𝓝 (H (1 / 2) z)) := by
  unfold G H
  refine tendsto_integral_of_dominated_convergence
    (fun u => ‖((Real.exp (1 / 2 * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)‖)
    (fun n => (integrable_G _ n z).aestronglyMeasurable.restrict)
    (integrable_H (1 / 2) z).norm.integrableOn ?_ ?_
  · intro n
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cosh_pow_le n u) (abs_nonneg _))
      (norm_nonneg _)
  · refine Eventually.of_forall fun u => ?_
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_cosh_pow u).mul_const (Φ u))).mul_const (Complex.cos (z * u))
    exact h

/-- **`H_{1/2}` has only real zeros** (de Bruijn 1950). -/
theorem half_mem_deBruijnNewmanSet : (1 / 2 : ℝ) ∈ deBruijnNewmanSet := by
  have hmono : LaguerrePolya.NormMonoIm (H (1 / 2)) :=
    LaguerrePolya.NormMonoIm.of_tendsto (l := atTop)
      (F := fun n : ℕ => G (Real.sqrt (1 / n)) n)
      ((eventually_ge_atTop 1).mono fun n hn => (isLaguerrePolya_G hn).normMonoIm)
      tendsto_G
  intro z hz
  exact hmono.im_eq_zero (differentiable_H _) ⟨0, H_zero_ne_zero _⟩ hz

/-- **De Bruijn's bound** `Λ ≤ 1/2`. -/
theorem deBruijnNewmanConstant_le_half : deBruijnNewmanConstant ≤ ((1 / 2 : ℝ) : EReal) :=
  sInf_le ⟨1 / 2, half_mem_deBruijnNewmanSet, rfl⟩

/-- Every `t ≥ 1/2` is in the de Bruijn–Newman set. -/
theorem mem_deBruijnNewmanSet_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) : t ∈ deBruijnNewmanSet :=
  LaguerrePolya.mem_deBruijnNewmanSet_of_le half_mem_deBruijnNewmanSet ht

end DbnConverse
