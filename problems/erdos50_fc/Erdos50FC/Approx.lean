import Erdos50FC.Main
import Erdos50FC.Singular

/-!
# Erdős #50, rung R5a: points well approximable by `φ(m)/m` have no derivative

`no_deriv_of_approx`: if `|x − φ(m)/m| ≤ C/(m log m)` for infinitely many `m`, then `f` has no derivative (of any
value) within `Icc 0 1` at `x`. It covers R1 on `E ∖ {1}` (`x = 1` is not approximable at this rate: Erdős 1946's
case stays R1's), and its set of `x` is a dense `G_δ` (prose argument, not formalized), so it gives R3's comeagre set
an explicit Diophantine description.

`ae_not_approx` (metric corollary): for Lebesgue-a.e. `x ∈ [0,1]` and every `C`, eventually
`C/(m log m) < |x − φ(m)/m|`. It needs only that a monotone function is differentiable a.e., and it is non-vacuous
once some `f` with `IsDistributionOfPhiRatio f` exists (Schoenberg 1928; FC `erdos_50_schoenberg`). Since
`∑ 1/(m log m) = ∞`, the naive Khintchine count would predict the opposite; the points `φ(m)/m` cluster.

Proof of `no_deriv_of_approx`. `spike_uniform`: uniformly in `m` with `m + 2 ≤ ε⁻²`, R1's spike with
`Y = ⌊ε⁻²⌋` gives `f(t_m) − f(t_m(1 − ε)) ≥ 1/(4 C_M m log ε⁻¹)` (`C_M = e^γ + 1`). Take `ε = 1/m²`: the left side
is `≥ 1/(8 C_M m log m)`. A derivative `y` at `x` bounds it by `|y|/m² + η(2C/(m log m) + 1/m²)` once both points are
within `δ(η)` of `x`; with `η = 1/(32 C_M (2C + 1))` and `|y| log m / m → 0` this is `< 1/(8 C_M m log m)`.
-/

open Filter Set Real Topology MeasureTheory
open scoped Nat

noncomputable section

namespace Erdos50
namespace Approx

open AtE

/-- `C_M = e^γ + 1`, the constant of `AtE.eventually_rho_ge`. -/
abbrev CM : ℝ := Real.exp Real.eulerMascheroniConstant + 1

lemma CM_pos : 0 < CM := by positivity

/-- **Uniform spike.** Eventually as `ε → 0⁺`, for every `m ≥ 1` with `m + 2 ≤ ε⁻²`,
`1/(4 C_M log ε⁻¹)/m ≤ f(t_m) − f(t_m(1 − ε))`, `t_m = φ(m)/m`. -/
theorem spike_uniform (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m → (m : ℝ) + 2 ≤ ε⁻¹ ^ 2 →
      1 / (4 * CM * Real.log ε⁻¹) / m ≤ f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := by
  have hCM := CM_pos
  set B := 16 * CM with hB
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Real.log ε⁻¹ * B < 1 := by
    have hc : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have : Tendsto (fun ε : ℝ => ε * Real.log ε⁻¹ * B) (𝓝[>] 0) (𝓝 0) := by
      have h := (hc.neg).mul_const B
      simp only [neg_zero, zero_mul] at h
      refine h.congr fun ε => ?_
      rw [Real.log_inv]; ring
    exact this.eventually (gt_mem_nhds one_pos)
  have hx : Tendsto (fun ε : ℝ => ε⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hmert := hx.eventually eventually_rho_ge
  filter_upwards [hg, hmert, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hgε hmε hε01
    m hm hmx
  set x := ε⁻¹ ^ 2 with hxdef
  set Y := ⌊x⌋₊
  have hε0 := hε01.1
  have hε1 := hε01.2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx2 : 2 ≤ x := by linarith
  have hYx : x - 1 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one x; linarith
  have hmY : m ≤ Y := by
    apply Nat.le_floor
    linarith
  have hY1 : 1 ≤ Y := by
    apply Nat.le_floor; push_cast; linarith
  have hεx : ε * x = ε⁻¹ := by
    simp only [hxdef]; field_simp
  have hsmall : 2 / (ε * Y) ≤ 4 * ε := by
    rw [div_le_iff₀ (by positivity)]
    have hY2 : x / 2 ≤ (Y : ℝ) := by linarith
    have : ε * (x / 2) ≤ ε * Y := mul_le_mul_of_nonneg_left hY2 hε0.le
    have hεx' : ε * ε * x = 1 := by
      rw [mul_assoc, hεx, mul_inv_cancel₀ hε0.ne']
    nlinarith
  have hL : Real.log x = 2 * Real.log ε⁻¹ := by
    simp only [hxdef]; rw [Real.log_pow]; push_cast; ring
  have hL0 : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  set Lg := Real.log ε⁻¹
  have hρ : 1 / (CM * (2 * Lg)) ≤ rho Y := by
    rw [← hL]; exact hmε
  -- 4ε ≤ 1/(4 C_M Lg)
  have h4 : 4 * ε ≤ 1 / (4 * CM * Lg) := by
    rw [le_div_iff₀ (by positivity)]
    have : ε * Lg * B < 1 := hgε
    simp only [hB] at this
    nlinarith
  have hhalf : 1 / (CM * (2 * Lg)) = 2 * (1 / (4 * CM * Lg)) := by
    field_simp; ring
  have ha : 2 / (ε * Y) ≤ rho Y := by
    have : 0 < 1 / (4 * CM * Lg) := by positivity
    linarith
  have hsp := spike f hf hm hε0 hε1.le hmY hY1 ha
  have hlow : 1 / (4 * CM * Lg) ≤ rho Y - 2 / (ε * Y) := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact (div_le_div_of_nonneg_right hlow hm'.le).trans hsp

/-- `ε = 1/m²` tends to `0⁺` along `m → ∞`. -/
lemma tendsto_inv_sq : Tendsto (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact Set.mem_Ioi.mpr (by positivity)

/-- `log m / m → 0` along the naturals, in the form `|y| · log m ≤ c · m` eventually. -/
lemma eventually_log_le (a c : ℝ) (hc : 0 < c) : ∀ᶠ m : ℕ in atTop, a * Real.log m ≤ c * m := by
  have ho := Real.isLittleO_log_id_atTop
  have h := ho.def (show 0 < c / (|a| + 1) by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hm1'
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hlog0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)] at hm
  have ha : a * Real.log m ≤ |a| * Real.log m := mul_le_mul_of_nonneg_right (le_abs_self a) hlog0
  have : |a| * Real.log m ≤ c * m := by
    have h1 : (|a| + 1) * Real.log m ≤ c * m := by
      have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ |a| + 1)
      have he : (|a| + 1) * (c / (|a| + 1) * m) = c * m := by field_simp
      linarith
    nlinarith
  linarith

lemma aux_eta {K C' : ℝ} (hK : 0 < K) (hC : 0 < C') :
    2 * (1 / (32 * K * (2 * C' + 1))) * C' < 1 / (16 * K) := by
  have e : 2 * (1 / (32 * K * (2 * C' + 1))) * C' = C' / (16 * K * (2 * C' + 1)) := by
    field_simp; ring
  rw [e, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma aux_sum {K : ℝ} (hK : 0 < K) : 1 / (32 * K) + 1 / (16 * K) < 1 / (8 * K) := by
  have e1 : 1 / (32 * K) + 1 / (16 * K) = 3 / (32 * K) := by field_simp; ring
  have e2 : 1 / (8 * K) = 4 / (32 * K) := by field_simp; ring
  rw [e1, e2]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- **R5a.** If `|x − φ(m)/m| ≤ C/(m log m)` for infinitely many `m`, then `f` has no derivative (of any value)
within `Icc 0 1` at `x`. -/
theorem no_deriv_of_approx (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {x C : ℝ}
    (happrox : ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Icc 0 1) x := by
  rintro ⟨y, hy⟩
  have hCM := CM_pos
  set C' := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  set η := 1 / (32 * CM * (2 * C' + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hasDerivWithinAt_iff_isLittleO.mp hy).def hη0)
  -- eventually-in-m conditions
  have hsp := tendsto_inv_sq.eventually (spike_uniform f hf)
  have hD : Tendsto (fun m : ℕ => C' / (m * Real.log m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) * Real.log m) atTop atTop := by
      have := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop this
    exact h1.const_div_atTop C'
  have hD' := hD.eventually (gt_mem_nhds (half_pos hδ))
  have hE' := (tendsto_nhdsWithin_iff.mp tendsto_inv_sq).1.eventually (gt_mem_nhds (half_pos hδ))
  have hlg := eventually_log_le (|y| + η) (1 / (32 * CM)) (by positivity)
  obtain ⟨m, hmx, hm3, hspm, hDm, hEm, hlgm⟩ :=
    (happrox.and_eventually ((eventually_ge_atTop 3).and (hsp.and (hD'.and (hE'.and hlg))))).exists
  -- basic facts
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hlogm : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hm0]; linarith [Real.exp_one_lt_d9]
  have hlogm0 : 0 < Real.log m := by linarith
  have hmlog : 0 < (m : ℝ) * Real.log m := by positivity
  set ε := ((m : ℝ) ^ 2)⁻¹ with hεdef
  have hε0 : 0 < ε := by positivity
  have hεinv : ε⁻¹ = (m : ℝ) ^ 2 := by simp [hεdef]
  have hmx2 : (m : ℝ) + 2 ≤ ε⁻¹ ^ 2 := by
    rw [hεinv]
    have hsq : (m : ℝ) + 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    have hsq1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsp' := hspm m (by omega) hmx2
  rw [hεinv, Real.log_pow] at hsp'
  push_cast at hsp'
  set t : ℝ := (φ m : ℝ) / m with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast Nat.totient_le m
  have hε1 : ε ≤ 1 := by
    rw [hεdef]; apply inv_le_one_of_one_le₀; nlinarith
  -- distances
  have hdist1 : |x - t| ≤ C' / (m * Real.log m) := by
    refine hmx.trans ?_
    apply div_le_div_of_nonneg_right _ hmlog.le
    simp only [hC']; linarith [le_abs_self C]
  have htx : |t - x| < δ := by rw [abs_sub_comm]; linarith
  have htε : t * ε ≤ ε := by nlinarith
  have htε0 : 0 ≤ t * ε := by positivity
  have hdist2 : |t * (1 - ε) - x| ≤ C' / (m * Real.log m) + ε := by
    have : t * (1 - ε) - x = (t - x) - t * ε := by ring
    rw [this]
    calc |(t - x) - t * ε| ≤ |t - x| + |t * ε| := abs_sub _ _
      _ ≤ C' / (m * Real.log m) + ε := by
          rw [abs_of_nonneg htε0, abs_sub_comm]; linarith
  have htεx : |t * (1 - ε) - x| < δ := by linarith
  have hI1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hI2 : t * (1 - ε) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht0 (by linarith), by nlinarith⟩
  have hb1 := hball ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact htx), hI1⟩
  have hb2 := hball ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact htεx), hI2⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul] at hb1 hb2
  -- upper bound on the increment
  have hup : f t - f (t * (1 - ε)) ≤
      |y| * ε + η * (2 * (C' / (m * Real.log m)) + ε) := by
    have e1 := (abs_le.mp hb1).2
    have e2 := (abs_le.mp hb2).1
    have hy1 : (t - x) * y - (t * (1 - ε) - x) * y = t * ε * y := by ring
    have hy2 : t * ε * y ≤ |y| * ε := by
      have : t * ε * y ≤ t * ε * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) htε0
      have : t * ε * |y| ≤ ε * |y| := mul_le_mul_of_nonneg_right htε (abs_nonneg y)
      linarith
    have hη1 : η * |t - x| ≤ η * (C' / (m * Real.log m)) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; rw [abs_sub_comm]; exact hdist1
    have hη2 : η * |t * (1 - ε) - x| ≤ η * (C' / (m * Real.log m) + ε) :=
      mul_le_mul_of_nonneg_left hdist2 hη0.le
    nlinarith
  -- lower bound: 1/(8 C_M m log m)
  have hlow : 1 / (8 * CM * Real.log m) / m ≤ f t - f (t * (1 - ε)) := by
    have : 1 / (4 * CM * (2 * Real.log m)) = 1 / (8 * CM * Real.log m) := by ring_nf
    rw [this] at hsp'; exact hsp'
  -- compare, after multiplying by m log m
  have key := hlow.trans hup
  have hεm : ε * (m * Real.log m) = Real.log m / m := by
    rw [hεdef]; field_simp
  have hL : 1 / (8 * CM * Real.log m) / m * (m * Real.log m) = 1 / (8 * CM) := by
    field_simp
  have hR : (|y| * ε + η * (2 * (C' / (m * Real.log m)) + ε)) * (m * Real.log m) =
      (|y| + η) * (Real.log m / m) + 2 * η * C' := by
    rw [← hεm]; field_simp; ring
  have key2 := mul_le_mul_of_nonneg_right key hmlog.le
  rw [hL, hR] at key2
  -- (|y| + η) log m / m ≤ 1/(32 C_M), and 2ηC' ≤ 1/(16 C_M)·... < 1/(8 C_M)
  have h1 : (|y| + η) * (Real.log m / m) ≤ 1 / (32 * CM) := by
    rw [mul_div_assoc', div_le_iff₀ hm0]
    have : 1 / (32 * CM) * m = 1 / (32 * CM) * m := rfl
    linarith [hlgm]
  have h2 : 2 * η * C' < 1 / (16 * CM) := by rw [hη]; exact aux_eta hCM hC'0
  have h3 : 1 / (32 * CM) + 1 / (16 * CM) < 1 / (8 * CM) := aux_sum hCM
  linarith

/-- **R5a, in the shape of formal-conjectures' `erdos_50`**: no `x ∈ [0,1]` that is approximable at rate
`C/(m log m)` by `φ(m)/m` is a point where `f` has a positive derivative within `Icc 0 1`. -/
theorem erdos_50_approx : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ¬ ∃ x ∈ Icc (0 : ℝ) 1, (∃ C : ℝ, ∃ᶠ m : ℕ in atTop, |x - (φ m : ℝ) / m| ≤ C / (m * Real.log m)) ∧
      ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x := by
  rintro f hf ⟨x, -, ⟨C, hC⟩, y, -, hy⟩
  exact no_deriv_of_approx f hf hC ⟨y, hy⟩

/-- **R5a, metric corollary.** For Lebesgue-a.e. `x ∈ [0,1]` and every `C`, eventually
`C/(m log m) < |x − φ(m)/m|`. (Stated for any `f` with `IsDistributionOfPhiRatio f`; the conclusion does not
mention `f`, so it holds outright once such an `f` exists.) -/
theorem ae_not_approx (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → ∀ C : ℝ, ∀ᶠ m : ℕ in atTop,
      C / (m * Real.log m) < |x - (φ m : ℝ) / m| := by
  filter_upwards [(Sing.monotoneOn_f f hf).ae_differentiableWithinAt_of_mem] with x hx hxI C
  have hd := (hx hxI).hasDerivWithinAt
  by_contra hne
  rw [Filter.not_eventually] at hne
  exact no_deriv_of_approx f hf (C := C) (hne.mono fun m hm => le_of_not_gt hm) ⟨_, hd⟩

end Approx
end Erdos50

end
