import DbnConverse.DobnerDigamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.IntegralBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The gamma factor `γ(z) = z(z−1)/2 · π^{−z/2} Γ(z/2)` of `ξ`, locally around a point high up

Dobner (arXiv:2005.05142) Lemma `gapproxlemma`, in the qualitative form the saddle point needs:
on the upper half-plane, for `‖z − s‖ ≤ ‖s‖/2`,

  `γ(z) = γ(s) · exp(½(z−s) Log(s/2π) + (z−s)²/(4s) + Λ)`,
  `‖Λ‖ ≤ ‖z−s‖³/‖s‖² + ‖z−s‖ · sup_{[s,z]} ‖ρ‖`,

where `ρ = γ'/γ − ½ Log(·/2π)` is `O(1/Im)` (from `DobnerDigamma`). The paper proves this from
Stirling's formula; here it comes from `γ(z) = γ(s) exp(∫_{[s,z]} γ'/γ)` (`eq_mul_exp_integral`, valid for
any nonvanishing holomorphic function on a convex open set) and a Taylor bound for `Log`.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real

namespace DbnConverse.Dobner

/-! ### `f(z) = f(s) exp(∫_{[s,z]} f'/f)` on a convex open set -/

lemma hasDerivAt_segment (s z : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => s + (r : ℂ) * (z - s)) (z - s) r := by
  have := ((hasDerivAt_id r).ofReal_comp.mul_const (z - s)).const_add s
  simpa using this

/-- A nonvanishing holomorphic function on a convex open set is `f(s)` times the exponential of the
integral of its logarithmic derivative along the segment `[s, z]`. -/
theorem eq_mul_exp_integral {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hf0 : ∀ w ∈ U, f w ≠ 0) {s z : ℂ} (hs : s ∈ U) (hz : z ∈ U) :
    f z = f s * cexp (∫ r in (0 : ℝ)..1,
      deriv f (s + r * (z - s)) / f (s + r * (z - s)) * (z - s)) := by
  set p : ℝ → ℂ := fun r => s + (r : ℂ) * (z - s) with hp_def
  have hp : ∀ r ∈ Icc (0 : ℝ) 1, p r ∈ U := by
    intro r hr
    have := hUc.add_smul_sub_mem hs hz hr
    simpa [p, Complex.real_smul] using this
  set g : ℂ → ℂ := fun w => deriv f w / f w
  have hgc : ContinuousOn g U := by
    have hd : ContinuousOn (deriv f) U :=
      ((hf.analyticOnNhd hUo).deriv).continuousOn
    exact hd.div (hf.continuousOn) hf0
  set pc : ℝ → ℂ := fun r => p (projIcc (0 : ℝ) 1 zero_le_one r)
  have hpc : Continuous pc := by
    have : Continuous p := by fun_prop
    exact this.comp (continuous_subtype_val.comp continuous_projIcc)
  have hpcU : ∀ r, pc r ∈ U := fun r => hp _ (projIcc (0 : ℝ) 1 zero_le_one r).2
  set ht : ℝ → ℂ := fun r => g (pc r) * (z - s)
  have htc : Continuous ht := (hgc.comp_continuous hpc hpcU).mul continuous_const
  set G : ℝ → ℂ := fun r => ∫ ρ in (0 : ℝ)..r, ht ρ
  have hG : ∀ r, HasDerivAt G (ht r) r := fun r => (htc.integral_hasStrictDerivAt 0 r).hasDerivAt
  set φ : ℝ → ℂ := fun r => f (p r) * cexp (-G r)
  have hφ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt φ 0 r := by
    intro r hr
    have hfd : HasDerivAt f (deriv f (p r)) (p r) :=
      (hf.differentiableAt (hUo.mem_nhds (hp r hr))).hasDerivAt
    have h1 : HasDerivAt (fun r => f (p r)) (deriv f (p r) * (z - s)) r :=
      hfd.comp r (hasDerivAt_segment s z r)
    have h2 : HasDerivAt (fun r => cexp (-G r)) (cexp (-G r) * (-ht r)) r :=
      (hG r).neg.cexp
    have h := h1.mul h2
    have hpr : pc r = p r := by
      simp only [pc, projIcc_of_mem _ hr]
    have hz0 : f (p r) ≠ 0 := hf0 _ (hp r hr)
    convert h using 1
    simp only [ht, hpr, g]
    field_simp
    ring
  have hconst := constant_of_derivWithin_zero (f := φ) (a := 0) (b := 1)
    (fun r hr => (hφ r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => ((hφ r (Ico_subset_Icc_self hr)).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r (Ico_subset_Icc_self hr)))
    1 (right_mem_Icc.mpr zero_le_one)
  simp only [φ, G, p, integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
  simp only [ofReal_one, one_mul, add_sub_cancel, ofReal_zero, zero_mul, add_zero] at hconst
  have hint : ∫ ρ in (0 : ℝ)..1, ht ρ =
      ∫ r in (0 : ℝ)..1, deriv f (s + r * (z - s)) / f (s + r * (z - s)) * (z - s) := by
    refine integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    simp only [ht, g, pc, projIcc_of_mem _ hr, p]
  rw [← hint, ← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### The upper half-plane -/

/-- The open upper half-plane `{Im z > 0}`. -/
def uhp : Set ℂ := {z | 0 < z.im}

lemma isOpen_uhp : IsOpen uhp := isOpen_lt continuous_const continuous_im

lemma convex_uhp : Convex ℝ uhp := by
  intro x hx y hy a b ha hb hab
  simp only [uhp, mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
  rcases ha.lt_or_eq with ha | rfl
  · nlinarith
  · simp only [zero_add] at hab; subst hab; simpa using hy

lemma segment_mem_uhp {s z : ℂ} (hs : 0 < s.im) (hz : 0 < z.im) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < (s + r * (z - s)).im := by
  have := convex_uhp.add_smul_sub_mem (show s ∈ uhp from hs) (show z ∈ uhp from hz) hr
  simpa [uhp, Complex.real_smul] using this

/-! ### A Taylor bound for `Log` -/

/-- `‖Log z − Log s − (z − s)/s‖ ≤ 2‖z − s‖²/‖s‖²` on the upper half-plane when `‖z − s‖ ≤ ‖s‖/2`. -/
theorem norm_log_sub_log_sub_le {s z : ℂ} (hs : 0 < s.im) (hz : 0 < z.im)
    (hzs : ‖z - s‖ ≤ ‖s‖ / 2) :
    ‖log z - log s - (z - s) / s‖ ≤ 2 * ‖z - s‖ ^ 2 / ‖s‖ ^ 2 := by
  set p : ℝ → ℂ := fun r => s + (r : ℂ) * (z - s)
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hpim : ∀ r ∈ Icc (0 : ℝ) 1, 0 < (p r).im := fun r hr => segment_mem_uhp hs hz hr
  have hpne : ∀ r ∈ Icc (0 : ℝ) 1, p r ≠ 0 := fun r hr h => by
    have := hpim r hr; rw [h] at this; simp at this
  have hpnorm : ∀ r ∈ Icc (0 : ℝ) 1, ‖s‖ / 2 ≤ ‖p r‖ := by
    intro r hr
    have h1 : ‖p r - s‖ ≤ ‖z - s‖ := by
      simp only [p, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    have := norm_sub_norm_le s (p r)
    rw [norm_sub_rev] at this
    linarith
  -- d/dr Log(p r) = (z − s)/p r
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => log (p r)) ((z - s) / p r) r := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hslit : p r ∈ slitPlane := Or.inr (hpim r hr).ne'
    have := (hasDerivAt_log hslit).comp r (hasDerivAt_segment s z r)
    rw [div_eq_inv_mul]
    exact this
  have hcont : ContinuousOn (fun r : ℝ => (z - s) / p r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.div (by fun_prop) hpne
  have hFTC := integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simp only [p, ofReal_one, one_mul, add_sub_cancel, ofReal_zero, zero_mul, add_zero] at hFTC
  have heq : log z - log s - (z - s) / s = ∫ r in (0 : ℝ)..1, ((z - s) / p r - (z - s) / s) := by
    rw [integral_sub (hcont.intervalIntegrable) intervalIntegrable_const, hFTC]
    simp
  rw [heq]
  have hbound : ∀ r ∈ uIoc (0 : ℝ) 1, ‖(z - s) / p r - (z - s) / s‖ ≤ 2 * ‖z - s‖ ^ 2 / ‖s‖ ^ 2 := by
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hr; exact Ioc_subset_Icc_self hr
    have hpr0 := hpne r hr'
    have e : (z - s) / p r - (z - s) / s = (z - s) * (s - p r) / (p r * s) := by
      field_simp
    rw [e, norm_div, norm_mul, norm_mul]
    have h1 : ‖s - p r‖ ≤ ‖z - s‖ := by
      simp only [p, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr'.2
    have h2 := hpnorm r hr'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖z - s‖ * ‖s - p r‖ * ‖s‖ ^ 2 ≤ ‖z - s‖ * ‖z - s‖ * ‖s‖ ^ 2 := by gcongr
      _ = 2 * ‖z - s‖ ^ 2 * (‖s‖ / 2 * ‖s‖) := by ring
      _ ≤ 2 * ‖z - s‖ ^ 2 * (‖p r‖ * ‖s‖) := by gcongr
  have := norm_integral_le_of_norm_le_const hbound
  simpa using this

/-! ### `γ`, its logarithmic derivative, and the ratio lemma -/

/-- **The gamma factor of `ξ`**: `γ(z) = z(z−1)/2 · π^{−z/2} Γ(z/2)`, so `ξ = γ ζ`. -/
noncomputable def gam (z : ℂ) : ℂ := z * (z - 1) / 2 * Gammaℝ z

/-- The defect `ρ(w) = γ'/γ(w) − ½(Log w − log 2π)`. -/
noncomputable def rhoG (w : ℂ) : ℂ := 1 / w + 1 / (w - 1) + (digamma (w / 2) - log (w / 2)) / 2

lemma half_not_mem_neg_nat {z : ℂ} (hz : z.im ≠ 0) : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
  intro m h; apply hz
  have := congrArg Complex.im h
  simp at this; linarith

lemma gam_ne_zero {z : ℂ} (hz : z.im ≠ 0) : gam z ≠ 0 := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hz1 : z - 1 ≠ 0 := fun h => hz (by
    have := congrArg Complex.im h; simpa using this)
  have hG : Gammaℝ z ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    apply hz; rw [hn]; simp
  unfold gam
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hz0 hz1) two_ne_zero) hG

lemma hasDerivAt_gam {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt gam (gam z * (1 / z + 1 / (z - 1) - Real.log π / 2 + digamma (z / 2) / 2)) z := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hz1 : z - 1 ≠ 0 := fun h => hz (by
    have := congrArg Complex.im h; simpa using this)
  have hw := half_not_mem_neg_nat hz
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ => z * (z - 1) / 2) ((1 * (z - 1) + z * 1) / 2) z :=
    ((hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const 1)).div_const 2
  have h2 : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2)) ((π : ℂ) ^ (-z / 2) * log π * (-1 / 2)) z :=
    ((hasDerivAt_id z).neg.div_const 2).const_cpow (Or.inl hπ)
  have h3 : HasDerivAt (fun z : ℂ => Gamma (z / 2)) (deriv Gamma (z / 2) * (1 / 2)) z :=
    (differentiableAt_Gamma (z / 2) hw).hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)
  have h := h1.mul (h2.mul h3)
  have hG : Gamma (z / 2) ≠ 0 := Gamma_ne_zero hw
  have hdig : digamma (z / 2) = deriv Gamma (z / 2) / Gamma (z / 2) := by
    rw [digamma_def, logDeriv_apply]
  have hlog : log (π : ℂ) = ((Real.log π : ℝ) : ℂ) := (ofReal_log Real.pi_pos.le).symm
  convert h using 1
  · funext w; simp only [gam, Gammaℝ_def, Pi.mul_apply, mul_assoc]
  · rw [hdig, ← hlog]
    simp only [gam, Gammaℝ_def, Pi.mul_apply]
    field_simp
    ring

lemma differentiableOn_gam : DifferentiableOn ℂ gam uhp := fun z hz =>
  (hasDerivAt_gam (ne_of_gt hz)).differentiableAt.differentiableWithinAt

/-- `γ'/γ(w) = ½(Log w − log 2π) + ρ(w)` on the upper half-plane. -/
lemma logDeriv_gam {w : ℂ} (hw : 0 < w.im) :
    deriv gam w / gam w = (log w - Real.log (2 * π)) / 2 + rhoG w := by
  rw [(hasDerivAt_gam hw.ne').deriv, mul_div_cancel_left₀ _ (gam_ne_zero hw.ne')]
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hlog2 : log (w / 2) = log w - Real.log 2 := by
    rw [show w / 2 = ((2⁻¹ : ℝ) : ℂ) * w by push_cast; ring, log_ofReal_mul (by norm_num) hw0,
      Real.log_inv]
    push_cast; ring
  rw [rhoG, hlog2, Real.log_mul two_ne_zero Real.pi_ne_zero]
  push_cast
  ring

lemma log_sub_log_two_pi_eq {w : ℂ} (hw : w ≠ 0) :
    log w - Real.log (2 * π) = log (((2 * π)⁻¹ : ℝ) * w) := by
  rw [log_ofReal_mul (by positivity) hw, Real.log_inv]; push_cast; ring

/-- **The ratio lemma** (Dobner's Lemma `gapproxlemma`, qualitative form). On the upper half-plane,
for `‖z − s‖ ≤ ‖s‖/2` and `‖ρ‖ ≤ B` on the segment `[s, z]`:
`γ(z) = γ(s) exp(½(Log s − log 2π)(z−s) + (z−s)²/(4s) + Λ)` with
`‖Λ‖ ≤ ‖z−s‖³/‖s‖² + ‖z−s‖ B`. -/
theorem gam_ratio {s z : ℂ} (hs : 0 < s.im) (hz : 0 < z.im) (hzs : ‖z - s‖ ≤ ‖s‖ / 2) {B : ℝ}
    (hB : ∀ r ∈ Icc (0 : ℝ) 1, ‖rhoG (s + r * (z - s))‖ ≤ B) :
    ∃ Λ : ℂ, gam z = gam s * cexp ((log s - Real.log (2 * π)) / 2 * (z - s) + (z - s) ^ 2 / (4 * s) + Λ) ∧
      ‖Λ‖ ≤ ‖z - s‖ ^ 3 / ‖s‖ ^ 2 + ‖z - s‖ * B := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hmain := eq_mul_exp_integral isOpen_uhp convex_uhp differentiableOn_gam
    (fun w hw => gam_ne_zero (ne_of_gt hw)) (show s ∈ uhp from hs) (show z ∈ uhp from hz)
  set p : ℝ → ℂ := fun r => s + (r : ℂ) * (z - s)
  have hp : ∀ r ∈ Icc (0 : ℝ) 1, 0 < (p r).im := fun r hr => segment_mem_uhp hs hz hr
  set F : ℝ → ℂ := fun r => deriv gam (p r) / gam (p r) * (z - s)
  set M : ℝ → ℂ := fun r => ((log s - Real.log (2 * π)) / 2 + (r : ℂ) * (z - s) / (2 * s)) * (z - s)
  have hFc : ContinuousOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hd : ContinuousOn (deriv gam) uhp :=
      ((differentiableOn_gam.analyticOnNhd isOpen_uhp).deriv).continuousOn
    have hg : ContinuousOn (fun w => deriv gam w / gam w) uhp :=
      hd.div differentiableOn_gam.continuousOn (fun w hw => gam_ne_zero (ne_of_gt hw))
    have hpc : Continuous p := by fun_prop
    exact (hg.comp hpc.continuousOn (fun r hr => hp r hr)).mul continuousOn_const
  have hMc : Continuous M := by fun_prop
  refine ⟨(∫ r in (0 : ℝ)..1, F r) - ((log s - Real.log (2 * π)) / 2 * (z - s) + (z - s) ^ 2 / (4 * s)),
    ?_, ?_⟩
  · rw [hmain]; congr 1; ring
  · have hMint : ∫ r in (0 : ℝ)..1, M r =
        (log s - Real.log (2 * π)) / 2 * (z - s) + (z - s) ^ 2 / (4 * s) := by
      set A : ℂ := (log s - Real.log (2 * π)) / 2 * (z - s)
      set Bc : ℂ := (z - s) ^ 2 / (2 * s)
      calc ∫ r in (0 : ℝ)..1, M r = ∫ r in (0 : ℝ)..1, (A + (r : ℂ) * Bc) := by
            congr 1; funext r; simp only [M, A, Bc]; field_simp
        _ = A + (∫ r in (0 : ℝ)..1, (r : ℂ)) * Bc := by
            have hc : Continuous (fun r : ℝ => (r : ℂ) * Bc) := by fun_prop
            rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
              intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
            simp
        _ = _ := by
            rw [intervalIntegral.integral_ofReal, integral_id]; simp only [A, Bc]; push_cast; field_simp; ring
    rw [← hMint, ← intervalIntegral.integral_sub (hFc.intervalIntegrable) (hMc.intervalIntegrable _ _)]
    have hbound : ∀ r ∈ uIoc (0 : ℝ) 1, ‖F r - M r‖ ≤ ‖z - s‖ ^ 3 / ‖s‖ ^ 2 + ‖z - s‖ * B := by
      intro r hr
      have hr' : r ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hr; exact Ioc_subset_Icc_self hr
      have hpr := hp r hr'
      have hpr0 : p r ≠ 0 := fun h => by rw [h] at hpr; simp at hpr
      have hps : ‖p r - s‖ ≤ ‖z - s‖ := by
        simp only [p, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr'.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hr'.2
      have htay := norm_log_sub_log_sub_le hs hpr (hps.trans hzs)
      have e : F r - M r = ((log (p r) - log s - (p r - s) / s) / 2 + rhoG (p r)) * (z - s) := by
        simp only [F, M]
        rw [logDeriv_gam hpr]
        have : p r - s = (r : ℂ) * (z - s) := by simp [p]
        rw [this]; field_simp; ring
      rw [e, norm_mul]
      have h1 : ‖(log (p r) - log s - (p r - s) / s) / 2 + rhoG (p r)‖ ≤
          ‖z - s‖ ^ 2 / ‖s‖ ^ 2 + B := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, Complex.norm_two]
        have : 2 * ‖p r - s‖ ^ 2 / ‖s‖ ^ 2 ≤ 2 * ‖z - s‖ ^ 2 / ‖s‖ ^ 2 := by gcongr
        have hB' : ‖rhoG (p r)‖ ≤ B := hB r hr'
        have e2 : 2 * ‖z - s‖ ^ 2 / ‖s‖ ^ 2 = 2 * (‖z - s‖ ^ 2 / ‖s‖ ^ 2) := by ring
        linarith
      calc ‖(log (p r) - log s - (p r - s) / s) / 2 + rhoG (p r)‖ * ‖z - s‖
          ≤ (‖z - s‖ ^ 2 / ‖s‖ ^ 2 + B) * ‖z - s‖ := by gcongr
        _ = _ := by ring
    have := norm_integral_le_of_norm_le_const hbound
    simpa using this

/-! ### Sizes: `ρ = O(1/Im)`, `γ` on `Re ≥ 2`, `γ` on the line `Re = 2` from below -/

/-- **`ρ(w) = O(1/Im w)`** on every right half-plane, high up. -/
theorem exists_norm_rhoG_le (a : ℝ) :
    ∃ C Y : ℝ, 0 < C ∧ 0 < Y ∧ ∀ w : ℂ, a ≤ w.re → Y ≤ w.im → ‖rhoG w‖ ≤ C / w.im := by
  obtain ⟨C₀, Y₀, hC₀, hY₀, h⟩ := exists_norm_digamma_sub_log_le (a / 2)
  refine ⟨2 + C₀, max (2 * Y₀) 1, by positivity, by positivity, fun w hre him => ?_⟩
  have hY1 : 1 ≤ w.im := le_trans (le_max_right _ _) him
  have hq : 0 < w.im := by linarith
  have hw0 : w ≠ 0 := fun h' => by simp [h'] at hq
  have h1 : ‖1 / w‖ ≤ 1 / w.im := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hq ((le_abs_self _).trans (abs_im_le_norm w))
  have h2 : ‖1 / (w - 1)‖ ≤ 1 / w.im := by
    rw [norm_div, norm_one]
    refine one_div_le_one_div_of_le hq ?_
    have : (w - 1).im = w.im := by simp
    rw [← this]; exact (le_abs_self _).trans (abs_im_le_norm _)
  have h3 := h (w / 2) (by simp; linarith) (by
    simp only [div_ofNat_im]
    have := le_trans (le_max_left _ _) him
    linarith)
  simp only [div_ofNat_im] at h3
  have h3' : ‖(digamma (w / 2) - log (w / 2)) / 2‖ ≤ C₀ / w.im := by
    rw [norm_div, Complex.norm_two]
    have : C₀ / (w.im / 2) = 2 * (C₀ / w.im) := by field_simp
    rw [this] at h3; linarith
  unfold rhoG
  calc ‖1 / w + 1 / (w - 1) + (digamma (w / 2) - log (w / 2)) / 2‖
      ≤ ‖1 / w‖ + ‖1 / (w - 1)‖ + ‖(digamma (w / 2) - log (w / 2)) / 2‖ := norm_add₃_le
    _ ≤ 1 / w.im + 1 / w.im + C₀ / w.im := by gcongr
    _ = (2 + C₀) / w.im := by ring

/-- `‖γ(z)‖ ≤ ‖z‖² Γ(Re z / 2)` for `Re z ≥ 2`. -/
theorem norm_gam_le {z : ℂ} (hz : 2 ≤ z.re) : ‖gam z‖ ≤ ‖z‖ ^ 2 * Real.Gamma (z.re / 2) := by
  have hz1 : ‖z - 1‖ ≤ ‖z‖ := by
    have h1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have : ‖z - 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [h1, h2]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hpi : ‖(π : ℂ) ^ (-z / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hG := Complex.Gamma.norm_le_Gamma_re (z := z / 2) (by simp; linarith)
  simp only [div_ofNat_re] at hG
  unfold gam
  rw [Gammaℝ_def, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_two]
  have hR : 0 ≤ Real.Gamma (z.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  calc ‖z‖ * ‖z - 1‖ / 2 * (‖(π : ℂ) ^ (-z / 2)‖ * ‖Gamma (z / 2)‖)
      ≤ ‖z‖ * ‖z‖ / 1 * (1 * Real.Gamma (z.re / 2)) := by
        gcongr
        · norm_num
    _ = ‖z‖ ^ 2 * Real.Gamma (z.re / 2) := by ring

/-- `‖Γ(1 + iu)‖² = πu / sinh(πu)` (from the reflection formula). -/
theorem norm_Gamma_one_add_I_sq {u : ℝ} (hu : u ≠ 0) :
    ‖Gamma (1 + u * I)‖ ^ 2 = π * u / Real.sinh (π * u) := by
  have huI : (u : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero
  have h1 := Complex.Gamma_mul_Gamma_one_sub ((u : ℂ) * I)
  have h2 := Gamma_add_one ((u : ℂ) * I) huI
  have h3 := Gamma_conj (1 + (u : ℂ) * I)
  have hc : (starRingEnd ℂ) (1 + (u : ℂ) * I) = 1 - (u : ℂ) * I := by
    simp [map_add, map_mul, conj_ofReal, conj_I]; ring
  rw [hc] at h3
  have hsin : Complex.sin (π * ((u : ℂ) * I)) = (Real.sinh (π * u) : ℂ) * I := by
    rw [show (π : ℂ) * ((u : ℂ) * I) = ((π * u : ℝ) : ℂ) * I by push_cast; ring, sin_mul_I,
      ← ofReal_sinh]
  have hsh : Real.sinh (π * u) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hu
  have key : Gamma (1 + (u : ℂ) * I) * (starRingEnd ℂ) (Gamma (1 + (u : ℂ) * I)) =
      ((π * u / Real.sinh (π * u) : ℝ) : ℂ) := by
    rw [← h3, add_comm, h2, mul_assoc, h1, hsin]
    push_cast
    field_simp
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
  exact_mod_cast key

/-- `‖Γ(1 + iu)‖ ≥ e^{−πu/2}` for `u ≥ 1`. -/
theorem norm_Gamma_one_add_I_ge {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-(π * u) / 2) ≤ ‖Gamma (1 + u * I)‖ := by
  have hu0 : u ≠ 0 := by linarith
  have h := norm_Gamma_one_add_I_sq hu0
  have hpu : 0 < π * u := by positivity
  have hsinh : Real.sinh (π * u) ≤ Real.exp (π * u) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(π * u))]
  have hsinh0 : 0 < Real.sinh (π * u) := Real.sinh_pos_iff.mpr hpu
  have hsq : Real.exp (-(π * u) / 2) ^ 2 ≤ ‖Gamma (1 + u * I)‖ ^ 2 := by
    rw [h, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (-(π * u) / 2) = -(π * u) by ring, Real.exp_neg,
      le_div_iff₀ hsinh0]
    calc (Real.exp (π * u))⁻¹ * Real.sinh (π * u) ≤ (Real.exp (π * u))⁻¹ * (Real.exp (π * u) / 2) := by
          gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ π * u := by nlinarith [Real.pi_gt_three]
  exact (sq_le_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp hsq

/-- `‖γ(2 + iy)‖ ≥ e^{−πy/4}` for `y ≥ 3`. -/
theorem norm_gam_two_add_I_ge {y : ℝ} (hy : 3 ≤ y) :
    Real.exp (-(π * y) / 4) ≤ ‖gam (2 + y * I)‖ := by
  have hG := norm_Gamma_one_add_I_ge (u := y / 2) (by linarith)
  have e : (2 + (y : ℂ) * I) / 2 = 1 + ((y / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hpi : ‖(π : ℂ) ^ (-(2 + (y : ℂ) * I) / 2)‖ = π⁻¹ := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have : (-(2 + (y : ℂ) * I) / 2).re = -1 := by simp
    rw [this, Real.rpow_neg_one]
  have hn1 : y ≤ ‖2 + (y : ℂ) * I‖ := by
    have := abs_im_le_norm (2 + (y : ℂ) * I); simp at this
    linarith [le_abs_self y]
  have hn2 : y ≤ ‖2 + (y : ℂ) * I - 1‖ := by
    have := abs_im_le_norm (2 + (y : ℂ) * I - 1); simp at this
    linarith [le_abs_self y]
  unfold gam
  rw [Gammaℝ_def, e, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_two, hpi]
  rw [show -(π * (y / 2)) / 2 = -(π * y) / 4 by ring] at hG
  have hy0 : 0 ≤ y := by linarith
  have hpos : 1 ≤ y * y / 2 * π⁻¹ := by
    rw [le_mul_inv_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_four]
  calc Real.exp (-(π * y) / 4) = 1 * Real.exp (-(π * y) / 4) := (one_mul _).symm
    _ ≤ (y * y / 2 * π⁻¹) * ‖Gamma (1 + ((y / 2 : ℝ) : ℂ) * I)‖ := by
        gcongr
    _ ≤ ‖2 + (y : ℂ) * I‖ * ‖2 + (y : ℂ) * I - 1‖ / 2 * (π⁻¹ * ‖Gamma (1 + ((y / 2 : ℝ) : ℂ) * I)‖) := by
        rw [← mul_assoc]
        gcongr

end DbnConverse.Dobner
