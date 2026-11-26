import LeanClassics.VonKoch

/-!
# The test function for Ingham's method on `π − Li`

Write `sT = Real.smoothTransition`. For `0 < δ ≤ 1` and `v ≥ 2` put

* `σ(u) = S(u)/u`, `S(u) = sT(5u − 1)` (so `σ = 0` on `u ≤ 1/5` and `σ(u) = 1/u` on `u ≥ 2/5`);
* `q(u) = 1 − sT((u − v)/δ)` (`1` on `u ≤ v`, `0` on `u ≥ v + δ`), `φ = σ q`;
* the explicit-formula test function `k_v(u) = e^{u/2} φ(u)` (C², support in `[1/5, v + 1]`);
* the kernel `K_δ(x) = δ⁻¹ sT′(x/δ) e^{x/2} ≥ 0` (support `[0, δ]`, `∫ K_δ ≥ 1`), `K̂ = paperFT K_δ`.

Since `log n ≥ log 2 > 2/5`, the prime side of the explicit formula for `k_v` is
`Σ Λ(n)/log n · q(log n)`, a smoothed `Π(e^v)`. On the zero side, with `c_v = v e^{−v/2}`,
`ρ = 1/2 + iγ` and `g_v = −c_v φ′ − e^{−v/2} δ⁻¹ sT′((u − v)/δ)` (`zero_side`),

  `c_v ρ h_v(γ) = e^{iγv} K̂(γ) + paperFT g_v (γ − i/2)`,

and `‖paperFT g_v (γ − i/2)‖ (1 + |γ|) ≤ ε(v)` with `ε(v) → 0` NOT depending on `δ` (`norm_g_le`).
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiTest

open LeanClassics.VonKoch (sT_contDiff s1_contDiff s2_contDiff s1_eq_zero s2_eq_zero exists_ramp_bound
  sT_differentiable s1_differentiable s1_zero_of_neg s1_zero_of_gt s2_zero_of_neg s2_zero_of_gt)

local notation "sT" => Real.smoothTransition

/-! ### The cutoff `σ(u) = sT(5u − 1)/u` -/

/-- `S(u) = sT(5u − 1)`. -/
def S (u : ℝ) : ℝ := sT (5 * u - 1)

/-- `σ(u) = S(u)/u`. -/
def σ (u : ℝ) : ℝ := S u * u⁻¹

lemma S_eq_zero {u : ℝ} (hu : u ≤ 1 / 5) : S u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma S_eq_one {u : ℝ} (hu : 2 / 5 ≤ u) : S u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma σ_eq_zero {u : ℝ} (hu : u ≤ 1 / 5) : σ u = 0 := by simp [σ, S_eq_zero hu]

lemma σ_eq_inv {u : ℝ} (hu : 2 / 5 ≤ u) : σ u = u⁻¹ := by simp [σ, S_eq_one hu]

lemma contDiff_S : ContDiff ℝ 3 S :=
  (sT_contDiff.of_le (by norm_num)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma contDiff_σ : ContDiff ℝ 3 σ := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u (1 / 5) with hu | hu
  · have : σ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hu] with w hw using σ_eq_zero hw.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact contDiff_S.contDiffAt.mul (contDiffAt_inv ℝ (by positivity))

lemma σ_eventually_inv {u : ℝ} (hu : 2 / 5 < u) : σ =ᶠ[𝓝 u] fun w => w⁻¹ := by
  filter_upwards [Ioi_mem_nhds hu] with w hw using σ_eq_inv hw.le

lemma σ_eventually_zero {u : ℝ} (hu : u < 1 / 5) : σ =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds hu] with w hw using σ_eq_zero hw.le

lemma deriv_σ_of_gt {u : ℝ} (hu : 2 / 5 < u) : deriv σ u = -(u ^ 2)⁻¹ := by
  rw [(σ_eventually_inv hu).deriv_eq, deriv_inv]

lemma hasDerivAt_neg_inv_sq {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun w : ℝ => -(w ^ 2)⁻¹) (2 * (u ^ 3)⁻¹) u := by
  have h := ((hasDerivAt_pow 2 u).inv (by positivity)).neg
  refine h.congr_deriv ?_
  field_simp
  ring

lemma deriv_deriv_σ_of_gt {u : ℝ} (hu : 2 / 5 < u) : deriv (deriv σ) u = 2 * (u ^ 3)⁻¹ := by
  have h : deriv σ =ᶠ[𝓝 u] fun w => -(w ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hu] with w hw using deriv_σ_of_gt hw
  rw [h.deriv_eq, (hasDerivAt_neg_inv_sq (by positivity)).deriv]

lemma deriv_σ_of_lt {u : ℝ} (hu : u < 1 / 5) : deriv σ u = 0 := by
  rw [(σ_eventually_zero hu).deriv_eq, deriv_const]

lemma deriv_deriv_σ_of_lt {u : ℝ} (hu : u < 1 / 5) : deriv (deriv σ) u = 0 := by
  have h : deriv σ =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hu] with w hw using deriv_σ_of_lt hw
  rw [h.deriv_eq, deriv_const]

lemma contDiff_deriv_σ : ContDiff ℝ 2 (deriv σ) :=
  (show ContDiff ℝ (2 + 1) σ from contDiff_σ).deriv'
lemma contDiff_deriv_deriv_σ : ContDiff ℝ 1 (deriv (deriv σ)) :=
  (show ContDiff ℝ (1 + 1) (deriv σ) from contDiff_deriv_σ).deriv'

/-- One constant bounding `σ, σ′, σ″` on `u ≤ 1`, and `|σ| ≤ Cσ` everywhere. -/
lemma exists_σ_bound : ∃ C : ℝ, 1 ≤ C ∧ (∀ u, |σ u| ≤ C) ∧
    ∀ u, u ≤ 1 → |deriv σ u| ≤ C ∧ |deriv (deriv σ) u| ≤ C := by
  obtain ⟨c₀, hc₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    contDiff_σ.continuous.continuousOn
  obtain ⟨c₁, hc₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    contDiff_deriv_σ.continuous.continuousOn
  obtain ⟨c₂, hc₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    contDiff_deriv_deriv_σ.continuous.continuousOn
  refine ⟨max 1 (max c₀ (max c₁ c₂)), le_max_left _ _, fun u => ?_, fun u hu1 => ?_⟩
  · rcases lt_or_ge u 0 with hu | hu
    · rw [σ_eq_zero (by linarith), abs_zero]; positivity
    rcases le_or_gt u 1 with hu1 | hu1
    · have := hc₀ u ⟨hu, hu1⟩; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [σ_eq_inv (by linarith), abs_of_pos (by positivity)]
      exact (inv_le_one_of_one_le₀ hu1.le).trans (le_max_left _ _)
  · rcases lt_or_ge u 0 with hu | hu
    · rw [deriv_σ_of_lt (by linarith), deriv_deriv_σ_of_lt (by linarith), abs_zero]
      exact ⟨by positivity, by positivity⟩
    have h1 := hc₁ u ⟨hu, hu1⟩; have h2 := hc₂ u ⟨hu, hu1⟩
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      h2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-! ### `q`, `φ`, the test function `k_v` and the kernel `K_δ` -/

lemma sT_comp_contDiff (δ v : ℝ) : ContDiff ℝ 3 fun u : ℝ => sT ((u - v) / δ) :=
  (sT_contDiff.of_le (by norm_num)).comp ((contDiff_id.sub contDiff_const).div_const δ)

lemma s1_comp_contDiff (δ v : ℝ) : ContDiff ℝ 2 fun u : ℝ => deriv sT ((u - v) / δ) :=
  s1_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)

lemma s1_nonneg (x : ℝ) : 0 ≤ deriv sT x := Real.smoothTransition.monotone.deriv_nonneg

lemma s1_comp_eq_zero {δ v u : ℝ} (hδ : 0 < δ) (hu : u ∉ Icc v (v + δ)) :
    deriv sT ((u - v) / δ) = 0 := by
  refine s1_eq_zero fun h => hu ⟨?_, ?_⟩
  · have := h.1; rw [le_div_iff₀ hδ] at this; linarith
  · have := h.2; rw [div_le_iff₀ hδ] at this; linarith

lemma s2_comp_eq_zero {δ v u : ℝ} (hδ : 0 < δ) (hu : u ∉ Icc v (v + δ)) :
    deriv (deriv sT) ((u - v) / δ) = 0 := by
  refine s2_eq_zero fun h => hu ⟨?_, ?_⟩
  · have := h.1; rw [le_div_iff₀ hδ] at this; linarith
  · have := h.2; rw [div_le_iff₀ hδ] at this; linarith

lemma hasDerivAt_sT_comp {δ v : ℝ} (hδ : δ ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => sT ((u - v) / δ)) (deriv sT ((u - v) / δ) / δ) u := by
  have h1 : HasDerivAt (fun u : ℝ => (u - v) / δ) (1 / δ) u := by
    simpa using ((hasDerivAt_id u).sub_const v).div_const δ
  exact ((sT_differentiable _).hasDerivAt.comp u h1).congr_deriv (by ring)

lemma hasDerivAt_s1_comp {δ v : ℝ} (hδ : δ ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => deriv sT ((u - v) / δ)) (deriv (deriv sT) ((u - v) / δ) / δ) u := by
  have h1 : HasDerivAt (fun u : ℝ => (u - v) / δ) (1 / δ) u := by
    simpa using ((hasDerivAt_id u).sub_const v).div_const δ
  exact ((s1_differentiable _).hasDerivAt.comp u h1).congr_deriv (by ring)

/-- `q(u) = 1 − sT((u − v)/δ)`. -/
def q (δ v u : ℝ) : ℝ := 1 - sT ((u - v) / δ)

/-- `φ = σ q`. -/
def φ (δ v u : ℝ) : ℝ := σ u * q δ v u

/-- The explicit-formula test function `k_v(u) = e^{u/2} φ(u)`. -/
def kv (δ v : ℝ) : ℝ → ℂ := fun u => ((Real.exp (u / 2) * φ δ v u : ℝ) : ℂ)

/-- The kernel `K_δ(x) = δ⁻¹ sT′(x/δ) e^{x/2}`. -/
def K (δ x : ℝ) : ℝ := δ⁻¹ * deriv sT (x / δ) * Real.exp (x / 2)

def KC (δ : ℝ) : ℝ → ℂ := fun x => ((K δ x : ℝ) : ℂ)

/-- `K̂(γ) = ∫ K_δ(x) e^{iγx} dx`. -/
def Khat (δ γ : ℝ) : ℂ := Zeta23.paperFT (KC δ) γ

/-- `c_v = v e^{−v/2}`. -/
def cv (v : ℝ) : ℝ := v * Real.exp (-(v / 2))

def g1 (δ v u : ℝ) : ℝ := -(cv v) * deriv σ u * q δ v u

def g2 (δ v u : ℝ) : ℝ := Real.exp (-(v / 2)) * δ⁻¹ * deriv sT ((u - v) / δ) * (v * σ u - 1)

/-- `g_v = −c_v φ′ − e^{−v/2} δ⁻¹ sT′((u − v)/δ) = g₁ + g₂`. -/
def gC (δ v : ℝ) : ℝ → ℂ := fun u => ((g1 δ v u + g2 δ v u : ℝ) : ℂ)

variable {δ v : ℝ}

lemma q_eq_one (hδ : 0 < δ) {u : ℝ} (hu : u ≤ v) : q δ v u = 1 := by
  unfold q; rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma q_eq_zero (hδ : 0 < δ) {u : ℝ} (hu : v + δ ≤ u) : q δ v u = 0 := by
  unfold q; rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ hδ]; linarith

lemma q_nonneg (u : ℝ) : 0 ≤ q δ v u := by
  unfold q; linarith [Real.smoothTransition.le_one ((u - v) / δ)]

lemma q_le_one (u : ℝ) : q δ v u ≤ 1 := by
  unfold q; linarith [Real.smoothTransition.nonneg ((u - v) / δ)]

lemma contDiff_q : ContDiff ℝ 3 (q δ v) := contDiff_const.sub (sT_comp_contDiff δ v)

lemma hasDerivAt_q (hδ : δ ≠ 0) (u : ℝ) :
    HasDerivAt (q δ v) (-(deriv sT ((u - v) / δ) / δ)) u :=
  (hasDerivAt_sT_comp hδ u).const_sub 1

lemma contDiff_φ : ContDiff ℝ 3 (φ δ v) := contDiff_σ.mul contDiff_q

lemma φ_eq_zero (hδ : 0 < δ) {u : ℝ} (hu : u ∉ Ioo (1 / 5) (v + δ)) : φ δ v u = 0 := by
  rcases not_and_or.mp hu with h | h
  · simp [φ, σ_eq_zero (not_lt.mp h)]
  · simp [φ, q_eq_zero hδ (not_lt.mp h)]

lemma φ_support (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {u : ℝ} (hu : φ δ v u ≠ 0) :
    |u| ≤ v + 1 := by
  by_contra h
  apply hu
  refine φ_eq_zero hδ fun hm => h ?_
  rw [abs_of_pos (by linarith [hm.1])]; linarith [hm.2]

lemma deriv_φ (hδ : δ ≠ 0) (u : ℝ) :
    deriv (φ δ v) u = deriv σ u * q δ v u + σ u * (-(deriv sT ((u - v) / δ) / δ)) :=
  ((contDiff_σ.differentiable (by norm_num) u).hasDerivAt.mul (hasDerivAt_q hδ u)).deriv

lemma contDiff_kv : ContDiff ℝ 2 (kv δ v) := by
  have : ContDiff ℝ 2 fun u => Real.exp (u / 2) * φ δ v u :=
    (Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul (contDiff_φ.of_le (by norm_num))
  exact Complex.ofRealCLM.contDiff.comp this

lemma kv_support (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (u : ℝ) (hu : kv δ v u ≠ 0) :
    |u| ≤ v + 1 := by
  refine φ_support hδ hδ1 hv fun h => hu ?_
  simp [kv, h]

lemma hasCompactSupport_kv (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    HasCompactSupport (kv δ v) :=
  Zeta23.hasCompactSupport_of_support_subset_abs (kv_support hδ hδ1 hv)

lemma K_nonneg (hδ : 0 < δ) (x : ℝ) : 0 ≤ K δ x := by
  unfold K; have := s1_nonneg (x / δ); positivity

lemma K_eq_zero (hδ : 0 < δ) {x : ℝ} (hx : x ∉ Icc 0 δ) : K δ x = 0 := by
  have h := s1_comp_eq_zero (v := 0) hδ (u := x) (by simpa using hx)
  simp only [sub_zero] at h
  simp [K, h]

lemma K_support (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) (hx : KC δ x ≠ 0) : |x| ≤ 1 := by
  by_contra h
  apply hx
  have : x ∉ Icc 0 δ := fun hm => h (by rw [abs_of_nonneg hm.1]; linarith [hm.2])
  simp [KC, K_eq_zero hδ this]

lemma contDiff_K : ContDiff ℝ 2 (K δ) := by
  have h := s1_comp_contDiff δ 0
  simp only [sub_zero] at h
  exact (contDiff_const.mul h).mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))

lemma contDiff_KC : ContDiff ℝ 2 (KC δ) := Complex.ofRealCLM.contDiff.comp contDiff_K

/-! ### Fourier transforms at `γ − i/2` -/

lemma integrable_mul_cexp {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) (z : ℂ) :
    Integrable fun u : ℝ => f u * cexp (I * z * u) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport (hs.mul_right)

lemma paperFT_add {f g : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (hg : Continuous g)
    (hgs : HasCompactSupport g) (z : ℂ) :
    Zeta23.paperFT (fun u => f u + g u) z = Zeta23.paperFT f z + Zeta23.paperFT g z := by
  simp only [Zeta23.paperFT_def, add_mul]
  exact integral_add (integrable_mul_cexp hf hfs z) (integrable_mul_cexp hg hgs z)

lemma cexp_shift (γ u : ℝ) :
    cexp (I * ((γ : ℂ) - I / 2) * u) = cexp (I * γ * u) * ((Real.exp (u / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]; ring

/-- `h_v(γ) = paperFT φ (γ − i/2)`. -/
lemma paperFT_kv (γ : ℝ) :
    Zeta23.paperFT (kv δ v) γ = Zeta23.paperFT (fun u => ((φ δ v u : ℝ) : ℂ)) ((γ : ℂ) - I / 2) := by
  simp only [Zeta23.paperFT_def, kv]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [cexp_shift]; push_cast; ring

/-- The translated kernel: `paperFT (e^{−v/2} δ⁻¹ sT′((u − v)/δ)) (γ − i/2) = e^{iγv} K̂(γ)`. -/
lemma paperFT_shift (γ : ℝ) :
    Zeta23.paperFT (fun u => ((Real.exp (-(v / 2)) * δ⁻¹ * deriv sT ((u - v) / δ) : ℝ) : ℂ))
      ((γ : ℂ) - I / 2) = cexp (I * γ * v) * Khat δ γ := by
  rw [Khat, Zeta23.paperFT_def, Zeta23.paperFT_def, ← Zeta23.EF.cintegral_const_mul]
  rw [← integral_sub_right_eq_self (μ := volume) (fun x : ℝ => cexp (I * γ * v) *
    (KC δ x * cexp (I * (γ : ℂ) * x))) v]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [KC, K, cexp_shift]
  have e2 : cexp (I * γ * v) * cexp (I * γ * ((u - v : ℝ) : ℂ)) = cexp (I * γ * u) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e3 : (Real.exp (-(v / 2)) * δ⁻¹ * deriv sT ((u - v) / δ)) * Real.exp (u / 2)
      = δ⁻¹ * deriv sT ((u - v) / δ) * Real.exp ((u - v) / 2) := by
    rw [show (u - v) / 2 = -(v / 2) + u / 2 by ring, Real.exp_add]; ring
  rw [← e2, ← e3]; push_cast; ring

/-! ### The zero-side identity -/

lemma g1_eq_zero (hδ : 0 < δ) {u : ℝ} (hu : u ∉ Ioo (1 / 5) (v + δ)) : g1 δ v u = 0 := by
  rcases not_and_or.mp hu with h | h
  · rcases lt_or_eq_of_le (not_lt.mp h) with h' | h'
    · simp [g1, deriv_σ_of_lt h']
    · -- at `u = 1/5`, `σ′ = 0` by continuity of `σ′`
      have hc : ContinuousAt (deriv σ) u := contDiff_deriv_σ.continuous.continuousAt
      have hz : deriv σ u = 0 := by
        have : Tendsto (deriv σ) (𝓝[<] u) (𝓝 0) := by
          refine tendsto_nhdsWithin_congr (fun w hw => (deriv_σ_of_lt (h' ▸ hw : w < 1 / 5)).symm) ?_
          exact tendsto_const_nhds
        exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) this
      simp [g1, hz]
  · simp [g1, q_eq_zero hδ (not_lt.mp h)]

lemma g2_eq_zero (hδ : 0 < δ) {u : ℝ} (hu : u ∉ Icc v (v + δ)) : g2 δ v u = 0 := by
  simp [g2, s1_comp_eq_zero hδ hu]

lemma gC_support (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (u : ℝ) (hu : gC δ v u ≠ 0) :
    |u| ≤ v + 1 := by
  by_contra h
  apply hu
  have h1 : u ∉ Ioo (1 / 5) (v + δ) := fun hm => h (by rw [abs_of_pos (by linarith [hm.1])]; linarith [hm.2])
  have h2 : u ∉ Icc v (v + δ) := fun hm => h (by rw [abs_of_pos (by linarith [hm.1])]; linarith [hm.2])
  simp [gC, g1_eq_zero hδ h1, g2_eq_zero hδ h2]

lemma contDiff_g1 : ContDiff ℝ 2 (g1 δ v) :=
  (contDiff_const.mul contDiff_deriv_σ).mul (contDiff_q.of_le (by norm_num))

lemma contDiff_g2 : ContDiff ℝ 2 (g2 δ v) :=
  ((contDiff_const.mul (s1_comp_contDiff δ v))).mul
    (contDiff_const.mul (contDiff_σ.of_le (by norm_num)) |>.sub contDiff_const)

lemma contDiff_gC : ContDiff ℝ 2 (gC δ v) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_g1.add contDiff_g2)

lemma hasCompactSupport_gC (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) : HasCompactSupport (gC δ v) :=
  Zeta23.hasCompactSupport_of_support_subset_abs (gC_support hδ hδ1 hv)

/-- The shifted kernel `e^{−v/2} δ⁻¹ sT′((u − v)/δ)`. -/
def shK (δ v : ℝ) : ℝ → ℂ := fun u => ((Real.exp (-(v / 2)) * δ⁻¹ * deriv sT ((u - v) / δ) : ℝ) : ℂ)

lemma continuous_shK : Continuous (shK δ v) :=
  Complex.continuous_ofReal.comp (continuous_const.mul (s1_comp_contDiff δ v).continuous)

lemma hasCompactSupport_shK (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) : HasCompactSupport (shK δ v) := by
  refine Zeta23.hasCompactSupport_of_support_subset_abs (Λ := v + 1) fun u hu => ?_
  by_contra h
  apply hu
  have : u ∉ Icc v (v + δ) := fun hm => h (by rw [abs_of_pos (by linarith [hm.1])]; linarith [hm.2])
  simp [shK, s1_comp_eq_zero hδ this]

lemma neg_cv_deriv_φ (hδ : 0 < δ) (u : ℝ) :
    -(cv v * deriv (φ δ v) u) = g1 δ v u + g2 δ v u + Real.exp (-(v / 2)) * δ⁻¹ * deriv sT ((u - v) / δ) := by
  rw [deriv_φ hδ.ne' u]
  simp only [g1, g2, cv]
  field_simp
  ring

/-- **Zero side.** `c_v (1/2 + iγ) h_v(γ) = e^{iγv} K̂(γ) + paperFT g_v (γ − i/2)`. -/
lemma zero_side (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (γ : ℝ) :
    (cv v : ℂ) * Zeta23.paperFT (kv δ v) γ * ((1 / 2 : ℂ) + I * γ)
      = cexp (I * γ * v) * Khat δ γ + Zeta23.paperFT (gC δ v) ((γ : ℂ) - I / 2) := by
  set z : ℂ := (γ : ℂ) - I / 2 with hz
  set φC : ℝ → ℂ := fun u => ((φ δ v u : ℝ) : ℂ) with hφC
  have hφ1 : ContDiff ℝ 1 φC := Complex.ofRealCLM.contDiff.comp (contDiff_φ.of_le (by norm_num))
  have hφs : HasCompactSupport φC := Zeta23.hasCompactSupport_of_support_subset_abs (Λ := v + 1)
    fun u hu => φ_support hδ hδ1 hv fun h => hu (by simp [hφC, h])
  have hd := Zeta23.paperFT_deriv hφ1 hφs z
  have hderiv : deriv φC = fun u => ((deriv (φ δ v) u : ℝ) : ℂ) := by
    funext u
    exact ((contDiff_φ.differentiable (by norm_num) u).hasDerivAt.ofReal_comp).deriv
  rw [hderiv] at hd
  have hIz : I * z = (1 / 2 : ℂ) + I * γ := by
    rw [hz]; ring_nf; rw [I_sq]; ring
  rw [hIz] at hd
  have hpt : (fun u => ((-(cv v * deriv (φ δ v) u) : ℝ) : ℂ)) = fun u => gC δ v u + shK δ v u := by
    funext u; rw [neg_cv_deriv_φ hδ u]; simp [gC, shK]
  have hlin : Zeta23.paperFT (fun u => ((-(cv v * deriv (φ δ v) u) : ℝ) : ℂ)) z
      = -(cv v : ℂ) * Zeta23.paperFT (fun u => ((deriv (φ δ v) u : ℝ) : ℂ)) z := by
    simp only [Zeta23.paperFT_def, ← Zeta23.EF.cintegral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    push_cast; ring
  rw [hpt, paperFT_add contDiff_gC.continuous (hasCompactSupport_gC hδ hδ1 hv) continuous_shK
    (hasCompactSupport_shK hδ hδ1 hv), hd] at hlin
  have hsh : Zeta23.paperFT (shK δ v) z = cexp (I * γ * v) * Khat δ γ := paperFT_shift γ
  rw [hsh] at hlin
  rw [paperFT_kv γ, ← hz]
  change (cv v : ℂ) * Zeta23.paperFT φC z * ((1 / 2 : ℂ) + I * γ) = _
  linear_combination -hlin

/-! ### Bounds for `paperFT g_v (γ − i/2)` -/

lemma norm_cexp_shift (γ u : ℝ) : ‖cexp (I * ((γ : ℂ) - I / 2) * u)‖ = Real.exp (u / 2) := by
  rw [Zeta23.norm_cexp_I_mul]; congr 1; simp; ring

/-- `‖paperFT f (γ − i/2)‖ ≤ ∫ ‖f u‖ e^{u/2}`. -/
lemma norm_paperFT_shift_le {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) (γ : ℝ) :
    ‖Zeta23.paperFT f ((γ : ℂ) - I / 2)‖ ≤ ∫ u, ‖f u‖ * Real.exp (u / 2) := by
  rw [Zeta23.paperFT_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext u; rw [norm_mul, norm_cexp_shift]

/-- `‖paperFT f (γ − i/2)‖ (1 + |γ|) ≤ ∫ (‖f‖ + ‖f′‖) e^{u/2}`. -/
lemma norm_paperFT_shift_mul_le {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (γ : ℝ) :
    ‖Zeta23.paperFT f ((γ : ℂ) - I / 2)‖ * (1 + |γ|) ≤
      (∫ u, ‖f u‖ * Real.exp (u / 2)) + ∫ u, ‖deriv f u‖ * Real.exp (u / 2) := by
  have h0 := norm_paperFT_shift_le hf.continuous hs γ
  have h1 := norm_paperFT_shift_le (hf.continuous_deriv le_rfl) hs.deriv γ
  rw [Zeta23.paperFT_deriv hf hs, norm_mul, norm_neg, norm_mul, norm_I, one_mul] at h1
  have hz : |γ| ≤ ‖(γ : ℂ) - I / 2‖ := by
    have := Complex.abs_re_le_norm ((γ : ℂ) - I / 2)
    simpa using this
  have hP := norm_nonneg (Zeta23.paperFT f ((γ : ℂ) - I / 2))
  nlinarith

variable (δ v) in
lemma hasDerivAt_g1 (hδ : δ ≠ 0) (u : ℝ) :
    HasDerivAt (g1 δ v) (-(cv v) * (deriv (deriv σ) u * q δ v u +
      deriv σ u * (-(deriv sT ((u - v) / δ) / δ)))) u := by
  have h1 := (contDiff_deriv_σ.differentiable (by norm_num) u).hasDerivAt
  have h := (h1.mul (hasDerivAt_q (v := v) hδ u)).const_mul (-(cv v))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [g1]; ring

variable (δ v) in
lemma hasDerivAt_g2 (hδ : δ ≠ 0) (u : ℝ) :
    HasDerivAt (g2 δ v) (Real.exp (-(v / 2)) * δ⁻¹ * (deriv (deriv sT) ((u - v) / δ) / δ * (v * σ u - 1)
      + deriv sT ((u - v) / δ) * (v * deriv σ u))) u := by
  have hs := hasDerivAt_s1_comp (v := v) hδ u
  have hσ := ((contDiff_σ.differentiable (by norm_num) u).hasDerivAt.const_mul v).sub_const 1
  have h := (hs.mul hσ).const_mul (Real.exp (-(v / 2)) * δ⁻¹)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [g2]; ring

lemma deriv_gC (hδ : δ ≠ 0) (u : ℝ) :
    deriv (gC δ v) u = ((deriv (g1 δ v) u + deriv (g2 δ v) u : ℝ) : ℂ) := by
  have h := ((hasDerivAt_g1 δ v hδ u).add (hasDerivAt_g2 δ v hδ u)).ofReal_comp
  rw [(hasDerivAt_g1 δ v hδ u).deriv, (hasDerivAt_g2 δ v hδ u).deriv]
  exact h.deriv

/-- The bound `ε(v)`; it does not depend on `δ`. -/
def εv (C c v : ℝ) : ℝ :=
  cv v * ((2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4)) * (v + 1)
    + 24 * Real.exp ((v + 1) / 2) / (v + 1) ^ 2) + 4 * c * Real.exp (1 / 2) / v

lemma σ'_σ''_weight (C : ℝ) (hC : 1 ≤ C) (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ C ∧ |deriv (deriv σ) u| ≤ C)
    {X u : ℝ} (hX : 2 ≤ X) (hu : u ∈ Icc 0 X) :
    (|deriv σ u| + |deriv (deriv σ) u|) * Real.exp (u / 2) ≤
      2 * C * Real.exp (1 / 2) + 3 * Real.exp (X / 4) + 12 * Real.exp (u / 2) / X ^ 2 := by
  have he := Real.exp_pos (u / 2)
  have h3 : 0 ≤ 3 * Real.exp (X / 4) := by positivity
  have h4 : 0 ≤ 12 * Real.exp (u / 2) / X ^ 2 := by positivity
  rcases le_or_gt u 1 with hu1 | hu1
  · obtain ⟨h1, h2⟩ := hσC u hu1
    have : Real.exp (u / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have : (|deriv σ u| + |deriv (deriv σ) u|) * Real.exp (u / 2) ≤ 2 * C * Real.exp (1 / 2) := by
      calc _ ≤ (2 * C) * Real.exp (u / 2) := by gcongr; linarith
        _ ≤ 2 * C * Real.exp (1 / 2) := by gcongr
    linarith
  · rw [deriv_σ_of_gt (by linarith), deriv_deriv_σ_of_gt (by linarith)]
    have hu0 : 0 < u := by linarith
    have hb : |-(u ^ 2)⁻¹| + |2 * (u ^ 3)⁻¹| ≤ 3 * (u ^ 2)⁻¹ := by
      rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    rcases le_or_gt u (X / 2) with hux | hux
    · have : 3 * (u ^ 2)⁻¹ * Real.exp (u / 2) ≤ 3 * Real.exp (X / 4) := by
        have : (u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have : Real.exp (u / 2) ≤ Real.exp (X / 4) := Real.exp_le_exp.mpr (by linarith)
        nlinarith
      have : (|-(u ^ 2)⁻¹| + |2 * (u ^ 3)⁻¹|) * Real.exp (u / 2) ≤ 3 * (u ^ 2)⁻¹ * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_right hb he.le
      have : 0 ≤ 2 * C * Real.exp (1 / 2) := by positivity
      linarith
    · have : 3 * (u ^ 2)⁻¹ * Real.exp (u / 2) ≤ 12 * Real.exp (u / 2) / X ^ 2 := by
        have hXu : X ^ 2 ≤ 4 * u ^ 2 := by nlinarith
        have hk : 3 * (u ^ 2)⁻¹ ≤ 12 / X ^ 2 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        calc 3 * (u ^ 2)⁻¹ * Real.exp (u / 2) ≤ 12 / X ^ 2 * Real.exp (u / 2) :=
              mul_le_mul_of_nonneg_right hk he.le
          _ = 12 * Real.exp (u / 2) / X ^ 2 := by ring
      have : (|-(u ^ 2)⁻¹| + |2 * (u ^ 3)⁻¹|) * Real.exp (u / 2) ≤ 3 * (u ^ 2)⁻¹ * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_right hb he.le
      have : 0 ≤ 2 * C * Real.exp (1 / 2) := by positivity
      linarith

lemma integral_exp_half {X : ℝ} : ∫ u in (0 : ℝ)..X, Real.exp (u / 2) = 2 * (Real.exp (X / 2) - 1) := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) X, HasDerivAt (fun u => 2 * Real.exp (u / 2)) (Real.exp (u / 2)) u := by
    intro u _
    have := ((Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
    exact this.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

/-- The pointwise majorant of `(‖g_v‖ + ‖g_v′‖) e^{u/2}`. -/
def Mg (C c δ v u : ℝ) : ℝ :=
  (Icc 0 (v + 1)).indicator (fun u => cv v * (2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4)
      + 12 * Real.exp (u / 2) / (v + 1) ^ 2)) u
    + (Icc v (v + δ)).indicator (fun _ => Real.exp (1 / 2) * (3 * c / (δ * v) + c / v)) u

lemma integral_Mg (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ∫ u, Mg C c δ v u ≤ εv C c v := by
  have hX : (0 : ℝ) ≤ v + 1 := by linarith
  have hcv : 0 ≤ cv v := by unfold cv; have := Real.exp_pos (-(v / 2)); positivity
  have i1 : IntegrableOn (fun u => cv v * (2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4)
      + 12 * Real.exp (u / 2) / (v + 1) ^ 2)) (Icc 0 (v + 1)) :=
    (Continuous.integrableOn_Icc (by fun_prop))
  simp only [Mg]
  rw [integral_add (i1.integrable_indicator measurableSet_Icc)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_exp_half]
  simp only [Measure.real, Real.volume_Icc, sub_zero, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith)]
  unfold εv
  have hv0 : 0 < v := by linarith
  have h1 : (v + δ - v) * (Real.exp (1 / 2) * (3 * c / (δ * v) + c / v)) ≤ 4 * c * Real.exp (1 / 2) / v := by
    rw [show v + δ - v = δ by ring]
    have : δ * (3 * c / (δ * v) + c / v) = 3 * c / v + δ * c / v := by field_simp
    have h2 : δ * c / v ≤ c / v := by
      rw [div_le_div_iff_of_pos_right hv0]; nlinarith
    calc δ * (Real.exp (1 / 2) * (3 * c / (δ * v) + c / v))
        = Real.exp (1 / 2) * (3 * c / v + δ * c / v) := by rw [← this]; ring
      _ ≤ Real.exp (1 / 2) * (3 * c / v + c / v) := by gcongr
      _ = 4 * c * Real.exp (1 / 2) / v := by ring
  have h3 : cv v * ((v + 1) * (2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4)) +
      12 * (2 * (Real.exp ((v + 1) / 2) - 1)) / (v + 1) ^ 2) ≤
      cv v * ((2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4)) * (v + 1) +
        24 * Real.exp ((v + 1) / 2) / (v + 1) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hcv
    have : 12 * (2 * (Real.exp ((v + 1) / 2) - 1)) / (v + 1) ^ 2 ≤ 24 * Real.exp ((v + 1) / 2) / (v + 1) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  linarith

lemma tendsto_εv (C c : ℝ) : Tendsto (εv C c) atTop (𝓝 0) := by
  unfold εv cv
  -- each piece is a multiple of `v^k e^{−v/4}` or `1/v`
  have hA : Tendsto (fun v : ℝ => v * Real.exp (-(v / 2)) * ((2 * C * Real.exp (1 / 2)) * (v + 1)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
    have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
    have := (h.const_mul (4 * (2 * C * Real.exp (1 / 2)))).add (h'.const_mul (2 * (2 * C * Real.exp (1 / 2))))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun v => ?_
    simp only [Function.comp, id]; ring
  have hB : Tendsto (fun v : ℝ => v * Real.exp (-(v / 2)) * (3 * Real.exp ((v + 1) / 4) * (v + 1)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.atTop_div_const
      (by norm_num : (0 : ℝ) < 4))
    have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const
      (by norm_num : (0 : ℝ) < 4))
    have := (h.const_mul (16 * 3 * Real.exp (1 / 4))).add (h'.const_mul (4 * 3 * Real.exp (1 / 4)))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun v => ?_
    simp only [Function.comp, id]
    have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 4) = Real.exp (1 / 4) * Real.exp (-(v / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination (-(3 * v * (v + 1))) * e
  have hC' : Tendsto (fun v : ℝ => v * Real.exp (-(v / 2)) * (24 * Real.exp ((v + 1) / 2) / (v + 1) ^ 2))
      atTop (𝓝 0) := by
    have h : Tendsto (fun v : ℝ => 24 * Real.exp (1 / 2) * (v / (v + 1) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun v : ℝ => (v + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
      have h2 : Tendsto (fun v : ℝ => v / (v + 1) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ h1
        · filter_upwards [eventually_ge_atTop 0] with v hv; positivity
        · filter_upwards [eventually_ge_atTop 0] with v hv
          rw [div_le_iff₀ (by positivity), pow_two, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          linarith
      simpa using h2.const_mul (24 * Real.exp (1 / 2))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
      rw [← Real.exp_add]; ring_nf
    symm
    calc v * Real.exp (-(v / 2)) * (24 * Real.exp ((v + 1) / 2) / (v + 1) ^ 2)
        = 24 * (Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2)) * (v / (v + 1) ^ 2) := by ring
      _ = _ := by rw [e]
  have hD : Tendsto (fun v : ℝ => 4 * c * Real.exp (1 / 2) / v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have := ((hA.add hB).add hC').add hD
  simp only [add_zero] at this
  refine this.congr fun v => ?_
  ring

lemma Mg_nonneg (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hδ : 0 < δ) (hv : 2 ≤ v) (u : ℝ) :
    0 ≤ Mg C c δ v u := by
  have hcv : 0 ≤ cv v := by unfold cv; have := Real.exp_pos (-(v / 2)); positivity
  have hv0 : 0 < v := by linarith
  unfold Mg
  refine add_nonneg (indicator_nonneg (fun u _ => by positivity) _) (indicator_nonneg (fun u _ => by positivity) _)

/-- Pointwise: `(‖g_v‖ + ‖g_v′‖) e^{u/2} ≤ Mg`. -/
lemma pointwise_Mg {C c : ℝ} (hC : 1 ≤ C)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ C ∧ |deriv (deriv σ) u| ≤ C) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (u : ℝ) :
    ‖gC δ v u‖ * Real.exp (u / 2) + ‖deriv (gC δ v) u‖ * Real.exp (u / 2) ≤ Mg C c δ v u := by
  have hv0 : 0 < v := by linarith
  have hcv : 0 ≤ cv v := by unfold cv; have := Real.exp_pos (-(v / 2)); positivity
  have he := Real.exp_pos (u / 2)
  set y := (u - v) / δ with hy
  rw [deriv_gC hδ.ne' u, (hasDerivAt_g1 δ v hδ.ne' u).deriv, (hasDerivAt_g2 δ v hδ.ne' u).deriv]
  simp only [gC, Complex.norm_real, Real.norm_eq_abs]
  have hq0 := q_nonneg (δ := δ) (v := v) u
  have hq1 := q_le_one (δ := δ) (v := v) u
  by_cases hu : u ∈ Icc 0 (v + 1)
  · -- the `σ′, σ″` part
    have hw := σ'_σ''_weight C hC hσC (X := v + 1) (by linarith) hu
    have hmain : cv v * (|deriv σ u| + |deriv (deriv σ) u|) * Real.exp (u / 2) ≤
        cv v * (2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4) + 12 * Real.exp (u / 2) / (v + 1) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hcv
    unfold Mg
    rw [indicator_of_mem hu]
    by_cases huv : u ∈ Icc v (v + δ)
    · rw [indicator_of_mem huv]
      have hu2 : 2 / 5 < u := by linarith [huv.1]
      have hσ := σ_eq_inv hu2.le
      have hσ' := deriv_σ_of_gt hu2
      have hu0 : 0 < u := by linarith
      have hvu : v ≤ u := huv.1
      have hσ'b : |deriv σ u| ≤ 1 / v ^ 2 := by
        rw [hσ', abs_neg, abs_of_pos (by positivity), one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hvσ : |v * σ u - 1| ≤ δ / v := by
        rw [hσ, show v * u⁻¹ - 1 = -((u - v) / u) by field_simp; ring, abs_neg, abs_of_nonneg (by
          apply div_nonneg <;> linarith)]
        rw [div_le_div_iff₀ hu0 hv0]; nlinarith [huv.2]
      have hs1 := (hc y).1
      have hs2 := (hc y).2
      have heu : Real.exp (-(v / 2)) * Real.exp (u / 2) ≤ Real.exp (1 / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [huv.2])
      have hev := Real.exp_pos (-(v / 2))
      -- the four pieces
      have b1 : |g1 δ v u| ≤ cv v * |deriv σ u| := by
        simp only [g1, abs_mul, abs_neg, abs_of_nonneg hcv, abs_of_nonneg hq0]
        exact mul_le_of_le_one_right (mul_nonneg hcv (abs_nonneg _)) hq1
      have b2 : |-(cv v) * (deriv (deriv σ) u * q δ v u + deriv σ u * -(deriv sT y / δ))| ≤
          cv v * |deriv (deriv σ) u| + cv v * (1 / v ^ 2) * (c / δ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hcv]
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hcv).trans ?_
        rw [mul_add]
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg hq0]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hq1) hcv
        · rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hcv
          rw [abs_mul, abs_neg, abs_div, abs_of_pos hδ]
          exact mul_le_mul hσ'b (div_le_div_of_nonneg_right hs1 hδ.le) (by positivity) (by positivity)
      have b3 : |g2 δ v u| ≤ Real.exp (-(v / 2)) * (c / v) := by
        simp only [g2]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hev, abs_of_pos (inv_pos.mpr hδ)]
        calc Real.exp (-(v / 2)) * δ⁻¹ * |deriv sT y| * |v * σ u - 1|
            ≤ Real.exp (-(v / 2)) * δ⁻¹ * c * (δ / v) := by gcongr
          _ = Real.exp (-(v / 2)) * (c / v) := by field_simp
      have b4 : |Real.exp (-(v / 2)) * δ⁻¹ * (deriv (deriv sT) y / δ * (v * σ u - 1) +
          deriv sT y * (v * deriv σ u))| ≤ Real.exp (-(v / 2)) * (2 * c / (δ * v)) := by
        rw [abs_mul, abs_mul, abs_of_pos hev, abs_of_pos (inv_pos.mpr hδ)]
        have hA : |deriv (deriv sT) y / δ * (v * σ u - 1)| ≤ c / v := by
          rw [abs_mul, abs_div, abs_of_pos hδ]
          calc |deriv (deriv sT) y| / δ * |v * σ u - 1| ≤ c / δ * (δ / v) := by gcongr
            _ = c / v := by field_simp
        have hB : |deriv sT y * (v * deriv σ u)| ≤ c / v := by
          rw [abs_mul, abs_mul, abs_of_pos hv0]
          calc |deriv sT y| * (v * |deriv σ u|) ≤ c * (v * (1 / v ^ 2)) := by gcongr
            _ = c / v := by field_simp
        calc Real.exp (-(v / 2)) * δ⁻¹ * |deriv (deriv sT) y / δ * (v * σ u - 1) + deriv sT y * (v * deriv σ u)|
            ≤ Real.exp (-(v / 2)) * δ⁻¹ * (c / v + c / v) := by
              gcongr; exact (abs_add_le _ _).trans (add_le_add hA hB)
          _ = Real.exp (-(v / 2)) * (2 * c / (δ * v)) := by field_simp; ring
      have hcvv : cv v * (1 / v ^ 2) * (c / δ) * Real.exp (u / 2) ≤ Real.exp (1 / 2) * (c / (δ * v)) := by
        unfold cv
        calc v * Real.exp (-(v / 2)) * (1 / v ^ 2) * (c / δ) * Real.exp (u / 2)
            = (Real.exp (-(v / 2)) * Real.exp (u / 2)) * (c / (δ * v)) := by field_simp
          _ ≤ Real.exp (1 / 2) * (c / (δ * v)) := by gcongr
      have h3 : Real.exp (-(v / 2)) * (c / v) * Real.exp (u / 2) ≤ Real.exp (1 / 2) * (c / v) := by
        calc Real.exp (-(v / 2)) * (c / v) * Real.exp (u / 2)
            = (Real.exp (-(v / 2)) * Real.exp (u / 2)) * (c / v) := by ring
          _ ≤ Real.exp (1 / 2) * (c / v) := by gcongr
      have h4 : Real.exp (-(v / 2)) * (2 * c / (δ * v)) * Real.exp (u / 2) ≤
          Real.exp (1 / 2) * (2 * c / (δ * v)) := by
        calc Real.exp (-(v / 2)) * (2 * c / (δ * v)) * Real.exp (u / 2)
            = (Real.exp (-(v / 2)) * Real.exp (u / 2)) * (2 * c / (δ * v)) := by ring
          _ ≤ Real.exp (1 / 2) * (2 * c / (δ * v)) := by gcongr
      have hsum1 : |g1 δ v u + g2 δ v u| ≤ cv v * |deriv σ u| + Real.exp (-(v / 2)) * (c / v) :=
        (abs_add_le _ _).trans (add_le_add b1 b3)
      have hsum2 := (abs_add_le
        (-(cv v) * (deriv (deriv σ) u * q δ v u + deriv σ u * -(deriv sT y / δ)))
        (Real.exp (-(v / 2)) * δ⁻¹ * (deriv (deriv sT) y / δ * (v * σ u - 1) +
          deriv sT y * (v * deriv σ u)))).trans (add_le_add b2 b4)
      have e3 : Real.exp (1 / 2) * (3 * c / (δ * v) + c / v) =
          Real.exp (1 / 2) * (c / v) + Real.exp (1 / 2) * (2 * c / (δ * v)) +
            Real.exp (1 / 2) * (c / (δ * v)) := by ring
      rw [e3]
      have A1 := mul_le_mul_of_nonneg_right hsum1 he.le
      have A2 := mul_le_mul_of_nonneg_right hsum2 he.le
      simp only [add_mul] at A1 A2
      have hm2 : cv v * |deriv σ u| * Real.exp (u / 2) + cv v * |deriv (deriv σ) u| * Real.exp (u / 2) ≤
          cv v * (2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4) + 12 * Real.exp (u / 2) / (v + 1) ^ 2) := by
        linarith [hmain]
      linarith
    · rw [indicator_of_notMem huv, add_zero]
      have hz1 : deriv sT y = 0 := s1_comp_eq_zero hδ huv
      have hz2 : deriv (deriv sT) y = 0 := s2_comp_eq_zero hδ huv
      have hg2 : g2 δ v u = 0 := g2_eq_zero hδ huv
      rw [hg2, hz1, hz2]
      simp only [add_zero, zero_div, neg_zero, mul_zero, zero_mul, abs_zero]
      have b1 : |g1 δ v u| ≤ cv v * |deriv σ u| := by
        simp only [g1, abs_mul, abs_neg, abs_of_nonneg hcv, abs_of_nonneg hq0]
        exact mul_le_of_le_one_right (mul_nonneg hcv (abs_nonneg _)) hq1
      have b2 : |-(cv v) * (deriv (deriv σ) u * q δ v u)| ≤ cv v * |deriv (deriv σ) u| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hcv, abs_mul, abs_of_nonneg hq0]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hq1) hcv
      have A1 := mul_le_mul_of_nonneg_right b1 he.le
      have A2 := mul_le_mul_of_nonneg_right b2 he.le
      have hm2 : cv v * |deriv σ u| * Real.exp (u / 2) + cv v * |deriv (deriv σ) u| * Real.exp (u / 2) ≤
          cv v * (2 * C * Real.exp (1 / 2) + 3 * Real.exp ((v + 1) / 4) + 12 * Real.exp (u / 2) / (v + 1) ^ 2) := by
        linarith [hmain]
      linarith
  · -- outside `[0, v + 1]` everything vanishes
    have huv : u ∉ Icc v (v + δ) := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
    have hz1 : deriv sT y = 0 := s1_comp_eq_zero hδ huv
    have hz2 : deriv (deriv sT) y = 0 := s2_comp_eq_zero hδ huv
    have hg1 : g1 δ v u = 0 := g1_eq_zero hδ fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
    have hg2 : g2 δ v u = 0 := g2_eq_zero hδ huv
    have hσ'' : deriv (deriv σ) u * q δ v u = 0 := by
      rcases not_and_or.mp hu with h | h
      · rw [deriv_deriv_σ_of_lt (by linarith), zero_mul]
      · rw [q_eq_zero hδ (by linarith), mul_zero]
    rw [hg1, hg2, hz1, hz2, hσ'']
    simp only [add_zero, zero_div, neg_zero, mul_zero, zero_mul, abs_zero]
    exact Mg_nonneg C c (by linarith) (by linarith) hδ hv u

/-- **The error bound**, uniform in `δ`. -/
lemma norm_g_le {C c : ℝ} (hC : 1 ≤ C)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ C ∧ |deriv (deriv σ) u| ≤ C) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) (γ : ℝ) :
    ‖Zeta23.paperFT (gC δ v) ((γ : ℂ) - I / 2)‖ * (1 + |γ|) ≤ εv C c v := by
  have hs := hasCompactSupport_gC hδ hδ1 hv
  have hcd : ContDiff ℝ 1 (gC δ v) := contDiff_gC.of_le (by norm_num)
  refine (norm_paperFT_shift_mul_le hcd hs γ).trans ?_
  have i0 : Integrable fun u => ‖gC δ v u‖ * Real.exp (u / 2) :=
    (hcd.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hs.norm.mul_right
  have i1 : Integrable fun u => ‖deriv (gC δ v) u‖ * Real.exp (u / 2) :=
    ((hcd.continuous_deriv le_rfl).norm.mul (by fun_prop)).integrable_of_hasCompactSupport
      hs.deriv.norm.mul_right
  have hM : Integrable (Mg C c δ v) := by
    unfold Mg
    refine Integrable.add ?_ ?_
    · exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
    · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  rw [← integral_add i0 i1]
  refine (integral_mono (i0.add i1) hM fun u => ?_).trans
    (integral_Mg C c (by linarith) (by linarith) hδ hδ1 hv)
  exact pointwise_Mg hC hσC hc1 hc hδ hδ1 hv u

/-! ### The kernel `K_δ` -/

lemma integral_s1 : ∫ y, deriv sT y = 1 := by
  have hs : ∀ y ∉ Icc (0 : ℝ) 1, deriv sT y = 0 := fun y hy => s1_eq_zero hy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => sT_differentiable x)
      (s1_contDiff.continuous.intervalIntegrable _ _)]
  rw [Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.zero_of_nonpos le_rfl]
  ring

lemma integral_s1_comp (hδ : 0 < δ) : ∫ x, δ⁻¹ * deriv sT (x / δ) = 1 := by
  rw [integral_const_mul, Measure.integral_comp_div (fun y => deriv sT y) δ, integral_s1,
    abs_of_pos hδ, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']

lemma integrable_K (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Integrable (K δ) :=
  contDiff_K.continuous.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => K_support hδ hδ1 x
      (by simpa [KC] using hx))

lemma one_le_integral_K (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ ∫ x, K δ x := by
  rw [← integral_s1_comp hδ]
  have hi : Integrable fun x => δ⁻¹ * deriv sT (x / δ) := by
    have := (s1_comp_contDiff δ 0).continuous
    simp only [sub_zero] at this
    refine (continuous_const.mul this).integrable_of_hasCompactSupport
      (Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => ?_)
    by_contra h
    apply hx
    have : x ∉ Icc 0 δ := fun hm => h (by rw [abs_of_nonneg hm.1]; linarith [hm.2])
    have h0 := s1_comp_eq_zero (v := 0) hδ (u := x) (by simpa using this)
    simp only [sub_zero] at h0
    simp [h0]
  refine integral_mono hi (integrable_K hδ hδ1) fun x => ?_
  by_cases hx : x ∈ Icc 0 δ
  · unfold K
    have h1 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith [hx.1])
    have h0 : 0 ≤ δ⁻¹ * deriv sT (x / δ) := by have := s1_nonneg (x / δ); positivity
    nlinarith
  · have h0 := s1_comp_eq_zero (v := 0) hδ (u := x) (by simpa using hx)
    simp only [sub_zero] at h0
    simp [K, h0]

lemma integral_K_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∫ x, K δ x ≤ Real.exp (1 / 2) := by
  have hi : Integrable fun x => δ⁻¹ * deriv sT (x / δ) * Real.exp (1 / 2) := by
    have := (s1_comp_contDiff δ 0).continuous
    simp only [sub_zero] at this
    refine ((continuous_const.mul this).mul continuous_const).integrable_of_hasCompactSupport
      (Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => ?_)
    by_contra h
    apply hx
    have : x ∉ Icc 0 δ := fun hm => h (by rw [abs_of_nonneg hm.1]; linarith [hm.2])
    have h0 := s1_comp_eq_zero (v := 0) hδ (u := x) (by simpa using this)
    simp only [sub_zero] at h0
    simp [h0]
  calc ∫ x, K δ x ≤ ∫ x, δ⁻¹ * deriv sT (x / δ) * Real.exp (1 / 2) := by
        refine integral_mono (integrable_K hδ hδ1) hi fun x => ?_
        by_cases hx : x ∈ Icc 0 δ
        · unfold K
          have h1 : Real.exp (x / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hx.2])
          have h0 : 0 ≤ δ⁻¹ * deriv sT (x / δ) := by have := s1_nonneg (x / δ); positivity
          exact mul_le_mul_of_nonneg_left h1 h0
        · have h0 := s1_comp_eq_zero (v := 0) hδ (u := x) (by simpa using hx)
          simp only [sub_zero] at h0
          simp [K, h0]
    _ = Real.exp (1 / 2) := by rw [integral_mul_const, integral_s1_comp hδ, one_mul]

/-- `‖K̂(γ)‖ γ² ≤ C_K`. -/
lemma exists_Khat_bound (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ CK : ℝ, ∀ γ : ℝ, ‖Khat δ γ‖ * γ ^ 2 ≤ CK := by
  refine ⟨∫ u, ‖deriv (deriv (KC δ)) u‖, fun γ => ?_⟩
  have h := Zeta23.norm_paperFT_mul_sq_le contDiff_KC (K_support hδ hδ1) (γ : ℂ)
  simpa [Khat] using h

lemma norm_Khat_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) : ‖Khat δ γ‖ ≤ Real.exp (1 / 2) := by
  rw [Khat, Zeta23.paperFT_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_of_eq_of_le ?_ (integral_K_le hδ hδ1)
  congr 1; ext x
  rw [norm_mul, Zeta23.norm_cexp_I_mul]
  simp [KC, abs_of_nonneg (K_nonneg hδ x)]

/-- `Re(K̂(γ) e^{iγw} (1/2 − iγ)) = ∫ K(x) (cos(γ(x+w))/2 + γ sin(γ(x+w))) dx`. -/
lemma re_Khat_mul (hδ : 0 < δ) (hδ1 : δ ≤ 1) (γ w : ℝ) :
    (Khat δ γ * cexp (I * γ * w) * ((1 / 2 : ℂ) - I * γ)).re =
      ∫ x, K δ x * (Real.cos (γ * (x + w)) / 2 + γ * Real.sin (γ * (x + w))) := by
  have hint : Integrable fun x : ℝ => KC δ x * (cexp (I * γ * x) * cexp (I * γ * w) * ((1 / 2 : ℂ) - I * γ)) := by
    refine (contDiff_KC.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport ?_
    exact (Zeta23.hasCompactSupport_of_support_subset_abs (K_support hδ hδ1)).mul_right
  rw [Khat, Zeta23.paperFT_def, ← Zeta23.EF.cintegral_mul_const, ← Zeta23.EF.cintegral_mul_const]
  rw [show (fun u : ℝ => KC δ u * cexp (I * γ * u) * cexp (I * γ * w) * ((1 / 2 : ℂ) - I * γ)) =
    fun x => KC δ x * (cexp (I * γ * x) * cexp (I * γ * w) * ((1 / 2 : ℂ) - I * γ)) by ext; ring]
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  congr 1; ext x
  rw [← Complex.exp_add, show I * γ * x + I * γ * w = ((γ * (x + w) : ℝ) : ℂ) * I by push_cast; ring]
  simp only [KC, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  left; ring

/-- **Main-term sign.** For `|γ| ≤ T`, `δ ≤ 1/(2T)` and `w = −1/T`:
`Re(K̂(γ) e^{iγw} (1/2 − iγ)) ≤ e^{1/2}/2 − γ²/(πT)`. -/
lemma re_Khat_mul_le {T : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T))
    {γ : ℝ} (hγ : |γ| ≤ T) :
    (Khat δ γ * cexp (I * γ * ((-(1 / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re ≤
      Real.exp (1 / 2) / 2 - γ ^ 2 / (π * T) := by
  rw [re_Khat_mul hδ hδ1]
  have hb : ∀ x, K δ x * (Real.cos (γ * (x + -(1 / T))) / 2 + γ * Real.sin (γ * (x + -(1 / T)))) ≤
      K δ x * (1 / 2) - K δ x * (γ ^ 2 / (π * T)) := by
    intro x
    by_cases hx : x ∈ Icc 0 δ
    · have hK := K_nonneg hδ x
      have hc : Real.cos (γ * (x + -(1 / T))) / 2 ≤ 1 / 2 := by linarith [Real.cos_le_one (γ * (x + -(1 / T)))]
      -- `γ sin(γ(x − 1/T)) ≤ −γ²/(πT)`
      have ha : 1 / (2 * T) ≤ 1 / T - x := by
        have : 1 / (2 * T) + 1 / (2 * T) = 1 / T := by field_simp; ring
        linarith [hx.2]
      have ha' : 1 / T - x ≤ 1 / T := by linarith [hx.1]
      set a := 1 / T - x with ha_def
      have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
      have hga : |γ| * a ≤ 1 := by
        calc |γ| * a ≤ T * (1 / T) := mul_le_mul hγ ha' hapos.le hT.le
          _ = 1 := by field_simp
      have hs : 2 / π * (|γ| * a) ≤ Real.sin (|γ| * a) :=
        Real.mul_le_sin (by positivity) (by linarith [Real.pi_gt_three])
      have hsin : γ * Real.sin (γ * (x + -(1 / T))) = -(|γ| * Real.sin (|γ| * a)) := by
        rw [show x + -(1 / T) = -a by rw [ha_def]; ring]
        rcases le_or_gt 0 γ with h | h
        · rw [abs_of_nonneg h, mul_neg, Real.sin_neg]; ring
        · rw [abs_of_neg h, show γ * -a = -γ * a by ring]; ring
      have hlow : γ ^ 2 / (π * T) ≤ |γ| * Real.sin (|γ| * a) := by
        have h1 : γ ^ 2 / (π * T) ≤ |γ| * (2 / π * (|γ| * a)) := by
          rw [div_le_iff₀ (by positivity)]
          have : |γ| * (2 / π * (|γ| * a)) * (π * T) = 2 * γ ^ 2 * (a * T) := by
            rw [← sq_abs γ]; field_simp
          rw [this]
          have : 1 / 2 ≤ a * T := by
            have := mul_le_mul_of_nonneg_right ha hT.le
            rwa [show 1 / (2 * T) * T = 1 / 2 by field_simp] at this
          nlinarith [sq_nonneg γ]
        exact h1.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg γ))
      rw [hsin]
      nlinarith
    · have h0 : K δ x = 0 := K_eq_zero hδ hx
      simp [h0]
  have hi1 : Integrable fun x => K δ x * (Real.cos (γ * (x + -(1 / T))) / 2 + γ * Real.sin (γ * (x + -(1 / T)))) :=
    (contDiff_K.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      ((Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => K_support hδ hδ1 x
        (by simpa [KC] using hx)).mul_right)
  have hi2 : Integrable fun x => K δ x * (1 / 2) - K δ x * (γ ^ 2 / (π * T)) :=
    ((integrable_K hδ hδ1).mul_const _).sub ((integrable_K hδ hδ1).mul_const _)
  refine (integral_mono hi1 hi2 hb).trans ?_
  rw [integral_sub ((integrable_K hδ hδ1).mul_const _) ((integrable_K hδ hδ1).mul_const _),
    integral_mul_const, integral_mul_const]
  have h1 := one_le_integral_K hδ hδ1
  have h2 := integral_K_le hδ hδ1
  have hg : 0 ≤ γ ^ 2 / (π * T) := by positivity
  nlinarith

end LeanClassics.PiLiTest
