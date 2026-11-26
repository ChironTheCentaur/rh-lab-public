import LeanClassics.BagchiReduction

/-!
# Bagchi's limit theorem for `ζ` (the `N → ∞` step)

`limit_zeta`: let `K` be a compact set in the strip `1/2 < Re s < 1` and `Φ : C(K, ℂ) → ℂ` bounded and
uniformly continuous (sup norm). Then the finite-`N` limits
`a_N = ∫ Φ(D_N(·, x)|_K) dHaar(x)` (`WeylDirichlet.limit_D`, torus of the primes `≤ N`) converge to
some `L`, and the time averages of `Φ` along the vertical shifts of `ζ` converge to the same `L`:

  `(1/T) ∫₀ᵀ Φ(ζ(· + iτ)|_K) dτ → L = lim_N a_N`.

By the portmanteau theorem (bounded uniformly continuous test functions suffice; NOT proved here),
this is the weak convergence of the law of `τ ↦ ζ(· + iτ)|_K`, `τ` uniform on `[0, T]`, to the limit of
the laws of the random Dirichlet polynomials `D_N(·, x)|_K`: Bagchi's limit theorem (1981), with the
limit law described as the limit of the finite-`N` laws rather than as the law of the random Euler
product on the infinite torus (that identification is not done here).

Proof: with `η` the modulus of uniform continuity for `δ/2`, `approx_in_measure` (Bohr–Bagchi in
measure) gives, for all large `N` and then all large `T`, `|ζ − D_N| < η` on `K + iτ` outside a set of
`τ ∈ [0, T]` of measure `≤ ε T`; there `|Φ(ζ_τ) − Φ(D_{N,τ})| ≤ 2M`. So the two time averages differ
by `≤ δ/2 + 2Mε ≤ δ`. With `limit_D`, every large `N` has `|Z(T) − a_N| ≤ 2δ` for all large `T`; this
makes `a_N` Cauchy (no random analysis needed) and then `Z(T) → lim a_N`.
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.BagchiLimit

open LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.BohrMean
  LeanClassics.BagchiReduction

lemma continuous_zeta_shift {K : Set ℂ} (hK : ∀ s ∈ K, s.re < 1) :
    Continuous fun p : ℝ × K => riemannZeta ((p.2 : ℂ) + p.1 * I) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hne : ((p.2 : ℂ) + p.1 * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [hK p.2 p.2.2]
  have hz := (differentiableAt_riemannZeta hne).continuousAt
  have hin : Continuous fun p : ℝ × K => (p.2 : ℂ) + p.1 * I := by fun_prop
  exact ContinuousAt.comp (f := fun p : ℝ × K => (p.2 : ℂ) + p.1 * I) hz hin.continuousAt

/-- The vertical shift `ζ(· + iτ)|_K` as an element of `C(K, ℂ)`. -/
def zshift {K : Set ℂ} (hK : ∀ s ∈ K, s.re < 1) (τ : ℝ) : C(K, ℂ) :=
  (ContinuousMap.curry ⟨fun p : ℝ × K => riemannZeta ((p.2 : ℂ) + p.1 * I),
    continuous_zeta_shift hK⟩) τ

lemma zshift_apply {K : Set ℂ} (hK : ∀ s ∈ K, s.re < 1) (τ : ℝ) (s : K) :
    zshift hK τ s = riemannZeta ((s : ℂ) + τ * I) := rfl

lemma continuous_zshift {K : Set ℂ} (hK : ∀ s ∈ K, s.re < 1) : Continuous (zshift hK) :=
  (ContinuousMap.curry _).continuous

section

variable {K : Set ℂ} [CompactSpace K] (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1})

omit [CompactSpace K] in
include hKs in
lemma re_lt_one : ∀ s ∈ K, s.re < 1 := fun _ hs => (hKs hs).2

/-- The time average of `Φ` along the shifts of `ζ`. -/
def Z (Φ : C(K, ℂ) → ℂ) (T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (zshift (re_lt_one hKs) τ)

/-- The time average of `Φ` along the shifts of `D_N`. -/
def A (Φ : C(K, ℂ) → ℂ) (N : ℕ) (T : ℝ) : ℂ := (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (shift N K τ)

/-- The finite-`N` limit `∫ Φ(D_N(·, x)|_K) dHaar(x)`. -/
def a (Φ : C(K, ℂ) → ℂ) (N : ℕ) : ℂ := ∫ x, Φ (DT N K x) ∂haarTorus (primesLe N)

include hKs in
/-- **ζ against `D_N`**: for all large `N` and then all large `T`, the two time averages are
within `δ`. -/
theorem norm_Z_sub_A_le {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) {M : ℝ}
    (hM : ∀ g, ‖Φ g‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ‖Z hKs Φ T - A Φ N T‖ ≤ δ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨η, hη, hηΦ⟩ := Metric.uniformContinuous_iff.mp hΦ (δ / 2) (by positivity)
  set ε := δ / (4 * M + 4) with hε
  have hε0 : 0 < ε := by positivity
  have hεM : 2 * M * ε ≤ δ / 2 := by
    rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  filter_upwards [approx_in_measure hK hKs hη hε0] with N hN
  filter_upwards [hN, eventually_gt_atTop (0 : ℝ)] with T hT hT0
  set hK1 := re_lt_one hKs
  set g : ℝ → ℂ := fun τ => Φ (zshift hK1 τ) - Φ (shift N K τ) with hg
  have hgc : Continuous g :=
    (hΦ.continuous.comp (continuous_zshift hK1)).sub (hΦ.continuous.comp (continuous_shift N K))
  set bad := {τ : ℝ | η ≤ ‖zshift hK1 τ - shift N K τ‖} with hbad
  have hbadm : MeasurableSet bad :=
    (isClosed_le continuous_const ((continuous_zshift hK1).sub (continuous_shift N K)).norm).measurableSet
  -- pointwise bound
  have hpt : ∀ τ, ‖g τ‖ ≤ δ / 2 + bad.indicator (fun _ => 2 * M) τ := by
    intro τ
    by_cases hτ : τ ∈ bad
    · rw [indicator_of_mem hτ]
      have := norm_sub_le (Φ (zshift hK1 τ)) (Φ (shift N K τ))
      linarith [hM (zshift hK1 τ), hM (shift N K τ)]
    · rw [indicator_of_notMem hτ, add_zero]
      have h1 : dist (zshift hK1 τ) (shift N K τ) < η := by
        rw [dist_eq_norm]; exact not_le.mp hτ
      have := hηΦ h1
      rw [dist_eq_norm] at this
      exact this.le
  -- the bad set has small measure
  have hsub : bad ∩ Ioc 0 T ⊆ {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K,
      η ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} := by
    rintro τ ⟨hτb, hτI⟩
    refine ⟨Ioc_subset_Icc_self hτI, ?_⟩
    by_contra hcon
    push Not at hcon
    have hlt : ‖zshift hK1 τ - shift N K τ‖ < η := by
      rw [ContinuousMap.norm_lt_iff _ hη]
      intro s
      have := hcon s s.2
      simpa [zshift_apply, shift] using this
    exact absurd hτb (not_le.mpr hlt)
  have hmeas : volume.real (bad ∩ Ioc 0 T) ≤ ε * T := by
    have h1 := (measure_mono hsub).trans hT
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  -- integrate
  have hint : ‖∫ τ in (0 : ℝ)..T, g τ‖ ≤ δ * T := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT0.le).trans ?_
    rw [intervalIntegral.integral_of_le hT0.le]
    have hi2 : IntegrableOn (fun τ => δ / 2 + bad.indicator (fun _ => 2 * M) τ) (Ioc 0 T) := by
      refine (integrableOn_const (by simp)).add ?_
      exact (integrableOn_const (by simp)).indicator hbadm
    calc ∫ τ in Ioc 0 T, ‖g τ‖
        ≤ ∫ τ in Ioc 0 T, (δ / 2 + bad.indicator (fun _ => 2 * M) τ) :=
          setIntegral_mono hgc.norm.integrableOn_Ioc hi2 hpt
      _ = δ / 2 * T + 2 * M * volume.real (bad ∩ Ioc 0 T) := by
          have hc1 : Integrable (fun _ : ℝ => δ / 2) (volume.restrict (Ioc 0 T)) :=
            integrableOn_const (by simp)
          have hc2 : Integrable (bad.indicator fun _ : ℝ => 2 * M) (volume.restrict (Ioc 0 T)) :=
            (integrableOn_const (by simp)).indicator hbadm
          rw [integral_add hc1 hc2, setIntegral_const, setIntegral_indicator hbadm, setIntegral_const,
            Real.volume_real_Ioc_of_le hT0.le, smul_eq_mul, smul_eq_mul, Set.inter_comm]
          ring
      _ ≤ δ / 2 * T + 2 * M * (ε * T) := by gcongr
      _ ≤ δ * T := by nlinarith
  have e : Z hKs Φ T - A Φ N T = (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, g τ := by
    rw [Z, A, ← mul_sub, intervalIntegral.integral_sub]
    · exact ((hΦ.continuous.comp (continuous_zshift hK1)).intervalIntegrable _ _)
    · exact ((hΦ.continuous.comp (continuous_shift N K)).intervalIntegrable _ _)
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  rw [inv_mul_le_iff₀ hT0]
  linarith

include hKs in
theorem eventually_norm_Z_sub_a_le {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) {M : ℝ}
    (hM : ∀ g, ‖Φ g‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ‖Z hKs Φ T - a Φ N‖ ≤ 2 * δ := by
  filter_upwards [norm_Z_sub_A_le hKs hΦ hM hδ] with N hN
  have hl := limit_D N K Φ hΦ.continuous
  have hl' : ∀ᶠ T : ℝ in atTop, ‖A Φ N T - a Φ N‖ < δ := by
    have := (Metric.tendsto_nhds.mp hl) δ hδ
    simpa [dist_eq_norm, A, a] using this
  filter_upwards [hN, hl'] with T h1 h2
  calc ‖Z hKs Φ T - a Φ N‖ = ‖(Z hKs Φ T - A Φ N T) + (A Φ N T - a Φ N)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Z hKs Φ T - A Φ N T‖ + ‖A Φ N T - a Φ N‖ := norm_add_le _ _
    _ ≤ 2 * δ := by linarith

include hKs in
/-- **Bagchi's limit theorem** (unconditional): for `K` compact in `1/2 < Re s < 1` and `Φ` bounded and
uniformly continuous on `C(K, ℂ)`, the finite-`N` limits `a_N = ∫ Φ(D_N(·, x)|_K) dHaar(x)` converge
to some `L`, and `(1/T) ∫₀ᵀ Φ(ζ(· + iτ)|_K) dτ → L`. -/
theorem limit_zeta {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) (hb : ∃ M, ∀ g, ‖Φ g‖ ≤ M) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∫ x, Φ (DT N K x) ∂haarTorus (primesLe N)) atTop (𝓝 L) ∧
      Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (zshift (re_lt_one hKs) τ)) atTop
        (𝓝 L) := by
  obtain ⟨M, hM⟩ := hb
  have hcauchy : CauchySeq (a Φ) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (eventually_norm_Z_sub_a_le hKs hΦ hM (show 0 < ε / 5 by positivity))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨T, h1, h2⟩ := ((hN₀ n hn).and (hN₀ N₀ le_rfl)).exists
    rw [dist_eq_norm]
    calc ‖a Φ n - a Φ N₀‖ = ‖(Z hKs Φ T - a Φ N₀) - (Z hKs Φ T - a Φ n)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖Z hKs Φ T - a Φ N₀‖ + ‖Z hKs Φ T - a Φ n‖ := norm_sub_le _ _
      _ < ε := by linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hN := eventually_norm_Z_sub_a_le hKs hΦ hM (show 0 < ε / 5 by positivity)
  have hL' := (Metric.tendsto_nhds.mp hL) (ε / 5) (by positivity)
  obtain ⟨N, h1, h2⟩ := (hN.and hL').exists
  filter_upwards [h1] with T hT
  rw [dist_eq_norm] at h2 ⊢
  calc ‖Z hKs Φ T - L‖ = ‖(Z hKs Φ T - a Φ N) + (a Φ N - L)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Z hKs Φ T - a Φ N‖ + ‖a Φ N - L‖ := norm_add_le _ _
    _ < ε := by linarith

end

end LeanClassics.BagchiLimit
