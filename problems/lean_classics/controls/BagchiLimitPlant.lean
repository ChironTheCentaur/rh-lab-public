import LeanClassics.BagchiLimit
-- Control for BagchiLimit (Bagchi's limit theorem for ζ): every line marked FAIL must fail (pinned in
-- controls/plant_bagchi_limit.sh); the positive controls after them must not.
open Filter Topology MeasureTheory LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.BagchiLimit

-- 1. without the strip hypothesis on K
example {K : Set ℂ} [CompactSpace K] (hK1 : ∀ s ∈ K, s.re < 1) {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) (hb : ∃ M, ∀ g, ‖Φ g‖ ≤ M) : ∃ L : ℂ, Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (zshift hK1 τ)) atTop (𝓝 L) := ⟨_, (limit_zeta hK1 hΦ hb).choose_spec.2⟩ -- FAIL
-- 2. without boundedness of Φ
example {K : Set ℂ} [CompactSpace K] (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) : ∃ L : ℂ, Tendsto (fun N : ℕ => ∫ x, Φ (DT N K x) ∂haarTorus (primesLe N)) atTop (𝓝 L) := (limit_zeta hKs hΦ).imp fun _ h => h.1 -- FAIL
-- 3. the limit claimed to be Φ(0)
example {K : Set ℂ} [CompactSpace K] (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) (hb : ∃ M, ∀ g, ‖Φ g‖ ≤ M) : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (zshift (re_lt_one hKs) τ)) atTop (𝓝 (Φ 0)) := (limit_zeta hKs hΦ hb).choose_spec.2 -- FAIL

-- Positive controls: the true statements, retyped
example {K : Set ℂ} [CompactSpace K] (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {Φ : C(K, ℂ) → ℂ} (hΦ : UniformContinuous Φ) (hb : ∃ M, ∀ g, ‖Φ g‖ ≤ M) : ∃ L : ℂ, Tendsto (fun N : ℕ => ∫ x, Φ (DT N K x) ∂haarTorus (primesLe N)) atTop (𝓝 L) ∧ Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (zshift (re_lt_one hKs) τ)) atTop (𝓝 L) := limit_zeta hKs hΦ hb
