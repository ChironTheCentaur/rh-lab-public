import LeanClassics.BagchiReduction
-- Control for BagchiReduction: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_bagchi_reduction.sh); the positive controls after it MUST NOT.
open Filter Set MeasureTheory Complex LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.BagchiReduction LeanClassics.BagchiRecurrence

-- 1. universality on a compact set touching the critical line (outside the hypothesis 1/2 < Re s)
example (f : ℂ → ℂ) (hsupp : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c ≤ haarTorus (primesLe N) {x | ∀ s : ({1 / 2} : Set ℂ), ‖DT N {1 / 2} x s - f s‖ ≤ ε}) : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s ∈ ({1 / 2} : Set ℂ), ‖riemannZeta (s + τ * I) - f s‖ < ε} := universal_of_support isCompact_singleton (by intro s hs; simp at hs; subst hs; norm_num) (continuousOn_singleton f _) hsupp
-- 2. strong recurrence from the support hypothesis on a strip left of the critical line (b = 0)
example (h : ZetaSupport 0) : StronglyRecurrent 0 := stronglyRecurrent_of_zetaSupport (by norm_num) h
-- 3. the fixed-N lower density with constant c instead of c/4 (not what is proved)
example {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (N : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hsupp : ENNReal.ofReal c ≤ haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - F s‖ ≤ δ / 2}) : ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s : K, ‖LeanClassics.BohrMean.D N ((s : ℂ) + τ * I) - F s‖ < δ} := lower_density_D F N hδ hc hsupp
-- 4. the cut-off bounded by the indicator of the δ/2-ball (false: φ = 1/2 at distance δ/2)
example {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) {δ : ℝ} (hδ : 0 < δ) (g : C(K, ℂ)) : φ F δ g ≤ {g : C(K, ℂ) | ‖g - F‖ < δ / 2}.indicator 1 g := φ_le_indicator F hδ g
-- 5. the fixed-N lower density with δ = 0 (false: the condition ‖·‖ < 0 is empty)
example {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (N : ℕ) {c : ℝ} (hc : 0 < c) (hsupp : ENNReal.ofReal c ≤ haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - F s‖ ≤ 0 / 2}) : ∀ᶠ T in atTop, ENNReal.ofReal (c / 4 * T) ≤ volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s : K, ‖LeanClassics.BohrMean.D N ((s : ℂ) + τ * I) - F s‖ < 0} := lower_density_D F N (by norm_num) hc hsupp

-- Positive controls: the true statements, retyped
example {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {f : ℂ → ℂ}
    (hf : ContinuousOn f K)
    (hsupp : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c ≤
      haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - f s‖ ≤ ε}) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s ∈ K, ‖riemannZeta (s + τ * I) - f s‖ < ε} :=
  universal_of_support hK hKs hf hsupp
example {b : ℝ} (hb : 1 / 2 ≤ b) (h : ZetaSupport b) : StronglyRecurrent b :=
  stronglyRecurrent_of_zetaSupport hb h
example (h : ZetaSupport (1 / 2)) : StronglyRecurrent (1 / 2) :=
  stronglyRecurrent_of_zetaSupport le_rfl h
example {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (N : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hsupp : ENNReal.ofReal c ≤ haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - F s‖ ≤ δ / 2}) :
    ∀ᶠ T in atTop, ENNReal.ofReal (c / 4 * T) ≤
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s : K, ‖LeanClassics.BohrMean.D N ((s : ℂ) + τ * I) - F s‖ < δ} :=
  lower_density_D F N hδ hc hsupp
