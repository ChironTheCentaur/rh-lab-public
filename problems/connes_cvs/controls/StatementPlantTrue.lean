import ConnesCvS

/-! SELF-PLANT: the planted statements with the dropped hypothesis restored, same proof terms. MUST compile. -/

open Complex Filter Topology ConnesCvS

namespace StatementPlant

/-- Hurwitz reduction (true form). -/
theorem noNonzeroConstant {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i))
    (hreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_real_rooted (by assumption) hF hreal hconv

/-- Hurwitz reduction (true form). -/
theorem noRealZeros {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i)) (hreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_real_rooted hc hF (by assumption) hconv

/-- CvS reduction (true form). -/
theorem noGroundState (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ) (hground : ∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i))
    (hs : ∀ᶠ i in l, s i ≠ 0) (hr : ∀ᶠ i in l, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r (by assumption) hs hr hc hconv

/-- CvS reduction (true form). -/
theorem noScaleNonzero (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ)
    (hground : ∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i)) (hs : ∀ᶠ i in l, s i ≠ 0)
    (hr : ∀ᶠ i in l, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r hground (by assumption) hr hc hconv

/-- CvS reduction (true form). -/
theorem noRescaleNonzero (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ)
    (hground : ∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i))
    (hs : ∀ᶠ i in l, s i ≠ 0) (hr : ∀ᶠ i in l, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r hground hs (by assumption) hc hconv

/-- Headline (true form). -/
theorem noCvSTheorem (hCvS : CvSTheorem56) (hconv : CvSConvergence) : RiemannHypothesis :=
  riemannHypothesis_of_cvsTheorem56_of_convergence (by assumption) hconv

end StatementPlant
