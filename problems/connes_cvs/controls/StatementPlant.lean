import ConnesCvS

/-! PLANTED CONTROL: each theorem reuses a real proof with one hypothesis dropped and MUST fail to
elaborate. `controls/statement_plant.sh` checks that lean reports an error inside each planted theorem
(compared as a set of theorem names) and none outside them. -/

open Complex Filter Topology ConnesCvS

namespace StatementPlant

/-- Hurwitz reduction with `c ≠ 0` dropped (false: `c = 0` makes the limit `0`). -/
theorem noNonzeroConstant {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {c : ℂ}
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i))
    (hreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_real_rooted (by assumption) hF hreal hconv

/-- Hurwitz reduction with the real-zeros hypothesis on the approximants dropped. -/
theorem noRealZeros {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i))
    (hconv : TendstoLocallyUniformly F (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_real_rooted hc hF (by assumption) hconv

/-- CvS reduction with the ground-state hypothesis dropped. -/
theorem noGroundState (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ)
    (hs : ∀ᶠ i in l, s i ≠ 0) (hr : ∀ᶠ i in l, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r (by assumption) hs hr hc hconv

/-- CvS reduction with `s_i ≠ 0` dropped (false: `s_i = 0` gives `F_i ≡ 0`). -/
theorem noScaleNonzero (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ)
    (hground : ∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i))
    (hr : ∀ᶠ i in l, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r hground (by assumption) hr hc hconv

/-- CvS reduction with `r_i ≠ 0` dropped (false: `r_i = 0` makes `F_i` an exponential). -/
theorem noRescaleNonzero (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ)
    (hground : ∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i))
    (hs : ∀ᶠ i in l, s i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r hground hs (by assumption) hc hconv

/-- Headline with the CvS Theorem 5.6 hypothesis dropped. -/
theorem noCvSTheorem (hconv : CvSConvergence) : RiemannHypothesis :=
  riemannHypothesis_of_cvsTheorem56_of_convergence (by assumption) hconv

end StatementPlant
