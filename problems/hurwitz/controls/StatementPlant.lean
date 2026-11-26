import Hurwitz

/-! PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement (one hypothesis
dropped or the conclusion strengthened) and MUST fail to elaborate. `controls/statement_plant.sh`
checks that `lean` reports an error inside each planted theorem (as a set of theorem names) and
none outside them. -/

open Complex Metric Filter Topology Set Hurwitz

namespace StatementPlant

variable {ι : Type*} {l : Filter ι} {Ω : Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}

/-- Hurwitz without the identically-zero alternative. -/
theorem noDichotomy [l.NeBot] (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hne : ∀ᶠ i in l, ∀ z ∈ Ω, F i z ≠ 0) :
    ∀ z ∈ Ω, g z ≠ 0 :=
  hurwitz hΩ hconn hF hconv hne

/-- Zeros attract, with `g` not identically zero dropped. -/
theorem zerosAttractWithoutNonconst [l.NeBot] (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 :=
  eventually_exists_zero hΩ hconn hF hconv (by assumption) hz₀ hgz₀ hε

/-- Local form with the isolated-zero hypothesis dropped. -/
theorem localWithoutIsolated [l.NeBot] (hΩ : IsOpen Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 :=
  eventually_exists_zero_of_isolated hΩ hF hconv hz₀ hgz₀ (by assumption) hε

/-- Minimum modulus without the zero-free hypothesis. -/
theorem minModulusWithZeros {h : ℂ → ℂ} {c : ℂ} {r m : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (closedBall c r))
    (hm : 0 < m) (hb : ∀ z ∈ sphere c r, m ≤ ‖h z‖) : m ≤ ‖h c‖ :=
  le_norm_center_of_forall_ne_zero hr hd (by assumption) hm hb

/-- Zero-locus form without `S` closed. -/
theorem zeroLocusNotClosed [l.NeBot] (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) {S : Set ℂ}
    (hzero : ∀ᶠ i in l, ∀ z ∈ Ω, F i z = 0 → z ∈ S) (hnc : ¬ ∀ z ∈ Ω, g z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) : z₀ ∈ S :=
  zero_mem_of_tendstoLocallyUniformlyOn hΩ hconn hF hconv (by assumption) hzero hnc hz₀ hgz₀

/-- Real-zeros form without `g` not identically zero. -/
theorem realZerosWithoutNonconst [l.NeBot]
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i)) (hconv : TendstoLocallyUniformly F g l)
    (hreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0)
    {z₀ : ℂ} (hgz₀ : g z₀ = 0) : z₀.im = 0 :=
  im_eq_zero_of_tendstoLocallyUniformly hF hconv hreal (by assumption) hgz₀

end StatementPlant
