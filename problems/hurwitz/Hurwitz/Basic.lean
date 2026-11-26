import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Hurwitz's theorem (zero-location forms)

Let `F i → g` locally uniformly on an open set `Ω ⊆ ℂ`, along any filter `l ≠ ⊥`, with `F i`
holomorphic on `Ω` for all sufficiently large `i`. Then:

* `Hurwitz.eventually_exists_zero_of_isolated`: if `g z₀ = 0` at an isolated zero `z₀ ∈ Ω`, then
  every ball about `z₀` eventually contains a zero of `F i`.
* `Hurwitz.eventually_exists_zero`: the same on a preconnected `Ω` for `g` not identically zero.
* `Hurwitz.hurwitz`: on a preconnected `Ω`, if the `F i` are eventually zero-free then `g` is
  zero-free or identically zero.
* `Hurwitz.forall_ne_or_forall_eq`: the same for an omitted value `v` in place of `0`.
* `Hurwitz.zero_mem_of_tendstoLocallyUniformlyOn`: zeros of the `F i` confined to a closed set `S`
  force the zeros of `g` into `S`, unless `g` vanishes identically.
* `Hurwitz.im_eq_zero_of_tendstoLocallyUniformly`: a locally uniform limit of entire functions
  with only real zeros has only real zeros, unless it is identically zero.

The proof is the minimum-modulus route, not the argument principle: on a small circle about an
isolated zero of `g`, `‖g‖ ≥ m > 0`; uniformly close `F i` satisfy `‖F i‖ > m/2` on the circle and
`‖F i z₀‖ < m/2` at the centre, and a zero-free `F i` would contradict the maximum modulus
principle applied to `1 / F i`. Zero counting with multiplicity is not proved here.
-/

open Complex Metric Filter Topology Set

namespace Hurwitz

variable {ι : Type*} {l : Filter ι} {Ω : Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}

/-- **Minimum modulus on a disc.** A function holomorphic and zero-free on `closedBall c r` with
`m ≤ ‖h‖` on the bounding circle has `m ≤ ‖h c‖`. (Maximum modulus for `1 / h`.) -/
theorem le_norm_center_of_forall_ne_zero {h : ℂ → ℂ} {c : ℂ} {r m : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (closedBall c r)) (hne : ∀ z ∈ closedBall c r, h z ≠ 0)
    (hm : 0 < m) (hb : ∀ z ∈ sphere c r, m ≤ ‖h z‖) : m ≤ ‖h c‖ := by
  have hinv : DiffContOnCl ℂ (fun z => (h z)⁻¹) (ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    exact hd.inv hne
  have key : ‖(h c)⁻¹‖ ≤ m⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (fun z hz => ?_)
      (subset_closure (mem_ball_self hr))
    rw [frontier_ball c hr.ne'] at hz
    have hz' : 0 < ‖h z‖ := norm_pos_iff.mpr (hne z (sphere_subset_closedBall hz))
    rw [norm_inv]
    exact inv_anti₀ hm (hb z hz)
  have hc : 0 < ‖h c‖ := norm_pos_iff.mpr (hne c (mem_closedBall_self hr.le))
  rw [norm_inv] at key
  exact (inv_le_inv₀ hc hm).mp key

/-- A function continuous and zero-free on a circle of positive radius is bounded below there by
a positive constant. -/
theorem exists_pos_le_norm_on_sphere {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (sphere c r)) (hne : ∀ z ∈ sphere c r, g z ≠ 0) :
    ∃ m > 0, ∀ z ∈ sphere c r, m ≤ ‖g z‖ := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc.norm
  exact ⟨‖g w‖, norm_pos_iff.mpr (hne w hw), fun z hz => hmin hz⟩

/-- **Hurwitz's theorem, local form.** If `F i → g` locally uniformly on an open `Ω`, the `F i`
are eventually holomorphic on `Ω`, and `z₀ ∈ Ω` is an isolated zero of `g`, then for every
`ε > 0`, eventually `F i` has a zero in `Ω ∩ ball z₀ ε`. -/
theorem eventually_exists_zero_of_isolated [l.NeBot] (hΩ : IsOpen Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) (hiso : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 := by
  have hgc : ContinuousOn g Ω :=
    hconv.continuousOn (hF.mono fun i hi => hi.continuousOn).frequently
  -- a closed disc in `Ω`, of radius `< ε`, on which `z₀` is the only zero of `g`
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ Ω ∧ (z ≠ z₀ → g z ≠ 0) :=
    (hΩ.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  set r := min r₀ (ε / 2) with hr_def
  have hr : 0 < r := lt_min hr₀ (half_pos hε)
  have hsub : closedBall z₀ r ⊆ closedBall z₀ r₀ := closedBall_subset_closedBall (min_le_left _ _)
  have hball : closedBall z₀ r ⊆ Ω := fun z hz => (hball₀ (hsub hz)).1
  have hrε : closedBall z₀ r ⊆ ball z₀ ε := closedBall_subset_ball
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
  have hsph : ∀ z ∈ sphere z₀ r, g z ≠ 0 := fun z hz =>
    (hball₀ (hsub (sphere_subset_closedBall hz))).2 (ne_of_mem_sphere hz hr.ne')
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_norm_on_sphere hr
    (hgc.mono (sphere_subset_closedBall.trans hball)) hsph
  -- uniform convergence on the compact closed disc
  have hunif : TendstoUniformlyOn F g l (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall z₀ r)).mp
      (hconv.mono hball)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (m / 2) (half_pos hm), hF]
    with i hi hFi
  by_contra hcon
  have hne : ∀ z ∈ closedBall z₀ r, F i z ≠ 0 := fun z hz hFz => hcon ⟨z, ⟨hball hz, hrε hz⟩, hFz⟩
  have hb : ∀ z ∈ sphere z₀ r, m / 2 ≤ ‖F i z‖ := by
    intro z hz
    have h1 := hi z (sphere_subset_closedBall hz)
    have h2 := hmle z hz
    rw [dist_eq_norm] at h1
    have h3 := norm_sub_norm_le (g z) (g z - F i z)
    rw [sub_sub_cancel] at h3
    linarith
  have hcen := le_norm_center_of_forall_ne_zero hr (hFi.mono hball) hne (half_pos hm) hb
  have h0 := hi z₀ (mem_closedBall_self hr.le)
  rw [dist_eq_norm, hgz₀, zero_sub, norm_neg] at h0
  linarith

/-- On a preconnected set, an analytic function that is not identically `0` has only isolated
zeros (identity theorem). -/
theorem eventually_ne_zero_of_not_forall_eq_zero (hconn : IsPreconnected Ω)
    (hgA : AnalyticOnNhd ℂ g Ω) (hnc : ¬ ∀ z ∈ Ω, g z = 0) {x : ℂ} (hx : x ∈ Ω) :
    ∀ᶠ z in 𝓝[≠] x, g z ≠ 0 := by
  rcases (hgA x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (fun z hz => hgA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx h hz)
      hnc
  · exact h

/-- **Hurwitz's theorem: zeros of the limit are limits of zeros.** On a preconnected open `Ω`, if
`F i → g` locally uniformly, the `F i` are eventually holomorphic, `g` is not identically zero and
`g z₀ = 0`, then every ball about `z₀` eventually contains a zero of `F i` lying in `Ω`. -/
theorem eventually_exists_zero [l.NeBot] (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hnc : ¬ ∀ z ∈ Ω, g z = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ z ∈ Ω ∩ ball z₀ ε, F i z = 0 := by
  have hgA : AnalyticOnNhd ℂ g Ω := (hconv.differentiableOn hF hΩ).analyticOnNhd hΩ
  exact eventually_exists_zero_of_isolated hΩ hF hconv hz₀ hgz₀
    (eventually_ne_zero_of_not_forall_eq_zero hconn hgA hnc hz₀) hε

/-- **Hurwitz's theorem.** On a preconnected open `Ω`, a locally uniform limit of functions that
are eventually holomorphic and zero-free on `Ω` is zero-free on `Ω` or identically zero there. -/
theorem hurwitz [l.NeBot] (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hne : ∀ᶠ i in l, ∀ z ∈ Ω, F i z ≠ 0) :
    (∀ z ∈ Ω, g z ≠ 0) ∨ (∀ z ∈ Ω, g z = 0) := by
  by_cases hnc : ∀ z ∈ Ω, g z = 0
  · exact Or.inr hnc
  refine Or.inl fun z₀ hz₀ hgz₀ => ?_
  obtain ⟨i, ⟨z, hz, hFz⟩, hnei⟩ :=
    ((eventually_exists_zero hΩ hconn hF hconv hnc hz₀ hgz₀ one_pos).and hne).exists
  exact hnei z hz.1 hFz

/-- **Hurwitz's theorem for an omitted value.** On a preconnected open `Ω`, a locally uniform limit
of functions that are eventually holomorphic on `Ω` and omit the value `v` there either omits `v`
on `Ω` or is constantly `v` on `Ω`. (`Hurwitz.hurwitz` applied to `F i - v`.) -/
theorem forall_ne_or_forall_eq [l.NeBot] (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    {v : ℂ} (hne : ∀ᶠ i in l, ∀ z ∈ Ω, F i z ≠ v) :
    (∀ z ∈ Ω, g z ≠ v) ∨ (∀ z ∈ Ω, g z = v) := by
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ι) (_ : ℂ) => v) (fun _ => v) l Ω :=
    (tendsto_const_nhds.tendstoUniformlyOn_const Ω).tendstoLocallyUniformlyOn
  rcases hurwitz (F := fun i z => F i z - v) (g := fun z => g z - v) hΩ hconn
      (hF.mono fun i hi => hi.sub_const v) (hconv.sub hconst)
      (hne.mono fun i hi z hz h => hi z hz (sub_eq_zero.mp h)) with h | h
  · exact Or.inl fun z hz hgz => h z hz (sub_eq_zero.mpr hgz)
  · exact Or.inr fun z hz => sub_eq_zero.mp (h z hz)

/-- **Hurwitz's theorem, zero-locus form.** On a preconnected open `Ω`, if the zeros in `Ω` of the
`F i` eventually lie in a closed set `S`, then so do the zeros in `Ω` of the locally uniform limit
`g`, unless `g` vanishes identically on `Ω`. -/
theorem zero_mem_of_tendstoLocallyUniformlyOn [l.NeBot] (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) {S : Set ℂ} (hS : IsClosed S)
    (hzero : ∀ᶠ i in l, ∀ z ∈ Ω, F i z = 0 → z ∈ S) (hnc : ¬ ∀ z ∈ Ω, g z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hgz₀ : g z₀ = 0) : z₀ ∈ S := by
  by_contra hz₀S
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hS.isOpen_compl z₀ hz₀S
  obtain ⟨i, ⟨z, hz, hFz⟩, hzi⟩ :=
    ((eventually_exists_zero hΩ hconn hF hconv hnc hz₀ hgz₀ hε).and hzero).exists
  exact hεS hz.2 (hzi z hz.1 hFz)

/-- **Real zeros pass to the limit.** If entire functions `F i` (eventually) have only real zeros
and converge locally uniformly on `ℂ` to `g`, then `g` has only real zeros, unless `g ≡ 0`. -/
theorem im_eq_zero_of_tendstoLocallyUniformly [l.NeBot]
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i)) (hconv : TendstoLocallyUniformly F g l)
    (hreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0) (hnc : ∃ z, g z ≠ 0)
    {z₀ : ℂ} (hgz₀ : g z₀ = 0) : z₀.im = 0 := by
  have hS : IsClosed {z : ℂ | z.im = 0} := isClosed_eq continuous_im continuous_const
  have := zero_mem_of_tendstoLocallyUniformlyOn (Ω := univ) isOpen_univ isPreconnected_univ
    (hF.mono fun i hi => hi.differentiableOn)
    ((tendstoLocallyUniformlyOn_univ).mpr hconv) hS
    (hreal.mono fun i hi z _ hz => hi z hz)
    (fun h => by obtain ⟨z, hz⟩ := hnc; exact hz (h z (mem_univ z))) (mem_univ z₀) hgz₀
  exact this

end Hurwitz
