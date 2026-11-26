import Mathlib

/-!
# Dividing out the zeros of an analytic function in a smaller disc

`factor_zeros`: let `f` be analytic on `|z − c| ≤ R`, with finite order of vanishing at every
point there, and let `r < R`. Then there are a finite set `S` of zeros of `f` in `|z − c| ≤ r`
and a function `g`, analytic on `|z − c| < R` and zero-free on `|z − c| ≤ r`, with
`f(z) = ∏_{u ∈ S} (z − u)^{m_u} · g(z)` on `|z − c| < R`, `m_u` the order of vanishing of `f`
at `u`.

Proof: Mathlib's `MeromorphicOn.extract_zeros_poles` on the closed disc of radius `R` gives the
factorization with every zero of the disc divided out, modulo equality on a codiscrete set; the
zeros outside the radius-`r` disc are multiplied back into `g`, and equality on the open disc
follows from continuity (`ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE`).
-/

open Complex Set Filter Metric Topology Classical

noncomputable section

namespace LeanClassics.Backlund

theorem factor_zeros {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfin : ∀ u ∈ closedBall c R, analyticOrderAt f u ≠ ⊤) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ), (∀ u ∈ S, u ∈ closedBall c r ∧ f u = 0) ∧
      AnalyticOnNhd ℂ g (ball c R) ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ z ∈ ball c R, f z = (∏ u ∈ S, (z - u) ^ (analyticOrderAt f u).toNat) * g z := by
  set U : Set ℂ := closedBall c R with hU
  have hmer : MeromorphicOn f U := hf.meromorphicOn
  have h₂ : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    rintro ⟨u, hu⟩
    rw [(hf u hu).meromorphicOrderAt_eq]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hfin u hu)
    rw [← hk]; simp
  have h₃ : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c R)
  obtain ⟨g₀, hg₀a, hg₀ne, hg₀eq⟩ := hmer.extract_zeros_poles h₂ h₃
  set D := MeromorphicOn.divisor f U with hD
  set T : Finset ℂ := h₃.toFinset with hT
  set n : ℂ → ℕ := fun u => (analyticOrderAt f u).toNat with hn
  have hDn : ∀ u ∈ U, D u = (n u : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hfin u hu)
    simp [hn, ← hk]
  have hTU : ∀ u ∈ T, u ∈ U := fun u hu =>
    D.supportWithinDomain (h₃.mem_toFinset.mp hu)
  have hprod : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ T, (z - u) ^ n u := by
    intro z
    rw [finprod_eq_prod_of_mulSupport_subset (s := T)]
    · rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [Pi.pow_apply, hDn u (hTU u hu), zpow_natCast]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, hT, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hu
      rw [h0, zpow_zero]
  set S := T.filter (· ∈ closedBall c r) with hS
  set S' := T.filter (· ∉ closedBall c r) with hS'
  set g : ℂ → ℂ := fun z => g₀ z * ∏ u ∈ S', (z - u) ^ n u with hg
  set H : ℂ → ℂ := fun z => (∏ u ∈ T, (z - u) ^ n u) * g₀ z with hH
  have hfH : f =ᶠ[codiscreteWithin U] H := by
    filter_upwards [hg₀eq] with z hz
    rw [hz, Pi.smul_apply', hprod, smul_eq_mul]
  have hHan : ∀ z ∈ U, AnalyticAt ℂ H z := by
    intro z hz
    refine AnalyticAt.mul ?_ (hg₀a z hz)
    exact Finset.analyticAt_fun_prod (f := fun u x => (x - u) ^ n u) _ fun u _ =>
      ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).pow _
  have heq : ∀ z ∈ ball c R, f z = H z := by
    intro z hz
    have hzU : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hfH) z hzU
    have hUn : U ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have h2 : {x | f x = H x} ∈ 𝓝[≠] z := by
      filter_upwards [h1, nhdsWithin_le_nhds hUn] with x hx hxU
      rcases hx with hx | hx
      · exact hx
      · exact absurd hxU hx
    have h3 := ((hf z hzU).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hHan z hzU).continuousAt).mp h2
    exact h3.eq_of_nhds
  refine ⟨S, g, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [hS, Finset.mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hsupp : D u ≠ 0 := Function.mem_support.mp (h₃.mem_toFinset.mp hu.1)
    rw [hDn u (hTU u hu.1)] at hsupp
    have hn0 : n u ≠ 0 := by exact_mod_cast hsupp
    by_contra hfu
    have : analyticOrderAt f u = 0 := (hf u (hTU u hu.1)).analyticOrderAt_eq_zero.mpr hfu
    exact hn0 (by simp [hn, this])
  · intro z hz
    refine AnalyticAt.mul (hg₀a z (ball_subset_closedBall hz)) ?_
    exact Finset.analyticAt_fun_prod (f := fun u x => (x - u) ^ n u) _ fun u _ =>
      ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).pow _
  · intro z hz
    have hzU : z ∈ U := closedBall_subset_closedBall hrR.le hz
    refine mul_ne_zero (hg₀ne ⟨z, hzU⟩) ?_
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    rw [hS', Finset.mem_filter] at hu
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl
    exact hu.2 hz
  · intro z hz
    rw [heq z hz]
    show (∏ u ∈ T, (z - u) ^ n u) * g₀ z = (∏ u ∈ S, (z - u) ^ n u) * (g₀ z * ∏ u ∈ S', (z - u) ^ n u)
    rw [← Finset.prod_filter_mul_prod_filter_not T (· ∈ closedBall c r)]
    ring

end LeanClassics.Backlund
