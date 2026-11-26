import DeBruijnNewman.Constant
import DeBruijnNewman.Closed
import Hurwitz.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Connes–van Suijlekom approximants: convergence to Ξ would give RH (a reduction, not progress on RH)

Connes and van Suijlekom (CvS), *Quadratic forms, real zeros and echoes of the spectral action*,
arXiv:2511.23257 (Commun. Math. Phys. 406:312, 2025), Theorem 5.6: let `Q = (q_ij)`, `i, j ∈ {−N,…,N}`,
be a real symmetric positive semidefinite matrix of the form (11),
`q_ii = a_i`, `q_ij = (b_i − b_j)/(i − j)` (`i ≠ j`), with `a_{−j} = a_j`, `b_{−j} = −b_j`, whose kernel is
one-dimensional and even under `γ : e_j ↦ e_{−j}`. If `ξ ∈ ker Q`, the Fourier transform
`ξ̂(z) = ∫_0^1 (∑ ξ_k e^{2πikx}) e^{−izx} dx` is entire with only real zeros.

Connes (arXiv:2602.04022) and Connes–Consani–Moscovici (arXiv:2511.22755) take `Q` to be the Weil
quadratic form cut off at primes `≤ x` on `2N + 1` Fourier modes; the open question is whether the
Fourier transforms of the ground states converge to Riemann's `Ξ` as `x, N → ∞`. They note that by
Hurwitz's theorem such convergence would imply RH. This file is that remark, in Lean:

* `CvSTheorem56`: the statement of CvS Theorem 5.6(ii), **as a named `Prop`; it is NOT proved here.**
  It is used only as a hypothesis.
* `GroundState N a b ξ`: the hypotheses of CvS Theorem 5.6 on `(a, b)` and `ξ`.
* `riemannHypothesis_of_tendsto_real_rooted`: entire functions with only real zeros converging locally
  uniformly to `c · Ξ`, `c ≠ 0`, give RH (Hurwitz + RH ↔ "Ξ has only real zeros").
* `riemannHypothesis_of_cvs_convergence` / `riemannHypothesis_of_cvsTheorem56_of_convergence`:
  `CvSTheorem56` + eventually a ground state of CvS form + locally uniform convergence of the rescaled
  transforms `s · e^{wz} · ξ̂(r z)` to `c · Ξ` ⇒ RH.

What is NOT here: the Weil matrices themselves (the family below is ANY family of CvS-form matrices,
which includes Connes's), a proof of CvS Theorem 5.6 or 6.1, simplicity or evenness of any ground state,
and any convergence. Each open input appears as an explicit hypothesis. This is a corollary of
Hurwitz's theorem and the reformulation of RH through `Ξ`; it is not progress on RH.

Conventions: `Ξ(z) = ξ(1/2 + iz)` with Riemann's `ξ(s) = s(s−1)/2 · π^{−s/2} Γ(s/2) ζ(s)`
(`DeBruijnNewman.xi`); `Ξ = 8 · H_0(2·)`. The Fourier sign convention `e^{−izx}` is CvS's (proof of
Theorem 5.6(ii)); real zeros are unchanged by `z ↦ −z` or any real rescaling.
-/

open Complex Filter Topology Set

noncomputable section

namespace ConnesCvS

/-! ## The finite CvS data -/

/-- The index set `{−N, …, N}`. -/
abbrev idx (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-- The matrix of CvS (11): `q_ii = a_i`, `q_ij = (b_i − b_j)/(i − j)` for `i ≠ j`. -/
def cvsMatrix (a b : ℤ → ℝ) (i j : ℤ) : ℝ :=
  if i = j then a i else (b i - b j) / ((i : ℝ) - j)

/-- The quadratic form `v ↦ ∑_{i,j} q_ij v_i v_j` on vectors indexed by `{−N, …, N}`. -/
def qform (N : ℕ) (a b v : ℤ → ℝ) : ℝ :=
  ∑ i ∈ idx N, ∑ j ∈ idx N, cvsMatrix a b i j * v i * v j

/-- The vector `Q v`. -/
def qapply (N : ℕ) (a b v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ j ∈ idx N, cvsMatrix a b i j * v j

/-- **The hypotheses of CvS Theorem 5.6** on `(a, b)` and a kernel vector `ξ`: the symmetries
`a_{−j} = a_j`, `b_{−j} = −b_j` (CvS §5), `Q ≥ 0`, `ker Q` is exactly the line through `ξ`, `ξ` is
even (`γξ = ξ`), and `ξ ≠ 0`. (`Q` is symmetric by its form.) Only the values on `{−N, …, N}` matter.

`ξ ≠ 0` is not written in CvS's statement ("let `ξ ∈ ker Q`"), but their proof takes `ξ ≠ 0`, and
for `ξ = 0` the transform is `0` and the conclusion is false (`cvsHat_zero_vec` in `Controls`). -/
structure GroundState (N : ℕ) (a b ξ : ℤ → ℝ) : Prop where
  a_even : ∀ i ∈ idx N, a (-i) = a i
  b_odd : ∀ i ∈ idx N, b (-i) = -b i
  nonneg : ∀ v : ℤ → ℝ, 0 ≤ qform N a b v
  ker_iff : ∀ v : ℤ → ℝ, (∀ i ∈ idx N, qapply N a b v i = 0) ↔ ∃ t : ℝ, ∀ i ∈ idx N, v i = t * ξ i
  even : ∀ i ∈ idx N, ξ (-i) = ξ i
  ne_zero : ∃ i ∈ idx N, ξ i ≠ 0

/-- The trigonometric polynomial `ξ(x) = ∑_{|k| ≤ N} ξ_k e^{2πikx}`. -/
def trigPoly (N : ℕ) (ξ : ℤ → ℝ) (x : ℝ) : ℂ :=
  ∑ k ∈ idx N, (ξ k : ℂ) * exp (2 * Real.pi * I * k * x)

/-- The Fourier transform of `ξ(x) · 1_{[0,1]}(x)`: `ξ̂(z) = ∫_0^1 ξ(x) e^{−izx} dx` (CvS Theorem 5.6(ii)). -/
def cvsHat (N : ℕ) (ξ : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, trigPoly N ξ x * exp (-I * z * x)

/-- **CvS Theorem 5.6(ii), as a named hypothesis (not proved here).** For every `N` and every CvS-form
matrix with a one-dimensional even kernel spanned by `ξ ≠ 0`, every zero of `ξ̂` is real. -/
def CvSTheorem56 : Prop :=
  ∀ (N : ℕ) (a b ξ : ℤ → ℝ), GroundState N a b ξ → ∀ z : ℂ, cvsHat N ξ z = 0 → z.im = 0

/-! ## `ξ̂` is entire -/

/-- `∫_0^1 e^{cx} dx = (e^c − 1)/c`, read as `1` at `c = 0`: the `dslope` of `exp` at `0`. -/
theorem integral_exp_mul_eq_dslope (c : ℂ) :
    ∫ x in (0 : ℝ)..1, exp (c * x) = dslope exp 0 c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [dslope_same, Complex.deriv_exp]
  · rw [integral_exp_mul_complex hc, dslope_of_ne _ hc, slope_def_field]
    simp

theorem differentiable_dslope_exp : Differentiable ℂ (dslope exp 0) := by
  intro z
  have h : DifferentiableOn ℂ (dslope exp (0 : ℂ)) univ :=
    (differentiableOn_dslope (Filter.univ_mem)).mpr differentiable_exp.differentiableOn
  exact (h z (mem_univ z)).differentiableAt (Filter.univ_mem)

/-- The closed form `ξ̂(z) = ∑_k ξ_k · E(i(2πk − z))` with `E(c) = (e^c − 1)/c`. -/
theorem cvsHat_eq_sum (N : ℕ) (ξ : ℤ → ℝ) (z : ℂ) :
    cvsHat N ξ z = ∑ k ∈ idx N, (ξ k : ℂ) * dslope exp 0 ((2 * Real.pi * I * k - I * z)) := by
  have hpt : ∀ x : ℝ, trigPoly N ξ x * exp (-I * z * x) =
      ∑ k ∈ idx N, (ξ k : ℂ) * exp ((2 * Real.pi * I * k - I * z) * x) := by
    intro x
    rw [trigPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [cvsHat, hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_eq_dslope]
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem differentiable_cvsHat (N : ℕ) (ξ : ℤ → ℝ) : Differentiable ℂ (cvsHat N ξ) := by
  have h : cvsHat N ξ = fun z => ∑ k ∈ idx N, (ξ k : ℂ) * dslope exp 0 ((2 * Real.pi * I * k - I * z)) :=
    funext (cvsHat_eq_sum N ξ)
  rw [h]
  have := differentiable_dslope_exp
  fun_prop

/-! ## Riemann's Ξ -/

/-- Riemann's `Ξ(z) = ξ(1/2 + iz)`. -/
def riemannXi (z : ℂ) : ℂ := DeBruijnNewman.xi (1 / 2 + I * z)

theorem riemannXi_eq_H (z : ℂ) : riemannXi z = 8 * DeBruijnNewman.H 0 (2 * z) := by
  rw [DeBruijnNewman.H_zero_eq, riemannXi]
  have : (1 + I * (2 * z)) / 2 = 1 / 2 + I * z := by ring
  rw [this]
  ring

theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  have h : riemannXi = fun z => 8 * DeBruijnNewman.H 0 (2 * z) := funext riemannXi_eq_H
  rw [h]
  have := DeBruijnNewman.differentiable_H 0
  fun_prop

theorem riemannXi_zero_ne_zero : riemannXi 0 ≠ 0 := by
  rw [riemannXi_eq_H, mul_zero]
  exact mul_ne_zero (by norm_num) (DeBruijnNewman.H_zero_ne_zero 0)

/-- **RH ↔ every zero of `Ξ` is real.** -/
theorem riemannHypothesis_iff_riemannXi_real_zeros :
    RiemannHypothesis ↔ ∀ z : ℂ, riemannXi z = 0 → z.im = 0 := by
  rw [DeBruijnNewman.riemannHypothesis_iff_H_zero_real_zeros]
  constructor
  · intro h z hz
    rw [riemannXi_eq_H, mul_eq_zero] at hz
    have := h _ (hz.resolve_left (by norm_num))
    simpa using this
  · intro h w hw
    have hz := h (w / 2) (by rw [riemannXi_eq_H, mul_div_cancel₀ w two_ne_zero, hw, mul_zero])
    simpa using hz

/-! ## The reduction -/

/-- **Real-rooted entire approximants of `c · Ξ` give RH.** If entire functions `F i` (eventually)
have only real zeros and converge locally uniformly on `ℂ` to `c · Ξ` with `c ≠ 0`, then RH holds.
(Hurwitz's theorem, `Hurwitz.im_eq_zero_of_tendstoLocallyUniformly`.) -/
theorem riemannHypothesis_of_tendsto_real_rooted {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ᶠ i in l, Differentiable ℂ (F i))
    (hreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F (fun z => c * riemannXi z) l) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_riemannXi_real_zeros]
  intro z hz
  exact Hurwitz.im_eq_zero_of_tendstoLocallyUniformly hF hconv hreal
    ⟨0, mul_ne_zero hc riemannXi_zero_ne_zero⟩ (by simp [hz])

/-- The rescaled approximant `s · e^{wz} · ξ̂(rz)` (`r` real). The rescaling covers the interval
`[0, L]` of CvS Theorem 6.1 (`r = s = L`) and a shift of the interval (the factor `e^{wz}`). -/
def approximant (s w : ℂ) (r : ℝ) (N : ℕ) (ξ : ℤ → ℝ) (z : ℂ) : ℂ :=
  s * exp (w * z) * cvsHat N ξ (r * z)

theorem differentiable_approximant (s w : ℂ) (r : ℝ) (N : ℕ) (ξ : ℤ → ℝ) :
    Differentiable ℂ (approximant s w r N ξ) := by
  unfold approximant
  have := differentiable_cvsHat N ξ
  fun_prop

/-- Under `CvSTheorem56`, a ground state gives an approximant with only real zeros. -/
theorem approximant_real_zeros (hCvS : CvSTheorem56) {N : ℕ} {a b ξ : ℤ → ℝ}
    (hg : GroundState N a b ξ) {s w : ℂ} {r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    ∀ z, approximant s w r N ξ z = 0 → z.im = 0 := by
  intro z hz
  unfold approximant at hz
  have h0 : cvsHat N ξ (r * z) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h (mul_ne_zero hs (Complex.exp_ne_zero _))
    · exact h
  have := hCvS N a b ξ hg _ h0
  rw [Complex.im_ofReal_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hr

/-- **Convergence of CvS ground-state transforms to `Ξ` would imply RH.** Given CvS Theorem 5.6(ii)
as a hypothesis, any family (along any filter `l ≠ ⊥`, e.g. `x, N → ∞`) of CvS-form matrices that are
eventually ground states (simple, even kernel), whose rescaled transforms `s_i e^{w_i z} ξ̂_i(r_i z)`
(`s_i ≠ 0`, `r_i ≠ 0` real) converge locally uniformly on `ℂ` to `c · Ξ`, `c ≠ 0`, gives RH. -/
theorem riemannHypothesis_of_cvs_convergence (hCvS : CvSTheorem56) {ι : Type*} {l : Filter ι}
    [l.NeBot] (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ) (r : ι → ℝ)
    (hground : ∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i))
    (hs : ∀ᶠ i in l, s i ≠ 0) (hr : ∀ᶠ i in l, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconv : TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_real_rooted hc
    (Eventually.of_forall fun _ => differentiable_approximant _ _ _ _ _)
    ((hground.and (hs.and hr)).mono fun _ h => approximant_real_zeros hCvS h.1 h.2.1 h.2.2)
    hconv

/-- **The convergence hypothesis, as a named `Prop` (open; not proved here).** Some family of
CvS-form ground states has rescaled transforms converging locally uniformly to a nonzero multiple of
`Ξ`. Connes's Weil-form approximants (primes `≤ x`, `2N + 1` modes) are one such candidate family; the
`Prop` does not single them out. -/
def CvSConvergence : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (N : ι → ℕ) (a b ξ : ι → ℤ → ℝ) (s w : ι → ℂ)
    (r : ι → ℝ) (c : ℂ),
    (∀ᶠ i in l, GroundState (N i) (a i) (b i) (ξ i)) ∧ (∀ᶠ i in l, s i ≠ 0) ∧
    (∀ᶠ i in l, r i ≠ 0) ∧ c ≠ 0 ∧
    TendstoLocallyUniformly (fun i => approximant (s i) (w i) (r i) (N i) (ξ i))
      (fun z => c * riemannXi z) l

/-- **`CvSTheorem56` and `CvSConvergence` together imply RH.** Both are hypotheses. -/
theorem riemannHypothesis_of_cvsTheorem56_of_convergence (hCvS : CvSTheorem56)
    (hconv : CvSConvergence) : RiemannHypothesis := by
  obtain ⟨ι, l, hl, N, a, b, ξ, s, w, r, c, hg, hs, hr, hc, h⟩ := hconv
  exact riemannHypothesis_of_cvs_convergence hCvS N a b ξ s w r hg hs hr hc h

end ConnesCvS
