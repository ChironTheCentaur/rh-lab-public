import LaguerrePolya.Poly

/-!
# The Laguerre–Pólya class

`IsLaguerrePolya f`: `f : ℂ → ℂ` is a locally uniform limit on `ℂ`, along some nontrivial filter, of
real polynomials whose zeros are all real. This is Pólya's definition of the class 𝓛-𝓟 (Pólya 1913;
Craven–Csordas use the same closure description). The zero function belongs to it here; the theorems
that need `f ≢ 0` assume it.

* `IsLaguerrePolya.differentiable`: members are entire (Weierstrass).
* `IsLaguerrePolya.normMonoIm`: `‖f(x+iy)‖ ≤ ‖f(x+iy')‖` whenever `|y| ≤ |y'|`.
* `NormMonoIm.of_tendsto`: that inequality passes to POINTWISE limits.
* `NormMonoIm.im_eq_zero`: an entire `f ≢ 0` with that inequality has only real zeros (a non-real
  zero would give a vertical segment of zeros, and the identity theorem would kill `f`). No Hurwitz
  theorem is used anywhere in this package.
* `IsLaguerrePolya.sub_smul_deriv_deriv`: for `a ≥ 0`, `f − a f''` is again in the class.
-/

open Polynomial Complex Filter Topology Set

namespace LaguerrePolya

/-- The Laguerre–Pólya class: locally uniform limits on `ℂ` of real-rooted real polynomials. -/
def IsLaguerrePolya (f : ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (l : Filter ι) (p : ι → ℝ[X]), l.NeBot ∧ (∀ i, RealRooted (p i)) ∧
    TendstoLocallyUniformlyOn (fun i z => aeval z (p i)) f l univ

/-- `‖f(x+iy)‖` is monotone in `|y|`. -/
def NormMonoIm (f : ℂ → ℂ) : Prop :=
  ∀ x y y' : ℝ, |y| ≤ |y'| → ‖f ((x : ℂ) + y * I)‖ ≤ ‖f ((x : ℂ) + y' * I)‖

theorem RealRooted.normMonoIm {p : ℝ[X]} (hp : RealRooted p) :
    NormMonoIm fun z => aeval z p :=
  fun x y y' hy => hp.norm_aeval_mono x y y' hy

/-- The inequality passes to pointwise limits. -/
theorem NormMonoIm.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ i in l, NormMonoIm (F i)) (h : ∀ z, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    NormMonoIm f :=
  fun x y y' hy => le_of_tendsto_of_tendsto (h _).norm (h _).norm
    (hF.mono fun _ hi => hi x y y' hy)

theorem IsLaguerrePolya.differentiable {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    Differentiable ℂ f := by
  obtain ⟨ι, l, p, hl, -, hc⟩ := hf
  have := hc.differentiableOn (Eventually.of_forall fun i => (p i).differentiableOn_aeval)
    isOpen_univ
  exact differentiableOn_univ.mp this

theorem IsLaguerrePolya.normMonoIm {f : ℂ → ℂ} (hf : IsLaguerrePolya f) : NormMonoIm f := by
  obtain ⟨ι, l, p, hl, hp, hc⟩ := hf
  exact NormMonoIm.of_tendsto (Eventually.of_forall fun _ => (hp _).normMonoIm)
    fun z => hc.tendsto_at (mem_univ z)

/-- **Real zeros.** An entire `f`, not identically zero, with `‖f(x+iy)‖` monotone in `|y|`, has only
real zeros. -/
theorem NormMonoIm.im_eq_zero {f : ℂ → ℂ} (hd : Differentiable ℂ f) (hm : NormMonoIm f)
    (hne : ∃ w, f w ≠ 0) {w₀ : ℂ} (hw₀ : f w₀ = 0) : w₀.im = 0 := by
  by_contra hne'
  set x₀ := w₀.re
  set y₀ := w₀.im
  have hzero : ∀ t : ℝ, |t| ≤ |y₀| → f ((x₀ : ℂ) + t * I) = 0 := by
    intro t ht
    have h := hm x₀ t y₀ ht
    have hw : (x₀ : ℂ) + y₀ * I = w₀ := Complex.re_add_im w₀
    rw [hw, hw₀, norm_zero] at h
    exact norm_le_zero_iff.mp h
  -- zeros `x₀ + i y₀/(n+2)` accumulate at `x₀`
  set u : ℕ → ℂ := fun n => (x₀ : ℂ) + ((y₀ / (n + 2) : ℝ) : ℂ) * I
  have hu0 : ∀ n, f (u n) = 0 := by
    intro n
    apply hzero
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hlim : Tendsto u atTop (𝓝[≠] (x₀ : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => y₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have h2 := ((continuous_ofReal.tendsto _).comp h1).mul_const I
      have h3 := (tendsto_const_nhds (x := (x₀ : ℂ))).add h2
      simpa [u, Function.comp_def] using h3
    · refine Eventually.of_forall fun n => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
      intro h
      have := congrArg Complex.im h
      have e : ((x₀ : ℂ) + ((y₀ / (n + 2) : ℝ) : ℂ) * I).im = y₀ / (n + 2) := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      rw [e, Complex.ofReal_im] at this
      have hpos : (0 : ℝ) < n + 2 := by positivity
      exact hne' (by simpa [hpos.ne'] using this)
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = 0 :=
    hlim.frequently (Frequently.of_forall hu0)
  have hA : AnalyticOnNhd ℂ f univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hall := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ _) hfreq
  obtain ⟨w, hw⟩ := hne
  exact hw (hall (Set.mem_univ w))

theorem IsLaguerrePolya.im_eq_zero {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (hne : ∃ w, f w ≠ 0)
    {w₀ : ℂ} (hw₀ : f w₀ = 0) : w₀.im = 0 :=
  hf.normMonoIm.im_eq_zero hf.differentiable hne hw₀

theorem aeval_sub_C_mul_derivative_derivative (p : ℝ[X]) (a : ℝ) (z : ℂ) :
    aeval z (p - C a * derivative (derivative p)) =
      aeval z p - (a : ℂ) * deriv (deriv fun w => aeval w p) z := by
  have h1 : deriv (fun w : ℂ => aeval w p) = fun w => aeval w (derivative p) :=
    funext fun w => Polynomial.deriv_aeval p
  rw [h1, Polynomial.deriv_aeval, map_sub, map_mul, aeval_C]
  simp

/-- **Closure under `1 − aD²`.** For `a ≥ 0`, `f − a f''` is in the class when `f` is. -/
theorem IsLaguerrePolya.sub_smul_deriv_deriv {f : ℂ → ℂ} (hf : IsLaguerrePolya f) {a : ℝ}
    (ha : 0 ≤ a) : IsLaguerrePolya fun z => f z - a * deriv (deriv f) z := by
  obtain ⟨ι, l, p, hl, hp, hc⟩ := hf
  refine ⟨ι, l, fun i => p i - C a * derivative (derivative (p i)), hl,
    fun i => (hp i).sub_C_mul_derivative_derivative ha, ?_⟩
  simp_rw [aeval_sub_C_mul_derivative_derivative]
  have hd1 := hc.deriv (Eventually.of_forall fun i => (p i).differentiableOn_aeval) isOpen_univ
  have hd2 := hd1.deriv (Eventually.of_forall fun i => by
    have e : (deriv ∘ fun (j : ι) (z : ℂ) => aeval z (p j)) i = fun w => aeval w (derivative (p i)) :=
      funext fun w => Polynomial.deriv_aeval (p i)
    rw [e]
    exact Polynomial.differentiableOn_aeval _) isOpen_univ
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ι) (_ : ℂ) => (a : ℂ)) (fun _ => (a : ℂ)) l univ :=
    (tendsto_const_nhds.tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn
  have hdiff : Differentiable ℂ f := by
    have := hc.differentiableOn (Eventually.of_forall fun i => (p i).differentiableOn_aeval)
      isOpen_univ
    exact differentiableOn_univ.mp this
  have hdd : Continuous (deriv (deriv f)) := by
    have hcd : ContDiff ℂ (⊤ : ℕ∞) f := hdiff.contDiff
    simpa using (hcd.iterate_deriv 2).continuous
  have hm := hconst.mul₀ hd2 continuousOn_const hdd.continuousOn
  exact hc.sub hm

end LaguerrePolya
