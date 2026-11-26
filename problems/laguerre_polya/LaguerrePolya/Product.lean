import LaguerrePolya.Class
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence

/-!
# An even entire function of order < 2 with only real zeros is in the Laguerre–Pólya class

`isLaguerrePolya_of_even`: let `f` be entire and even, with `f(0)` real and nonzero, every zero of `f`
real, and `‖f z‖ ≤ exp(C (1 + ‖z‖²)^ρ)` for some `C` and some `0 ≤ ρ < 1` (so `f` has order `≤ 2ρ < 2`).
Then `f` is a locally uniform limit of the real polynomials `f(0) ∏ (1 − X²/a)`, which have only
real zeros, so `f` is in the Laguerre–Pólya class.

Route: `f(z) = G(z²)` with `G(w) = ∑ c_{2k} w^k` from the Taylor coefficients of `f`
(`exists_comp_sq_of_even`); `G` is entire of order `≤ ρ < 1`, so PNT+'s Hadamard theorem gives the
genus-zero product `G(w) = G(0) ∏ (1 − w/a)` over the zeros `a` of `G` with multiplicity. A zero
`a = z²` of `G` comes from a real zero `z ≠ 0` of `f`, so `a > 0` and `1 − X²/a` has the real zeros
`±√a`. The partial products converge locally uniformly (PNT+), and so do their compositions with
`z ↦ z²`.
-/

open Polynomial Complex Filter Topology Set Complex.Hadamard
open scoped NNReal

namespace LaguerrePolya

/-- An even entire function is `G(z²)` for an entire `G`. -/
theorem exists_comp_sq_of_even {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, G (z ^ 2) = f z := by
  obtain ⟨P, hP⟩ : ∃ P : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall f P 0 ⊤ :=
    ⟨_, hf.hasFPowerSeriesOnBall 0 one_pos⟩
  have hrad : P.radius = ⊤ := top_le_iff.mp hP.r_le
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun k => P.coeff (2 * k) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : FormalMultilinearSeries ℂ ℂ ℂ, Q = FormalMultilinearSeries.ofScalars ℂ c :=
    ⟨_, rfl⟩
  have hsum : ∀ r : ℝ≥0, Summable fun n => ‖P.coeff n‖ * (r : ℝ) ^ n := by
    intro r
    have := P.summable_norm_mul_pow (r := r) (by rw [hrad]; exact ENNReal.coe_lt_top)
    simpa [FormalMultilinearSeries.norm_apply_eq_norm_coef] using this
  have hQrad : Q.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
    simp_rw [hQdef, FormalMultilinearSeries.ofScalars_norm]
    set s : ℝ≥0 := NNReal.sqrt r
    have h2 : Summable ((fun n => ‖P.coeff n‖ * (s : ℝ) ^ n) ∘ fun k => 2 * k) :=
      (hsum s).comp_injective (fun a b h => by simpa using h)
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, hc, pow_mul, s]
    rw [← NNReal.coe_pow, NNReal.sq_sqrt]
  have hQ := Q.hasFPowerSeriesOnBall (by rw [hQrad]; simp)
  rw [hQrad] at hQ
  refine ⟨Q.sum, fun w => (hQ.analyticAt_of_mem (by simp)).differentiableAt, fun z => ?_⟩
  -- `f z = ∑ c_n z^n` and `f z = f (-z) = ∑ c_n (-z)^n`; average and keep the even terms
  have h1 : HasSum (fun n => z ^ n • P.coeff n) (f z) := by
    have := hP.hasSum (y := z) (by simp)
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using this
  have h2 : HasSum (fun n => (-z) ^ n • P.coeff n) (f z) := by
    have := hP.hasSum (y := -z) (by simp)
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, he] using this
  have h3 : HasSum (fun n => (z ^ n + (-z) ^ n) / 2 * P.coeff n) (f z) := by
    have := (h1.add h2).div_const 2
    simp only [smul_eq_mul] at this
    convert this using 1
    · funext n; ring
    · ring
  have hodd : ∀ n, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (z ^ n + (-z) ^ n) / 2 * P.coeff n = 0 := by
    intro n hn
    have hn' : Odd n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | h
      · exact absurd ⟨k, show 2 * k = n by omega⟩ hn
      · exact h
    rw [hn'.neg_pow]; ring
  have h4 := ((Function.Injective.hasSum_iff (fun a b h => by simpa using h) hodd).mpr h3)
  have h5 : HasSum (fun k => Q k (fun _ => z ^ 2)) (f z) := by
    refine h4.congr_fun fun k => ?_
    simp only [Function.comp_apply, hQdef, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hc]
    rw [Even.neg_pow ⟨k, by ring⟩, ← pow_mul]
    ring
  exact h5.tsum_eq

/-- Growth of `G` from that of `f`. -/
theorem entireOfOrderAtMost_of_comp_sq {f G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGf : ∀ z, G (z ^ 2) = f z) {K ρ : ℝ} (hK : 0 < K) (_hρ : 0 ≤ ρ)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ)) : EntireOfOrderAtMost ρ G := by
  refine ⟨hG, fun ε hε => ⟨K, hK, fun w => ?_⟩⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  rw [← hz, hGf, norm_pow]
  refine (hb z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK.le))
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg z]) (by linarith)

/-- **The product step.** An even entire function of order `< 2` (in the form
`‖f z‖ ≤ exp(C (1+‖z‖²)^ρ)`, `ρ < 1`) with `f(0)` real and nonzero and only real zeros is in the
Laguerre–Pólya class. -/
theorem isLaguerrePolya_of_even {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z)
    {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ))
    (h0 : f 0 ≠ 0) (h0im : (f 0).im = 0) (hreal : ∀ z, f z = 0 → z.im = 0) :
    IsLaguerrePolya f := by
  obtain ⟨G, hG, hGf⟩ := exists_comp_sq_of_even hf he
  have hG0 : G 0 = f 0 := by simpa using hGf 0
  have hord := entireOfOrderAtMost_of_comp_sq hG hGf hK hρ0 hb
  have hfl : Nat.floor ρ = 0 := Nat.floor_eq_zero.mpr hρ1
  have hnot : ∃ w, G w ≠ 0 := ⟨0, hG0 ▸ h0⟩
  have hsum : Summable (fun p : divisorZeroIndex₀ G (univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (0 + 1)) := by
    have h := EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀ hord hρ0 hnot
    rwa [hfl] at h
  -- Hadamard, genus zero: `G w = G 0 * ∏ (1 − w/a)`
  have hfac : ∀ w, G w = G 0 * divisorCanonicalProduct 0 G univ w := by
    obtain ⟨Pz, hP, hfac⟩ := hadamard_factorization_of_order hρ0 hnot hord
    rw [hfl] at hP hfac
    have hord0 : analyticOrderNatAt G 0 = 0 := by
      by_contra h
      exact (hG0 ▸ h0) (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    have hPc : ∀ z, Polynomial.eval z Pz = Pz.coeff 0 := by
      intro z
      rw [eq_C_of_degree_le_zero (p := Pz) (by exact_mod_cast hP), eval_C, coeff_C_zero]
    have hcp0 : divisorCanonicalProduct 0 G univ 0 = 1 := by simp [divisorCanonicalProduct]
    have hG00 := hfac 0
    rw [hord0, pow_zero, mul_one, hPc, hcp0, mul_one] at hG00
    intro w
    rw [hfac w, hord0, pow_zero, mul_one, hPc, hG00]
  -- every zero `a` of `G` is a positive real
  have hzero : ∀ p : divisorZeroIndex₀ G (univ : Set ℂ),
      (divisorZeroIndex₀_val p).im = 0 ∧ 0 < (divisorZeroIndex₀_val p).re := by
    intro p
    have hGa : G (divisorZeroIndex₀_val p) = 0 := by
      rw [hfac, divisorCanonicalProduct_eq_zero_at_index 0 G hsum p, mul_zero]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (divisorZeroIndex₀_val p) two_pos
    have hzi : z.im = 0 := hreal z (by rw [← hGf, hz, hGa])
    have hne := divisorZeroIndex₀_val_ne_zero p
    rw [← hz] at hne ⊢
    have hzr : z.re ≠ 0 := fun h => hne (by
      rw [show z = 0 from Complex.ext (by simp [h]) (by simp [hzi])]; ring)
    simp only [sq, Complex.mul_im, Complex.mul_re, hzi]
    constructor
    · ring
    · have := mul_self_pos.mpr hzr; linarith
  -- the real partial products
  set p : Finset (divisorZeroIndex₀ G (univ : Set ℂ)) → ℝ[X] := fun s =>
    C (f 0).re * ∏ q ∈ s, (1 - C ((divisorZeroIndex₀_val q).re)⁻¹ * X ^ 2) with hpdef
  have hpR : ∀ s, RealRooted (p s) := fun s =>
    (realRooted_prod s _ fun q _ => realRooted_one_sub_C_mul_X_sq (hzero q).2).C_mul _
  have hreal_val : ∀ q : divisorZeroIndex₀ G (univ : Set ℂ),
      (((divisorZeroIndex₀_val q).re : ℝ) : ℂ) = divisorZeroIndex₀_val q := fun q =>
    Complex.ext (by simp) (by simp [(hzero q).1])
  have hf0 : (((f 0).re : ℝ) : ℂ) = f 0 := Complex.ext (by simp) (by simp [h0im])
  have hpeval : ∀ s z, aeval z (p s) =
      G 0 * ∏ q ∈ s, weierstrassFactor 0 (z ^ 2 / divisorZeroIndex₀_val q) := by
    intro s z
    simp only [hpdef, map_mul, aeval_C, map_prod, map_sub, map_one, map_pow, aeval_X,
      weierstrassFactor_zero, Complex.coe_algebraMap, hf0, hG0]
    congr 1
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Complex.ofReal_inv, hreal_val q, div_eq_inv_mul]
  refine ⟨Finset (divisorZeroIndex₀ G (univ : Set ℂ)), atTop, p, inferInstance, hpR, ?_⟩
  have hloc : TendstoLocallyUniformlyOn
      (fun s w => ∏ q ∈ s, weierstrassFactor 0 (w / divisorZeroIndex₀_val q))
      (divisorCanonicalProduct 0 G univ) atTop univ :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 0 G hsum
  have hcomp := hloc.comp (t := univ) (fun z : ℂ => z ^ 2) (mapsTo_univ _ _) (continuous_pow 2).continuousOn
  have hconst : TendstoLocallyUniformlyOn
      (fun (_ : Finset (divisorZeroIndex₀ G (univ : Set ℂ))) (_ : ℂ) => G 0) (fun _ => G 0)
      atTop univ :=
    (tendsto_const_nhds.tendstoUniformlyOn_const univ).tendstoLocallyUniformlyOn
  have hcont : Continuous fun z : ℂ => divisorCanonicalProduct 0 G univ (z ^ 2) := by
    have hd : Differentiable ℂ (divisorCanonicalProduct 0 G univ) := by
      have := hloc.differentiableOn (Eventually.of_forall fun s =>
        (Differentiable.differentiableOn (by simp only [weierstrassFactor_zero]; fun_prop))) isOpen_univ
      exact differentiableOn_univ.mp this
    exact hd.continuous.comp (continuous_pow 2)
  have hm := hconst.mul₀ hcomp continuousOn_const hcont.continuousOn
  refine hm.congr_right ?_ |>.congr ?_
  · intro z _
    simp [Function.comp_def, ← hfac, hGf]
  · intro s z _
    simp [Function.comp_def, hpeval]

end LaguerrePolya
