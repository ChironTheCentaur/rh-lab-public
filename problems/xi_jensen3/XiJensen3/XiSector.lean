/- rh-lab attribution notice: this file contains text from another repository.
* `analyticOrderAt_conj`, adapted from `Zeta23.analyticOrderAt_conj_conj`: from anthropics/zeta-23-lean (https://github.com/anthropics/zeta-23-lean), commit e1a4e6508154ea59f030480661590a9fe3018011,
  file `zeta23/Zeta23/ZetaReflect.lean`.
  Copyright (c) 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import JensenPolya.XiConverse
import XiJensen3.Xi
import XiJensen3.Sector
import XiJensen3.ZetaSmall

/-!
# Every `J^{3,n}_γ` is hyperbolic

**`XiJensen3.isHyperbolic_jensenPoly_three_xiGamma`**: for every `n`, the degree-3 Jensen polynomial
`J^{3,n}_γ` of Riemann's `Ξ` (GORZ's `γ`) is hyperbolic; equivalently
(**`XiJensen3.higherTuran_xiGamma_nonneg`**) `γ` satisfies every higher-order Turán inequality.
Unconditional: no RH.

Proof.
1. `F(x) = ∑ γ(j) x^j / j!` has `F(z²) = 8 ξ(1/2 + z)`. A zero `a = w²` of `F` (choose `Re w ≥ 0`)
   gives a zero `ρ = 1/2 + w` of `ζ` with `1/2 ≤ Re ρ < 1`, so `|Im w| > 8/5`
   (`riemannZeta_ne_zero_of_small`), and then `a ∈ sector` (`egfXi_zero_mem_sector`).
2. Hadamard (PNT+, as in `JensenPolya.XiConverse`): `F(x) = F(0) ∏ (1 − x/a)`. The partial product
   over the zeros with `|a| ≤ N` (with multiplicity) has real coefficients: `F(x̄) = conj F(x)`, so
   the order of `F` at `ā` equals that at `a` (`analyticOrderAt_conj`, adapted from
   anthropics/zeta-23-lean `Zeta23.analyticOrderAt_conj_conj`, Apache-2.0). Its zeros lie in
   `sector`, so every higher-order Turán inequality holds for its jets (`higherTuran_jet_nonneg`).
3. The jets converge to `γ(j)` as `N → ∞` (Weierstrass), and `higherTuran` is continuous.
-/

open Complex Polynomial Filter Topology Complex.Hadamard Set ComplexConjugate
open scoped Nat

namespace XiJensen3

open JensenPolya

/-! ### 1. Zeros of `F` lie in the sector -/

theorem egfXi_zero_mem_sector {a : ℂ} (ha : egfXi a = 0) : a ∈ sector := by
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  -- choose the square root with `Re w ≥ 0`
  obtain ⟨w, hw, hwre⟩ : ∃ w : ℂ, w ^ 2 = a ∧ 0 ≤ w.re := by
    rcases le_total 0 w₀.re with h | h
    · exact ⟨w₀, hw₀, h⟩
    · exact ⟨-w₀, by rw [neg_sq, hw₀], by simp; linarith⟩
  rw [← hw, egfXi, egf_xiGamma_sq, xiShift, mul_eq_zero] at ha
  have hxi := ha.resolve_left (by norm_num)
  obtain ⟨hz, -, -⟩ := riemannZeta_eq_zero_of_riemannXi hxi
  have hre1 : (1 / 2 + w).re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  have hre : (1 / 2 + w).re = 1 / 2 + w.re := by simp
  have him : (1 / 2 + w).im = w.im := by simp
  have hbig : 8 / 5 < |w.im| := by
    by_contra h
    exact riemannZeta_ne_zero_of_small (by rw [hre]; linarith) hre1 (by rw [him]; exact not_lt.mp h) hz
  have hu : w.re < 1 / 2 := by rw [hre] at hre1; linarith
  have hv : 64 / 25 < w.im ^ 2 := by
    have h0 : (0 : ℝ) ≤ 8 / 5 := by norm_num
    have := pow_lt_pow_left₀ hbig h0 two_ne_zero
    rw [sq_abs] at this; norm_num at this; linarith
  rw [← hw]
  refine ⟨?_, ?_⟩
  · simp only [sq, mul_re]; nlinarith
  · simp only [sq, mul_re, mul_im]
    have hx : w.re * w.re < 1 / 4 := by nlinarith
    have hy : 64 / 25 < w.im * w.im := by nlinarith
    have key : 10 * (w.re * w.re) * (w.im * w.im) ≤ 5 / 2 * (w.im * w.im) := by
      nlinarith [mul_le_mul_of_nonneg_right hx.le (mul_self_nonneg w.im)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < w.im * w.im) (by linarith : (0:ℝ) < w.im * w.im - 5 / 2),
      mul_self_nonneg (w.re * w.re)]

/-! ### 2. Conjugation symmetry of the zeros of `F` -/

theorem egfXi_conj (x : ℂ) : egfXi (conj x) = conj (egfXi x) := by
  simp only [egfXi, egf]
  rw [Complex.conj_tsum]
  congr 1; funext j
  rw [map_mul, Complex.conj_ofReal, map_pow]

private theorem tendsto_conj_nhds (w : ℂ) :
    Tendsto (fun z => conj z) (𝓝 (conj w)) (𝓝 w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private theorem analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

/-- For an entire `F` with `F(x̄) = conj F(x)`, the order at `w̄` equals the order at `w`
(adapted from anthropics/zeta-23-lean `Zeta23.analyticOrderAt_conj_conj`, Apache-2.0). -/
theorem analyticOrderAt_conj {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hc : ∀ x, F (conj x) = conj (F x)) (w : ℂ) :
    analyticOrderAt F (conj w) = analyticOrderAt F w := by
  have hFc : (fun z => conj (F (conj z))) = F := by
    funext z; rw [hc, Complex.conj_conj]
  have hf : AnalyticAt ℂ F w := hF.analyticAt w
  conv_lhs => rw [← hFc]
  by_cases htop : analyticOrderAt F w = ⊤
  · rw [htop, analyticOrderAt_eq_top]
    filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
    simp [hz]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
    obtain ⟨g, hg, hgne, hfg⟩ := hn
    rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
    refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
    filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
    have : conj (F (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
    rw [this]
    simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
    rfl

theorem analyticOrderNatAt_egfXi_conj (w : ℂ) :
    analyticOrderNatAt egfXi (conj w) = analyticOrderNatAt egfXi w := by
  simp only [analyticOrderNatAt,
    analyticOrderAt_conj (differentiable_egf entireEgf_xiGamma) egfXi_conj w]

/-! ### 3. Real partial products -/

/-- Index type of the zeros of `F` (with multiplicity). -/
abbrev ZI := divisorZeroIndex₀ egfXi (univ : Set ℂ)

/-- The zeros with `|a| ≤ N`, with multiplicity. -/
noncomputable def sN (N : ℕ) : Finset ZI :=
  (divisorZeroIndex₀_norm_le_finite (f := egfXi) (U := univ) (N : ℝ) (by simp)).toFinset

theorem mem_sN {N : ℕ} {p : ZI} : p ∈ sN N ↔ ‖divisorZeroIndex₀_val p‖ ≤ N := by
  simp [sN]

theorem card_filter_sN {N : ℕ} {z : ℂ} (hz : z ∈ (sN N).image divisorZeroIndex₀_val) :
    ((sN N).filter (fun p => divisorZeroIndex₀_val p = z)).card = analyticOrderNatAt egfXi z := by
  classical
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hz
  have hz0 : divisorZeroIndex₀_val p₀ ≠ 0 := divisorZeroIndex₀_val_ne_zero p₀
  rw [← divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    (differentiable_egf entireEgf_xiGamma) hz0]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_divisorZeroIndex₀_fiberFinset, and_iff_right_iff_imp]
  intro hp
  rw [mem_sN, hp]; exact mem_sN.mp hp₀

theorem conj_mem_image_sN {N : ℕ} {z : ℂ} (hz : z ∈ (sN N).image divisorZeroIndex₀_val) :
    conj z ∈ (sN N).image divisorZeroIndex₀_val := by
  classical
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hz
  set z := divisorZeroIndex₀_val p₀
  have hz0 : z ≠ 0 := divisorZeroIndex₀_val_ne_zero p₀
  have hcz0 : conj z ≠ 0 := by simpa using hz0
  have hdf := differentiable_egf entireEgf_xiGamma
  have hpos : 0 < analyticOrderNatAt egfXi z := by
    rw [← divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hdf hz0]
    exact Finset.card_pos.mpr ⟨p₀, by simp [z]⟩
  rw [← analyticOrderNatAt_egfXi_conj,
    ← divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hdf hcz0] at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [mem_divisorZeroIndex₀_fiberFinset] at hp
  refine Finset.mem_image.mpr ⟨p, ?_, hp⟩
  rw [mem_sN, hp, Complex.norm_conj]
  exact mem_sN.mp hp₀

theorem prod_sN_conj {M : Type*} [CommMonoid M] (N : ℕ) (g : ℂ → M) :
    ∏ p ∈ sN N, g (conj (divisorZeroIndex₀_val p)) = ∏ p ∈ sN N, g (divisorZeroIndex₀_val p) := by
  classical
  set Z := (sN N).image divisorZeroIndex₀_val
  rw [Finset.prod_comp (fun z => g (conj z)), Finset.prod_comp g]
  refine Finset.prod_nbij' (fun z => conj z) (fun z => conj z) (fun z hz => conj_mem_image_sN hz)
    (fun z hz => conj_mem_image_sN hz) (fun z _ => Complex.conj_conj z)
    (fun z _ => Complex.conj_conj z) ?_
  intro z hz
  rw [card_filter_sN hz, card_filter_sN (conj_mem_image_sN hz), analyticOrderNatAt_egfXi_conj]

/-- The complex partial product `F(0) ∏_{p∈s} (1 − X/a_p)`. -/
noncomputable def partialC (s : Finset ZI) : ℂ[X] :=
  C (egfXi 0) * ∏ p ∈ s, (1 - C (divisorZeroIndex₀_val p)⁻¹ * X)

theorem map_conj_partialC (N : ℕ) : (partialC (sN N)).map (starRingEnd ℂ) = partialC (sN N) := by
  have hK : conj (egfXi 0) = egfXi 0 := by
    rw [← egfXi_conj, map_zero]
  rw [partialC, Polynomial.map_mul, map_C, hK, Polynomial.map_prod]
  congr 1
  rw [← prod_sN_conj N (fun z => (1 - C z⁻¹ * X : ℂ[X]))]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, Polynomial.map_X, map_inv₀]

theorem exists_real_partial (N : ℕ) : ∃ P : ℝ[X], P.map (algebraMap ℝ ℂ) = partialC (sN N) := by
  have : partialC (sN N) ∈ lifts (algebraMap ℝ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    have h := congrArg (fun q => q.coeff k) (map_conj_partialC N)
    simp only [coeff_map] at h
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
    exact ⟨r, hr.symm⟩
  exact (mem_lifts _).mp this

/-- The real partial product over the zeros with `|a| ≤ N`. -/
noncomputable def partialR (N : ℕ) : ℝ[X] := (exists_real_partial N).choose

theorem map_partialR (N : ℕ) : (partialR N).map (algebraMap ℝ ℂ) = partialC (sN N) :=
  (exists_real_partial N).choose_spec

theorem partialR_roots (N : ℕ) :
    ∀ z : ℂ, partialR N ≠ 0 → aeval z (partialR N) = 0 → z ∈ sector := by
  intro z _ hz
  rw [aeval_def, ← eval_map, map_partialR, partialC, eval_mul, eval_C, eval_prod] at hz
  have hK : egfXi 0 ≠ 0 := egfXi_zero_ne_zero
  obtain ⟨p, _, hp⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hK)
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hp
  have hv := divisorZeroIndex₀_val_ne_zero p
  have hzv : z = divisorZeroIndex₀_val p := by
    field_simp at hp; linear_combination -hp
  rw [hzv]
  exact egfXi_zero_mem_sector (egfXi_divisorZeroIndex₀_val p)

/-! ### 4. Convergence of the jets -/

theorem tendsto_partialC_coeff (j : ℕ) :
    Tendsto (fun s => (j ! : ℂ) * (partialC s).coeff j) atTop (𝓝 (xiGamma j : ℂ)) := by
  set K := egfXi 0
  set G : Finset ZI → ℂ → ℂ :=
    fun s x => ∏ p ∈ s, weierstrassFactor 0 (x / divisorZeroIndex₀_val p)
  have hloc : TendstoLocallyUniformlyOn G (divisorCanonicalProduct 0 egfXi univ) atTop univ :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 0 egfXi summable_divisorZeroIndex₀_egfXi
  have hdiff : ∀ s k, Differentiable ℂ (iteratedDeriv k (G s)) := by
    intro s k
    have : G s = fun x => (∏ p ∈ s, (1 - C (divisorZeroIndex₀_val p)⁻¹ * X)).eval x :=
      prod_weierstrassFactor_eq_eval s
    rw [this, iteratedDeriv_eval]
    exact Polynomial.differentiable _
  have hder := (tendstoLocallyUniformlyOn_iteratedDeriv hloc hdiff j).tendsto_at (Set.mem_univ 0)
  have hK := hder.const_mul K
  have hlimit : K * iteratedDeriv j (divisorCanonicalProduct 0 egfXi univ) 0 = (xiGamma j : ℂ) := by
    rw [← iteratedDeriv_const_mul_field, ← iteratedDeriv_egf entireEgf_xiGamma j]
    congr 1
    funext x
    exact (egfXi_eq_mul_divisorCanonicalProduct x).symm
  have hterm : ∀ s, K * iteratedDeriv j (G s) 0 = (j ! : ℂ) * (partialC s).coeff j := by
    intro s
    rw [← iteratedDeriv_const_mul_field]
    have : (fun x => K * G s x) = fun x => (partialC s).eval x := by
      funext x
      have h := congrFun (prod_weierstrassFactor_eq_eval s) x
      rw [partialC, eval_mul, eval_C, ← h]
    rw [this, iteratedDeriv_eval_zero]
  simp_rw [hterm, hlimit] at hK
  exact hK

theorem tendsto_sN : Tendsto sN atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro N M hNM p hp
    rw [mem_sN] at hp ⊢
    exact hp.trans (by exact_mod_cast hNM)
  · intro p
    obtain ⟨N, hN⟩ := exists_nat_ge ‖divisorZeroIndex₀_val p‖
    exact ⟨N, mem_sN.mpr hN⟩

theorem tendsto_jet_partialR (j : ℕ) :
    Tendsto (fun N => jet (partialR N) j) atTop (𝓝 (xiGamma j)) := by
  have h := (tendsto_partialC_coeff j).comp tendsto_sN
  have h2 := (Complex.continuous_re.tendsto _).comp h
  refine (h2.congr fun N => ?_).trans (by simp)
  · simp only [Function.comp_def, jet]
    rw [← map_partialR, coeff_map]
    simp

/-! ### 5. The theorem -/

/-- **Every higher-order Turán inequality holds for `γ`.** -/
theorem higherTuran_xiGamma_nonneg (n : ℕ) : 0 ≤ higherTuran xiGamma n := by
  have h : ∀ k, Tendsto (fun N => jet (partialR N) (n + k)) atTop (𝓝 (xiGamma (n + k))) :=
    fun k => tendsto_jet_partialR (n + k)
  have hlim : Tendsto (fun N => higherTuran (jet (partialR N)) n) atTop
      (𝓝 (higherTuran xiGamma n)) := by
    simp only [higherTuran]
    have h0 := h 0
    simp only [add_zero] at h0
    exact ((((h 1).pow 2).sub (h0.mul (h 2))).const_mul 4 |>.mul
      (((h 2).pow 2).sub ((h 1).mul (h 3)))).sub ((((h 1).mul (h 2)).sub (h0.mul (h 3))).pow 2)
  exact ge_of_tendsto' hlim fun N => higherTuran_jet_nonneg (partialR_roots N) n

/-- **Every degree-3 Jensen polynomial `J^{3,n}_γ` of Riemann's `Ξ` is hyperbolic.** -/
theorem isHyperbolic_jensenPoly_three_xiGamma (n : ℕ) : IsHyperbolic (jensenPoly xiGamma 3 n) :=
  (isHyperbolic_jensenPoly_three_xi_iff n).mpr (higherTuran_xiGamma_nonneg n)

end XiJensen3
