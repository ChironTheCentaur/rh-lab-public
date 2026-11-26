/-
**L(1, χ) is a positive real number for every real Dirichlet character χ ≠ 1** (idoneal full chain, step A).

* `LFunction_ofReal_pos_of_one_lt`: for χ² = 1 and real σ > 1, L(σ, χ) = r with r > 0 real. Proof:
  ζ(σ)L(σ, χ) = Σ (1 ∗ χ)(n) n^{−σ} (Mathlib's `zetaMul`), whose coefficients are ≥ 0 and equal 1 at n = 1, so the
  product is a real ≥ 1; ζ(σ) is a positive real.
* `LFunction_one_im_eq_zero`, `LFunction_one_re_pos`: let σ → 1⁺. L is continuous at 1 (χ ≠ 1), so Im L(1) = 0 and
  Re L(1) ≥ 0; L(1) ≠ 0 (`DirichletCharacter.LFunction_apply_one_ne_zero`) then gives Re L(1) > 0.
* `log_L_one_re_ge_of_oai_primitive_odd`, `exp_le_L_one_re_of_oai_primitive_odd`: the bound of
  `log_L_one_ge_of_oai_primitive_odd` stated with Real.log (L(1, χ)).re, and in the form exp(RHS) ≤ L(1, χ).
-/
import LeanClassics.IdonealL1PartBTsum

open Complex Filter Topology

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For χ² = 1 and real σ > 1, L(σ, χ) is a positive real. -/
theorem LFunction_ofReal_pos_of_one_lt (hχ : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    ∃ r : ℝ, 0 < r ∧ DirichletCharacter.LFunction χ (σ : ℂ) = (r : ℂ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  set a : ℕ → ℝ := fun n => (χ.zetaMul n).re with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have h := DirichletCharacter.zetaMul_nonneg hχ n
    rw [Complex.le_def] at h
    simpa using h.1
  have ha1 : a 1 = 1 := by
    simp [ha, χ.isMultiplicative_zetaMul.map_one]
  have hLS : LSeries (fun n => χ.zetaMul n) (σ : ℂ) = LSeries (fun n => (a n : ℂ)) (σ : ℂ) :=
    LSeries_congr (fun {n} _ => zetaMul_eq_ofReal hχ n) _
  have hsumm : LSeriesSummable (fun n => (a n : ℂ)) (σ : ℂ) :=
    (LSeriesSummable_congr _ fun {n} _ => (zetaMul_eq_ofReal hχ n).symm).mpr
      (χ.LSeriesSummable_zetaMul hs)
  set b : ℕ → ℝ := fun n => if n = 0 then 0 else a n / (n : ℝ) ^ σ with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [hb]; split_ifs
    · exact le_rfl
    · exact div_nonneg (ha0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have hb1 : b 1 = 1 := by simp [hb, ha1]
  have hbS : Summable b := summable_ofReal_term hsumm
  have hBpos : 0 < ∑' n, b n := by
    have := hbS.le_tsum 1 (fun j _ => hb0 j)
    rw [hb1] at this
    linarith
  have hprod : riemannZeta (σ : ℂ) * DirichletCharacter.LFunction χ (σ : ℂ) = ((∑' n, b n : ℝ) : ℂ) := by
    rw [zeta_mul_LFunction_eq χ hs, hLS, LSeries_ofReal_eq]
  have hz1 := riemannZeta_ofReal_eq hσ
  set Z1 : ℝ := ∑' n : ℕ, if n = 0 then 0 else 1 / (n : ℝ) ^ σ with hZ1
  have hZ1pos : 0 < Z1 := by
    have := riemannZeta_re_pos_of_one_lt hσ
    rwa [hz1, Complex.ofReal_re] at this
  refine ⟨(∑' n, b n) / Z1, div_pos hBpos hZ1pos, ?_⟩
  have hZne : ((Z1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ1pos.ne'
  rw [hz1] at hprod
  rw [Complex.ofReal_div, eq_div_iff hZne, mul_comm, hprod]

/-- L(σ, χ) → L(1, χ) as σ → 1⁺ along the reals, for χ ≠ 1. -/
theorem tendsto_LFunction_one (hχ1 : χ ≠ 1) :
    Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) (𝓝[>] 1)
      (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  have h := ((DirichletCharacter.differentiable_LFunction hχ1).continuous.tendsto ((1 : ℝ) : ℂ)).comp
    (Complex.continuous_ofReal.tendsto (1 : ℝ))
  rw [Complex.ofReal_one] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Im L(1, χ) = 0** for χ ≠ 1, χ² = 1. -/
theorem LFunction_one_im_eq_zero (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    (DirichletCharacter.LFunction χ 1).im = 0 := by
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_LFunction_one hχ1)
  have h0 : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).im) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    obtain ⟨r, -, hr⟩ := LFunction_ofReal_pos_of_one_lt hχ2 (σ := σ) hσ
    rw [hr, Complex.ofReal_im]
  exact tendsto_nhds_unique h h0

/-- **Re L(1, χ) > 0** for χ ≠ 1, χ² = 1. -/
theorem LFunction_one_re_pos (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    0 < (DirichletCharacter.LFunction χ 1).re := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_LFunction_one hχ1)
  have hge : 0 ≤ (DirichletCharacter.LFunction χ 1).re := by
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    obtain ⟨r, hr0, hr⟩ := LFunction_ofReal_pos_of_one_lt hχ2 (σ := σ) hσ
    simp only [Function.comp_apply, hr, Complex.ofReal_re]
    exact hr0.le
  have hne := DirichletCharacter.LFunction_apply_one_ne_zero hχ1
  have him := LFunction_one_im_eq_zero hχ1 hχ2
  rcases hge.eq_or_lt with h0 | hpos
  · exact absurd (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl)) hne
  · exact hpos

/-- ‖L(1, χ)‖ = Re L(1, χ) for χ ≠ 1, χ² = 1. -/
theorem norm_LFunction_one_eq_re (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ‖DirichletCharacter.LFunction χ 1‖ = (DirichletCharacter.LFunction χ 1).re := by
  have him := LFunction_one_im_eq_zero hχ1 hχ2
  have hre := LFunction_one_re_pos hχ1 hχ2
  have e : DirichletCharacter.LFunction χ 1 = ((DirichletCharacter.LFunction χ 1).re : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  rw [e, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_of_pos hre]

/-- **The OAI bound with log L(1, χ) = Real.log (Re L(1, χ))**, for primitive odd real χ mod q > 1. -/
theorem log_L_one_re_ge_of_oai_primitive_odd (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hχ2 : χ ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8))
      ≤ Real.log (DirichletCharacter.LFunction χ 1).re := by
  rw [← norm_LFunction_one_eq_re (Zeta23.ThmE.ne_one_of_primitive hq hprim) hχ2]
  exact log_L_one_ge_of_oai_primitive_odd H hq hprim hodd hχ2 hδ

/-- **The OAI bound in exponential form**: exp(RHS) ≤ L(1, χ) (a positive real). -/
theorem exp_le_L_one_re_of_oai_primitive_odd (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hχ2 : χ ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8)))
      ≤ (DirichletCharacter.LFunction χ 1).re := by
  have hpos := LFunction_one_re_pos (Zeta23.ThmE.ne_one_of_primitive hq hprim) hχ2
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (log_L_one_re_ge_of_oai_primitive_odd H hq hprim hodd hχ2 hδ)

end LeanClassics.IdonealL1
