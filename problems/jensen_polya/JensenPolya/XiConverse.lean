import JensenPolya.Laguerre
import JensenPolya.Xi
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard

/-!
# Pólya's criterion, the direction "RH ⇒ Jensen"

Let `F(x) = ∑ γ(n) x^n / n!`, so that `F(z²) = 8 ξ(1/2 + z)`. `F` is entire of order at most `1/2`
(`entireOfOrderAtMost_half`), so PNT+'s Hadamard theorem gives the genus-zero product
`F(x) = F(0) ∏ (1 − x/a)` over the zeros `a` of `F` (`egfXi_eq_mul_divisorCanonicalProduct`). Under RH
every zero `a` is real. The finite partial products are real polynomials with only real zeros, their
Jensen polynomials are real-rooted (Jensen's theorem for polynomials), and their Taylor coefficients
converge to `γ(n)` (locally uniform convergence and Weierstrass's theorem on derivatives), so every
`J^{d,n}_γ` is real-rooted (`realRooted_jensenPoly_xiGamma_of_RH`).

Real-rooted means zero or hyperbolic; `JensenPolya.isHyperbolic_jensenPoly_xiGamma_of_RH` removes the
"zero" case where it is proved.
-/

open Complex Polynomial Filter Topology Complex.Hadamard Set
open scoped Nat

namespace JensenPolya

/-! ### Power-series facts about `egf` -/

theorem hasFPowerSeriesOnBall_egf {α : ℕ → ℝ} (hα : EntireEgf α) :
    HasFPowerSeriesOnBall (egf α)
      (FormalMultilinearSeries.ofScalars ℂ fun j => ((α j / j ! : ℝ) : ℂ)) 0 ⊤ := by
  set c : ℕ → ℂ := fun j => ((α j / j ! : ℝ) : ℂ)
  have hrad : (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
    simp_rw [FormalMultilinearSeries.ofScalars_norm]
    simpa [c, Complex.norm_real, Real.norm_eq_abs, abs_div] using hα r r.2
  have hps := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall (by rw [hrad]; simp)
  have heq : (FormalMultilinearSeries.ofScalars ℂ c).sum = egf α := by
    funext w
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    simp [egf, c, smul_eq_mul]
  rwa [hrad, heq] at hps

theorem iteratedDeriv_egf {α : ℕ → ℝ} (hα : EntireEgf α) (n : ℕ) :
    iteratedDeriv n (egf α) 0 = α n := by
  have h := (hasFPowerSeriesOnBall_egf hα).factorial_smul 1 n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, FormalMultilinearSeries.ofScalars_apply_eq]
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  simp only [one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  push_cast
  field_simp

theorem differentiable_egf {α : ℕ → ℝ} (hα : EntireEgf α) : Differentiable ℂ (egf α) :=
  fun x => ((analyticOnNhd_egf hα) x (Set.mem_univ x)).differentiableAt

/-! ### Iterated derivatives of polynomials and of locally uniform limits -/

theorem iteratedDeriv_eval (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => ((Polynomial.derivative)^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem iteratedDeriv_eval_zero (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) 0 = k ! * p.coeff k := by
  rw [iteratedDeriv_eval]
  change ((Polynomial.derivative)^[k] p).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {L : Filter ι} {G : ι → ℂ → ℂ}
    {g : ℂ → ℂ} (h : TendstoLocallyUniformlyOn G g L univ)
    (hG : ∀ i k, Differentiable ℂ (iteratedDeriv k (G i))) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (G i)) (iteratedDeriv k g) L univ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp_rw [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun i => (hG i k).differentiableOn) isOpen_univ

/-! ### The function `F` -/

/-- `F(x) = ∑ γ(n) x^n / n!`, with `F(z²) = 8 ξ(1/2 + z)`. -/
noncomputable abbrev egfXi : ℂ → ℂ := egf xiGamma

theorem egfXi_zero_ne_zero : egfXi 0 ≠ 0 := by
  have h := egf_xiGamma_sq 0
  rw [show (0 : ℂ) ^ 2 = 0 by ring] at h
  rw [egfXi, h, xiShift, add_zero]
  have := riemannXi_ofReal_ne_zero (1 / 2)
  push_cast at this
  exact mul_ne_zero (by norm_num) this

theorem norm_le_two_sqrt (t : ℝ) (_ht : 0 ≤ t) : 3 / 2 + t ≤ 2 * Real.sqrt (1 + t ^ 2) := by
  have h : (3 / 2 + t) / 2 ≤ Real.sqrt (1 + t ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (t - 1 / 2)]
  linarith

/-- `F` is entire of order at most `1/2`. -/
theorem entireOfOrderAtMost_half : EntireOfOrderAtMost (1 / 2) egfXi := by
  refine ⟨differentiable_egf entireEgf_xiGamma, fun ε hε => ?_⟩
  obtain ⟨C, hC, hb⟩ := riemannXi_entireOfOrderAtMost_one.2 (2 * ε) (by linarith)
  set b : ℝ := 1 + 2 * ε
  refine ⟨3 + C * 2 ^ b, by positivity, fun x => ?_⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
  set B : ℝ := (1 + ‖x‖) ^ (1 / 2 + ε)
  have hB1 : 1 ≤ B := Real.one_le_rpow (by linarith [norm_nonneg x]) (by linarith)
  have hxw : ‖x‖ = ‖w‖ ^ 2 := by rw [← hw, norm_pow]
  have hs : 1 + ‖(1 / 2 : ℂ) + w‖ ≤ 2 * Real.sqrt (1 + ‖w‖ ^ 2) := by
    have : ‖(1 / 2 : ℂ) + w‖ ≤ 1 / 2 + ‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      norm_num
    linarith [norm_le_two_sqrt ‖w‖ (norm_nonneg w)]
  have hpow : (1 + ‖(1 / 2 : ℂ) + w‖) ^ b ≤ 2 ^ b * B := by
    have hBw : B = (1 + ‖w‖ ^ 2) ^ (1 / 2 + ε) := by simp only [B, hxw]
    calc (1 + ‖(1 / 2 : ℂ) + w‖) ^ b ≤ (2 * Real.sqrt (1 + ‖w‖ ^ 2)) ^ b :=
          Real.rpow_le_rpow (by positivity) hs (by positivity)
      _ = 2 ^ b * B := by
          rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity), hBw]
          congr 2
          simp only [b]
          ring
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
    linarith
  have hxi := hb ((1 / 2 : ℂ) + w)
  have hF : egfXi x = 8 * riemannXi (1 / 2 + w) := by
    rw [← hw]
    exact egf_xiGamma_sq w
  have hCb : 0 ≤ C * 2 ^ b := by positivity
  have hfin : 3 + C * 2 ^ b * B ≤ (3 + C * 2 ^ b) * B := by nlinarith
  rw [hF, norm_mul]
  calc ‖(8 : ℂ)‖ * ‖riemannXi (1 / 2 + w)‖
      ≤ Real.exp 3 * Real.exp (C * (1 + ‖(1 / 2 : ℂ) + w‖) ^ b) := by
        refine mul_le_mul ?_ hxi (norm_nonneg _) (Real.exp_pos _).le
        simpa using h8
    _ ≤ Real.exp 3 * Real.exp (C * (2 ^ b * B)) := by
        gcongr
    _ = Real.exp (3 + C * 2 ^ b * B) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((3 + C * 2 ^ b) * B) := Real.exp_le_exp.mpr hfin

theorem floor_half : Nat.floor (1 / 2 : ℝ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)

theorem summable_divisorZeroIndex₀_egfXi :
    Summable (fun p : divisorZeroIndex₀ egfXi (univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (0 + 1)) := by
  have h := EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀ entireOfOrderAtMost_half
    (by norm_num) ⟨0, egfXi_zero_ne_zero⟩
  rwa [floor_half] at h

theorem divisorCanonicalProduct_zero_apply_zero :
    divisorCanonicalProduct 0 egfXi univ 0 = 1 := by
  simp [divisorCanonicalProduct]

/-- Hadamard, genus zero: `F(x) = F(0) ∏ (1 − x/a)`. -/
theorem egfXi_eq_mul_divisorCanonicalProduct (x : ℂ) :
    egfXi x = egfXi 0 * divisorCanonicalProduct 0 egfXi univ x := by
  obtain ⟨P, hP, hfac⟩ := hadamard_factorization_of_order (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ⟨0, egfXi_zero_ne_zero⟩ entireOfOrderAtMost_half
  rw [floor_half] at hP hfac
  have hord : analyticOrderNatAt egfXi 0 = 0 := by
    by_contra h
    exact egfXi_zero_ne_zero (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  have hPc : ∀ z, Polynomial.eval z P = P.coeff 0 := by
    intro z
    rw [eq_C_of_degree_le_zero (p := P) (by exact_mod_cast hP), eval_C, coeff_C_zero]
  have h0 := hfac 0
  rw [hord, pow_zero, mul_one, hPc, divisorCanonicalProduct_zero_apply_zero, mul_one] at h0
  rw [hfac x, hord, pow_zero, mul_one, hPc, h0]

theorem egfXi_divisorZeroIndex₀_val (p : divisorZeroIndex₀ egfXi (univ : Set ℂ)) :
    egfXi (divisorZeroIndex₀_val p) = 0 := by
  rw [egfXi_eq_mul_divisorCanonicalProduct, divisorCanonicalProduct_eq_zero_at_index 0 egfXi
    summable_divisorZeroIndex₀_egfXi p, mul_zero]

/-- A zero of `ξ` is a nontrivial zero of `ζ`. -/
theorem riemannZeta_eq_zero_of_riemannXi {s : ℂ} (h : riemannXi s = 0) :
    riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; rw [riemannXi_zero] at h; norm_num at h
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [show (1 : ℂ) = 1 - 0 by ring, riemannXi_one_sub, riemannXi_zero] at h
    norm_num at h
  refine ⟨?_, ?_, hs1⟩
  · rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1] at h
    have hL : completedRiemannZeta s = 0 := by
      have h2 : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
      have := (div_eq_zero_iff.mp h).resolve_right two_ne_zero
      exact (mul_eq_zero.mp this).resolve_left h2
    rw [riemannZeta_def_of_ne_zero hs0, hL, zero_div]
  · rintro ⟨n, rfl⟩
    have := riemannXi_ofReal_ne_zero (-2 * (n + 1))
    push_cast at this
    exact this h

/-- Under RH every zero of `F` is real. -/
theorem egfXi_zero_real_of_RH (hRH : RiemannHypothesis) {a : ℂ} (ha : egfXi a = 0) :
    a.im = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  rw [← hw, egfXi, egf_xiGamma_sq, xiShift, mul_eq_zero] at ha
  have hxi := ha.resolve_left (by norm_num)
  obtain ⟨hz, htriv, h1⟩ := riemannZeta_eq_zero_of_riemannXi hxi
  have hre := hRH _ hz htriv h1
  have hw0 : w.re = 0 := by simpa using hre
  rw [← hw, sq, Complex.mul_im, hw0]
  ring

/-! ### Partial products -/

/-- The real partial product `F(0) ∏_{p∈s} (1 − X/a_p)` (real parts taken). -/
noncomputable def partialPoly (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) : ℝ[X] :=
  C (egfXi 0).re * ∏ p ∈ s, (1 - C ((divisorZeroIndex₀_val p).re)⁻¹ * X)

theorem egfXi_zero_im : (egfXi 0).im = 0 := by
  have : egfXi 0 = ((xiGamma 0 : ℝ) : ℂ) := by
    rw [egfXi, egf, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  rw [this, ofReal_im]

theorem eval_partialPoly_of_RH (hRH : RiemannHypothesis)
    (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) (x : ℂ) :
    ((partialPoly s).map (algebraMap ℝ ℂ)).eval x =
      egfXi 0 * ∏ p ∈ s, weierstrassFactor 0 (x / divisorZeroIndex₀_val p) := by
  have hreal : ∀ p : divisorZeroIndex₀ egfXi (univ : Set ℂ),
      (((divisorZeroIndex₀_val p).re : ℝ) : ℂ) = divisorZeroIndex₀_val p := fun p =>
    Complex.ext (by simp) (by simp [egfXi_zero_real_of_RH hRH (egfXi_divisorZeroIndex₀_val p)])
  have h0 : (((egfXi 0).re : ℝ) : ℂ) = egfXi 0 := Complex.ext (by simp) (by simp [egfXi_zero_im])
  simp only [partialPoly, Polynomial.map_mul, map_C, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X,
    weierstrassFactor_zero]
  rw [Complex.coe_algebraMap, h0]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.ofReal_inv, hreal p, div_eq_inv_mul]

theorem divisorZeroIndex₀_val_re_ne_zero_of_RH (hRH : RiemannHypothesis)
    (p : divisorZeroIndex₀ egfXi (univ : Set ℂ)) : (divisorZeroIndex₀_val p).re ≠ 0 := by
  intro h
  apply divisorZeroIndex₀_val_ne_zero p
  exact Complex.ext (by simp [h]) (by simp [egfXi_zero_real_of_RH hRH (egfXi_divisorZeroIndex₀_val p)])

/-- Under RH, `partialPoly s = c ∏ (X − a_p)` for a real `c`. -/
theorem partialPoly_eq_prod_of_RH (hRH : RiemannHypothesis)
    (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) :
    ∃ c : ℝ, partialPoly s = C c * ∏ p ∈ s, (X - C (divisorZeroIndex₀_val p).re) := by
  refine ⟨(egfXi 0).re * ∏ p ∈ s, (-((divisorZeroIndex₀_val p).re)⁻¹), ?_⟩
  rw [partialPoly, C_mul, mul_assoc, map_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  have hne := divisorZeroIndex₀_val_re_ne_zero_of_RH hRH p
  rw [mul_sub, ← C_mul, neg_mul, inv_mul_cancel₀ hne]
  simp only [C_neg, C_1, neg_mul]
  ring

/-! ### Coefficient convergence and the main theorem -/

/-- `β_s(j) = j! · coeff_j(partialPoly s)`. -/
noncomputable def partialSeq (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) (j : ℕ) : ℝ :=
  j ! * (partialPoly s).coeff j

theorem realRooted_jensenPoly_partialSeq_of_RH (hRH : RiemannHypothesis)
    (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) (d : ℕ) :
    RealRooted (jensenPoly (partialSeq s) d 0) := by
  obtain ⟨c, hc⟩ := partialPoly_eq_prod_of_RH hRH s
  exact realRooted_jensenPoly_of_prod s (fun p => (divisorZeroIndex₀_val p).re) c _
    (fun j => by rw [partialSeq, hc]) d

/-- The partial products as polynomial functions. -/
theorem prod_weierstrassFactor_eq_eval (s : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ))) :
    (fun x => ∏ p ∈ s, weierstrassFactor 0 (x / divisorZeroIndex₀_val p)) =
      fun x => (∏ p ∈ s, (1 - C (divisorZeroIndex₀_val p)⁻¹ * X)).eval x := by
  funext x
  rw [eval_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [weierstrassFactor_zero, eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_inv_mul]

theorem tendsto_partialSeq_of_RH (hRH : RiemannHypothesis) (j : ℕ) :
    Tendsto (fun s => partialSeq s j) atTop (𝓝 (xiGamma j)) := by
  set K := egfXi 0
  set G : Finset (divisorZeroIndex₀ egfXi (univ : Set ℂ)) → ℂ → ℂ :=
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
  have hterm : ∀ s, K * iteratedDeriv j (G s) 0 = (partialSeq s j : ℂ) := by
    intro s
    rw [← iteratedDeriv_const_mul_field]
    have : (fun x => K * G s x) = fun x => ((partialPoly s).map (algebraMap ℝ ℂ)).eval x := by
      funext x
      rw [eval_partialPoly_of_RH hRH]
    rw [this, iteratedDeriv_eval_zero, coeff_map, partialSeq]
    push_cast
    rfl
  simp_rw [hterm, hlimit] at hK
  have := (Complex.continuous_re.tendsto _).comp hK
  simpa [Function.comp_def] using this

/-- **Pólya's criterion, the direction "RH ⇒ Jensen"** (real-rooted form): under RH every Jensen
polynomial `J^{d,n}_γ` is zero or hyperbolic. -/
theorem realRooted_jensenPoly_xiGamma_of_RH (hRH : RiemannHypothesis) (d n : ℕ) :
    RealRooted (jensenPoly xiGamma d n) :=
  realRooted_jensenPoly_of_tendsto (L := atTop) partialSeq
    (realRooted_jensenPoly_partialSeq_of_RH hRH) (tendsto_partialSeq_of_RH hRH) d n

end JensenPolya
