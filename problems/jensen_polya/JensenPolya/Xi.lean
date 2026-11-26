import JensenPolya.Limit
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.CompletedXi
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaAbelContinuation

/-!
# The Taylor coefficients `γ(n)` of Riemann's Ξ and one direction of Pólya's criterion

Following Griffin–Ono–Rolen–Zagier (arXiv:1902.07321v2, eq. (1)), the sequence `γ(n)` is defined by
`(−1 + 4z²) Λ(1/2 + z) = ∑ γ(n) z^{2n} / n!`, where `Λ(s) = π^{-s/2} Γ(s/2) ζ(s)` is Mathlib's
`completedRiemannZeta`. With PNT+'s entire `riemannXi s = (s(s−1) Λ₀(s) + 1)/2` the left side is
`xiShift z = 8 ξ(1/2 + z)` (`xiShift_eq`), and `xiGamma n = n! · ξShift^{(2n)}(0) / (2n)!`.

Main results:
* `JensenPolya.hasSum_xiGamma`: GORZ eq. (1) for every `z ≠ ±1/2`.
* `JensenPolya.riemannXi_ofReal_ne_zero`: `ξ` has no real zero (via `ζ(σ) < 0` on `[1/2, 1)`,
  from PNT+'s Abel-summation formula for `ζ`).
* `JensenPolya.riemannHypothesis_of_jensen`: if every Jensen polynomial `J^{d,0}_γ` is hyperbolic,
  then the Riemann hypothesis (Mathlib's `RiemannHypothesis`) holds.

Not proved here: the converse (RH ⇒ hyperbolicity, which needs the Laguerre–Pólya theory of `Ξ`),
`γ(n) > 0`, and any hyperbolicity of a particular `J^{d,n}_γ`.
-/

open Complex Polynomial Filter Topology MeasureTheory Set
open scoped Nat ComplexConjugate

namespace JensenPolya

/-- `xiShift z = 8 ξ(1/2 + z)`; equals `(−1 + 4z²) Λ(1/2 + z)` away from `z = ±1/2`. -/
noncomputable def xiShift (z : ℂ) : ℂ := 8 * riemannXi (1 / 2 + z)

theorem xiShift_eq {z : ℂ} (h1 : z ≠ 1 / 2) (h2 : z ≠ -1 / 2) :
    xiShift z = (-1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z) := by
  have hs0 : (1 / 2 + z) ≠ 0 := by
    intro h; apply h2; linear_combination h
  have hs1 : (1 / 2 + z) ≠ 1 := by
    intro h; apply h1; linear_combination h
  rw [xiShift, riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
  ring

theorem differentiable_xiShift : Differentiable ℂ xiShift :=
  (differentiable_riemannXi.comp ((differentiable_const _).add differentiable_id)).const_mul 8

theorem xiShift_neg (z : ℂ) : xiShift (-z) = xiShift z := by
  rw [xiShift, xiShift, ← riemannXi_one_sub (1 / 2 + z)]
  ring_nf

theorem completedRiemannZeta₀_conj (s : ℂ) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  have h := completedRiemannZeta_eq (conj s)
  rw [completedRiemannZeta_conj, completedRiemannZeta_eq] at h
  have h' : completedRiemannZeta₀ (conj s) =
      conj (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) + 1 / conj s + 1 / (1 - conj s) := by
    rw [h]; ring
  rw [h']
  simp only [map_sub, map_div₀, map_one]
  ring

theorem riemannXi_conj (s : ℂ) : riemannXi (conj s) = conj (riemannXi s) := by
  simp only [riemannXi, completedRiemannZeta₀_conj, map_div₀, map_add, map_mul, map_sub, map_one,
    map_ofNat]

theorem xiShift_conj (z : ℂ) : xiShift (conj z) = conj (xiShift z) := by
  rw [xiShift, xiShift, map_mul, ← riemannXi_conj, map_add, map_div₀, map_one, map_ofNat, map_ofNat]

theorem iteratedDeriv_conj_conj (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv k f ∘ conj := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_conj_conj]

theorem iteratedDeriv_xiShift_im (k : ℕ) : (iteratedDeriv k xiShift 0).im = 0 := by
  have hf : conj ∘ xiShift ∘ conj = xiShift := by
    funext z
    simp [Function.comp_def, xiShift_conj]
  have h := congrFun (iteratedDeriv_conj_conj xiShift k) 0
  rw [hf] at h
  simp only [Function.comp_apply, map_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem iteratedDeriv_xiShift_odd (n : ℕ) : iteratedDeriv (2 * n + 1) xiShift 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2 * n + 1) xiShift 0
  have hf : (fun x => xiShift (-x)) = xiShift := funext xiShift_neg
  rw [hf, neg_zero, pow_succ, pow_mul] at h
  norm_num at h
  linear_combination h / 2

/-- GORZ's `γ(n)`: `n!` times the coefficient of `z^{2n}` in `(−1 + 4z²) Λ(1/2 + z)`. -/
noncomputable def xiGamma (n : ℕ) : ℝ :=
  ((n ! : ℂ) * iteratedDeriv (2 * n) xiShift 0 / ((2 * n) ! : ℂ)).re

theorem xiGamma_div_factorial (n : ℕ) :
    ((xiGamma n / n ! : ℝ) : ℂ) = iteratedDeriv (2 * n) xiShift 0 / ((2 * n) ! : ℂ) := by
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hD : iteratedDeriv (2 * n) xiShift 0 = ((iteratedDeriv (2 * n) xiShift 0).re : ℂ) :=
    Complex.ext (by simp) (by simp [iteratedDeriv_xiShift_im])
  have hx : xiGamma n = n ! * (iteratedDeriv (2 * n) xiShift 0).re / (2 * n) ! := by
    rw [xiGamma, hD]
    rw [show ((n ! : ℂ) * ((iteratedDeriv (2 * n) xiShift 0).re : ℂ) / ((2 * n) ! : ℂ)) =
      ((n ! * (iteratedDeriv (2 * n) xiShift 0).re / (2 * n) ! : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    simp
  rw [hx]
  conv_rhs => rw [hD]
  push_cast
  field_simp

/-- Absolute convergence of the Taylor series of an entire function at the origin. -/
theorem summable_norm_taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k => ‖iteratedDeriv k f 0 / (k ! : ℂ)‖ * R ^ k := by
  have hs := (hasSum_taylorSeries_of_entire hf 0 ((R + 1 : ℝ) : ℂ)).summable.tendsto_atTop_zero
  have hq : R / (R + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by positivity) hq) ?_
  filter_upwards [hs.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with k hk
  rw [norm_mul, norm_norm, norm_pow, Real.norm_of_nonneg hR]
  have e : ‖(k ! : ℂ)⁻¹ • (((R + 1 : ℝ) : ℂ) - 0) ^ k • iteratedDeriv k f 0‖ =
      ‖iteratedDeriv k f 0 / (k ! : ℂ)‖ * (R + 1) ^ k := by
    rw [sub_zero, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), norm_div, norm_inv]
    ring
  rw [e] at hk
  have hR1 : (0 : ℝ) < (R + 1) ^ k := by positivity
  rw [div_pow, le_div_iff₀ hR1]
  calc ‖iteratedDeriv k f 0 / (k ! : ℂ)‖ * R ^ k * (R + 1) ^ k
      = ‖iteratedDeriv k f 0 / (k ! : ℂ)‖ * (R + 1) ^ k * R ^ k := by ring
    _ ≤ 1 * R ^ k := by gcongr
    _ = R ^ k := one_mul _

theorem entireEgf_xiGamma : EntireEgf xiGamma := by
  intro r hr
  have hs := summable_norm_taylor differentiable_xiShift (Real.sqrt_nonneg r)
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
  refine (hs.comp_injective hinj).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [pow_mul, Real.sq_sqrt hr, ← xiGamma_div_factorial, Complex.norm_real, Real.norm_eq_abs]

/-- `F(z²) = ξShift(z)`, where `F = egf xiGamma`. -/
theorem hasSum_egf_xiGamma_sq (z : ℂ) :
    HasSum (fun n => ((xiGamma n / n ! : ℝ) : ℂ) * (z ^ 2) ^ n) (xiShift z) := by
  have h := hasSum_taylorSeries_of_entire differentiable_xiShift 0 z
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
  have hzero : ∀ k ∉ Set.range (fun n : ℕ => 2 * n),
      (k ! : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k xiShift 0 = 0 := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact absurd ⟨n, show 2 * n = k by omega⟩ hk
      · exact ⟨n, hn⟩
    rw [iteratedDeriv_xiShift_odd, smul_zero, smul_zero]
  have h2 := (hinj.hasSum_iff hzero).mpr h
  refine h2.congr_fun fun n => ?_
  simp only [Function.comp_apply, sub_zero, smul_eq_mul]
  rw [xiGamma_div_factorial, ← pow_mul]
  ring

theorem egf_xiGamma_sq (z : ℂ) : egf xiGamma (z ^ 2) = xiShift z :=
  (hasSum_egf_xiGamma_sq z).tsum_eq

/-- GORZ, eq. (1): `(−1 + 4z²) Λ(1/2 + z) = ∑ γ(n) z^{2n} / n!` for `z ≠ ±1/2`. -/
theorem hasSum_xiGamma {z : ℂ} (h1 : z ≠ 1 / 2) (h2 : z ≠ -1 / 2) :
    HasSum (fun n => (xiGamma n : ℂ) * z ^ (2 * n) / (n ! : ℂ))
      ((-1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z)) := by
  rw [← xiShift_eq h1 h2]
  refine (hasSum_egf_xiGamma_sq z).congr_fun fun n => ?_
  push_cast
  rw [← pow_mul]
  ring

/-- `ζ(σ) < 0` for real `σ ∈ (1/10, 1)`, from PNT+'s Abel-summation formula
`ζ(s) = 1 + 1/(s−1) − s ∫_1^∞ {u} u^{−s−1} du`. -/
theorem riemannZeta_ofReal_ne_zero_of_mem {σ : ℝ} (h0 : 1 / 10 < σ) (h1 : σ < 1) :
    riemannZeta σ ≠ 0 := by
  have hdom : (σ : ℂ) ∈ zetaAbelContinuationDomain := by
    refine ⟨fun h => by have := congrArg Complex.re h; simp at this; linarith, ?_⟩
    simp only [zetaAbelContinuationReLower, ofReal_re]
    linarith
  rw [riemannZeta_eq_zetaAbelContinuationFormula _ hdom, zetaAbelContinuationFormula]
  have hI : ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel σ u =
      ((∫ u in Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [zetaAbelFractKernel]
    rw [ofReal_mul, ofReal_cpow (le_of_lt (lt_trans one_pos hu))]
    push_cast
    ring_nf
  set I : ℝ := ∫ u in Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (Int.fract_nonneg u) (Real.rpow_nonneg (le_of_lt (lt_trans one_pos hu)) _)
  rw [hI]
  have hval : (1 : ℂ) + 1 / (σ - 1) - σ * I = ((1 + 1 / (σ - 1) - σ * I : ℝ) : ℂ) := by push_cast; ring
  rw [hval, ofReal_ne_zero]
  have hneg : 1 + 1 / (σ - 1) < 0 := by
    have : 1 / (σ - 1) < -1 := by
      rw [div_lt_iff_of_neg (by linarith)]
      linarith
    linarith
  have : 0 ≤ σ * I := mul_nonneg (by linarith) hI0
  linarith

/-- `ξ` has no real zero. -/
theorem riemannXi_ofReal_ne_zero (σ : ℝ) : riemannXi σ ≠ 0 := by
  -- reduce to `σ ≥ 1/2` by the functional equation
  wlog hσ : 1 / 2 ≤ σ generalizing σ
  · have h := this (1 - σ) (by linarith)
    rwa [ofReal_sub, ofReal_one, riemannXi_one_sub] at h
  rcases eq_or_ne σ 1 with rfl | h1
  · rw [ofReal_one, show (1 : ℂ) = 1 - 0 by ring, riemannXi_one_sub, riemannXi_zero]
    norm_num
  have hs0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (show σ ≠ 0 by linarith)
  have hs1 : (σ : ℂ) ≠ 1 := by exact_mod_cast h1
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
  have hG : Gammaℝ σ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hz : riemannZeta σ ≠ 0 := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact riemannZeta_ofReal_ne_zero_of_mem (by linarith) h
    · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hL : completedRiemannZeta σ ≠ 0 := by
    intro h
    rw [riemannZeta_def_of_ne_zero hs0, h, zero_div] at hz
    exact hz rfl
  have : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs1
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs0 this) hL) two_ne_zero

/-- A nontrivial zero of `ζ` (not `1`, not a trivial zero) is a zero of `ξ`. -/
theorem riemannXi_eq_zero_of_riemannZeta {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : riemannXi s = 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hs
    norm_num at hs
  have hG : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    rcases n with _ | m
    · exact hs0 (by simpa using hn)
    · exact htriv ⟨m, by rw [hn]; push_cast; ring⟩
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 h1]
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hs
  rcases hs with h | h
  · rw [h]; ring
  · exact absurd h hG

/-- **Pólya's criterion, the direction "Jensen ⇒ RH".** If every Jensen polynomial `J^{d,0}_γ` of
GORZ's sequence `γ(n)` is hyperbolic, then the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_jensen (hJ : ∀ d, IsHyperbolic (jensenPoly xiGamma d 0)) :
    RiemannHypothesis := by
  intro s hs htriv h1
  have hxi := riemannXi_eq_zero_of_riemannZeta hs htriv h1
  have hF : ∃ w, egf xiGamma w ≠ 0 := by
    refine ⟨(-1 / 2 : ℂ) ^ 2, ?_⟩
    rw [egf_xiGamma_sq, xiShift, show (1 / 2 : ℂ) + -1 / 2 = 0 by ring, riemannXi_zero]
    norm_num
  have hz : egf xiGamma ((s - 1 / 2) ^ 2) = 0 := by
    rw [egf_xiGamma_sq, xiShift, show (1 / 2 : ℂ) + (s - 1 / 2) = s by ring, hxi, mul_zero]
  have him := im_eq_zero_of_jensen entireEgf_xiGamma hJ hF hz
  have him' : 2 * (s.re - 1 / 2) * s.im = 0 := by
    rw [sq, Complex.mul_im] at him
    simp at him
    linarith
  rcases mul_eq_zero.mp him' with h | h
  · linarith [mul_eq_zero.mp h |>.resolve_left two_ne_zero]
  · exfalso
    have hreal : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [h])
    rw [hreal] at hxi
    exact riemannXi_ofReal_ne_zero s.re hxi

/-- The same conclusion from hyperbolicity of all `J^{d,n}_γ`. -/
theorem riemannHypothesis_of_jensen_all (hJ : ∀ d n, IsHyperbolic (jensenPoly xiGamma d n)) :
    RiemannHypothesis :=
  riemannHypothesis_of_jensen fun d => hJ d 0

end JensenPolya
