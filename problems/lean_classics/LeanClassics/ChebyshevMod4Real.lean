import LeanClassics.ChebyshevMod4Basic
import LeanClassics.Polya

/-!
# `L(σ, χ₄) > 0` for every real `σ > 0`

Rung R1c of the mod-4 Chebyshev-bias ladder (`chebyshev-bias-mod4-2026-11-26/): the one
analytic input Landau's method needs beyond the ζ template (`RealZeros.riemannZeta_ne_zero_of_mem_Ioo`).

Proof. Pair the terms of the Dirichlet series: `g_k(s) = (4k+1)^{−s} − (4k+3)^{−s}`. By the mean value bound
(`Polya.cpow_neg_sub_le'`) `|g_k(s)| ≤ 2|s| (4k+1)^{−Re s−1}`, so `G(s) = Σ_k g_k(s)` converges locally
uniformly and is holomorphic on `Re s > 0`. For `Re s > 1` regrouping the absolutely convergent series
`Σ χ₄(n) n^{−s}` (even terms vanish; odd terms split by `n mod 4`) gives `G(s) = L(s, χ₄)`, so by the identity
theorem `G = L(·, χ₄)` on the connected half-plane `Re s > 0` (Mathlib's `LFunction` is entire for `χ₄ ≠ 1`).
At real `σ > 0` every `g_k(σ)` is a positive real number, so `L(σ, χ₄) = Σ g_k(σ) > 0`.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace LeanClassics.ChebyshevMod4

/-- `g_k(s) = (4k+1)^{−s} − (4k+3)^{−s}`. -/
def gpair (k : ℕ) (s : ℂ) : ℂ := ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)

/-- The paired series `G(s) = Σ_k g_k(s)`. -/
def Gpair (s : ℂ) : ℂ := ∑' k : ℕ, gpair k s

lemma norm_gpair_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖gpair k s‖ ≤ 2 * ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hx : (0 : ℝ) < ((4 * k + 1 : ℕ) : ℝ) := by positivity
  have hxy : ((4 * k + 1 : ℕ) : ℝ) ≤ ((4 * k + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * k + 1 ≤ 4 * k + 3 by omega)
  have h := Polya.cpow_neg_sub_le' hx hxy hs0 (by linarith)
  rw [Complex.ofReal_natCast, Complex.ofReal_natCast,
    show ((4 * k + 3 : ℕ) : ℝ) - ((4 * k + 1 : ℕ) : ℝ) = 2 by push_cast; ring] at h
  have hmono : ((4 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (show k + 1 ≤ 4 * k + 1 by omega)) (by linarith)
  rw [gpair]
  calc _ ≤ ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-s.re - 1) * 2 := h
    _ ≤ ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1) * 2 := by gcongr
    _ = 2 * ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma summable_shift_rpow {p : ℝ} (hp : p < -1) : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ p :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)

lemma summable_gpair {s : ℂ} (hs : 0 < s.re) : Summable fun k => gpair k s :=
  Summable.of_norm_bounded ((summable_shift_rpow (p := -s.re - 1) (by linarith)).mul_left (2 * ‖s‖))
    fun k => norm_gpair_le k hs

lemma gpair_differentiable (k : ℕ) : Differentiable ℂ (gpair k) := by
  intro s
  have h1 : ((4 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 4 * k + 1 ≠ 0 by omega)
  have h3 : ((4 * k + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 4 * k + 3 ≠ 0 by omega)
  exact ((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
    ((differentiableAt_id.neg).const_cpow (Or.inl h3))

lemma Gpair_differentiableOn : DifferentiableOn ℂ Gpair {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set σ₀ : ℝ := s.re / 2
  have hσ₀ : 0 < σ₀ := by positivity
  have hV : IsOpen {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsV : s ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} := ⟨by simp [σ₀]; linarith, by linarith⟩
  have hsum : Summable fun k : ℕ => 2 * (‖s‖ + 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) :=
    (summable_shift_rpow (by linarith)).mul_left _
  have hbd : ∀ (k : ℕ), ∀ z ∈ {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1},
      ‖gpair k z‖ ≤ 2 * (‖s‖ + 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) := by
    rintro k z ⟨hre, hn⟩
    refine (norm_gpair_le k (by linarith)).trans ?_
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
    have h2 : ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hk (by linarith)
    have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1) := by positivity
    calc 2 * ‖z‖ * ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1)
        ≤ 2 * (‖s‖ + 1) * ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1) := by gcongr
      _ ≤ 2 * (‖s‖ + 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) := by gcongr
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, gpair k w)
      {z : ℂ | σ₀ < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
    differentiableOn_tsum_of_summable_norm hsum
      (fun k => (gpair_differentiable k).differentiableOn) hV hbd
  exact (hd.differentiableAt (hV.mem_nhds hsV)).differentiableWithinAt

/-! ### `G = L(·, χ₄)` on `Re s > 1` -/

lemma term_chi4_two_mul (s : ℂ) (k : ℕ) : term (fun n => chi4 n) s (2 * k) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [term_of_ne_zero (by omega), chi4_natCast]
  have h1 : ¬ (2 * k) % 4 = 1 := by omega
  have h3 : ¬ (2 * k) % 4 = 3 := by omega
  simp [h1, h3]

lemma term_chi4_four_mul_add_one (s : ℂ) (k : ℕ) :
    term (fun n => chi4 n) s (4 * k + 1) = ((4 * k + 1 : ℕ) : ℂ) ^ (-s) := by
  rw [term_of_ne_zero (by omega), chi4_natCast, ite_eq_left (by omega), Complex.cpow_neg]
  simp

lemma term_chi4_four_mul_add_three (s : ℂ) (k : ℕ) :
    term (fun n => chi4 n) s (4 * k + 3) = -((4 * k + 3 : ℕ) : ℂ) ^ (-s) := by
  rw [term_of_ne_zero (by omega), chi4_natCast, ite_eq_right (by omega), ite_eq_left (by omega),
    Complex.cpow_neg]
  simp [neg_div]

lemma Gpair_eq_LFunction_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    Gpair s = DirichletCharacter.LFunction chi4 s := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi4 hs]
  set f : ℕ → ℂ := term (fun n => chi4 n) s with hf
  have hsum : Summable f := DirichletCharacter.LSeriesSummable_of_one_lt_re chi4 hs
  have hu : Summable fun k : ℕ => ((4 * k + 1 : ℕ) : ℂ) ^ (-s) := by
    have := hsum.comp_injective (i := fun k : ℕ => 4 * k + 1) (fun a b h => by simp at h; omega)
    exact this.congr fun k => by simp only [Function.comp, hf, term_chi4_four_mul_add_one]
  have hv : Summable fun k : ℕ => ((4 * k + 3 : ℕ) : ℂ) ^ (-s) := by
    have := (hsum.comp_injective (i := fun k : ℕ => 4 * k + 3) (fun a b h => by simp at h; omega)).neg
    exact this.congr fun k => by simp only [Function.comp, hf, term_chi4_four_mul_add_three, neg_neg]
  have he : HasSum (fun k => f (2 * k)) 0 := by
    have : (fun k => f (2 * k)) = fun _ => 0 := funext fun k => term_chi4_two_mul s k
    rw [this]; exact hasSum_zero
  have hoo : HasSum (fun m => f (2 * m + 1))
      (∑' k, ((4 * k + 1 : ℕ) : ℂ) ^ (-s) + -∑' k, ((4 * k + 3 : ℕ) : ℂ) ^ (-s)) := by
    have h1 : HasSum (fun k => f (2 * (2 * k) + 1)) (∑' k, ((4 * k + 1 : ℕ) : ℂ) ^ (-s)) := by
      convert hu.hasSum using 1
      funext k
      rw [show 2 * (2 * k) + 1 = 4 * k + 1 by ring]
      exact term_chi4_four_mul_add_one s k
    have h3 : HasSum (fun k => f (2 * (2 * k + 1) + 1)) (-∑' k, ((4 * k + 3 : ℕ) : ℂ) ^ (-s)) := by
      convert hv.hasSum.neg using 1
      funext k
      rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring]
      exact term_chi4_four_mul_add_three s k
    exact HasSum.even_add_odd (f := fun m => f (2 * m + 1)) h1 h3
  have hall := HasSum.even_add_odd he hoo
  rw [zero_add] at hall
  show Gpair s = ∑' n, f n
  rw [hall.tsum_eq, Gpair, ← sub_eq_add_neg, ← hu.tsum_sub hv]
  rfl

/-! ### The identity theorem and positivity -/

lemma Gpair_eq_LFunction {s : ℂ} (hs : 0 < s.re) :
    Gpair s = DirichletCharacter.LFunction chi4 s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : AnalyticOnNhd ℂ Gpair {s : ℂ | 0 < s.re} := Gpair_differentiableOn.analyticOnNhd hU
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi4) {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableOn.analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  refine hG.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected h2 ?_ hs
  have : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [this] with w hw using Gpair_eq_LFunction_of_one_lt hw

lemma gpair_ofReal (k : ℕ) (σ : ℝ) :
    gpair k σ = ((((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [gpair, Complex.ofReal_sub, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_cpow (by positivity)]
  push_cast
  ring

/-- **`L(σ, χ₄)` has positive real part (it is in fact a positive real number) for every real `σ > 0`.** -/
theorem LFunction_chi4_re_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < (DirichletCharacter.LFunction chi4 σ).re := by
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hpos : ∀ k : ℕ, 0 < ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) := fun k =>
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity)
      (by exact_mod_cast (show 4 * k + 1 < 4 * k + 3 by omega)) (by linarith))
  have hsum : Summable fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) := by
    refine (Complex.reCLM.summable (summable_gpair hσ')).congr fun k => ?_
    simp [gpair_ofReal]
  have hre : (Gpair σ).re = ∑' k : ℕ, (((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ)) := by
    rw [Gpair, Complex.re_tsum (summable_gpair hσ')]
    simp only [gpair_ofReal, Complex.ofReal_re]
  rw [← Gpair_eq_LFunction hσ', hre]
  exact hsum.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)

/-- **`L(σ, χ₄) ≠ 0` for every real `σ > 0`.** -/
theorem LFunction_chi4_ne_zero_of_pos {σ : ℝ} (hσ : 0 < σ) :
    DirichletCharacter.LFunction chi4 σ ≠ 0 := fun h => by
  have := LFunction_chi4_re_pos hσ
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

end LeanClassics.ChebyshevMod4
