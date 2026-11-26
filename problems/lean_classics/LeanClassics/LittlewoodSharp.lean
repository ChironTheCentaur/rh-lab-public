/-
# Littlewood (1925, 1928): under RH, `|ζ(1 + it)| ≤ (2e^γ + o(1)) log log t` and
# `1/|ζ(1 + it)| ≤ (12e^γ/π² + o(1)) log log t`

`zeta_one_line_sharp`: under `RiemannHypothesis`, for every `ε > 0` there is `T` such that for
`t ≥ T`, `‖ζ(1 + it)‖ ≤ (2e^γ + ε) log log t` and `‖ζ(1 + it)‖⁻¹ ≤ (12e^γ/π² + ε) log log t`;
`zeta_one_line_sharp_abs` is the same for `|t| ≥ T`. This sharpens
`LittlewoodOne.zeta_one_line_of_riemannHypothesis` (an unspecified constant) to Littlewood's constants.

Proof. Fix `a > 2`, `σ₀ = 3/4 − 1/(2a)` (so `a(1 − σ₀) > 1`), `X = (log t)^a`, `Y = ⌊X/2⌋`.
* `log_norm_zeta_approx`: `log |ζ(1 + it)| = Re ∑_{n < 2X} Λ(n) w(n)/(log n · n^{1+it}) + o(1)`.
* `short_range`: `w(n) = 1` for `n ≤ Y`, and `∑_{Y < n ≤ 2X+1} Λ(n)/(n log n) ≤ (log 12 + 2C)/log Y`
  (`Zeta23.Cheb.mertensFirst`), so the sum may be cut at `Y` (`Rsum`).
* `R_bounds`: `±Re ∑_{n ≤ Y} …` are at most `∑_{p ≤ Y} −log(1 − 1/p)`, resp. `∑_{p ≤ Y} log(1 + 1/p)`, up
  to `o(1)`; `log(1 + 1/p) = −log(1 − 1/p) + log(1 − 1/p²)`.
* `MertensThird.tendsto_prod_div_log` (`∏_{p ≤ Y} (1 − 1/p)⁻¹ ~ e^γ log Y`), Mathlib's Euler product
  for `ζ(2) = π²/6` (`∏_{p ≤ Y} (1 − 1/p²) → 6/π²`) and `log Y ≤ a log log t` give
  `limsup |ζ(1 + it)|^{±1}/log log t ≤ a e^γ`, resp. `6a e^γ/π²`; then let `a ↓ 2`.

Sources: J. E. Littlewood, "On the Riemann zeta-function", Proc. London Math. Soc. (2) 24 (1925),
175–201, and "On the function 1/ζ(1 + ti)", Proc. London Math. Soc. (2) 27 (1928), 349–357; the two
constants as quoted (with these references) in the introduction of arXiv:2602.06199. The original
papers were not read. The proof here is the smoothed-Perron route of `LittlewoodOne`, not Littlewood's.
Not proved: the matching Ω-results (`limsup ≥ e^γ`, `6e^γ/π²`), which are unconditional.
-/
import LeanClassics.LittlewoodSharpLog
import LeanClassics.LittlewoodSharpEuler
import LeanClassics.MertensThird

open Complex Real Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.LittlewoodSharp

open LittlewoodOne

/-! ### 1. Cutting the smoothed sum at `Y = ⌊X/2⌋` -/

/-- The sum `∑_{n ≤ Y} Λ(n)/(log n · n^{1+it})`. -/
def Rsum (Y : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (Y + 1), ((Λ n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + t * I))

/-- `|P(1) − R| ≤ (log 12 + 2(log 4 + 4))/log Y` for `X ≥ 8`. -/
lemma short_range {ν : ℝ → ℝ} (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {X : ℝ} (hX : 8 ≤ X) (t : ℝ) :
    ‖Psum (fun n : ℕ => Smooth1 ν (1 / 2) (n / X)) ⌈2 * X⌉₊ t 1 - Rsum ⌊X / 2⌋₊ t‖ ≤
      (Real.log 12 + 2 * (Real.log 4 + 4)) / Real.log ⌊X / 2⌋₊ := by
  have hX0 : 0 < X := by linarith
  set w : ℕ → ℝ := fun n => Smooth1 ν (1 / 2) (n / X) with hw
  set Y : ℕ := ⌊X / 2⌋₊ with hY
  set B : ℕ := ⌈2 * X⌉₊ with hB
  have hYle : (Y : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
  have hYge : X / 4 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one (X / 2); rw [← hY] at this; linarith
  have hY2 : (2 : ℝ) ≤ Y := by linarith
  have hBge : 2 * X ≤ (B : ℝ) := Nat.le_ceil _
  have hBle : (B : ℝ) ≤ 3 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * X by linarith); rw [← hB] at this; linarith
  have hYB : Y + 1 ≤ B := by
    have : (Y : ℝ) + 1 ≤ B := by linarith
    exact_mod_cast this
  obtain ⟨c, -, hc, hbelow⟩ := Smooth1Properties_below suppν mass_one
  have hw1 : ∀ n : ℕ, 1 ≤ n → n ≤ Y → w n = 1 := by
    intro n hn1 hnY
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    apply hbelow (1 / 2) _ (by norm_num) (div_pos hnR hX0)
    rw [hc]
    have hnY' : (n : ℝ) ≤ Y := by exact_mod_cast hnY
    have : (n : ℝ) / X ≤ 1 / 2 := by rw [div_le_iff₀ hX0]; linarith
    linarith [Real.log_two_lt_d9]
  -- split P(1) at Y
  have hsplit : Psum w B t 1 = Rsum Y t +
      ∑ n ∈ Finset.Ico (Y + 1) B, (coef w n : ℂ) * (n : ℂ) ^ (-(1 + t * I)) := by
    unfold Psum Rsum
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (Y + 1)) hYB,
      ← Finset.range_eq_Ico]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [coef]
    · rw [coef, hw1 n hn0 (by omega)]; push_cast; ring
  rw [hsplit, add_sub_cancel_left]
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  -- each term is at most Λ(n)/n / log Y
  have hterm : ∀ n ∈ Finset.Ico (Y + 1) B,
      ‖(coef w n : ℂ) * (n : ℂ) ^ (-(1 + t * I))‖ ≤ Λ n / n / Real.log Y := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnY : (Y : ℝ) < n := by exact_mod_cast (by omega : Y < n)
    have hlog : Real.log Y ≤ Real.log n := Real.log_le_log (by linarith) hnY.le
    have hln : 0 < Real.log n := lt_of_lt_of_le hlY hlog
    have hw0 := Smooth1Nonneg νpos (div_pos hnR hX0) (by norm_num : (0 : ℝ) < 1 / 2)
    have hw1' := Smooth1LeOne νpos mass_one (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hnR hX0)
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    rw [norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos hn0, Real.norm_eq_abs, coef,
      abs_of_nonneg (by positivity)]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [Real.rpow_neg_one]
    calc Λ n / Real.log n * w n * (n : ℝ)⁻¹ ≤ Λ n / Real.log n * 1 * (n : ℝ)⁻¹ := by gcongr
      _ = Λ n / n / Real.log n := by ring
      _ ≤ Λ n / n / Real.log Y := div_le_div_of_nonneg_left (by positivity) hlY hlog
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hlY.le
  -- ∑_{Y < n < B} Λ(n)/n ≤ log B − log Y + 2C
  have hmB := Zeta23.Cheb.mertensFirst (x := (B : ℝ)) (by linarith)
  have hmY := Zeta23.Cheb.mertensFirst (x := (Y : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hmB hmY
  have hsub : ∑ n ∈ Finset.Ico (Y + 1) B, Λ n / (n : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 B, Λ n / (n : ℝ) - ∑ n ∈ Finset.Ioc 0 Y, Λ n / (n : ℝ) := by
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le Y) (by omega : Y ≤ B), add_sub_cancel_left]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
      (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢; omega
  have hratio : Real.log B - Real.log Y ≤ Real.log 12 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  linarith [(abs_le.mp hmB).2, (abs_le.mp hmY).1]

/-! ### 2. The product limits -/

lemma primesBelow_eq_Icc (Y : ℕ) :
    Nat.primesBelow (Y + 1) = (Finset.Icc 0 ⌊(Y : ℝ)⌋₊).filter Nat.Prime := by
  rw [Nat.floor_natCast, Nat.primesBelow, Nat.range_succ_eq_Icc_zero]

/-- `∏_{p ≤ Y} (1 − 1/p)⁻¹ / log Y → e^γ` along the naturals. -/
lemma tendsto_prod1 :
    Tendsto (fun Y : ℕ => (∏ p ∈ Nat.primesBelow (Y + 1), (1 - 1 / (p : ℝ))⁻¹) / Real.log Y)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  refine (MertensThird.tendsto_prod_div_log.comp tendsto_natCast_atTop_atTop).congr fun Y => ?_
  simp only [Function.comp, primesBelow_eq_Icc]

/-- `∏_{p ≤ Y} (1 − 1/p²) → 6/π²`. -/
lemma tendsto_prod2 :
    Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow (Y + 1), (1 - 1 / (p : ℝ) ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have h := (riemannZeta_eulerProduct (s := 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  rw [riemannZeta_two] at h
  have hre := (Complex.continuous_re.tendsto _).comp h
  have e : ∀ Y : ℕ, (Complex.re ∘ (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)
      ∘ (fun Y => Y + 1)) Y = (∏ p ∈ Nat.primesBelow (Y + 1), (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
    intro Y
    simp only [Function.comp]
    have : ∀ p : ℕ, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ = (((1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      intro p
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast; ring
    simp_rw [this]
    rw [← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_inv_distrib]
  have hre' := hre.congr e
  have hpi : ((π : ℂ) ^ 2 / 6).re = Real.pi ^ 2 / 6 := by
    rw [show (π : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hpi] at hre'
  have := hre'.inv₀ (by positivity)
  simpa [inv_inv] using this

/-! ### 3. The main estimate for fixed `a > 2` -/

lemma sqrt_div_tendsto :
    Tendsto (fun y : ℝ => 2 * (1 + Real.log y) / Real.sqrt y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun y : ℝ => 1 / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).inv_tendsto_atTop.congr
      fun y => by simp [one_div]
  have := (h2.add h1).const_mul 2
  rw [show (2 : ℝ) * (0 + 0) = 0 by ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [Real.sqrt_eq_rpow]; ring

/-- **Under RH**, for fixed `a > 2` and `δ > 0`, eventually
`|ζ(1 + it)| ≤ (a e^γ + δ) log log t` and `|ζ(1 + it)|⁻¹ ≤ (6a e^γ/π² + δ) log log t`. -/
theorem zeta_one_line_of_gt_two (hRH : RiemannHypothesis) {a : ℝ} (ha : 2 < a) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ t : ℝ in atTop,
      ‖riemannZeta (1 + t * I)‖ ≤ (a * Real.exp Real.eulerMascheroniConstant + δ) *
          Real.log (Real.log t) ∧
        ‖riemannZeta (1 + t * I)‖⁻¹ ≤
          (6 * a * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + δ) *
            Real.log (Real.log t) := by
  obtain ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set σ₀ : ℝ := 3 / 4 - 1 / (2 * a) with hσ₀
  have ha0 : 0 < a := by linarith
  have h2a : 1 / (2 * a) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ₀1 : 1 / 2 < σ₀ := by rw [hσ₀]; linarith
  have hσ₀2 : σ₀ ≤ 3 / 4 := by rw [hσ₀]; linarith [show 0 < 1 / (2 * a) by positivity]
  have hκ : 1 < a * (1 - σ₀) := by
    rw [hσ₀, show a * (1 - (3 / 4 - 1 / (2 * a))) = a / 4 + 1 / 2 by field_simp; ring]; linarith
  set κ : ℝ := a * (1 - σ₀) - 1 with hκdef
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  obtain ⟨K, T, hK, hT8, happrox⟩ :=
    log_norm_zeta_approx hRH diffν νpos ν_supp mass_one ha.le hσ₀1 hσ₀2 hκ
  set γe : ℝ := Real.exp Real.eulerMascheroniConstant with hγe
  set C₀ : ℝ := Real.log 12 + 2 * (Real.log 4 + 4) with hC₀
  -- the functions of t
  set L : ℝ → ℝ := fun t => Real.log t with hL
  set X : ℝ → ℝ := fun t => L t ^ a with hX
  set Y : ℝ → ℕ := fun t => ⌊X t / 2⌋₊ with hY
  set e : ℝ → ℝ := fun t => K * L t ^ (-κ) + K / Real.log (X t / 2) +
    C₀ / Real.log (Y t) + 2 * (1 + Real.log (Y t)) / Real.sqrt (Y t) with he
  set Q₁ : ℕ → ℝ := fun Y => ∏ p ∈ Nat.primesBelow (Y + 1), (1 - 1 / (p : ℝ))⁻¹ with hQ₁
  set Q₂ : ℕ → ℝ := fun Y => ∏ p ∈ Nat.primesBelow (Y + 1), (1 - 1 / (p : ℝ) ^ 2) with hQ₂
  -- limits
  have hLt : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hXt : Tendsto X atTop atTop := (tendsto_rpow_atTop ha0).comp hLt
  have hX2t : Tendsto (fun t => X t / 2) atTop atTop := hXt.atTop_div_const (by norm_num)
  have hYt : Tendsto Y atTop atTop := (tendsto_nat_floor_atTop (α := ℝ)).comp hX2t
  have hYRt : Tendsto (fun t => (Y t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hYt
  have het : Tendsto e atTop (𝓝 0) := by
    have t1 : Tendsto (fun t => K * L t ^ (-κ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hκ0).comp hLt).const_mul K
    have t2 : Tendsto (fun t => K / Real.log (X t / 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hX2t)).const_mul K)
    have t3 : Tendsto (fun t => C₀ / Real.log (Y t)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hYRt)).const_mul C₀)
    have t4 := sqrt_div_tendsto.comp hYRt
    have := ((t1.add t2).add t3).add t4
    simpa [he] using this
  have hf1 : Tendsto (fun t => a * (Q₁ (Y t) / Real.log (Y t)) * Real.exp (e t)) atTop
      (𝓝 (a * γe * Real.exp 0)) :=
    ((tendsto_prod1.comp hYt).const_mul a).mul ((Real.continuous_exp.tendsto 0).comp het)
  have hf2 : Tendsto (fun t => a * (Q₁ (Y t) / Real.log (Y t)) * Q₂ (Y t) * Real.exp (e t))
      atTop (𝓝 (a * γe * (6 / Real.pi ^ 2) * Real.exp 0)) :=
    ((((tendsto_prod1.comp hYt).const_mul a).mul (tendsto_prod2.comp hYt))).mul
      ((Real.continuous_exp.tendsto 0).comp het)
  rw [Real.exp_zero, mul_one] at hf1 hf2
  have hev1 := (tendsto_order.1 hf1).2 _ (lt_add_of_pos_right (a * γe) hδ)
  have hev2 := (tendsto_order.1 hf2).2 _
    (lt_add_of_pos_right (a * γe * (6 / Real.pi ^ 2)) hδ)
  -- large t: X ≥ 8 and log log t > 0
  have hX8 : ∀ᶠ t in atTop, 8 ≤ X t := hXt.eventually_ge_atTop 8
  have hL3 : ∀ᶠ t in atTop, 3 ≤ L t := hLt.eventually_ge_atTop 3
  filter_upwards [hev1, hev2, hX8, hL3, eventually_ge_atTop T] with t h1 h2 hX8t hL3t hTt
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) hTt
  have hLpos : 0 < L t := by linarith
  have hLL : 0 < Real.log (L t) := Real.log_pos (by linarith)
  have hYge : X t / 4 ≤ (Y t : ℝ) := by
    have := Nat.lt_floor_add_one (X t / 2); simp only [hY]; linarith
  have hYle : (Y t : ℝ) ≤ X t := by
    have := Nat.floor_le (show 0 ≤ X t / 2 by linarith); simp only [hY]; linarith
  have hY2 : (2 : ℝ) ≤ Y t := by linarith
  have hY1 : 1 ≤ Y t := by exact_mod_cast (show (1 : ℝ) ≤ Y t by linarith)
  have hlY : 0 < Real.log (Y t) := Real.log_pos (by linarith)
  have hlogY : Real.log (Y t) ≤ a * Real.log (L t) := by
    rw [← Real.log_rpow hLpos]
    exact Real.log_le_log (by linarith) hYle
  -- the three approximations
  have hA := happrox t hTt
  have hS := short_range νpos ν_supp mass_one hX8t t
  obtain ⟨hR1, hR2⟩ := R_bounds t hY1
  set P1 := (Psum (fun n : ℕ => Smooth1 ν (1 / 2) (n / Real.log t ^ a))
    ⌈2 * Real.log t ^ a⌉₊ t 1).re with hP1
  have hPR : |P1 - (Rsum (Y t) t).re| ≤ C₀ / Real.log (Y t) := by
    rw [hP1, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hS
  have hRdef : (Rsum (Y t) t).re = (∑ n ∈ Finset.range (Y t + 1),
      ((Λ n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + t * I))).re := rfl
  rw [← hRdef] at hR1 hR2
  set S1 := ∑ p ∈ Nat.primesBelow (Y t + 1), -Real.log (1 - 1 / (p : ℝ)) with hS1
  have hpos1 : ∀ p ∈ Nat.primesBelow (Y t + 1), 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hpos2 : ∀ p ∈ Nat.primesBelow (Y t + 1), 0 < 1 - 1 / (p : ℝ) ^ 2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hQ₁pos : 0 < Q₁ (Y t) := Finset.prod_pos fun p hp => inv_pos.mpr (hpos1 p hp)
  have hQ₂pos : 0 < Q₂ (Y t) := Finset.prod_pos fun p hp => hpos2 p hp
  have hlogQ₁ : Real.log (Q₁ (Y t)) = S1 := by
    rw [hQ₁, Real.log_prod fun p hp => (inv_pos.mpr (hpos1 p hp)).ne']
    exact Finset.sum_congr rfl fun p _ => Real.log_inv _
  have hlogQ₂ : ∑ p ∈ Nat.primesBelow (Y t + 1), Real.log (1 + 1 / (p : ℝ)) =
      S1 + Real.log (Q₂ (Y t)) := by
    rw [hQ₂, Real.log_prod fun p hp => (hpos2 p hp).ne', hS1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := hpos1 p hp
    have hp0 : 0 < 1 + 1 / (p : ℝ) := by positivity
    rw [show 1 - 1 / (p : ℝ) ^ 2 = (1 - 1 / p) * (1 + 1 / p) by ring,
      Real.log_mul h1.ne' hp0.ne']
    ring
  have he_def : e t = K * Real.log t ^ (-κ) + K / Real.log (Real.log t ^ a / 2) +
      C₀ / Real.log (Y t) + 2 * (1 + Real.log (Y t)) / Real.sqrt (Y t) := rfl
  have hz1 : riemannZeta (1 + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
  have hn1 : 0 < ‖riemannZeta (1 + t * I)‖ := norm_pos_iff.mpr hz1
  have hup : Real.log ‖riemannZeta (1 + t * I)‖ ≤ Real.log (Q₁ (Y t)) + e t := by
    rw [hlogQ₁, he_def]
    linarith [(abs_le.mp hA).2, (abs_le.mp hPR).2]
  have hdown : -Real.log ‖riemannZeta (1 + t * I)‖ ≤
      Real.log (Q₁ (Y t)) + Real.log (Q₂ (Y t)) + e t := by
    rw [hlogQ₁, he_def]
    linarith [(abs_le.mp hA).1, (abs_le.mp hPR).1, hlogQ₂]
  have hratio : ∀ q : ℝ, 0 ≤ q → q * Real.log (Y t) ≤ a * q * Real.log (L t) := by
    intro q hq
    calc q * Real.log (Y t) ≤ q * (a * Real.log (L t)) := mul_le_mul_of_nonneg_left hlogY hq
      _ = a * q * Real.log (L t) := by ring
  constructor
  · have hb : ‖riemannZeta (1 + t * I)‖ ≤ Q₁ (Y t) * Real.exp (e t) := by
      calc ‖riemannZeta (1 + t * I)‖ = Real.exp (Real.log ‖riemannZeta (1 + t * I)‖) :=
            (Real.exp_log hn1).symm
        _ ≤ Real.exp (Real.log (Q₁ (Y t)) + e t) := Real.exp_le_exp.mpr hup
        _ = _ := by rw [Real.exp_add, Real.exp_log hQ₁pos]
    have hq : 0 ≤ Q₁ (Y t) / Real.log (Y t) * Real.exp (e t) := by positivity
    calc ‖riemannZeta (1 + t * I)‖ ≤ Q₁ (Y t) * Real.exp (e t) := hb
      _ = (Q₁ (Y t) / Real.log (Y t) * Real.exp (e t)) * Real.log (Y t) := by
          field_simp
      _ ≤ a * (Q₁ (Y t) / Real.log (Y t) * Real.exp (e t)) * Real.log (L t) := hratio _ hq
      _ = (a * (Q₁ (Y t) / Real.log (Y t)) * Real.exp (e t)) * Real.log (L t) := by ring
      _ ≤ (a * γe + δ) * Real.log (L t) := mul_le_mul_of_nonneg_right h1.le hLL.le
      _ = _ := rfl
  · have hb : ‖riemannZeta (1 + t * I)‖⁻¹ ≤ Q₁ (Y t) * Q₂ (Y t) * Real.exp (e t) := by
      calc ‖riemannZeta (1 + t * I)‖⁻¹ = Real.exp (-Real.log ‖riemannZeta (1 + t * I)‖) := by
            rw [Real.exp_neg, Real.exp_log hn1]
        _ ≤ Real.exp (Real.log (Q₁ (Y t)) + Real.log (Q₂ (Y t)) + e t) :=
            Real.exp_le_exp.mpr hdown
        _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hQ₁pos, Real.exp_log hQ₂pos]
    have hq : 0 ≤ Q₁ (Y t) / Real.log (Y t) * Q₂ (Y t) * Real.exp (e t) := by positivity
    have e6 : a * γe * (6 / Real.pi ^ 2) + δ = 6 * a * γe / Real.pi ^ 2 + δ := by ring
    calc ‖riemannZeta (1 + t * I)‖⁻¹ ≤ Q₁ (Y t) * Q₂ (Y t) * Real.exp (e t) := hb
      _ = (Q₁ (Y t) / Real.log (Y t) * Q₂ (Y t) * Real.exp (e t)) * Real.log (Y t) := by
          field_simp
      _ ≤ a * (Q₁ (Y t) / Real.log (Y t) * Q₂ (Y t) * Real.exp (e t)) * Real.log (L t) :=
          hratio _ hq
      _ = (a * (Q₁ (Y t) / Real.log (Y t)) * Q₂ (Y t) * Real.exp (e t)) * Real.log (L t) := by
          ring
      _ ≤ (a * γe * (6 / Real.pi ^ 2) + δ) * Real.log (L t) :=
          mul_le_mul_of_nonneg_right h2.le hLL.le
      _ = _ := by rw [e6]

/-! ### 4. Littlewood's constants -/

/-- **Littlewood (1925, 1928).** Under the Riemann hypothesis, for every `ε > 0` and all large `t`,
`|ζ(1 + it)| ≤ (2e^γ + ε) log log t` and `1/|ζ(1 + it)| ≤ (12e^γ/π² + ε) log log t`. -/
theorem zeta_one_line_sharp (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (1 + t * I)‖ ≤
          (2 * Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log t) ∧
        ‖riemannZeta (1 + t * I)‖⁻¹ ≤
          (12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + ε) *
            Real.log (Real.log t) := by
  set γe : ℝ := Real.exp Real.eulerMascheroniConstant with hγe
  have hγ0 : 0 < γe := Real.exp_pos _
  set η : ℝ := ε / (2 * γe) with hη
  have hη0 : 0 < η := by positivity
  have hev := zeta_one_line_of_gt_two hRH (a := 2 + η) (by linarith) (δ := ε / 2) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hev.and (eventually_ge_atTop (Real.exp (Real.exp 1))))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨⟨h1, h2⟩, hte⟩ := hT t ht
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) hte
  have hLe : Real.exp 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr hte
  have hLL : 0 ≤ Real.log (Real.log t) :=
    Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe)
  have hηγ : η * γe = ε / 2 := by rw [hη]; field_simp
  have hpi : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  constructor
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hLL)
    nlinarith
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ hLL)
    have e : 6 * (2 + η) * γe / Real.pi ^ 2 = 12 * γe / Real.pi ^ 2 + (η * γe) * (6 / Real.pi ^ 2) := by
      ring
    rw [e, hηγ]
    nlinarith

lemma conj_one_add' (t : ℝ) :
    (starRingEnd ℂ) ((1 : ℂ) + ((-t : ℝ) : ℂ) * I) = (1 : ℂ) + (t : ℂ) * I := by
  apply Complex.ext <;> simp

/-- **Littlewood (1925, 1928)**, both signs of `t`. -/
theorem zeta_one_line_sharp_abs (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| →
      ‖riemannZeta (1 + t * I)‖ ≤
          (2 * Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log |t|) ∧
        ‖riemannZeta (1 + t * I)‖⁻¹ ≤
          (12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 + ε) *
            Real.log (Real.log |t|) := by
  obtain ⟨T, h⟩ := zeta_one_line_sharp hRH hε
  refine ⟨T, fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact h t ht
  · rw [abs_of_neg h0] at ht ⊢
    rw [← conj_one_add' t, riemannZeta_conj, Complex.norm_conj]
    exact h (-t) ht

end LeanClassics.LittlewoodSharp
