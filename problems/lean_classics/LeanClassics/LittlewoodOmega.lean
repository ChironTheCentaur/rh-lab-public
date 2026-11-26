/-
# Littlewood's Ω-results on the 1-line (unconditional)

* `zeta_one_line_omega`: for every `ε > 0` there are arbitrarily large `t` with
  `|ζ(1 + it)| ≥ (e^γ − ε) log log t`.
* `inv_zeta_one_line_omega`: for every `ε > 0` there are arbitrarily large `t` with
  `1/|ζ(1 + it)| ≥ (6e^γ/π² − ε) log log t`.

So the constants `2e^γ` and `12e^γ/π²` of `LittlewoodSharp` (under RH) are within a factor 2 of the
truth, and `ζ(1+it)^{±1} = O(log log t)` (`LittlewoodOne`, under RH) cannot be improved to
`o(log log t)`. These are Littlewood's (1926) and Titchmarsh's (Theorem 8.9) Ω-results,
Titchmarsh §8.8–8.9; the proofs here are not theirs.

Proof. Take `y = 2^n`, `M = n² + 1`, `σ = 1 + y^{−4}`, `η = 1/y`. `core_sigma` (a quantitative
Kronecker theorem via a Fejér product kernel) gives `t ∈ [T, 2T]`, `log T ≤ 15 y M`, with
`|ζ(σ + it)| ≥ e^{−ε₁} ∏_{p ≤ y} (1 − 1/p)⁻¹` (`w = 1`), resp.
`|ζ(σ + it)| ≤ e^{ε₁} ∏_{p ≤ y} (1 + 1/p)⁻¹` (`w = −1`), where
`ε₁ = 2y^{−4}(y+1) + 4(1 + log y)/M + 2/y → 0`. Moving to `σ = 1` costs
`|ζ(σ+it) − ζ(1+it)| ≤ C (log t)² y^{−4} → 0` (PNT+'s `ζ′ = O(log² t)`). Finally
`∏_{p≤y}(1 − 1/p)⁻¹ ~ e^γ log y`, `∏_{p≤y}(1 + 1/p) ~ (6/π²) e^γ log y` (Mertens, `MertensThird`)
and `log log t ≤ log(15 y M) ~ log y`.
-/
import LeanClassics.LittlewoodOmegaSigma
import LeanClassics.LittlewoodSharp
import Zeta23.FromPNTPlus.ZetaBounds

open Complex Real Finset Filter Topology

noncomputable section

namespace LeanClassics.LittlewoodOmega

/-! ### From `σ = 1 + δ` to `σ = 1` -/

/-- `|ζ(1 + δ + it) − ζ(1 + it)| ≤ C (log t)² δ` for `t > 3`, `0 ≤ δ ≤ 1`. -/
lemma transfer : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 < t → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    ‖riemannZeta (((1 + δ : ℝ) : ℂ) + t * I) - riemannZeta (1 + t * I)‖ ≤
      C * Real.log t ^ 2 * δ := by
  obtain ⟨A, hA, C, hC, h⟩ := ZetaDerivUpperBnd
  refine ⟨C, hC, fun t ht δ hδ0 hδ1 => ?_⟩
  have htabs : |t| = t := abs_of_pos (by linarith)
  set f : ℝ → ℂ := fun u => riemannZeta ((u : ℂ) + t * I)
  have hne : ∀ u : ℝ, (u : ℂ) + t * I ≠ 1 := fun u h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hderiv : ∀ u ∈ Set.Icc (1 : ℝ) (1 + δ),
      HasDerivWithinAt f (deriv riemannZeta ((u : ℂ) + t * I)) (Set.Icc 1 (1 + δ)) u := by
    intro u _
    have h1 : HasDerivAt riemannZeta (deriv riemannZeta ((u : ℂ) + t * I)) ((u : ℂ) + t * I) :=
      (differentiableAt_riemannZeta (hne u)).hasDerivAt
    have h3 : HasDerivAt (fun w : ℂ => riemannZeta (w + t * I))
        (deriv riemannZeta ((u : ℂ) + t * I)) (u : ℂ) := by
      have := h1.comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).add_const (t * I))
      simp only [mul_one, id] at this
      exact this
    exact h3.comp_ofReal.hasDerivWithinAt
  have hlog : 0 ≤ Real.log |t| := Real.log_nonneg (by rw [htabs]; linarith)
  have hbound : ∀ u ∈ Set.Ico (1 : ℝ) (1 + δ),
      ‖deriv riemannZeta ((u : ℂ) + t * I)‖ ≤ C * Real.log t ^ 2 := by
    intro u hu
    have hAl : 0 ≤ A / Real.log |t| := div_nonneg hA.1.le hlog
    have := h u t (by rw [htabs]; exact ht) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [htabs] at this
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (1 + δ)
    ⟨by linarith, le_rfl⟩
  simp only [f, Complex.ofReal_one] at this
  rw [show 1 + δ - 1 = δ by ring] at this
  exact this

/-! ### Per-prime comparisons between `σ = 1 + δ` and `σ = 1` -/

lemma rpow_gap {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-(1 + δ)) ∧ 1 / (p : ℝ) - (p : ℝ) ^ (-(1 + δ)) ≤ δ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have e : (p : ℝ) ^ (-(1 + δ)) = 1 / p * (p : ℝ) ^ (-δ) := by
    rw [show -(1 + δ) = -1 + -δ by ring, Real.rpow_add hp0, Real.rpow_neg_one, one_div]
  have hq : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hq' : 1 - δ * Real.log p ≤ (p : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos hp0]
    have := Real.add_one_le_exp (Real.log p * -δ)
    linarith
  have hlogp : Real.log p ≤ p := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
  rw [e]
  constructor
  · have : 1 / (p : ℝ) * (p : ℝ) ^ (-δ) ≤ 1 / p := by
      calc 1 / (p : ℝ) * (p : ℝ) ^ (-δ) ≤ 1 / p * 1 := by gcongr
        _ = 1 / p := mul_one _
    linarith
  · have h1 : 1 / (p : ℝ) - 1 / p * (p : ℝ) ^ (-δ) = 1 / p * (1 - (p : ℝ) ^ (-δ)) := by ring
    rw [h1]
    calc 1 / (p : ℝ) * (1 - (p : ℝ) ^ (-δ)) ≤ 1 / p * (δ * Real.log p) := by
          gcongr; linarith
      _ = δ * (Real.log p / p) := by ring
      _ ≤ δ * 1 := by
          gcongr; rw [div_le_one hp0]; exact hlogp
      _ = δ := mul_one δ

lemma neg_log_ge {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 ≤ δ) :
    -Real.log (1 - 1 / (p : ℝ)) - 2 * δ ≤ -Real.log (1 - (p : ℝ) ^ (-(1 + δ))) := by
  obtain ⟨h0, h1⟩ := rpow_gap hp hδ
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hb0 : 0 < (p : ℝ) ^ (-(1 + δ)) := Real.rpow_pos_of_pos (by linarith) _
  have hpos1 : 0 < 1 - 1 / (p : ℝ) := by linarith
  have hpos2 : 0 < 1 - (p : ℝ) ^ (-(1 + δ)) := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
  rw [Real.log_div hpos2.ne' hpos1.ne'] at hl
  have : (1 - (p : ℝ) ^ (-(1 + δ))) / (1 - 1 / p) - 1 ≤ 2 * δ := by
    rw [div_sub_one hpos1.ne', div_le_iff₀ hpos1]
    nlinarith
  linarith

lemma log_one_add_ge {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.log (1 + 1 / (p : ℝ)) - δ ≤ Real.log (1 + (p : ℝ) ^ (-(1 + δ))) := by
  obtain ⟨h0, h1⟩ := rpow_gap hp hδ
  have hb0 : 0 < (p : ℝ) ^ (-(1 + δ)) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hpos1 : 0 < 1 + 1 / (p : ℝ) := by positivity
  have hpos2 : 0 < 1 + (p : ℝ) ^ (-(1 + δ)) := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
  rw [Real.log_div hpos1.ne' hpos2.ne'] at hl
  have : (1 + 1 / (p : ℝ)) / (1 + (p : ℝ) ^ (-(1 + δ))) - 1 ≤ δ := by
    rw [div_sub_one hpos2.ne', div_le_iff₀ hpos2]
    nlinarith
  linarith

/-! ### Parameters -/

/-- `y = 2^n`. -/
def yN (n : ℕ) : ℕ := 2 ^ n
/-- `M = n² + 1`. -/
def MN (n : ℕ) : ℕ := n ^ 2 + 1
/-- `S = {p ≤ y}`. -/
def SN (n : ℕ) : Finset ℕ := Nat.primesBelow (yN n + 1)
/-- `δ = y^{−4}`. -/
def δN (n : ℕ) : ℝ := 1 / ((2 : ℝ) ^ n) ^ 4
/-- `η = 1/y`. -/
def ηN (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ n
/-- The kernel error constant `E = 4 M^{|S|} ∏_{p ≤ y} p^M`. -/
def EN (n : ℕ) : ℝ := 4 * (MN n : ℝ) ^ (SN n).card * Ybd (MN n) (SN n)
/-- `T = 2 (4y⁵ + 1) E + 1`. -/
def TN (n : ℕ) : ℝ := 2 * ((4 * ((2 : ℝ) ^ n) ^ 5 + 1) * EN n) + 1

lemma yN_cast (n : ℕ) : ((yN n : ℕ) : ℝ) = (2 : ℝ) ^ n := by simp [yN]

lemma MN_pos (n : ℕ) : (1 : ℝ) ≤ MN n := by
  unfold MN; push_cast; nlinarith [sq_nonneg (n : ℝ)]

lemma Ybd_ge_one (n : ℕ) : 1 ≤ Ybd (MN n) (SN n) := by
  unfold Ybd
  calc (1 : ℝ) = ∏ p ∈ SN n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le
      exact one_le_pow₀ this

lemma EN_ge (n : ℕ) : 4 ≤ EN n := by
  unfold EN
  have h1 : (1 : ℝ) ≤ (MN n : ℝ) ^ (SN n).card := one_le_pow₀ (MN_pos n)
  have h2 := Ybd_ge_one n
  nlinarith

lemma hT_core (n : ℕ) :
    (4 / ((1 + δN n) - 1) + ηN n) * (4 * (MN n : ℝ) ^ (Nat.primesBelow (yN n + 1)).card *
      Ybd (MN n) (Nat.primesBelow (yN n + 1))) < ηN n * TN n := by
  have hE := EN_ge n
  change (4 / ((1 + δN n) - 1) + ηN n) * EN n < ηN n * TN n
  unfold TN δN ηN
  set Y := (2 : ℝ) ^ n
  have hY : 0 < Y := by positivity
  rw [show (1 + 1 / Y ^ 4) - 1 = 1 / Y ^ 4 by ring, div_div_eq_mul_div, div_one]
  have : 1 / Y * (2 * ((4 * Y ^ 5 + 1) * EN n) + 1) =
      2 * ((4 * Y ^ 4 + 1 / Y) * EN n) + 1 / Y := by field_simp
  rw [this]
  have : 0 < 1 / Y := by positivity
  have : 0 ≤ (4 * Y ^ 4 + 1 / Y) * EN n := by positivity
  linarith

lemma TN_ge (n : ℕ) : (2 : ℝ) ^ n ≤ TN n := by
  unfold TN
  have hE := EN_ge n
  have hY : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h5 : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 5 := by
    calc (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 1 := (pow_one _).symm
      _ ≤ ((2 : ℝ) ^ n) ^ 5 := pow_le_pow_right₀ hY (by norm_num)
  nlinarith

lemma TN_gt_three (n : ℕ) : 3 < TN n := by
  unfold TN
  have hE := EN_ge n
  have : 0 ≤ ((2 : ℝ) ^ n) ^ 5 := by positivity
  nlinarith

/-- `2T ≤ exp(15 y M)`. -/
lemma two_TN_le (n : ℕ) : 2 * TN n ≤ Real.exp (15 * (2 : ℝ) ^ n * MN n) := by
  set y : ℝ := (2 : ℝ) ^ n
  set M : ℝ := (MN n : ℝ)
  have hy : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hM : 1 ≤ M := MN_pos n
  -- E ≤ 4 M^{y+1} 4^{yM}
  have hcard : ((SN n).card : ℝ) ≤ y + 1 := by
    have : (SN n).card ≤ yN n + 1 := (Finset.card_filter_le _ _).trans (by simp)
    have h' : ((SN n).card : ℝ) ≤ ((yN n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_add, yN_cast, Nat.cast_one] at h'
  have hY : Ybd (MN n) (SN n) ≤ (4 : ℝ) ^ (y * M) := by
    unfold Ybd
    rw [Finset.prod_pow]
    have hprim : (∏ p ∈ SN n, (p : ℝ)) ≤ (4 : ℝ) ^ y := by
      have h := primorial_le_four_pow (yN n)
      have h' : ((primorial (yN n) : ℕ) : ℝ) ≤ ((4 ^ yN n : ℕ) : ℝ) := by exact_mod_cast h
      rw [primorial_eq_prod_primesLE, Nat.primesLE] at h'
      push_cast at h'
      have e4 : (4 : ℝ) ^ (yN n) = (4 : ℝ) ^ y := by rw [← Real.rpow_natCast, yN_cast]
      rw [e4] at h'
      exact h'
    calc (∏ p ∈ SN n, (p : ℝ)) ^ MN n ≤ ((4 : ℝ) ^ y) ^ MN n := by
          gcongr
      _ = (4 : ℝ) ^ (y * M) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hMc : (MN n : ℝ) ^ (SN n).card ≤ Real.exp (M * (y + 1)) := by
    calc (MN n : ℝ) ^ (SN n).card = M ^ (((SN n).card : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ M ^ (y + 1) := Real.rpow_le_rpow_of_exponent_le hM hcard
      _ ≤ Real.exp M ^ (y + 1) := by
          gcongr
          linarith [Real.add_one_le_exp M]
      _ = Real.exp (M * (y + 1)) := by rw [← Real.exp_mul]
  have h4 : (4 : ℝ) ^ (y * M) ≤ Real.exp (2 * (y * M)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hE : EN n ≤ 4 * Real.exp (M * (y + 1)) * Real.exp (2 * (y * M)) := by
    unfold EN
    have := Ybd_ge_one n
    calc 4 * (MN n : ℝ) ^ (SN n).card * Ybd (MN n) (SN n) ≤
        4 * Real.exp (M * (y + 1)) * (4 : ℝ) ^ (y * M) := by gcongr
      _ ≤ _ := by gcongr
  have hy5 : 4 * y ^ 5 + 1 ≤ 5 * Real.exp (5 * y) := by
    have : y ^ 5 ≤ Real.exp (5 * y) := by
      calc y ^ 5 ≤ Real.exp y ^ 5 := by
            gcongr; linarith [Real.add_one_le_exp y]
        _ = Real.exp (5 * y) := by rw [← Real.exp_nat_mul]; norm_num
    have : 1 ≤ Real.exp (5 * y) := Real.one_le_exp (by linarith)
    linarith
  have hexp5 : (82 : ℝ) ≤ Real.exp 5 := by
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    norm_num at this ⊢
    linarith
  set X := 5 * y + M * (y + 1) + 2 * (y * M)
  have hX1 : 1 ≤ Real.exp X := Real.one_le_exp (by positivity)
  have hT : 2 * TN n ≤ 82 * Real.exp X := by
    unfold TN
    have hE0 := EN_ge n
    have hprod : (4 * y ^ 5 + 1) * EN n ≤
        (5 * Real.exp (5 * y)) * (4 * Real.exp (M * (y + 1)) * Real.exp (2 * (y * M))) :=
      mul_le_mul hy5 hE (by linarith) (by positivity)
    have hexpX : Real.exp X = Real.exp (5 * y) * Real.exp (M * (y + 1)) * Real.exp (2 * (y * M)) := by
      simp only [X]; rw [Real.exp_add, Real.exp_add]
    nlinarith
  calc 2 * TN n ≤ 82 * Real.exp X := hT
    _ ≤ Real.exp 5 * Real.exp X := by gcongr
    _ = Real.exp (5 + X) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (15 * y * M) := by
        gcongr
        simp only [X]; nlinarith

/-! ### The asymptotics -/

/-- `∏_{p ≤ y} (1 − 1/p)⁻¹`. -/
def PN (n : ℕ) : ℝ := ∏ p ∈ SN n, (1 - 1 / (p : ℝ))⁻¹
/-- `∏_{p ≤ y} (1 + 1/p)`. -/
def QN (n : ℕ) : ℝ := ∏ p ∈ SN n, (1 + 1 / (p : ℝ))
/-- `log y = n log 2`. -/
def LY (n : ℕ) : ℝ := Real.log ((yN n : ℕ) : ℝ)
/-- The total loss `ε₁ = 2δ(y + 1) + 4(1 + log y)/M + 2η`. -/
def ε1N (n : ℕ) : ℝ := 2 * δN n * ((2 : ℝ) ^ n + 1) + 4 * (1 + LY n) / MN n + 2 * ηN n
/-- `V = log(15 y M) ≥ log log t`. -/
def VN (n : ℕ) : ℝ := Real.log (15 * (2 : ℝ) ^ n * MN n)
/-- The cost of moving to `σ = 1`. -/
def errN (C : ℝ) (n : ℕ) : ℝ := C * (15 * (2 : ℝ) ^ n * MN n) ^ 2 * δN n

lemma LY_eq (n : ℕ) : LY n = n * Real.log 2 := by
  rw [LY, yN_cast, Real.log_pow]

lemma tendsto_yN : Tendsto yN atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)

lemma tendsto_PN : Tendsto (fun n => PN n / LY n) atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
  LittlewoodSharp.tendsto_prod1.comp tendsto_yN

lemma QN_eq (n : ℕ) : QN n = PN n * ∏ p ∈ SN n, (1 - 1 / (p : ℝ) ^ 2) := by
  unfold QN PN
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have : 1 - 1 / (p : ℝ) ≠ 0 := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [show 1 - 1 / (p : ℝ) ^ 2 = (1 - 1 / p) * (1 + 1 / p) by ring, ← mul_assoc,
    inv_mul_cancel₀ this, one_mul]

lemma tendsto_QN :
    Tendsto (fun n => QN n / LY n) atTop (𝓝 (6 * Real.exp Real.eulerMascheroniConstant / π ^ 2)) := by
  have h := tendsto_PN.mul (LittlewoodSharp.tendsto_prod2.comp tendsto_yN)
  rw [show 6 * Real.exp Real.eulerMascheroniConstant / π ^ 2 =
    Real.exp Real.eulerMascheroniConstant * (6 / π ^ 2) by ring]
  refine h.congr fun n => ?_
  simp only [Function.comp, QN_eq, SN]
  ring

lemma tendsto_inv_two_pow (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => 1 / ((2 : ℝ) ^ n) ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n) ^ k) atTop atTop :=
    (tendsto_pow_atTop hk).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine h.inv_tendsto_atTop.congr fun n => ?_
  simp [one_div]

lemma tendsto_ε1N : Tendsto ε1N atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * δN n * ((2 : ℝ) ^ n + 1)) atTop (𝓝 0) := by
    have e : ∀ n : ℕ, 2 * δN n * ((2 : ℝ) ^ n + 1) =
        2 * (1 / ((2 : ℝ) ^ n) ^ 3) + 2 * (1 / ((2 : ℝ) ^ n) ^ 4) := by
      intro n; unfold δN; field_simp
    simp_rw [e]
    simpa using ((tendsto_inv_two_pow 3 (by norm_num)).const_mul 2).add
      ((tendsto_inv_two_pow 4 (by norm_num)).const_mul 2)
  have h2 : Tendsto (fun n : ℕ => 4 * (1 + LY n) / MN n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => (8 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 8
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hb
    · have := MN_pos n
      have : 0 ≤ LY n := by rw [LY_eq]; positivity
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : LY n ≤ n := by
        rw [LY_eq]
        have := Real.log_two_lt_d9
        nlinarith
      have hM : (MN n : ℝ) = n ^ 2 + 1 := by simp [MN]
      rw [hM, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have h3 : Tendsto (fun n : ℕ => 2 * ηN n) atTop (𝓝 0) := by
    simpa [ηN] using (tendsto_inv_two_pow 1 (by norm_num)).const_mul 2
  have := (h1.add h2).add h3
  simp only [add_zero] at this
  exact this.congr fun n => by simp [ε1N]

lemma tendsto_VN : Tendsto (fun n => VN n / LY n) atTop (𝓝 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log(n² + 1)/n → 0`
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) ^ 2 + 1) / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simp only [pow_one, one_mul, add_zero] at this
      exact this
    have h2 : Tendsto (fun n : ℕ => Real.log 2 / n + 2 * (Real.log (n : ℝ) / n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add (h1.const_mul 2)
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 ≤ Real.log ((n : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg (n : ℝ)])
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hle : Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log 2 + 2 * Real.log n := by
        have e2 : 2 * Real.log n = Real.log ((n : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        rw [e2, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      rw [show Real.log 2 / n + 2 * (Real.log n / n) = (Real.log 2 + 2 * Real.log n) / n by ring]
      exact div_le_div_of_nonneg_right hle (by positivity)
  have e : ∀ n : ℕ, 1 ≤ n → VN n / LY n =
      1 + (Real.log 15 / n + Real.log ((n : ℝ) ^ 2 + 1) / n) / Real.log 2 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold VN
    rw [LY_eq, Real.log_mul (by positivity) (by have := MN_pos n; positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hM : (MN n : ℝ) = n ^ 2 + 1 := by simp [MN]
    rw [hM]
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => 1 + (Real.log 15 / n + Real.log ((n : ℝ) ^ 2 + 1) / n) /
      Real.log 2) atTop (𝓝 1) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (Real.log 15)).add hlog).div_const
      (Real.log 2)).const_add 1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (e n hn).symm

lemma errN_eq (C : ℝ) (n : ℕ) :
    errN C n = 225 * C * ((n : ℝ) ^ 2 + 1) ^ 2 / (4 : ℝ) ^ n := by
  unfold errN δN
  have hM : (MN n : ℝ) = n ^ 2 + 1 := by simp [MN]
  rw [hM, show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  field_simp
  ring

lemma tendsto_errN_mul (C : ℝ) : Tendsto (fun n => errN C n * LY n) atTop (𝓝 0) := by
  have h5 := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1 : ℝ) < 4)
  have hb := h5.const_mul (900 * |C| * Real.log 2)
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [errN_eq, LY_eq, Real.norm_eq_abs]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hpoly : ((n : ℝ) ^ 2 + 1) ^ 2 * n ≤ 4 * (n : ℝ) ^ 5 := by
    have : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by positivity
    calc ((n : ℝ) ^ 2 + 1) ^ 2 * n ≤ (2 * (n : ℝ) ^ 2) ^ 2 * n := by gcongr
      _ = 4 * (n : ℝ) ^ 5 := by ring
  rw [show 225 * C * ((n : ℝ) ^ 2 + 1) ^ 2 / (4 : ℝ) ^ n * (n * Real.log 2) =
    (225 * C * Real.log 2) * (((n : ℝ) ^ 2 + 1) ^ 2 * n / (4 : ℝ) ^ n) by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 2 + 1) ^ 2 * n / (4 : ℝ) ^ n)]
  rw [abs_mul, abs_mul, abs_of_pos hl2, abs_of_pos (by norm_num : (0 : ℝ) < 225)]
  calc 225 * |C| * Real.log 2 * (((n : ℝ) ^ 2 + 1) ^ 2 * n / (4 : ℝ) ^ n) ≤
      225 * |C| * Real.log 2 * (4 * (n : ℝ) ^ 5 / (4 : ℝ) ^ n) := by gcongr
    _ = 900 * |C| * Real.log 2 * ((n : ℝ) ^ 5 / (4 : ℝ) ^ n) := by ring

lemma tendsto_errN_div (C : ℝ) : Tendsto (fun n => errN C n / LY n) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (tendsto_errN_mul C).div_atTop (show Tendsto (fun n => LY n ^ 2) atTop atTop by
    simp_rw [LY_eq]
    exact (tendsto_pow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hl2))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : LY n ≠ 0 := by
    rw [LY_eq]; exact mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) hl2.ne'
  field_simp

/-! ### The point `t` and its bookkeeping -/

lemma LY_pos {n : ℕ} (hn : 1 ≤ n) : 0 < LY n := by
  rw [LY_eq]; exact mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))

lemma δN_pos (n : ℕ) : 0 < δN n := by unfold δN; positivity
lemma δN_le_one (n : ℕ) : δN n ≤ 1 := by
  unfold δN
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (one_le_pow₀ (by norm_num))
lemma ηN_pos (n : ℕ) : 0 < ηN n := by unfold ηN; positivity

lemma MN_one_le (n : ℕ) : 1 ≤ MN n := by unfold MN; omega

lemma card_SN_le (n : ℕ) : ((SN n).card : ℝ) ≤ (2 : ℝ) ^ n + 1 := by
  have : (SN n).card ≤ yN n + 1 := (Finset.card_filter_le _ _).trans (by simp)
  have h' : ((SN n).card : ℝ) ≤ ((yN n + 1 : ℕ) : ℝ) := by exact_mod_cast this
  rwa [Nat.cast_add, yN_cast, Nat.cast_one] at h'

/-- For `t ∈ [T, 2T]`: `3 < t`, `0 ≤ log log t ≤ V` and the transfer error is at most `errN`. -/
lemma t_bounds {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (TN n) (2 * TN n)) :
    3 < t ∧ 0 ≤ Real.log (Real.log t) ∧ Real.log (Real.log t) ≤ VN n ∧
      0 ≤ Real.log t ∧ Real.log t ≤ 15 * (2 : ℝ) ^ n * MN n := by
  have h3 : 3 < t := (TN_gt_three n).trans_le ht.1
  have hlt : Real.log t ≤ 15 * (2 : ℝ) ^ n * MN n := by
    rw [← Real.log_exp (15 * (2 : ℝ) ^ n * MN n)]
    exact Real.log_le_log (by linarith) (ht.2.trans (two_TN_le n))
  have hl1 : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have := Real.exp_one_lt_d9; linarith
  refine ⟨h3, Real.log_nonneg hl1, ?_, by linarith, hlt⟩
  exact Real.log_le_log (by linarith) hlt

lemma transfer_le {C : ℝ} (hC : 0 < C)
    (htr : ∀ t : ℝ, 3 < t → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ‖riemannZeta (((1 + δ : ℝ) : ℂ) + t * I) - riemannZeta (1 + t * I)‖ ≤
        C * Real.log t ^ 2 * δ)
    {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (TN n) (2 * TN n)) :
    ‖riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I) - riemannZeta (1 + t * I)‖ ≤ errN C n := by
  obtain ⟨h3, -, -, hl0, hlt⟩ := t_bounds ht
  refine (htr t h3 (δN n) (δN_pos n).le (δN_le_one n)).trans ?_
  unfold errN
  have := δN_pos n
  gcongr

lemma log_PN (n : ℕ) : Real.log (PN n) = ∑ p ∈ SN n, -Real.log (1 - 1 / (p : ℝ)) := by
  unfold PN
  rw [Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primesBelow hp).two_le
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast this
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    exact inv_ne_zero (by linarith))]
  exact Finset.sum_congr rfl fun p _ => Real.log_inv _

lemma log_QN (n : ℕ) : Real.log (QN n) = ∑ p ∈ SN n, Real.log (1 + 1 / (p : ℝ)) := by
  unfold QN
  exact Real.log_prod (fun p _ => by positivity)

lemma PN_pos (n : ℕ) : 0 < PN n := by
  unfold PN
  refine Finset.prod_pos fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  exact inv_pos.mpr (by linarith)

lemma QN_pos (n : ℕ) : 0 < QN n := by unfold QN; exact Finset.prod_pos fun p _ => by positivity

/-- `w = 1`: `|ζ(σ + it)| > e^{−ε₁} ∏_{p ≤ y} (1 − 1/p)⁻¹`, for some `t ∈ [T, 2T]`. -/
lemma large_sigma (n : ℕ) : ∃ t ∈ Set.Icc (TN n) (2 * TN n),
    PN n * Real.exp (-ε1N n) < ‖riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I)‖ := by
  obtain ⟨t, ht, h⟩ := core_sigma (y := yN n) (M := MN n) (MN_one_le n) (w := 1) (by norm_num)
    (σ := 1 + δN n) (by linarith [δN_pos n]) (η := ηN n) (ηN_pos n) (T := TN n) (hT_core n)
  refine ⟨t, ht, ?_⟩
  simp only [one_mul] at h
  have hs : 1 < (((1 + δN n : ℝ) : ℂ) + t * I).re := by simp [δN_pos n]
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have hsum : ∑ p ∈ SN n, -Real.log (1 - 1 / (p : ℝ)) - 2 * δN n * ((2 : ℝ) ^ n + 1) ≤
      ∑ p ∈ SN n, -Real.log (1 - (p : ℝ) ^ (-(1 + δN n))) := by
    have h1 := Finset.sum_le_sum (s := SN n) fun p hp =>
      neg_log_ge (Nat.prime_of_mem_primesBelow hp) (δN_pos n).le (p := p)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hc := mul_le_mul_of_nonneg_right (card_SN_le n) (by linarith [δN_pos n] :
      (0 : ℝ) ≤ 2 * δN n)
    simp only [SN] at h1 hc ⊢
    linarith
  have hlog : Real.log (PN n) - ε1N n < Real.log ‖riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I)‖ := by
    rw [log_PN]
    unfold ε1N
    simp only [SN, LY, yN_cast] at hsum h ⊢
    linarith
  rw [← Real.exp_log (PN_pos n), ← Real.exp_add, ← Real.exp_log (norm_pos_iff.mpr hz)]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- `w = −1`: `|ζ(σ + it)| < e^{ε₁} / ∏_{p ≤ y} (1 + 1/p)`, for some `t ∈ [T, 2T]`. -/
lemma small_sigma (n : ℕ) : ∃ t ∈ Set.Icc (TN n) (2 * TN n),
    ‖riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I)‖ < Real.exp (ε1N n) / QN n := by
  obtain ⟨t, ht, h⟩ := core_sigma (y := yN n) (M := MN n) (MN_one_le n) (w := -1) (by norm_num)
    (σ := 1 + δN n) (by linarith [δN_pos n]) (η := ηN n) (ηN_pos n) (T := TN n) (hT_core n)
  refine ⟨t, ht, ?_⟩
  have hs : 1 < (((1 + δN n : ℝ) : ℂ) + t * I).re := by simp [δN_pos n]
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have e : ∀ p : ℕ, -1 * -Real.log (1 - -1 * (p : ℝ) ^ (-(1 + δN n))) =
      Real.log (1 + (p : ℝ) ^ (-(1 + δN n))) := fun p => by ring_nf
  simp only [e] at h
  have hsum : ∑ p ∈ SN n, Real.log (1 + 1 / (p : ℝ)) - δN n * ((2 : ℝ) ^ n + 1) ≤
      ∑ p ∈ SN n, Real.log (1 + (p : ℝ) ^ (-(1 + δN n))) := by
    have h1 := Finset.sum_le_sum (s := SN n) fun p hp =>
      log_one_add_ge (Nat.prime_of_mem_primesBelow hp) (δN_pos n).le (p := p)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hc := mul_le_mul_of_nonneg_right (card_SN_le n) (δN_pos n).le
    simp only [SN] at h1 hc ⊢
    linarith
  have hlog : Real.log ‖riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I)‖ < ε1N n - Real.log (QN n) := by
    rw [log_QN]
    unfold ε1N
    have := δN_pos n
    have : 0 ≤ δN n * ((2 : ℝ) ^ n + 1) := by positivity
    simp only [SN, LY, yN_cast] at hsum h ⊢
    linarith
  rw [div_eq_mul_inv, ← Real.exp_log (QN_pos n), ← Real.exp_neg, ← Real.exp_add,
    ← Real.exp_log (norm_pos_iff.mpr hz)]
  exact Real.exp_lt_exp.mpr (by linarith)

/-! ### The theorems -/

/-- **Littlewood (1926).** For every `ε > 0` there are arbitrarily large `t` with
`|ζ(1 + it)| ≥ (e^γ − ε) log log t`. Unconditional. -/
theorem zeta_one_line_omega {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, (Real.exp Real.eulerMascheroniConstant - ε) * Real.log (Real.log t) ≤
      ‖riemannZeta (1 + t * I)‖ := by
  obtain ⟨C, hC, htr⟩ := transfer
  set a := Real.exp Real.eulerMascheroniConstant
  have hF : Tendsto (fun n => PN n / LY n * Real.exp (-ε1N n) - errN C n / LY n -
      (a - ε) * (VN n / LY n)) atTop (𝓝 (a * 1 - 0 - (a - ε) * 1)) := by
    have hexp : Tendsto (fun n => Real.exp (-ε1N n)) atTop (𝓝 1) := by
      have hn : Tendsto (fun n => -ε1N n) atTop (𝓝 0) := by
        simpa using tendsto_ε1N.neg
      have := (Real.continuous_exp.tendsto 0).comp hn
      rw [Real.exp_zero] at this
      exact this
    exact ((tendsto_PN.mul hexp).sub (tendsto_errN_div C)).sub (tendsto_VN.const_mul (a - ε))
  have hlim : (0 : ℝ) < a * 1 - 0 - (a - ε) * 1 := by linarith
  rw [frequently_atTop]
  intro T₀
  have hpow : ∀ᶠ n : ℕ in atTop, T₀ ≤ (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop T₀
  obtain ⟨n, ⟨hFn, hn1⟩, hT⟩ := ((hF.eventually (lt_mem_nhds hlim)).and
    (eventually_ge_atTop 1) |>.and hpow).exists
  obtain ⟨t, ht, hbig⟩ := large_sigma n
  obtain ⟨_, hll0, hllV, _, _⟩ := t_bounds ht
  refine ⟨t, hT.trans ((TN_ge n).trans ht.1), ?_⟩
  have htrn := transfer_le hC htr ht
  have h1 : PN n * Real.exp (-ε1N n) - errN C n ≤ ‖riemannZeta (1 + t * I)‖ := by
    have := norm_sub_norm_le (riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I))
      (riemannZeta (1 + t * I))
    linarith
  have hLY := LY_pos hn1
  have h2 : (a - ε) * VN n < PN n * Real.exp (-ε1N n) - errN C n := by
    have := mul_lt_mul_of_pos_right hFn hLY
    rw [zero_mul] at this
    have e : (PN n / LY n * Real.exp (-ε1N n) - errN C n / LY n - (a - ε) * (VN n / LY n)) *
        LY n = PN n * Real.exp (-ε1N n) - errN C n - (a - ε) * VN n := by
      field_simp
    rw [e] at this
    linarith
  rcases le_or_gt 0 (a - ε) with hae | hae
  · calc (a - ε) * Real.log (Real.log t) ≤ (a - ε) * VN n := mul_le_mul_of_nonneg_left hllV hae
      _ ≤ _ := by linarith
  · calc (a - ε) * Real.log (Real.log t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hae.le hll0
      _ ≤ _ := norm_nonneg _

/-- **Titchmarsh, Theorem 8.9.** For every `ε > 0` there are arbitrarily large `t` with
`1/|ζ(1 + it)| ≥ (6e^γ/π² − ε) log log t`. Unconditional. -/
theorem inv_zeta_one_line_omega {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, (6 * Real.exp Real.eulerMascheroniConstant / π ^ 2 - ε) *
      Real.log (Real.log t) ≤ ‖riemannZeta (1 + t * I)‖⁻¹ := by
  obtain ⟨C, hC, htr⟩ := transfer
  set b := 6 * Real.exp Real.eulerMascheroniConstant / π ^ 2
  have hb : 0 < b := by positivity
  have hF : Tendsto (fun n => QN n / LY n / (Real.exp (ε1N n) + errN C n * LY n * (QN n / LY n)) -
      (b - ε) * (VN n / LY n)) atTop (𝓝 (b / (1 + 0 * b) - (b - ε) * 1)) := by
    have hexp : Tendsto (fun n => Real.exp (ε1N n)) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp tendsto_ε1N
      rw [Real.exp_zero] at this
      exact this
    refine (tendsto_QN.div (hexp.add ((tendsto_errN_mul C).mul tendsto_QN)) (by simp)).sub
      (tendsto_VN.const_mul (b - ε))
  have hlim : (0 : ℝ) < b / (1 + 0 * b) - (b - ε) * 1 := by simp; linarith
  rw [frequently_atTop]
  intro T₀
  have hpow : ∀ᶠ n : ℕ in atTop, T₀ ≤ (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop T₀
  obtain ⟨n, ⟨hFn, hn1⟩, hT⟩ := ((hF.eventually (lt_mem_nhds hlim)).and
    (eventually_ge_atTop 1) |>.and hpow).exists
  obtain ⟨t, ht, hsmall⟩ := small_sigma n
  obtain ⟨_, hll0, hllV, _, _⟩ := t_bounds ht
  refine ⟨t, hT.trans ((TN_ge n).trans ht.1), ?_⟩
  have htrn := transfer_le hC htr ht
  have hz1 : riemannZeta (1 + t * I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp)
  have hD : ‖riemannZeta (1 + t * I)‖ ≤ Real.exp (ε1N n) / QN n + errN C n := by
    have := norm_sub_norm_le (riemannZeta (1 + t * I))
      (riemannZeta (((1 + δN n : ℝ) : ℂ) + t * I))
    rw [norm_sub_rev] at this
    linarith
  have hQ := QN_pos n
  have hLY := LY_pos hn1
  have herr0 : 0 ≤ errN C n := by unfold errN; have := δN_pos n; positivity
  have hpos : 0 < Real.exp (ε1N n) / QN n + errN C n := by positivity
  have hinv : (Real.exp (ε1N n) / QN n + errN C n)⁻¹ ≤ ‖riemannZeta (1 + t * I)‖⁻¹ :=
    inv_anti₀ (norm_pos_iff.mpr hz1) hD
  have e1 : (Real.exp (ε1N n) / QN n + errN C n)⁻¹ =
      QN n / (Real.exp (ε1N n) + errN C n * QN n) := by
    field_simp
  have h2 : (b - ε) * VN n < QN n / (Real.exp (ε1N n) + errN C n * QN n) := by
    have := mul_lt_mul_of_pos_right hFn hLY
    rw [zero_mul] at this
    have e : (QN n / LY n / (Real.exp (ε1N n) + errN C n * LY n * (QN n / LY n)) -
        (b - ε) * (VN n / LY n)) * LY n =
        QN n / (Real.exp (ε1N n) + errN C n * QN n) - (b - ε) * VN n := by
      have : errN C n * LY n * (QN n / LY n) = errN C n * QN n := by field_simp
      rw [this]
      have : 0 < Real.exp (ε1N n) + errN C n * QN n := by positivity
      field_simp
    rw [e] at this
    linarith
  rw [e1] at hinv
  rcases le_or_gt 0 (b - ε) with hbe | hbe
  · calc (b - ε) * Real.log (Real.log t) ≤ (b - ε) * VN n := mul_le_mul_of_nonneg_left hllV hbe
      _ ≤ _ := by linarith
  · calc (b - ε) * Real.log (Real.log t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbe.le hll0
      _ ≤ _ := inv_nonneg.mpr (norm_nonneg _)

end LeanClassics.LittlewoodOmega
