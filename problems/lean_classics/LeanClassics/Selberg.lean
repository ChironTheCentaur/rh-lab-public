import LeanClassics.SelbergKernel

/-!
# Selberg (1943): primes in almost all short intervals under RH

**`selberg_mean_square`.** Under the Riemann hypothesis there is `K` such that for all `X`, `δ` with
`0 < δ ≤ 1` and `δX ≥ 1`,

  `∫_X^{2X} (ψ(x + δx) − ψ(x) − δx)² dx ≤ K δ X² log²(2/δ)`.

(Selberg, *Arch. Math. Naturvid.* 47 (1943); this `δ`-form is Saffari–Vaughan's.)

**`volume_no_prime_le`.** Consequently, under RH there is `K` such that for `X ≥ 1` and
`16 log²(4X) ≤ H ≤ √X` the set of `x ∈ [X, 2X]` with no prime in `(x, x + H]` has measure at most
`K X log²(4X)/H`. So for any `f → ∞`, almost all `x` (in measure) have a prime in
`(x, x + f(x) log² x]`.

Proof of the mean square. For `δX < 16` the integrand is `O(log²(2/δ))` pointwise (`psi_sub_le`).
Otherwise put `η = √(δ/X)`, `ℓ = log(1 + δ)`. With VonKoch's smoothed sums,
`ψ(x + δx) − ψ(x)` lies between the explicit-formula windows `(p, q) = (0, ℓ − η)` and `(−η, ℓ)`
around `log x`. For each window the explicit formula (`SelbergKernel`) gives, under RH,

  `W(x) − δx = x (m₀ − δ) + ĝ(i/2) + √x H(log x) − √x S(log x)`

with `|m₀ − δ| ≤ 5η` and `H`, `S` the Γ-term and zero sum of `SelbergGamma`, `SelbergZero`. So
`(W − δx)² ≤ 4(100δX + 4 + x F(log x))` with `F = |H|² + |S|²`, and
`∫_X^{2X} x F(log x) dx ≤ 4X² ∫_{log X}^{log X + 3/2} F ≤ 4X² B δ (log(1/δ) + 1)²`.
-/

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch
open scoped Interval

noncomputable section

namespace LeanClassics.Selberg

local notation "sT" => Real.smoothTransition

/-! ### Elementary pieces -/

lemma sum_Ioc_floor_sub (f : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, f n - ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n
      = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n := by
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hxy)]; ring

lemma sum_Ioc_floor_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n ≤ Real.log n) {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n ≤ (y - x + 1) * Real.log y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n ≤ Real.log y := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hn.2
    have hn1 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn.1
    exact (hf n).trans (Real.log_le_log hn1 hny)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hfl]
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  nlinarith

open ArithmeticFunction in
/-- `ψ(y) − ψ(x) ≤ (y − x + 1) log y` for `1 ≤ x ≤ y`. -/
lemma psi_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Chebyshev.psi y - Chebyshev.psi x ≤ (y - x + 1) * Real.log y := by
  unfold Chebyshev.psi
  rw [sum_Ioc_floor_sub _ hxy]
  exact sum_Ioc_floor_le (fun n => vonMangoldt_le_log) hx hxy

/-- `∫_X^{2X} x F(log x) dx ≤ 4X² ∫_{log X}^{log X + 3/2} F` for continuous `F ≥ 0`. -/
lemma integral_mul_comp_log_le {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ u, 0 ≤ F u) {X : ℝ}
    (hX : 0 < X) :
    ∫ x in X..2 * X, x * F (Real.log x) ≤ 4 * X ^ 2 * ∫ u in Real.log X..Real.log X + 3 / 2, F u := by
  have hg : ContinuousOn (fun y : ℝ => y * F (Real.log y)) (Real.exp '' [[Real.log X, Real.log (2 * X)]]) := by
    refine ContinuousOn.mono ?_ (fun y ⟨u, _, hu⟩ => (hu ▸ Real.exp_pos u : 0 < y))
    exact continuousOn_id.mul (hF.comp_continuousOn
      (Real.continuousOn_log.mono fun y (hy : 0 < y) => hy.ne'))
  have hcv := intervalIntegral.integral_comp_mul_deriv' (a := Real.log X) (b := Real.log (2 * X))
    (f := Real.exp) (f' := Real.exp) (fun u _ => Real.hasDerivAt_exp u)
    Real.continuous_exp.continuousOn hg
  rw [Real.exp_log hX, Real.exp_log (by positivity)] at hcv
  rw [← hcv]
  simp only [Function.comp_apply, Real.log_exp]
  have hlog2 : Real.log (2 * X) = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX.ne'
  have hle : Real.log X ≤ Real.log (2 * X) := by
    rw [hlog2]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hle' : Real.log (2 * X) ≤ Real.log X + 3 / 2 := by
    rw [hlog2]; linarith [Real.log_two_lt_d9]
  calc ∫ u in Real.log X..Real.log (2 * X), Real.exp u * F u * Real.exp u
      ≤ ∫ u in Real.log X..Real.log (2 * X), 4 * X ^ 2 * F u := by
        have i1 : IntervalIntegrable (fun u => Real.exp u * F u * Real.exp u) volume
            (Real.log X) (Real.log (2 * X)) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have i2 : IntervalIntegrable (fun u => 4 * X ^ 2 * F u) volume
            (Real.log X) (Real.log (2 * X)) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        refine intervalIntegral.integral_mono_on hle i1 i2 (fun u hu => ?_)
        have he : Real.exp u ≤ 2 * X := by
          rw [← Real.exp_log (show 0 < 2 * X by positivity)]; exact Real.exp_le_exp.mpr hu.2
        have he0 := Real.exp_pos u
        have := hF0 u
        have h2 : Real.exp u * Real.exp u ≤ (2 * X) * (2 * X) := mul_le_mul he he he0.le (by positivity)
        nlinarith
    _ = 4 * X ^ 2 * ∫ u in Real.log X..Real.log (2 * X), F u := intervalIntegral.integral_const_mul _ _
    _ ≤ 4 * X ^ 2 * ∫ u in Real.log X..Real.log X + 3 / 2, F u := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.integral_mono_interval le_rfl hle hle'
          (Eventually.of_forall hF0) (hF.intervalIntegrable _ _)

/-! ### One window, under RH -/

section window

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- The constant of one window's mean square. -/
def Bc (c Cd CK : ℝ) : ℝ :=
  1 / (2 * Real.pi) * ((9 + 36 * c ^ 2) * Cd ^ 2 * (2 * Real.pi + 2 * Jc))
    + 96 * (9 + 36 * c ^ 2) * CK ^ 2 * (2 * Real.pi + 2 * Jc)

lemma Bc_nonneg (c Cd CK : ℝ) : 0 ≤ Bc c Cd CK := by
  unfold Bc; have := Jc_nonneg; positivity

/-- Under RH, one window `(p, q)`: `(W(x) − δx)² ≤ 4((x|m₀ − δ|)² + 4 + x F(log x))` with `F ≥ 0`
continuous and `∫_U^{U+3/2} F ≤ B δ (log(1/δ) + 1)²`. -/
lemma window_sq_le (hRH : RiemannHypothesis) {c Cd CK : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (hCK0 : 0 ≤ CK)
    (hCK : ∀ t : ℝ, Summable (kz t) ∧ ∑' ρ, kz t ρ ≤ CK * Real.log (|t| + 3))
    {p q η δ : ℝ} (hη : 0 < η) (hpq : p ≤ q) (hq1 : q + η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : q + η - p ≤ 3 / 2 * δ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ u, 0 ≤ F u) ∧
      (∀ U, ∫ u in U..U + 3 / 2, F u ≤ Bc c Cd CK * δ * (Real.log (1 / δ) + 1) ^ 2) ∧
      ∀ x : ℝ, 0 < x → 1 / 2 ≤ Real.log x + p →
        (primeSum (Real.log x + q) η - primeSum (Real.log x + p) η - δ * x) ^ 2
          ≤ 4 * ((x * |(∫ v, Real.exp v * Bw p q η v) - δ|) ^ 2 + 4 + x * F (Real.log x)) := by
  set gh : ℝ → ℂ := fun r => paperFT (gC p q η) r with hgh_def
  obtain ⟨M', hM'⟩ := norm_ghat_le_inv hη hpq
  have hgh : Continuous gh := continuous_ghat hη hpq
  have hM0 : (0 : ℝ) ≤ 9 + 36 * c ^ 2 := by positivity
  have hM := norm_sq_ghat_le hη hpq hq1 hc1 hc hδ hδ1 hw
  obtain ⟨hHc, hHi, hHb⟩ := integral_norm_sq_Hz_le hgh hM' hCd hG hδ hδ1 hM0 hM
  have hSc : Continuous (Sz gh) := continuous_Sz hM'
  refine ⟨fun u => ‖Hz gh u‖ ^ 2 + ‖Sz gh u‖ ^ 2, by fun_prop, fun u => by positivity,
    fun U => ?_, fun x hx hp => ?_⟩
  · -- the mean square over a window of length 3/2
    have hS := integral_norm_sq_Sz_le hM' hRH hCK0 hCK hδ hδ1 hM0 hM U
    have hH : ∫ u in U..U + 3 / 2, ‖Hz gh u‖ ^ 2 ≤ ∫ u, ‖Hz gh u‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hHi (Eventually.of_forall fun u => by positivity)
    show ∫ u in U..U + 3 / 2, (‖Hz gh u‖ ^ 2 + ‖Sz gh u‖ ^ 2) ≤ _
    rw [intervalIntegral.integral_add (f := fun u => ‖Hz gh u‖ ^ 2) (g := fun u => ‖Sz gh u‖ ^ 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have e : Bc c Cd CK * δ * (Real.log (1 / δ) + 1) ^ 2
        = 1 / (2 * Real.pi) * ((9 + 36 * c ^ 2) * Cd ^ 2 * ((2 * Real.pi + 2 * Jc) * δ
            * (Real.log (1 / δ) + 1) ^ 2))
          + 96 * (9 + 36 * c ^ 2) * CK ^ 2 * (2 * Real.pi + 2 * Jc) * δ
            * (Real.log (1 / δ) + 1) ^ 2 := by unfold Bc; ring
    rw [e]; linarith
  · -- the explicit formula at `x`
    set L := Real.log x with hL
    set s := Real.exp (L / 2) with hs
    have hs0 : 0 < s := Real.exp_pos _
    have hs2 : s ^ 2 = x := by
      rw [hs, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (L / 2) = L by push_cast; ring, hL,
        Real.exp_log hx]
    set m₀ := ∫ v, Real.exp v * Bw p q η v with hm₀
    have hid := ef_identity_W (P := L + p) (Q := L + q) hη
    have hI2 : paperFT (kW (L + p) (L + q) η) (I / 2) = paperFT (gC p q η) (I / 2) := by
      rw [paperFT_kW hη hpq hp, show I * (I / 2) * (L : ℂ) = ((-(L / 2) : ℝ) : ℂ) by
        push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        ← Real.exp_add, show L / 2 + -(L / 2) = 0 by ring, Real.exp_zero, Complex.ofReal_one,
        one_mul]
    have hmI2 : paperFT (kW (L + p) (L + q) η) (-I / 2) = ((x * m₀ : ℝ) : ℂ) := by
      rw [paperFT_kW hη hpq hp, paperFT_gC_neg_I_half, show I * (-I / 2) * (L : ℂ) = ((L / 2 : ℝ) : ℂ) by
        push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← hs, ← hs2]
      push_cast; ring
    have hGm : (∫ r : ℝ, paperFT (kW (L + p) (L + q) η) r * (Zeta23.EF.gammaBracket r : ℂ))
        = (s : ℂ) * ∫ r : ℝ, φg gh r * cexp (I * r * L) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only
      rw [paperFT_kW hη hpq hp]
      simp only [φg, hgh_def]
      ring
    have hZm : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kW (L + p) (L + q) η) (gammaOf ρ)
        = (s : ℂ) * Sz gh L := by
      rw [Sz, ← tsum_mul_left]
      refine tsum_congr fun ρ => ?_
      rw [gammaOf_eq_of_rh hRH ρ, paperFT_kW hη hpq hp]
      simp only [za, hgh_def]
      ring
    rw [hI2, hmI2, hGm, hZm] at hid
    -- `W − δx = ĝ(i/2) + x(m₀ − δ) + s H(L) − s S(L)`
    set W := primeSum (L + q) η - primeSum (L + p) η with hW
    have hkey : ((W - δ * x : ℝ) : ℂ) = paperFT (gC p q η) (I / 2) + ((x * (m₀ - δ) : ℝ) : ℂ)
        + (s : ℂ) * Hz gh L - (s : ℂ) * Sz gh L := by
      rw [Complex.ofReal_sub, hid, Hz]; push_cast; ring
    have hnorm : |W - δ * x| ≤ ‖paperFT (gC p q η) (I / 2)‖ + x * |m₀ - δ|
        + s * ‖Hz gh L‖ + s * ‖Sz gh L‖ := by
      have h := congrArg norm hkey
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      rw [h]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl ?_)) ?_)) ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hx]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hI : ‖paperFT (gC p q η) (I / 2)‖ ≤ 2 :=
      (norm_paperFT_gC_I_half hη hpq).trans (by linarith)
    set a := ‖paperFT (gC p q η) (I / 2)‖
    set b := x * |m₀ - δ|
    set c' := s * ‖Hz gh L‖
    set d := s * ‖Sz gh L‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := by positivity
    have hc0 : 0 ≤ c' := by positivity
    have hd0 : 0 ≤ d := by positivity
    have hsq : (W - δ * x) ^ 2 ≤ (a + b + c' + d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    have hc2 : c' ^ 2 = x * ‖Hz gh L‖ ^ 2 := by rw [mul_pow, hs2]
    have hd2 : d ^ 2 = x * ‖Sz gh L‖ ^ 2 := by rw [mul_pow, hs2]
    have ha2 : a ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ ha0 hI 2; norm_num at this; linarith
    have h4 : (a + b + c' + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c' ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c'), sq_nonneg (a - d), sq_nonneg (b - c'),
        sq_nonneg (b - d), sq_nonneg (c' - d)]
    calc (W - δ * x) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c' ^ 2 + d ^ 2) := hsq.trans h4
      _ ≤ 4 * (b ^ 2 + 4 + x * (‖Hz gh L‖ ^ 2 + ‖Sz gh L‖ ^ 2)) := by
        have e : x * (‖Hz gh L‖ ^ 2 + ‖Sz gh L‖ ^ 2) = x * ‖Hz gh L‖ ^ 2 + x * ‖Sz gh L‖ ^ 2 := by
          ring
        rw [hc2, hd2, e]; linarith

end window


/-! ### The mean square -/

section main

lemma log_inv_add_one_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (1 / δ) + 1 ≤ 2 * Real.log (2 / δ) := by
  have h2 : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have := Real.log_two_gt_d9
  rw [h2]; linarith

lemma log_two_le_log_two_div {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log 2 ≤ Real.log (2 / δ) :=
  Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)

/-- **Selberg (1943), under RH**: `∫_X^{2X} (ψ(x + δx) − ψ(x) − δx)² dx ≤ K δ X² log²(2/δ)`
for `0 < δ ≤ 1`, `δX ≥ 1`. -/
theorem selberg_mean_square (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X →
      ∫ x in X..2 * X, (Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x) ^ 2
        ≤ K * δ * X ^ 2 * Real.log (2 / δ) ^ 2 := by
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := gammaBracket_bound
  obtain ⟨CK, hCK0, hCK⟩ := zero_kernel_bound hRH
  set B := Bc c Cd CK with hB
  have hB0 : 0 ≤ B := Bc_nonneg _ _ _
  refine ⟨68644 + 3328 + 128 * B, by positivity, fun X δ hδ hδ1 hδX => ?_⟩
  have hX1 : 1 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  set Lg := Real.log (2 / δ) with hLg
  have hLg2 := log_two_le_log_two_div hδ hδ1
  have hLg0 : 1 / 2 ≤ Lg := by linarith [Real.log_two_gt_d9]
  set Δ : ℝ → ℝ := fun x => Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x with hΔ
  have hRHS0 : 0 ≤ (68644 + 3328 + 128 * B) * δ * X ^ 2 * Lg ^ 2 := by positivity
  have hXδ : X ≤ δ * X ^ 2 := by nlinarith
  show ∫ x in X..2 * X, Δ x ^ 2 ≤ _
  by_cases hint : IntervalIntegrable (fun x => Δ x ^ 2) volume X (2 * X)
  swap
  · rw [intervalIntegral.integral_undef hint]; exact hRHS0
  rcases lt_or_ge (δ * X) 16 with hsmall | hlarge
  · -- `δX < 16`: the pointwise bound `|Δ| ≤ 262 log(2/δ)`
    have hpt : ∀ x ∈ Icc X (2 * X), Δ x ^ 2 ≤ 68644 * Lg ^ 2 := by
      intro x hx
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hδx : δ * x ≤ 32 := by nlinarith [hx.2]
      have hδx0 : 0 ≤ δ * x := by positivity
      have hup := psi_sub_le hx1 (show x ≤ x + δ * x by linarith)
      have hmono := Chebyshev.psi_mono (show x ≤ x + δ * x by linarith)
      have hlogy : Real.log (x + δ * x) ≤ 6 * Lg := by
        have h1 : Real.log (x + δ * x) ≤ Real.log (64 / δ) := Real.log_le_log (by linarith) (by
          rw [le_div_iff₀ hδ]; nlinarith [hx.2])
        have h2 : Real.log (64 / δ) = 5 * Real.log 2 + Lg := by
          rw [hLg, show (64 : ℝ) / δ = 2 ^ 5 * (2 / δ) by ring,
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
        linarith
      have hl0 : 0 ≤ Real.log (x + δ * x) := Real.log_nonneg (by linarith)
      have habs : |Δ x| ≤ 262 * Lg := by
        rw [abs_le]; constructor
        · simp only [hΔ]; linarith
        · simp only [hΔ]
          have : (x + δ * x - x + 1) * Real.log (x + δ * x) ≤ 33 * (6 * Lg) := by
            rw [show x + δ * x - x + 1 = δ * x + 1 by ring]
            exact mul_le_mul (by linarith) hlogy hl0 (by norm_num)
          linarith
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at h
      nlinarith
    calc ∫ x in X..2 * X, Δ x ^ 2 ≤ ∫ x in X..2 * X, 68644 * Lg ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const hpt
      _ = 68644 * Lg ^ 2 * X := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := by
        have h2 : 68644 * Lg ^ 2 * X ≤ 68644 * Lg ^ 2 * (δ * X ^ 2) :=
          mul_le_mul_of_nonneg_left hXδ (by positivity)
        have h3 : 0 ≤ (3328 + 128 * B) * δ * X ^ 2 * Lg ^ 2 := by positivity
        linarith [show (68644 + 3328 + 128 * B) * δ * X ^ 2 * Lg ^ 2
          = 68644 * Lg ^ 2 * (δ * X ^ 2) + (3328 + 128 * B) * δ * X ^ 2 * Lg ^ 2 by ring]
  · -- `δX ≥ 16`: the two explicit-formula windows
    set η := Real.sqrt (δ / X) with hη_def
    set ℓ := Real.log (1 + δ) with hℓ
    have hX16 : 16 ≤ X := by nlinarith
    have hη0 : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hη2 : η ^ 2 = δ / X := Real.sq_sqrt (by positivity)
    have hηδ : η ≤ δ / 4 := by
      rw [hη_def]
      calc Real.sqrt (δ / X) ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt (by
            rw [div_le_iff₀ hX0]; nlinarith [mul_le_mul_of_nonneg_left hlarge hδ.le])
        _ = δ / 4 := Real.sqrt_sq (by positivity)
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
    have hℓδ : ℓ ≤ δ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith); linarith
    have hℓ2 : δ / 2 ≤ ℓ := by
      rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
      have h := Real.abs_exp_sub_one_le (x := δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
      rw [abs_of_pos (by positivity : 0 < δ / 2)] at h
      linarith [le_abs_self (Real.exp (δ / 2) - 1)]
    have hℓ1 : ℓ ≤ 3 / 4 := by
      have := Real.log_le_log (by linarith) (show 1 + δ ≤ 2 by linarith)
      linarith [Real.log_two_lt_d9]
    have hexpℓ : Real.exp ℓ = 1 + δ := Real.exp_log (by linarith)
    have he1 : Real.exp η - 1 ≤ 2 * η := by
      have h := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη0]; linarith)
      rw [abs_of_pos hη0] at h
      linarith [le_abs_self (Real.exp η - 1)]
    have he2 : 1 - Real.exp (-η) ≤ η := by linarith [Real.add_one_le_exp (-η)]
    have he3 : 1 ≤ Real.exp η := Real.one_le_exp hη0.le
    have he4 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    -- the upper window `(−η, ℓ)` and the lower window `(0, ℓ − η)`
    obtain ⟨Fu, hFuc, hFu0, hFuI, hFu⟩ := window_sq_le hRH hc1 hc hCd hG hCK0 hCK
      (p := -η) (q := ℓ) hη0 (by linarith) (by linarith) hδ hδ1 (by linarith)
    obtain ⟨Fl, hFlc, hFl0, hFlI, hFl⟩ := window_sq_le hRH hc1 hc hCd hG hCK0 hCK
      (p := 0) (q := ℓ - η) hη0 (by linarith) (by linarith) hδ hδ1 (by linarith)
    set mu := ∫ v, Real.exp v * Bw (-η) ℓ η v with hmu_def
    set ml := ∫ v, Real.exp v * Bw 0 (ℓ - η) η v with hml_def
    have hmu := main_bounds (p := -η) (q := ℓ) hη0 (by linarith) (by linarith)
    rw [show -η + η = 0 by ring, Real.exp_zero, hexpℓ, Real.exp_add, hexpℓ, ← hmu_def] at hmu
    have hml := main_bounds (p := 0) (q := ℓ - η) hη0 (by linarith) (by linarith)
    rw [zero_add, sub_add_cancel, hexpℓ, Real.exp_zero,
      show Real.exp (ℓ - η) = (1 + δ) * Real.exp (-η) by
        rw [sub_eq_add_neg, Real.exp_add, hexpℓ], ← hml_def] at hml
    have hmu' : |mu - δ| ≤ 5 * η := by
      rw [abs_le]; constructor
      · linarith [hmu.1]
      · nlinarith [hmu.2, mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith)
          (show 0 ≤ Real.exp η - 1 by linarith)]
    have hml' : |ml - δ| ≤ 5 * η := by
      rw [abs_le]; constructor
      · nlinarith [hml.1, mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith)
          (show 0 ≤ 1 - Real.exp (-η) by linarith)]
      · linarith [hml.2]
    have hsq5 : ∀ x : ℝ, x ≤ 2 * X → 0 < x → ∀ m : ℝ, |m - δ| ≤ 5 * η →
        (x * |m - δ|) ^ 2 ≤ 100 * δ * X := by
      intro x hx2 hx0 m hm
      have h1 : x * |m - δ| ≤ 10 * X * η := by
        calc x * |m - δ| ≤ (2 * X) * (5 * η) :=
              mul_le_mul hx2 hm (abs_nonneg _) (by positivity)
          _ = 10 * X * η := by ring
      have h2 : (10 * X * η) ^ 2 = 100 * δ * X := by
        rw [mul_pow, hη2]; field_simp; ring
      rw [← h2]
      exact pow_le_pow_left₀ (by positivity) h1 2
    set F : ℝ → ℝ := fun u => Fu u + Fl u with hF
    have hFc : Continuous F := hFuc.add hFlc
    have hF0 : ∀ u, 0 ≤ F u := fun u => add_nonneg (hFu0 u) (hFl0 u)
    have hpt : ∀ x ∈ Icc X (2 * X),
        Δ x ^ 2 ≤ 8 * (100 * δ * X + 4) + 4 * (x * F (Real.log x)) := by
      intro x hx
      have hx0 : 0 < x := by linarith only [hx.1, hX16]
      have hx1 : 1 ≤ x := by linarith only [hx.1, hX16]
      have hlogx : 1 ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, hx.1, hX16]
      have hy : Real.log (x + δ * x) = Real.log x + ℓ := by
        rw [show x + δ * x = x * (1 + δ) by ring, Real.log_mul hx0.ne' (by linarith only [hδ])]
      have hy1 : 1 ≤ x + δ * x := by nlinarith only [hx1, hδ]
      have hU1 := psi_le_primeSum hη0 hy1
      have hU2 := primeSum_le_psi hη0 hx1
      have hL1 := primeSum_le_psi hη0 hy1
      have hL2 := psi_le_primeSum hη0 hx1
      rw [hy] at hU1 hL1
      have hu := hFu x hx0 (by linarith only [hlogx, hηδ, hδ1])
      have hl := hFl x hx0 (by linarith only [hlogx])
      rw [show Real.log x + -η = Real.log x - η by ring] at hu
      rw [show Real.log x + (ℓ - η) = Real.log x + ℓ - η by ring, add_zero] at hl
      have hbu := hsq5 x hx.2 hx0 mu hmu'
      have hbl := hsq5 x hx.2 hx0 ml hml'
      set Wu := primeSum (Real.log x + ℓ) η - primeSum (Real.log x - η) η with hWu
      set Wl := primeSum (Real.log x + ℓ - η) η - primeSum (Real.log x) η with hWl
      have hΔu : Δ x ≤ Wu - δ * x := by simp only [hΔ, hWu]; linarith only [hU1, hU2]
      have hΔl : Wl - δ * x ≤ Δ x := by simp only [hΔ, hWl]; linarith only [hL1, hL2]
      have hsq : Δ x ^ 2 ≤ (Wu - δ * x) ^ 2 + (Wl - δ * x) ^ 2 := by
        rcases le_or_gt 0 (Δ x) with h0 | h0
        · have := pow_le_pow_left₀ h0 hΔu 2
          linarith only [this, sq_nonneg (Wl - δ * x)]
        · have h1 : 0 ≤ -Δ x := by linarith only [h0]
          have := pow_le_pow_left₀ h1 (show -Δ x ≤ -(Wl - δ * x) by linarith only [hΔl]) 2
          rw [neg_sq, neg_sq] at this
          linarith only [this, sq_nonneg (Wu - δ * x)]
      have e : x * F (Real.log x) = x * Fu (Real.log x) + x * Fl (Real.log x) := by
        simp only [hF]; ring
      rw [e]
      linarith only [hsq, hu, hl, hbu, hbl]
    have hFI : ∫ u in Real.log X..Real.log X + 3 / 2, F u
        ≤ 2 * (B * δ * (Real.log (1 / δ) + 1) ^ 2) := by
      simp only [hF]
      rw [intervalIntegral.integral_add (hFuc.intervalIntegrable _ _) (hFlc.intervalIntegrable _ _)]
      linarith [hFuI (Real.log X), hFlI (Real.log X)]
    have hcov := integral_mul_comp_log_le hFc hF0 hX0
    have hi2 : IntervalIntegrable (fun x => x * F (Real.log x)) volume X (2 * X) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_id.mul (hFc.comp_continuousOn (Real.continuousOn_log.mono fun y hy => ?_))
      rw [uIcc_of_le (by linarith)] at hy
      exact (show (0 : ℝ) < y by linarith [hy.1]).ne'
    have hl1 := log_inv_add_one_le hδ hδ1
    have hl1' : (Real.log (1 / δ) + 1) ^ 2 ≤ 4 * Lg ^ 2 := by
      have h0 : 0 ≤ Real.log (1 / δ) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 1 / δ by rw [le_div_iff₀ hδ]; linarith); linarith
      have := pow_le_pow_left₀ h0 hl1 2
      linarith [show (2 * Lg) ^ 2 = 4 * Lg ^ 2 by ring]
    calc ∫ x in X..2 * X, Δ x ^ 2
        ≤ ∫ x in X..2 * X, (8 * (100 * δ * X + 4) + 4 * (x * F (Real.log x))) :=
          intervalIntegral.integral_mono_on (by linarith) hint
            (intervalIntegrable_const.add (hi2.const_mul 4)) hpt
      _ = 8 * (100 * δ * X + 4) * X + 4 * ∫ x in X..2 * X, x * F (Real.log x) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hi2.const_mul 4),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
      _ ≤ 8 * (100 * δ * X + 4) * X
            + 4 * (4 * X ^ 2 * (2 * (B * δ * (Real.log (1 / δ) + 1) ^ 2))) := by
          gcongr
          exact hcov.trans (mul_le_mul_of_nonneg_left hFI (by positivity))
      _ ≤ _ := by
          have hT : 1 ≤ 4 * Lg ^ 2 := by nlinarith only [hLg0]
          have hdX : 0 ≤ δ * X ^ 2 := by positivity
          have h1 : B * δ * X ^ 2 * (Real.log (1 / δ) + 1) ^ 2 ≤ B * δ * X ^ 2 * (4 * Lg ^ 2) :=
            mul_le_mul_of_nonneg_left hl1' (by positivity)
          have h2 : X ≤ δ * X ^ 2 * (4 * Lg ^ 2) :=
            hXδ.trans (le_mul_of_one_le_right hdX hT)
          have h3 : δ * X ^ 2 ≤ δ * X ^ 2 * (4 * Lg ^ 2) := le_mul_of_one_le_right hdX hT
          have h4 : 0 ≤ 68644 * δ * X ^ 2 * Lg ^ 2 := by positivity
          have e1 : 8 * (100 * δ * X + 4) * X
              + 4 * (4 * X ^ 2 * (2 * (B * δ * (Real.log (1 / δ) + 1) ^ 2)))
              = 800 * (δ * X ^ 2) + 32 * X + 32 * (B * δ * X ^ 2 * (Real.log (1 / δ) + 1) ^ 2) := by
            ring
          have e2 : (68644 + 3328 + 128 * B) * δ * X ^ 2 * Lg ^ 2
              = 68644 * δ * X ^ 2 * Lg ^ 2 + 832 * (δ * X ^ 2 * (4 * Lg ^ 2))
                + 32 * (B * δ * X ^ 2 * (4 * Lg ^ 2)) := by ring
          rw [e1, e2]
          linarith only [h1, h2, h3, h4]

end main

/-! ### Short intervals without primes -/

section short

lemma theta_eq (x : ℝ) :
    Chebyshev.theta x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (if n.Prime then Real.log n else 0) := by
  unfold Chebyshev.theta; rw [Finset.sum_filter]

lemma theta_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤ (b - a + 1) * Real.log b := by
  rw [theta_eq, theta_eq, sum_Ioc_floor_sub _ hab]
  refine sum_Ioc_floor_le (fun n => ?_) ha hab
  split_ifs
  · exact le_rfl
  · exact Real.log_natCast_nonneg n

lemma theta_sub_eq_zero {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hno : ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ y)) :
    Chebyshev.theta y - Chebyshev.theta x = 0 := by
  rw [theta_eq, theta_eq, sum_Ioc_floor_sub _ hxy]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finset.mem_Ioc] at hn
  rw [if_neg]
  intro hp
  exact hno n hp ⟨(Nat.floor_lt hx).mp hn.1, (Nat.le_floor_iff (by linarith)).mp hn.2⟩

/-- For `n ≥ 2`, `1 ≤ x ≤ y ≤ x + √x`: `y^{1/n} − x^{1/n} ≤ 1`. -/
lemma rpow_inv_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hyx : y - x ≤ Real.sqrt x) {n : ℕ}
    (hn : 2 ≤ n) : y ^ ((1 : ℝ) / n) - x ^ ((1 : ℝ) / n) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set t := (1 : ℝ) / n with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hs0 : 0 ≤ (y - x) / x := div_nonneg (by linarith) hx0.le
  have hB := rpow_one_add_le_one_add_mul_self (s := (y - x) / x) (by linarith) ht0
    (by linarith)
  have hy : y ^ t = x ^ t * (1 + (y - x) / x) ^ t := by
    rw [← Real.mul_rpow hx0.le (by positivity)]
    congr 1; field_simp; ring
  have hxt : x ^ t ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx ht1
  have hxt0 : 0 ≤ x ^ t := by positivity
  have h1 : t * ((y - x) / x) ≤ 1 / 2 * (Real.sqrt x / x) :=
    mul_le_mul ht1 (div_le_div_of_nonneg_right hyx hx0.le) hs0 (by norm_num)
  calc y ^ t - x ^ t = x ^ t * ((1 + (y - x) / x) ^ t - 1) := by rw [hy]; ring
    _ ≤ x ^ t * (t * ((y - x) / x)) := mul_le_mul_of_nonneg_left (by linarith) hxt0
    _ ≤ Real.sqrt x * (1 / 2 * (Real.sqrt x / x)) :=
        mul_le_mul hxt h1 (by positivity) (Real.sqrt_nonneg _)
    _ = 1 / 2 := by
        rw [show Real.sqrt x * (1 / 2 * (Real.sqrt x / x)) = (Real.sqrt x * Real.sqrt x) / (2 * x) by
          ring, Real.mul_self_sqrt hx0.le]
        field_simp
    _ ≤ 1 := by norm_num

/-- With no prime in `(x, y]`, `y − x ≤ √x`: the prime powers there give `ψ(y) − ψ(x) ≤ 3 log² y`. -/
lemma psi_sub_le_of_no_prime {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hyx : y - x ≤ Real.sqrt x)
    (hno : ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ y)) :
    Chebyshev.psi y - Chebyshev.psi x ≤ 3 * Real.log y ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hy1 : 1 ≤ y := by linarith
  set N := ⌊Real.log y / Real.log 2⌋₊ with hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNx : ⌊Real.log x / Real.log 2⌋₊ ≤ N :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hxy) hl2.le)
  rw [Chebyshev.psi_eq_sum_theta' (x := y) (by linarith) (le_refl N),
    Chebyshev.psi_eq_sum_theta' hx0 hNx, ← Finset.sum_sub_distrib]
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hterm : ∀ n ∈ Finset.Icc 1 N, Chebyshev.theta (y ^ ((1 : ℝ) / n))
      - Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ 2 * Real.log y := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rcases eq_or_lt_of_le hn.1 with h1 | h1
    · subst h1
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      rw [theta_sub_eq_zero hx0 hxy hno]; positivity
    · have hn2 : 2 ≤ n := h1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have ha1 : 1 ≤ x ^ ((1 : ℝ) / n) := Real.one_le_rpow hx (by positivity)
      have hab : x ^ ((1 : ℝ) / n) ≤ y ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hx0 hxy (by positivity)
      have hd := rpow_inv_sub_le hx hxy hyx hn2
      have hn1 : (1 : ℝ) / n ≤ 1 := by
        rw [div_le_one hn0]; exact_mod_cast (by omega : 1 ≤ n)
      have hb : Real.log (y ^ ((1 : ℝ) / n)) ≤ Real.log y := by
        rw [Real.log_rpow (by linarith)]
        nlinarith
      have hb0 : 0 ≤ Real.log (y ^ ((1 : ℝ) / n)) := Real.log_nonneg (ha1.trans hab)
      calc Chebyshev.theta (y ^ ((1 : ℝ) / n)) - Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ (y ^ ((1 : ℝ) / n) - x ^ ((1 : ℝ) / n) + 1) * Real.log (y ^ ((1 : ℝ) / n)) :=
            theta_sub_le ha1 hab
        _ ≤ 2 * Real.log y := by nlinarith
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hN' : (N : ℝ) ≤ Real.log y / Real.log 2 := Nat.floor_le (div_nonneg hly hl2.le)
  have hl23 : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hN'' : (N : ℝ) ≤ 3 / 2 * Real.log y :=
    hN'.trans (by rw [div_le_iff₀ hl2]; nlinarith)
  nlinarith

/-- **Primes in almost all short intervals, under RH** (Selberg 1943): for `X ≥ 1` and
`16 log²(4X) ≤ H ≤ √X`, the `x ∈ (X, 2X]` with no prime in `(x, x + H]` have measure at most
`K X log²(4X)/H`. -/
theorem volume_no_prime_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X H : ℝ, 1 ≤ X → 16 * Real.log (4 * X) ^ 2 ≤ H → H ≤ Real.sqrt X →
      volume {x ∈ Ioc X (2 * X) | ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ x + H)}
        ≤ ENNReal.ofReal (K * X * Real.log (4 * X) ^ 2 / H) := by
  obtain ⟨K, hK0, hK⟩ := selberg_mean_square hRH
  refine ⟨8 * K, by positivity, fun X H hX hH hHX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hl4 : 1 ≤ Real.log (4 * X) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hH16 : 16 ≤ H := by nlinarith
  have hH0 : 0 < H := by linarith
  have hsX : Real.sqrt X ≤ X := by
    calc Real.sqrt X ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = X := Real.sqrt_sq hX0.le
  set δ := H / (2 * X) with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ_def, div_le_one (by positivity)]; linarith
  have hδX : δ * X = H / 2 := by rw [hδ_def]; field_simp
  have hδ2X : δ * (2 * X) = H := by rw [hδ_def]; field_simp
  have hmain := hK X δ hδ0 hδ1 (by rw [hδX]; linarith)
  set Δ : ℝ → ℝ := fun x => Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x with hΔ
  set S := {x ∈ Ioc X (2 * X) | ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ x + H)} with hS
  -- on `S`, `Δ ≤ −H/4`
  have hpt : ∀ x ∈ S, H ^ 2 / 16 ≤ Δ x ^ 2 := by
    intro x hx
    obtain ⟨hxI, hno⟩ := hx
    have hx1 : 1 ≤ x := by linarith [hxI.1]
    have hδx : δ * x ≤ H := by
      rw [← hδ2X]; exact mul_le_mul_of_nonneg_left hxI.2 hδ0.le
    have hδx' : H / 2 ≤ δ * x := by
      rw [← hδX]; exact mul_le_mul_of_nonneg_left hxI.1.le hδ0.le
    have hyx : x + δ * x - x ≤ Real.sqrt x := by
      rw [add_sub_cancel_left]; exact hδx.trans (hHX.trans (Real.sqrt_le_sqrt hxI.1.le))
    have hno' : ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ x + δ * x) :=
      fun p hp h => hno p hp ⟨h.1, h.2.trans (by linarith)⟩
    have hps := psi_sub_le_of_no_prime hx1 (by linarith) hyx hno'
    have hlog : Real.log (x + δ * x) ≤ Real.log (4 * X) :=
      Real.log_le_log (by linarith) (by linarith [hxI.2, hδx, hHX, hsX])
    have hlog0 : 0 ≤ Real.log (x + δ * x) := Real.log_nonneg (by linarith)
    have hsq : Real.log (x + δ * x) ^ 2 ≤ Real.log (4 * X) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    have hΔle : Δ x ≤ -(H / 4) := by simp only [hΔ]; linarith only [hps, hsq, hH, hδx', hH0]
    have h := pow_le_pow_left₀ (by linarith) (show H / 4 ≤ -Δ x by linarith) 2
    rw [neg_sq] at h
    linarith [show (H / 4) ^ 2 = H ^ 2 / 16 by ring]
  -- `Δ²` is integrable on `(X, 2X]`
  have hmeas : Measurable Δ := by
    have h1 : Monotone fun x => Chebyshev.psi (x + δ * x) := fun a b hab =>
      Chebyshev.psi_mono (by nlinarith)
    exact (h1.measurable.sub Chebyshev.psi_mono.measurable).sub (measurable_const.mul measurable_id)
  set μ := volume.restrict (Ioc X (2 * X)) with hμ
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hbd : ∀ x ∈ Ioc X (2 * X), ‖Δ x ^ 2‖ ≤ (Chebyshev.psi (4 * X) + 2 * X) ^ 2 := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hδx0 : 0 ≤ δ * x := by nlinarith [hx.1]
    have hδx2 : δ * x ≤ 2 * X := by nlinarith [hx.2]
    have h0 : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have h1 : Chebyshev.psi x ≤ Chebyshev.psi (x + δ * x) := Chebyshev.psi_mono (by linarith)
    have h2 : Chebyshev.psi (x + δ * x) ≤ Chebyshev.psi (4 * X) :=
      Chebyshev.psi_mono (by linarith [hx.2])
    have habs : |Δ x| ≤ Chebyshev.psi (4 * X) + 2 * X := by
      rw [abs_le]; simp only [hΔ]; constructor <;> linarith
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint : Integrable (fun x => Δ x ^ 2) μ :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable _
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hbd))
  -- Markov
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun x => sq_nonneg (Δ x)) hint (H ^ 2 / 16)
  have hI : ∫ x, Δ x ^ 2 ∂μ = ∫ x in X..2 * X, Δ x ^ 2 :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  rw [hI] at hM
  set T := {x | H ^ 2 / 16 ≤ Δ x ^ 2} with hT
  have hST : S ⊆ T ∩ Ioc X (2 * X) := fun x hx => ⟨hpt x hx, hx.1⟩
  have hvS : volume S ≤ μ T := (measure_mono hST).trans (Measure.le_restrict_apply _ _)
  have hμT : μ T ≠ ⊤ := measure_ne_top μ T
  have hLg : Real.log (2 / δ) ≤ Real.log (4 * X) := Real.log_le_log (by positivity) (by
    rw [hδ_def, div_div_eq_mul_div, div_le_iff₀ hH0]; nlinarith)
  have hLg0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hLsq : Real.log (2 / δ) ^ 2 ≤ Real.log (4 * X) ^ 2 := pow_le_pow_left₀ hLg0 hLg 2
  have hreal : μ.real T ≤ 8 * K * X * Real.log (4 * X) ^ 2 / H := by
    have h16 : 0 < H ^ 2 / 16 := by positivity
    have e : K * δ * X ^ 2 * Real.log (2 / δ) ^ 2 / (H ^ 2 / 16)
        = 8 * K * X * Real.log (2 / δ) ^ 2 / H := by
      rw [hδ_def]; field_simp; ring
    calc μ.real T ≤ K * δ * X ^ 2 * Real.log (2 / δ) ^ 2 / (H ^ 2 / 16) := by
          rw [le_div_iff₀ h16]; linarith
      _ = 8 * K * X * Real.log (2 / δ) ^ 2 / H := e
      _ ≤ 8 * K * X * Real.log (4 * X) ^ 2 / H := by
          gcongr
  calc volume S ≤ μ T := hvS
    _ = ENNReal.ofReal (μ.real T) := (ENNReal.ofReal_toReal hμT).symm
    _ ≤ ENNReal.ofReal (8 * K * X * Real.log (4 * X) ^ 2 / H) := ENNReal.ofReal_le_ofReal hreal

end short

end LeanClassics.Selberg
