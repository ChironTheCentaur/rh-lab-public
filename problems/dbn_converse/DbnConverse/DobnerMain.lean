import DbnConverse.DobnerSaddle
import DbnConverse.DobnerZeta
import DbnConverse.RTReduction

/-!
# Dobner's theorem: `Λ ≥ 0` (Newman's conjecture)

A. Dobner, "A proof of Newman's conjecture for the extended Selberg class", arXiv:2005.05142
(case `F = ζ`), assembled from the pieces in `DobnerConv`, `DobnerSeries`, `DobnerSaddle`,
`DobnerZeta` and `RTReduction`. Throughout `t = −c < 0`.

* `xiT_div_gamT_eq` : high in a strip, `ξ_t(J(s)) / γ_t(s) = ∑_n e^{−Ls − cL²/4} R_n(s)` with
  `L = log(n+1)` and `R_n(s) = (πc)^{−1/2} ∫ Rat c K s (cL/2) v dv`, and `ζ_t(s) = ∑_n e^{−Ls − cL²/4}`.
* `tendsto_xiT_div_gamT_sub_zetaT` (**Dobner's Theorem `mainthm`**, qualitative): `ξ_t(J(s))/γ_t(s) − ζ_t(s) → 0`
  uniformly on every vertical strip as `Im s → ∞` (each `R_n → 1` by `tendsto_integral_Rat`; the
  terms are dominated by `e^{−cL²/8}` up to constants, by `exists_norm_Rat_le` and a Gaussian
  bound for `Γ`).
* `exists_nonreal_zero_H` : for every `t < 0`, `H_t` has a non-real zero (Hurwitz's theorem in the
  form `exists_zero_high_of_approx`, and `Re J(s) → ∞`).
* `newmanConjecture` : **`Λ ≥ 0`**.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace DbnConverse.Dobner

open DeBruijnNewman

/-! ### A Gaussian bound for `Γ` on `[1, ∞)` -/

/-- For every `q > 0`, `Γ(x) ≤ C e^{q x²}` on `x ≥ 1` (from PNT+'s Stirling bound). -/
theorem exists_Gamma_le_exp_sq {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.Gamma x ≤ C * Real.exp (q * x ^ 2) := by
  obtain ⟨C₁, hC₁, hst⟩ := Complex.Gamma.stirling_bound_re_ge_zero
  set m : ℝ := 2 * C₁ / q
  have hm : 0 < m := by positivity
  set β : ℝ := q / 2 + C₁ * |Real.log m|
  refine ⟨Real.exp (β ^ 2 / (2 * q)), Real.exp_pos _, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxn : 1 ≤ ‖(x : ℂ)‖ := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx
  have hG := hst (x : ℂ) (by simp [hx0]) hxn
  rw [Complex.Gamma_ofReal, norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Real.Gamma_pos_of_pos (by linarith)).le, norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at hG
  refine hG.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 + x) ≤ (1 + x) / m + Real.log m - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / m by positivity)
    rw [Real.log_div (by linarith) hm.ne'] at h
    linarith
  have h1 : C₁ * x * Real.log (1 + x) ≤ C₁ * x * ((1 + x) / m + Real.log m - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h2 : C₁ * x * ((1 + x) / m) = q / 2 * (x + x ^ 2) := by
    simp only [m]; field_simp
  have h3 : C₁ * x * (Real.log m - 1) ≤ C₁ * |Real.log m| * x := by
    have : Real.log m - 1 ≤ |Real.log m| := by linarith [le_abs_self (Real.log m)]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₁ * x)
    linarith
  have h4 : β * x ≤ q / 2 * x ^ 2 + β ^ 2 / (2 * q) := by
    have : 0 ≤ (q * x - β) ^ 2 / (2 * q) := by positivity
    have e : (q * x - β) ^ 2 / (2 * q) = q / 2 * x ^ 2 - β * x + β ^ 2 / (2 * q) := by
      field_simp; ring
    linarith
  have e5 : C₁ * x * ((1 + x) / m + Real.log m - 1) =
      C₁ * x * ((1 + x) / m) + C₁ * x * (Real.log m - 1) := by ring
  simp only [β] at h4
  nlinarith

/-! ### Summability of Gaussian-in-`log n` sequences -/

lemma summable_exp_lin_sub_sq {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Summable fun n : ℕ => Real.exp (β * Lg n - α * Lg n ^ 2) := by
  have hs := (summable_nat_add_iff 1).mpr (summable_gmaj hα)
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (hs.mul_left (Real.exp (β ^ 2 / (2 * α))))
  simp only [gmaj, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL : Real.log ((n + 1 : ℕ) : ℝ) = Lg n := by simp [Lg]
  rw [hL]
  have : 0 ≤ (α * Lg n - β) ^ 2 / (2 * α) := by positivity
  have e : (α * Lg n - β) ^ 2 / (2 * α) = α / 2 * Lg n ^ 2 - β * Lg n + β ^ 2 / (2 * α) := by
    field_simp; ring
  nlinarith

/-! ### `ξ_t ∘ J / γ_t` and `ζ_t` as series over the same coefficients -/

/-- `e^{−Ls − cL²/4}`, `L = log(n+1)`. -/
noncomputable def Aco (c : ℝ) (n : ℕ) (s : ℂ) : ℂ := cexp (-(Lg n * s) - c * Lg n ^ 2 / 4)

/-- `R_n(s) = (πc)^{−1/2} ∫ Rat c K s (cL/2) v dv`. -/
noncomputable def Rn (c K : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ((Real.sqrt (π * c) : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, Rat c K s (c * Lg n / 2) v

lemma gamT_ne_zero (c : ℝ) {s : ℂ} (hs : 0 < s.im) : gamT c s ≠ 0 :=
  mul_ne_zero (gam_ne_zero hs.ne') (Complex.exp_ne_zero _)

lemma term_eq {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 4 ≤ K) {s : ℂ} (hs : 0 < s.im)
    (hJ : 4 ≤ (JJ c s).re) (n : ℕ) :
    cexp (-(Lg n * JJ c s) - c * Lg n ^ 2 / 4) *
        ∫ v : ℝ, gK c (JJ c s + c * Lg n / 2) (JJ c s + v * I) =
      gamT c s * (Aco c n s * ∫ v : ℝ, Rat c K s (c * Lg n / 2) v) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  set h : ℝ := c * Lg n / 2
  have hh : 0 ≤ h := by have := Lg_nonneg n; positivity
  have hW : JJ c s + (c : ℂ) * Lg n / 2 = JJ c s + ((h : ℝ) : ℂ) := by simp only [h]; push_cast; ring
  rw [hW, integral_gK_shift' hc _ (q := s + ((h + K - s.re : ℝ) : ℂ)) hJ (by simp; linarith)]
  unfold Rat
  rw [integral_div]
  set X := ∫ v : ℝ, gK c (JJ c s + h) (s + ((h + K - s.re : ℝ) : ℂ) + v * I)
  have hg := gamT_ne_zero c hs
  have key : cexp (-(Lg n * JJ c s) - c * Lg n ^ 2 / 4) * cexp (2 * h / c * EE c s) = Aco c n s := by
    rw [← Complex.exp_add, Aco]; congr 1
    simp only [h, JJ]; push_cast; field_simp; ring
  have he : cexp (2 * h / c * EE c s) ≠ 0 := Complex.exp_ne_zero _
  rw [← key]; field_simp

lemma xiT_div_gamT_eq {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 4 ≤ K) {s : ℂ} (hs : 0 < s.im)
    (hJ : 4 ≤ (JJ c s).re) :
    xiT (-c) (JJ c s) / gamT c s = ∑' n : ℕ, Aco c n s * Rn c K n s := by
  rw [xiT_eq_tsum (by linarith : -c < 0) (by linarith : 2 ≤ (JJ c s).re)]
  simp only [neg_neg]
  push_cast
  simp only [neg_neg]
  have hT : ∀ n : ℕ, cexp (-(Lg n * JJ c s) - c * Lg n ^ 2 / 4) *
      ∫ v : ℝ, gK c (JJ c s + c * Lg n / 2) (JJ c s + v * I) =
      gamT c s * (Aco c n s * ∫ v : ℝ, Rat c K s (c * Lg n / 2) v) := term_eq hc hK hs hJ
  simp_rw [hT]
  rw [tsum_mul_left]
  have hg := gamT_ne_zero c hs
  rw [mul_comm (gamT c s), ← mul_assoc, mul_div_assoc, div_self hg, mul_one, ← tsum_mul_left]
  congr 1; funext n
  unfold Rn; ring

lemma zetaT_eq_tsum {c : ℝ} (hc : 0 < c) (s : ℂ) : zetaT (-c) s = ∑' n : ℕ, Aco c n s := by
  have hsum := zetaT_summable (t := -c) (by linarith) s
  unfold zetaT LSeries
  rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  congr 1; funext n
  rw [LSeries.term_of_ne_zero n.succ_ne_zero]
  simp only [ct, Nat.succ_ne_zero, if_false]
  push_cast
  rw [div_eq_mul_one_div, one_div_cpow_eq, ← Complex.exp_add, Aco]
  congr 1
  simp only [Lg]; push_cast; ring

/-! ### `Re J(s) → ∞` -/

lemma re_JJ (c : ℝ) (s : ℂ) :
    (JJ c s).re = s.re + c / 4 * (Real.log ‖s‖ - Real.log (2 * π)) := by
  simp [JJ, EE, log_re]

theorem exists_le_re_JJ {c : ℝ} (hc : 0 < c) (a T : ℝ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ s : ℂ, a ≤ s.re → Y ≤ s.im → T ≤ (JJ c s).re := by
  set Y : ℝ := 2 * π * Real.exp (4 * |T - a| / c)
  refine ⟨Y, by positivity, fun s ha hY => ?_⟩
  rw [re_JJ]
  have hY0 : 0 < Y := by positivity
  have hsn : Y ≤ ‖s‖ := hY.trans (im_le_norm' (by linarith))
  have hlog : Real.log Y ≤ Real.log ‖s‖ := Real.log_le_log hY0 hsn
  have hlY : Real.log Y = Real.log (2 * π) + 4 * |T - a| / c := by
    simp only [Y]; rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have : |T - a| ≤ c / 4 * (Real.log ‖s‖ - Real.log (2 * π)) := by
    have h1 : 4 * |T - a| / c ≤ Real.log ‖s‖ - Real.log (2 * π) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 4)
    have e : c / 4 * (4 * |T - a| / c) = |T - a| := by field_simp
    linarith
  linarith [le_abs_self (T - a)]

/-! ### Domination -/

lemma norm_Aco (c : ℝ) (n : ℕ) (s : ℂ) :
    ‖Aco c n s‖ = Real.exp (-(Lg n * s.re) - c * Lg n ^ 2 / 4) := by
  rw [Aco, Complex.norm_exp]; congr 1
  simp; left; rw [← ofReal_pow, ofReal_re]

lemma norm_Aco_le (c : ℝ) {a : ℝ} (n : ℕ) {s : ℂ} (ha : a ≤ s.re) :
    ‖Aco c n s‖ ≤ Real.exp (|a| * Lg n - c / 4 * Lg n ^ 2) := by
  rw [norm_Aco]; apply Real.exp_le_exp.mpr
  have hL := Lg_nonneg n
  have : -(Lg n * s.re) ≤ |a| * Lg n := by
    have h1 : Lg n * a ≤ Lg n * s.re := mul_le_mul_of_nonneg_left ha hL
    have h2 : -a ≤ |a| := neg_le_abs a
    nlinarith
  linarith

/-- The dominating sequence. -/
theorem exists_dom {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∃ (D : ℕ → ℝ) (Y : ℝ), Summable D ∧ 0 < Y ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      ∀ n : ℕ, ‖Aco c n s‖ * (‖Rn c (4 + |a| + |b|) n s‖ + 1) ≤ D n := by
  set K : ℝ := 4 + |a| + |b|
  have hK : 4 ≤ K := by show 4 ≤ 4 + |a| + |b|; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨C, κ, YP, hC, hκ, hYP, hP⟩ := exists_norm_Rat_le hc a b
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_Gamma_le_exp_sq (q := 1 / c) (by positivity)
  set I₀ : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * c))
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun v => (Real.exp_pos _).le
  set M₀ : ℝ := (Real.sqrt (π * c))⁻¹ * C * I₀ * CΓ * Real.exp (K ^ 2 / (2 * c))
  have hM₀ : 0 ≤ M₀ := by positivity
  refine ⟨fun n => Real.exp (|a| * Lg n - c / 4 * Lg n ^ 2) +
      M₀ * Real.exp ((|a| + κ * c / 2) * Lg n - c / 8 * Lg n ^ 2), YP,
    (summable_exp_lin_sub_sq (by positivity) _).add
      ((summable_exp_lin_sub_sq (by positivity) _).mul_left M₀), hYP, fun s ha hb hY n => ?_⟩
  set L := Lg n
  have hL := Lg_nonneg n
  set h : ℝ := c * L / 2
  have hh : 0 ≤ h := by positivity
  -- the bound on `R_n`
  have hR : ‖Rn c K n s‖ ≤ M₀ * Real.exp (κ * c / 2 * L + c / 8 * L ^ 2) := by
    unfold Rn
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hint : ‖∫ v : ℝ, Rat c K s h v‖ ≤
        C * Real.exp (κ * h) * Real.Gamma ((h + K) / 2) * I₀ := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((integrable_gauss0 hc).const_mul _)
        (Eventually.of_forall fun v => hP s ha hb hY h hh v)
    have hG : Real.Gamma ((h + K) / 2) ≤ CΓ * Real.exp (c / 8 * L ^ 2 + K ^ 2 / (2 * c)) := by
      refine (hΓ _ (by linarith)).trans ?_
      gcongr
      have : ((h + K) / 2) ^ 2 ≤ c ^ 2 * L ^ 2 / 8 + K ^ 2 / 2 := by
        simp only [h]; nlinarith [sq_nonneg (c * L / 4 - K / 2)]
      calc 1 / c * ((h + K) / 2) ^ 2 ≤ 1 / c * (c ^ 2 * L ^ 2 / 8 + K ^ 2 / 2) := by gcongr
        _ = c / 8 * L ^ 2 + K ^ 2 / (2 * c) := by field_simp
    have hsq : 0 ≤ (Real.sqrt (π * c))⁻¹ := by positivity
    calc (Real.sqrt (π * c))⁻¹ * ‖∫ v : ℝ, Rat c K s h v‖
        ≤ (Real.sqrt (π * c))⁻¹ * (C * Real.exp (κ * h) * Real.Gamma ((h + K) / 2) * I₀) := by gcongr
      _ ≤ (Real.sqrt (π * c))⁻¹ * (C * Real.exp (κ * h) *
            (CΓ * Real.exp (c / 8 * L ^ 2 + K ^ 2 / (2 * c))) * I₀) := by gcongr
      _ = M₀ * Real.exp (κ * c / 2 * L + c / 8 * L ^ 2) := by
          simp only [M₀, h]
          rw [show κ * c / 2 * L + c / 8 * L ^ 2 = κ * (c * L / 2) + c / 8 * L ^ 2 by ring,
            Real.exp_add, Real.exp_add]
          ring
  have hA := norm_Aco_le c n ha
  calc ‖Aco c n s‖ * (‖Rn c K n s‖ + 1)
      ≤ Real.exp (|a| * L - c / 4 * L ^ 2) * (M₀ * Real.exp (κ * c / 2 * L + c / 8 * L ^ 2) + 1) := by
        gcongr
    _ = Real.exp (|a| * L - c / 4 * L ^ 2) +
          M₀ * Real.exp ((|a| + κ * c / 2) * L - c / 8 * L ^ 2) := by
        rw [mul_add, mul_one, add_comm]
        congr 1
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring

/-! ### Dobner's Theorem `mainthm` (qualitative) -/

lemma tendsto_Rn {c : ℝ} (hc : 0 < c) (a b : ℝ) (n : ℕ) :
    Tendsto (Rn c (4 + |a| + |b|) n) (stripTop a b) (𝓝 1) := by
  have hh : 0 ≤ c * Lg n / 2 := by have := Lg_nonneg n; positivity
  have h := (tendsto_integral_Rat hc a b hh).const_mul (((Real.sqrt (π * c) : ℝ) : ℂ)⁻¹)
  have hne : ((Real.sqrt (π * c) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [inv_mul_cancel₀ hne] at h
  exact h

/-- **Dobner's Theorem `mainthm`** (case `F = ζ`, qualitative): `ξ_t(J(s))/γ_t(s) − ζ_t(s) → 0`
uniformly on the strip `a ≤ Re s ≤ b` as `Im s → ∞` (`t = −c < 0`). -/
theorem xiT_div_gamT_sub_zetaT {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∀ ε > 0, ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      ‖xiT (-c) (JJ c s) / gamT c s - zetaT (-c) s‖ < ε := by
  intro ε hε
  set K : ℝ := 4 + |a| + |b|
  have hK : 4 ≤ K := by show 4 ≤ 4 + |a| + |b|; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨D, YD, hDsum, hYD, hD⟩ := exists_dom hc a b
  obtain ⟨YJ, hYJ, hJ⟩ := exists_le_re_JJ hc a 4
  set f : ℕ → ℂ → ℂ := fun n s => Aco c n s * (Rn c K n s - 1)
  have hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → YD ≤ s.im → ∀ n, ‖f n s‖ ≤ D n := by
    intro s ha hb hY n
    refine le_trans ?_ (hD s ha hb hY n)
    simp only [f, norm_mul]
    gcongr
    exact (norm_sub_le _ _).trans (by simp; exact le_rfl)
  have hrep : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → max YD (max YJ 1) ≤ s.im →
      xiT (-c) (JJ c s) / gamT c s - zetaT (-c) s = ∑' n, f n s := by
    intro s ha hb hY
    have hYD' : YD ≤ s.im := le_trans (le_max_left _ _) hY
    have hYJ' : YJ ≤ s.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
    have hs : 0 < s.im := by linarith [le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY]
    have h1 : Summable fun n => Aco c n s * Rn c K n s := by
      refine Summable.of_norm_bounded hDsum fun n => le_trans ?_ (hD s ha hb hYD' n)
      rw [norm_mul]; gcongr; linarith
    have h2 : Summable fun n => Aco c n s := by
      refine Summable.of_norm_bounded hDsum fun n => le_trans ?_ (hD s ha hb hYD' n)
      have := norm_nonneg (Rn c K n s)
      nlinarith [norm_nonneg (Aco c n s)]
    rw [xiT_div_gamT_eq hc hK hs (hJ s ha hYJ'), zetaT_eq_tsum hc, ← h1.tsum_sub h2]
    congr 1; funext n; simp only [f]; ring
  have hlim : ∀ n, Tendsto (f n) (stripTop a b) (𝓝 0) := by
    intro n
    have hR := ((tendsto_Rn hc a b n).sub_const 1).norm
    rw [sub_self, norm_zero] at hR
    have hg := hR.const_mul (Real.exp (|a| * Lg n - c / 4 * Lg n ^ 2))
    rw [mul_zero] at hg
    refine squeeze_zero_norm' (eventually_stripTop 0 fun s ha _ _ => ?_) hg
    simp only [f, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_Aco_le c n ha) (norm_nonneg _)
  -- the tail
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((_root_.tendsto_sum_nat_add D).eventually
    (gt_mem_nhds (half_pos hε)))
  have hfin : Tendsto (fun s => ∑ n ∈ Finset.range N, f n s) (stripTop a b) (𝓝 0) := by
    have := tendsto_finset_sum (Finset.range N) (fun n _ => hlim n)
    simpa using this
  have hev : ∀ᶠ s in stripTop a b, ‖∑ n ∈ Finset.range N, f n s‖ < ε / 2 :=
    (hfin.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact half_pos hε))).mono fun s hs => by simpa using hs
  have hall : ∀ᶠ s in stripTop a b,
      ‖xiT (-c) (JJ c s) / gamT c s - zetaT (-c) s‖ < ε := by
    filter_upwards [hev, eventually_stripTop (max YD (max YJ 1)) fun s ha hb hY =>
      And.intro ha (And.intro hb hY)] with s hs ⟨ha, hb, hY⟩
    have hYD' : YD ≤ s.im := le_trans (le_max_left _ _) hY
    rw [hrep s ha hb hY]
    have hsum : Summable fun n => f n s := Summable.of_norm_bounded hDsum (hf s ha hb hYD')
    rw [← hsum.sum_add_tsum_nat_add N]
    have htail : ‖∑' n, f (n + N) s‖ ≤ ∑' n, D (n + N) :=
      tsum_of_norm_bounded ((summable_nat_add_iff N).mpr hDsum).hasSum
        fun n => hf s ha hb hYD' (n + N)
    have := hN N le_rfl
    calc ‖∑ n ∈ Finset.range N, f n s + ∑' n, f (n + N) s‖
        ≤ ‖∑ n ∈ Finset.range N, f n s‖ + ‖∑' n, f (n + N) s‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  exact exists_of_eventually_stripTop hall

/-! ### The off-line zeros and `Λ ≥ 0` -/

lemma differentiableAt_EE (c : ℝ) {s : ℂ} (hs : 0 < s.im) : DifferentiableAt ℂ (EE c) s := by
  have hslit : s ∈ slitPlane := Or.inr hs.ne'
  have := differentiableAt_log hslit
  unfold EE; fun_prop

lemma differentiableOn_xiT_comp {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (fun s => xiT (-c) (JJ c s) / gamT c s) {s : ℂ | 0 < s.im} := by
  intro s hs
  have hs' : 0 < s.im := hs
  have hE := differentiableAt_EE c hs'
  have hJ : DifferentiableAt ℂ (JJ c) s := by unfold JJ; fun_prop
  have hX : Differentiable ℂ (xiT (-c)) := by
    have := differentiable_H (-c); unfold xiT; fun_prop
  have hg : DifferentiableAt ℂ gam s := (hasDerivAt_gam hs'.ne').differentiableAt
  have hT : DifferentiableAt ℂ (gamT c) s := by unfold gamT; fun_prop
  exact ((hX.differentiableAt.comp s hJ).div hT (gamT_ne_zero c hs')).differentiableWithinAt

/-- **For every `t < 0`, `H_t` has a non-real zero** (Dobner, case `F = ζ`). -/
theorem exists_nonreal_zero_H {t : ℝ} (ht : t < 0) : ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := by
  obtain ⟨σ₀, r, hr, hmain⟩ := exists_zero_high_of_approx ht
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, t = -c := ⟨-t, by ring⟩
  have hc : 0 < c := by linarith
  obtain ⟨YJ, -, hJ⟩ := exists_le_re_JJ hc (σ₀ - r) 1
  obtain ⟨s, hs1, hs2, hs0⟩ := hmain (fun s => xiT (-c) (JJ c s) / gamT c s)
    (differentiableOn_xiT_comp hc) (fun ε hε => by
      obtain ⟨Y, hY⟩ := xiT_div_gamT_sub_zetaT hc (σ₀ - r) (σ₀ + r) ε hε
      refine ⟨Y, fun s hs hYs => hY s ?_ ?_ hYs⟩
      · linarith [(abs_le.mp hs).1]
      · linarith [(abs_le.mp hs).2]) (max YJ 1)
  have him : 0 < s.im := by linarith [le_max_right YJ 1]
  have hre : 1 ≤ (JJ c s).re := hJ s (by linarith [(abs_lt.mp hs1).1]) (by linarith [le_max_left YJ 1])
  have hx : xiT (-c) (JJ c s) = 0 := by
    have := (div_eq_zero_iff.mp hs0).resolve_right (gamT_ne_zero c him)
    exact this
  refine ⟨I * (1 - 2 * JJ c s), ?_, ?_⟩
  · unfold xiT at hx
    exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
  · simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, sub_re, one_re, mul_re,
      re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith

/-- **Newman's conjecture `Λ ≥ 0`** (Rodgers–Tao 2020; proof here following Dobner 2020). -/
theorem newmanConjecture : RodgersTao.NewmanConjecture :=
  RodgersTao.zero_le_iff.mpr fun _ ht => exists_nonreal_zero_H ht

end DbnConverse.Dobner
