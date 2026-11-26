import LeanClassics.MontgomeryPrime

/-!
# Pair correlation, rung 3: the mean square of the zero sum

Under RH, for `g ∈ C²` supported in `[−a, a]` and `L > a`, put

  `Z(t) = ∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t)`   (`Zr`; `γ_ρ = Im ρ`, `ĝ = paperFT g`).

`zero_sum_mean_sq`: there is an absolute `K` such that for every `T ≥ 0` and `ε > 0`,

  `|∫_0^T |Z(t)|² dt − T (L ∫ ‖g‖² + ∫ v ‖g(v)‖² dv)|
     ≤ (1 + ε) (T D + 52 M² (L + a)² e^{L+a}) + ε T (L ∫ ‖g‖² + ∫ v ‖g(v)‖²)
       + (1 + 1/ε) (2 ‖g‖²_{C²} KG² T + 64 ‖g‖²_{C²} e^{2a} e^L)`,

with `D` the error of `MontgomeryPrime.diag_rh` (which is `O((1 + L) e^{−L/2})` for fixed `g`, by
`MontgomeryPrime.Ng_WL_le`). Proof: `|Z + P| ≤ E` pointwise (`MontgomeryEF.montgomery_explicit_rh`), so
`||Z|² − |P|²| ≤ ε |P|² + (1 + 1/ε) E²`; the mean square of `P` is `MontgomeryPrime.integral_norm_sq_Pm` and its
diagonal is `MontgomeryPrime.diag_rh`; `∫_0^T E² ≤ 2 ‖g‖²_{C²} KG² T + 64 ‖g‖²_{C²} e^{2a} e^L`.

For fixed `g`, taking `ε → 0` slowly, this should give `∫_0^T |Z(t)|² dt ~ T L ∫ ‖g‖²` when `L → ∞` with
`L² e^L = o(T)`: Montgomery's `F(α) = α` for these kernels in that range. That asymptotic corollary is
NOT proved in this file (rung 4 of the plan); only the explicit inequality above is.
-/

open Complex Filter Topology MeasureTheory Set
open scoped ArithmeticFunction

noncomputable section

namespace LeanClassics.MontgomeryMean

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.MontgomeryEF LeanClassics.MontgomeryPrime

local notation "C" => zetaZeroConfig.carrier

/-- The zero sum `Z(t) = ∑_ρ m_ρ e^{i(Im ρ − t)L} ĝ(Im ρ − t)`. -/
def Zr (g : ℝ → ℂ) (L t : ℝ) : ℂ :=
  ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) *
    (cexp (I * (((ρ : ℂ).im - t : ℝ) : ℂ) * L) * paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ))

variable {g : ℝ → ℂ} {a L M : ℝ}

/-- `1/(1 + (γ − t)²) ≤ 2 (1 + t²)/(1 + γ²)`. -/
lemma peetre (γ t : ℝ) : 1 / (1 + (γ - t) ^ 2) ≤ 2 * (1 + t ^ 2) / (1 + γ ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (γ - 2 * t), sq_nonneg t, sq_nonneg (γ - t), sq_nonneg (t * (γ - t))]

/-- Under RH (for the summability of `∑ m_ρ/(1 + γ²)`), `Z` is continuous on every `[−R, R]`. -/
lemma continuousOn_Zr (hRH : RiemannHypothesis) (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a)
    (R : ℝ) : ContinuousOn (Zr g L) (Icc (-R) R) := by
  obtain ⟨CK, -, hCK⟩ := Selberg.zero_kernel_bound hRH
  have hks := (hCK 0).1
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs hsupp)
  have hgc : Continuous fun r : ℝ => paperFT g r := Zeta23.Taper.continuous_paperFT_ofReal hgi
  refine continuousOn_tsum (u := fun ρ => Ng g * (2 * (1 + R ^ 2)) * Selberg.kz 0 ρ) (fun ρ => ?_)
    ((hks.mul_left _)) (fun ρ t ht => ?_)
  · refine Continuous.continuousOn ?_
    refine continuous_const.mul ((Continuous.cexp ?_).mul (hgc.comp ?_))
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).mul
        continuous_const
    · exact continuous_const.sub continuous_id
  · have h1 : ‖cexp (I * (((ρ : ℂ).im - t : ℝ) : ℂ) * (L : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2 := Zeta23.EF.norm_paperFT_mul_one_add_sq_le hg hsupp ((ρ : ℂ).im - t)
    rw [norm_mul, norm_mul, h1, one_mul, Complex.norm_natCast]
    have hp := peetre (ρ : ℂ).im t
    have ht2 : t ^ 2 ≤ R ^ 2 := by
      have := abs_le.mpr ⟨ht.1, ht.2⟩
      nlinarith [abs_nonneg t, sq_abs t]
    have hN := Ng_nonneg g
    have hb : ‖paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ)‖ ≤ Ng g * (2 * (1 + R ^ 2) / (1 + (ρ : ℂ).im ^ 2)) := by
      have hpos : 0 < 1 + ((ρ : ℂ).im - t) ^ 2 := by positivity
      have h3 : ‖paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ)‖ ≤ Ng g * (1 / (1 + ((ρ : ℂ).im - t) ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ hpos]; exact h2
      refine h3.trans (mul_le_mul_of_nonneg_left (hp.trans ?_) hN)
      gcongr
    unfold Selberg.kz
    rw [show (0 - (ρ : ℂ).im) ^ 2 = (ρ : ℂ).im ^ 2 by ring]
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ)‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (Ng g * (2 * (1 + R ^ 2) / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = Ng g * (2 * (1 + R ^ 2)) * ((zeroMult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2)) := by ring

/-! ### Pointwise comparison -/

lemma amgm {p e ε : ℝ} (hε : 0 < ε) : 2 * p * e ≤ ε * p ^ 2 + e ^ 2 / ε := by
  have h := div_nonneg (sq_nonneg (ε * p - e)) hε.le
  have e1 : (ε * p - e) ^ 2 / ε = ε * p ^ 2 - 2 * p * e + e ^ 2 / ε := by
    field_simp; ring
  linarith

/-- `‖Z + P‖ ≤ e` ⇒ `|‖Z‖² − ‖P‖²| ≤ ε ‖P‖² + (1 + 1/ε) e²`. -/
lemma sq_diff_le {Z P : ℂ} {e ε : ℝ} (h : ‖Z + P‖ ≤ e) (hε : 0 < ε) :
    |‖Z‖ ^ 2 - ‖P‖ ^ 2| ≤ ε * ‖P‖ ^ 2 + (1 + 1 / ε) * e ^ 2 := by
  have h1 : ‖Z‖ ≤ e + ‖P‖ := by
    have := norm_sub_le (Z + P) P; simp only [add_sub_cancel_right] at this; linarith
  have h2 : ‖P‖ ≤ e + ‖Z‖ := by
    have := norm_sub_le (Z + P) Z; simp only [add_sub_cancel_left] at this; linarith
  have he : 0 ≤ e := (norm_nonneg _).trans h
  have hz := norm_nonneg Z
  have hp := norm_nonneg P
  have key : |‖Z‖ ^ 2 - ‖P‖ ^ 2| ≤ 2 * ‖P‖ * e + e ^ 2 := by
    rw [abs_le]; constructor
    · rcases le_or_gt ‖P‖ (2 * e) with hc | hc
      · nlinarith
      · nlinarith
    · nlinarith
  have := amgm (p := ‖P‖) (e := e) hε
  have e2 : (1 + 1 / ε) * e ^ 2 = e ^ 2 + e ^ 2 / ε := by ring
  linarith

/-! ### The error term in mean square -/

/-- `∫_0^T E² ≤ 2 N² KG² T + 64 N² e^{2a} e^L` for `E(t) = N (KG + 2 e^a (e^{L/2} + e^{−L/2})/(1 + t²))`. -/
lemma integral_E_sq_le {N : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (N * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2))) ^ 2
      ≤ 2 * N ^ 2 * KG ^ 2 * T + 64 * N ^ 2 * Real.exp (2 * a) * Real.exp L := by
  set c := Real.exp (L / 2) + Real.exp (-(L / 2))
  have hc : c ^ 2 ≤ 4 * Real.exp L := by
    have h1 : Real.exp (-(L / 2)) ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (L / 2) ^ 2 = Real.exp L := by rw [← Real.exp_nat_mul]; ring_nf
    have h0 := Real.exp_pos (-(L / 2))
    nlinarith
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (N * (KG + 2 * Real.exp a * c / (1 + t ^ 2))) ^ 2
        ≤ 2 * N ^ 2 * KG ^ 2 + 8 * N ^ 2 * Real.exp (2 * a) * c ^ 2 * (1 / (1 + t ^ 2)) := by
    intro t _
    have hq : 0 < 1 + t ^ 2 := by positivity
    have hq1 : 1 / (1 + t ^ 2) ≤ 1 := by rw [div_le_one hq]; nlinarith [sq_nonneg t]
    have hq0 : 0 ≤ 1 / (1 + t ^ 2) := by positivity
    have hea : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    set u := 1 / (1 + t ^ 2)
    have e : 2 * Real.exp a * c / (1 + t ^ 2) = 2 * Real.exp a * c * u := by simp [u]; ring
    rw [e, hea]
    have hK := KG_nonneg
    have hx : 0 ≤ Real.exp a * c := by positivity
    have hsq : u ^ 2 ≤ u := by nlinarith
    nlinarith [sq_nonneg (KG - 2 * Real.exp a * c * u), mul_nonneg (mul_nonneg hN hN) (sq_nonneg (Real.exp a * c)),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg hN hN) (sq_nonneg (Real.exp a * c)))]
  have hint1 : IntervalIntegrable (fun t : ℝ => (N * (KG + 2 * Real.exp a * c / (1 + t ^ 2))) ^ 2) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine (continuous_const.mul (continuous_const.add (continuous_const.div (by fun_prop) fun t => ?_))).pow 2
    positivity
  have hint2 : IntervalIntegrable (fun t : ℝ => 2 * N ^ 2 * KG ^ 2 + 8 * N ^ 2 * Real.exp (2 * a) * c ^ 2
      * (1 / (1 + t ^ 2))) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.add (continuous_const.mul (continuous_const.div (by fun_prop) fun t => ?_))
    positivity
  refine (intervalIntegral.integral_mono_on hT hint1 hint2 fun t ht => hpt t (by rw [Set.uIcc_of_le hT]; exact ht)).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_const.mul_continuousOn (by
      refine Continuous.continuousOn (continuous_const.div (by fun_prop) fun t => ?_); positivity)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_one_div_one_add_sq]
  simp only [sub_zero, smul_eq_mul, Real.arctan_zero]
  have hat : Real.arctan T ≤ 2 := (Real.arctan_lt_pi_div_two T).le.trans (by linarith [Real.pi_lt_four])
  have hat0 : 0 ≤ Real.arctan T := Real.arctan_nonneg.mpr hT
  have hB : 0 ≤ 8 * N ^ 2 * Real.exp (2 * a) * c ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hat hB
  have h2 : 8 * N ^ 2 * Real.exp (2 * a) * c ^ 2 * 2 ≤ 64 * N ^ 2 * Real.exp (2 * a) * Real.exp L := by
    have : 0 ≤ N ^ 2 * Real.exp (2 * a) := by positivity
    nlinarith
  nlinarith

/-! ### The mean square -/

open ArithmeticFunction in
/-- **Montgomery's mean square, smoothed, under RH.** There is an absolute `K` such that for `g ∈ C²`
supported in `[−a, a]` with `‖g‖ ≤ M`, `L > a`, `T ≥ 0` and `ε > 0`, with `Mn = L ∫ ‖g‖² + ∫ v ‖g(v)‖² dv`
and `D` the error of `MontgomeryPrime.diag_rh`,
  `|∫_0^T |Z(t)|² dt − T Mn| ≤ (1 + ε)(T D + 52 M² (L + a)² e^{L+a}) + ε T Mn
                                + (1 + 1/ε)(2 ‖g‖²_{C²} KG² T + 64 ‖g‖²_{C²} e^{2a} e^L)`. -/
theorem zero_sum_mean_sq (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : ℝ → ℂ} {a L M T ε : ℝ}, ContDiff ℝ 2 g → 0 ≤ a → (∀ v, g v ≠ 0 → |v| ≤ a) →
      (∀ v, ‖g v‖ ≤ M) → a < L → 0 ≤ T → 0 < ε →
      |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)|
        ≤ (1 + ε) * (T * (Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
              + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))))
            + 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a))
          + ε * T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)
          + (1 + 1 / ε) * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp L) := by
  obtain ⟨K, hK0, hK⟩ := diag_rh hRH
  refine ⟨K, hK0, ?_⟩
  intro g a L M T ε hg ha hsupp hM hL hT hε
  set Mn := L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2
  set Dd := Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
    + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a)))
  set Er := 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a)
  set dg := ∑' n : ℕ, Λ n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2
  have hdiag : |dg - Mn| ≤ Dd := hK hg ha hsupp hM hL
  have hPm : |(∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2) - (T - 0) * dg| ≤ Er :=
    integral_norm_sq_Pm hsupp hM ha hL 0 T
  rw [sub_zero] at hPm
  set E : ℝ → ℝ := fun t => Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2))
  have hE : ∀ t, ‖Zr g L t + Pm g L t‖ ≤ E t := fun t => montgomery_explicit_rh hRH hg ha hsupp hL t
  have hEi := integral_E_sq_le (a := a) (Ng_nonneg g) (by linarith : 0 ≤ L) hT
  -- integrability
  have hZc : ContinuousOn (fun t => ‖Zr g L t‖ ^ 2) (Set.uIcc 0 T) := by
    refine ((continuousOn_Zr hRH hg hsupp T).norm.pow 2).mono ?_
    rw [Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hPc : Continuous fun t => ‖Pm g L t‖ ^ 2 := ((continuous_Pm hsupp).norm).pow 2
  have hZi : IntervalIntegrable (fun t => ‖Zr g L t‖ ^ 2) volume 0 T := hZc.intervalIntegrable
  have hPi : IntervalIntegrable (fun t => ‖Pm g L t‖ ^ 2) volume 0 T := hPc.intervalIntegrable _ _
  have hEc : Continuous fun t => E t ^ 2 := by
    refine (continuous_const.mul (continuous_const.add (continuous_const.div (by fun_prop) fun t => ?_))).pow 2
    positivity
  have hRi : IntervalIntegrable (fun t => ε * ‖Pm g L t‖ ^ 2 + (1 + 1 / ε) * E t ^ 2) volume 0 T :=
    (hPi.const_mul ε).add ((hEc.intervalIntegrable _ _).const_mul _)
  have hI1 : |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2|
      ≤ ε * (∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2) + (1 + 1 / ε) * ∫ t in (0 : ℝ)..T, E t ^ 2 := by
    rw [← intervalIntegral.integral_sub hZi hPi]
    refine (intervalIntegral.abs_integral_le_integral_abs hT).trans ?_
    refine (intervalIntegral.integral_mono_on hT (hZi.sub hPi).abs hRi fun t _ => sq_diff_le (hE t) hε).trans
      (le_of_eq ?_)
    rw [intervalIntegral.integral_add (hPi.const_mul ε) ((hEc.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hP_le : (∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2) ≤ T * (Mn + Dd) + Er := by
    have := (abs_le.mp hPm).2
    have h2 : T * dg ≤ T * (Mn + Dd) := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hdiag).2]) hT
    linarith
  have hTd : |T * dg - T * Mn| ≤ T * Dd := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hT]; exact mul_le_mul_of_nonneg_left hdiag hT
  have h1 := mul_le_mul_of_nonneg_left hP_le hε.le
  have h2 := mul_le_mul_of_nonneg_left hEi (by positivity : (0 : ℝ) ≤ 1 + 1 / ε)
  have htri : |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - T * Mn|
      ≤ |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2|
        + |(∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2) - T * dg| + |T * dg - T * Mn| := by
    have := abs_sub_le ((∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2)) (∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2) (T * Mn)
    have := abs_sub_le ((∫ t in (0 : ℝ)..T, ‖Pm g L t‖ ^ 2)) (T * dg) (T * Mn)
    linarith
  nlinarith

end LeanClassics.MontgomeryMean
