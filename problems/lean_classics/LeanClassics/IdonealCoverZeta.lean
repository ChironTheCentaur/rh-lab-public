import Mathlib

/-!
# Idoneal E4a, part 1: two-sided bounds for ζ(s) and an upper bound for −ζ'(s), real s > 1

For real `s > 1` and `N ≥ 1`, with `f(x) = x^{−s}` and `g(x) = log x · x^{−s}`:

* `zeta_ofReal_eq_tsum`: `ζ(s) = ∑ n^{−s}` as a real series (n = 0 term is 0);
* `deriv_zeta_ofReal_eq`: `ζ'(s) = −∑ log n · n^{−s}`;
* `tsum_rpow_le`, `le_tsum_rpow`: `∑_{n ≤ N} n^{−s} + (N+1)^{1−s}/(s−1) ≤ ζ(s) ≤ ∑_{n ≤ N} n^{−s} + N^{1−s}/(s−1)`
  (integral test, `f` antitone);
* `tsum_log_rpow_le`: for `N ≥ 3`, `∑ log n · n^{−s} ≤ ∑_{n ≤ N} log n · n^{−s} + N^{1−s}(log N/(s−1) + 1/(s−1)²)`
  (`g` antitone on `[3, ∞)` because `log 3 > 1 ≥ 1/s`; antiderivative `−x^{1−s}(log x/(s−1) + 1/(s−1)²)`).

No prime-counting input: −ζ'/ζ is then bounded by the quotient of the two series bounds (E4_BUDGET.md, item 2).
-/

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace LeanClassics.IdonealCover

/-! ### The series -/

lemma term_one_ofReal {s : ℝ} (hs : 0 < s) (n : ℕ) :
    LSeries.term 1 (s : ℂ) n = (((n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases n with _ | n
  · simp [LSeries.term, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Pi.one_apply, Real.rpow_neg hpos,
      Complex.ofReal_inv, Complex.ofReal_cpow hpos, Complex.ofReal_natCast, one_div]

lemma term_logMul_ofReal (s : ℝ) (n : ℕ) :
    LSeries.term (LSeries.logMul 1) (s : ℂ) n = ((Real.log n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases n with _ | n
  · simp [LSeries.term]
  · have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
      Real.rpow_neg hpos, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow hpos,
      Complex.ofReal_natCast, Complex.ofReal_log hpos, Complex.ofReal_natCast, div_eq_mul_inv]

theorem zeta_ofReal_eq_tsum {s : ℝ} (hs : 1 < s) :
    riemannZeta (s : ℂ) = ((∑' n : ℕ, (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta (by simpa using hs), LSeries, Complex.ofReal_tsum]
  exact tsum_congr (term_one_ofReal (by linarith))

theorem deriv_zeta_ofReal_eq {s : ℝ} (hs : 1 < s) :
    deriv riemannZeta (s : ℂ) = -((∑' n : ℕ, Real.log n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  have hre : 1 < (s : ℂ).re := by simpa using hs
  have hab : LSeries.abscissaOfAbsConv 1 < (s : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hre
  have hEq : riemannZeta =ᶠ[𝓝 (s : ℂ)] LSeries 1 := by
    have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (s : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
    filter_upwards [hU] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  rw [hEq.deriv_eq, LSeries_deriv hab, LSeries, Complex.ofReal_tsum]
  exact congrArg Neg.neg (tsum_congr (term_logMul_ofReal s))

/-! ### Integral test for `x^{−s}` -/

lemma rpow_neg_antitoneOn {s : ℝ} (hs : 0 ≤ s) {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x : ℝ => x ^ (-s)) (Ici a) := fun x hx y _ hxy =>
  Real.rpow_le_rpow_of_nonpos (ha.trans_le hx) hxy (by linarith)

lemma integral_Ioi_rpow_neg {s : ℝ} (hs : 1 < s) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi c, x ^ (-s) = c ^ (1 - s) / (s - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hc]
  rw [show -s + 1 = 1 - s by ring, neg_div, ← div_neg, neg_sub]

theorem tsum_rpow_le {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-s) + (N : ℝ) ^ (1 - s) / (s - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  gcongr
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-s)) N
    (rpow_neg_antitoneOn (by linarith) hNpos) (integrableOn_Ioi_rpow_of_lt (by linarith) hNpos)
    (fun t ht => Real.rpow_nonneg (hNpos.trans ht).le _)
  rw [integral_Ioi_rpow_neg hs hNpos] at h
  simpa [add_assoc] using h

theorem le_tsum_rpow {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-s) + ((N : ℝ) + 1) ^ (1 - s) / (s - 1) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  gcongr
  have h := AntitoneOn.integral_le_tsum_comp_add (f := fun x : ℝ => x ^ (-s)) (N + 1)
    (rpow_neg_antitoneOn (by linarith) hNpos) hsum
    (fun t ht => Real.rpow_nonneg (hNpos.trans ht).le _)
  rw [integral_Ioi_rpow_neg hs hNpos] at h
  simpa using h

/-! ### Integral test for `log x · x^{−s}` -/

/-- The antiderivative `G(x) = −x^{1−s}(log x/(s−1) + 1/(s−1)²)` of `log x · x^{−s}`. -/
def logRpowPrim (s x : ℝ) : ℝ := -(x ^ (1 - s) * (Real.log x / (s - 1) + 1 / (s - 1) ^ 2))

lemma hasDerivAt_logRpowPrim {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logRpowPrim s) (Real.log x * x ^ (-s)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (1 - s)) ((1 - s) * x ^ (1 - s - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y : ℝ => Real.log y / (s - 1) + 1 / (s - 1) ^ 2) (x⁻¹ / (s - 1)) x := by
    simpa using ((Real.hasDerivAt_log hx.ne').div_const (s - 1)).add_const (1 / (s - 1) ^ 2)
  have h := (h1.mul h2).neg
  have hs1 : s - 1 ≠ 0 := by linarith
  have e1 : x ^ (1 - s - 1) = x ^ (-s) := by ring_nf
  have e2 : x ^ (1 - s) = x * x ^ (-s) := by
    rw [show (1 - s) = 1 + (-s) by ring, Real.rpow_add hx, Real.rpow_one]
  refine h.congr_deriv ?_
  rw [e1, e2]
  field_simp
  ring

lemma tendsto_logRpowPrim {s : ℝ} (hs : 1 < s) : Tendsto (logRpowPrim s) atTop (𝓝 0) := by
  have hA : Tendsto (fun x : ℝ => Real.log x / x ^ (s - 1)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith : (0:ℝ) < s - 1)).tendsto_div_nhds_zero
  have hB : Tendsto (fun x : ℝ => x ^ (-(s - 1))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
  have hC : Tendsto (fun x : ℝ => -(Real.log x / x ^ (s - 1) / (s - 1) + x ^ (-(s - 1)) / (s - 1) ^ 2))
      atTop (𝓝 0) := by
    simpa using ((hA.div_const (s - 1)).add (hB.div_const ((s - 1) ^ 2))).neg
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have e : x ^ (1 - s) = (x ^ (s - 1))⁻¹ := by
    rw [← Real.rpow_neg hx.le, neg_sub]
  have e' : x ^ (-(s - 1)) = (x ^ (s - 1))⁻¹ := Real.rpow_neg hx.le _
  rw [logRpowPrim, e, e']
  ring

lemma log_rpow_antitoneOn {s : ℝ} (hs : 1 ≤ s) :
    AntitoneOn (fun x : ℝ => Real.log x * x ^ (-s)) (Ici 3) := by
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hderiv : ∀ x ∈ interior (Ici (3 : ℝ)),
      HasDerivAt (fun x : ℝ => Real.log x * x ^ (-s)) (x ^ (-s - 1) * (1 - s * Real.log x)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have h := (Real.hasDerivAt_log hx0.ne').mul (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hx0.ne'))
    convert h using 1
    have e : x ^ (-s) = x * x ^ (-s - 1) := by
      rw [show -s = 1 + (-s - 1) by ring, Real.rpow_add hx0, Real.rpow_one]
      ring_nf
    rw [e]
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
    exact ((Real.continuousAt_log hx0.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).continuousWithinAt
  · intro x hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hderiv x hx).deriv]
    rw [interior_Ici] at hx
    have hx3 : 3 < x := mem_Ioi.mp hx
    have hx0 : 0 < x := by linarith
    have hl : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3.le
    have : 1 - s * Real.log x ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx0.le _) this

theorem tsum_log_rpow_le {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 3 ≤ N) :
    ∑' n : ℕ, Real.log n * (n : ℝ) ^ (-s) ≤ ∑ n ∈ Finset.range (N + 1), Real.log n * (n : ℝ) ^ (-s)
      + (N : ℝ) ^ (1 - s) * (Real.log N / (s - 1) + 1 / (s - 1) ^ 2) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hanti : AntitoneOn (fun x : ℝ => Real.log x * x ^ (-s)) (Ici (N : ℝ)) :=
    (log_rpow_antitoneOn hs.le).mono (Ici_subset_Ici.mpr hN3)
  have hnonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ Real.log t * t ^ (-s) := fun t ht =>
    mul_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp ht])) (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  have hderiv : ∀ x ∈ Ioi (N : ℝ), HasDerivAt (logRpowPrim s) (Real.log x * x ^ (-s)) x :=
    fun x hx => hasDerivAt_logRpowPrim hs (hNpos.trans hx)
  have hcont : ContinuousWithinAt (logRpowPrim s) (Ici (N : ℝ)) N :=
    (hasDerivAt_logRpowPrim hs hNpos).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun x : ℝ => Real.log x * x ^ (-s)) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg (tendsto_logRpowPrim hs)
  have hval : ∫ x in Ioi (N : ℝ), Real.log x * x ^ (-s) = 0 - logRpowPrim s N :=
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg (tendsto_logRpowPrim hs)
  have hsum : Summable (fun n : ℕ => Real.log n * (n : ℝ) ^ (-s)) :=
    AntitoneOn.summable_of_integrableOn_Ioi (f := fun x : ℝ => Real.log x * x ^ (-s)) hanti hint hnonneg
  rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  gcongr
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => Real.log x * x ^ (-s)) N hanti hint hnonneg
  rw [hval, logRpowPrim] at h
  simpa [add_assoc] using h

end LeanClassics.IdonealCover
