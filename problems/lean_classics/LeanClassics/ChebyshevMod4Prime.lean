import LeanClassics.ChebyshevMod4Basic

/-!
# The prime side of Ingham's method on `L(s, χ₄)`

Rung R1b of the mod-4 Chebyshev-bias ladder (`chebyshev-bias-mod4-2026-11-26/SCOPE.md`), file 1 of 3.

For the test function `k_v` of `PiLiTest` the prime side of the explicit formula for `L(s, χ₄)` is
`P_χ = Σ_k χ₄(k) Λ(k) φ(log k)`; unlike the `ζ` case there is no main term (`L(s, χ₄)` is entire). With the
weight `w ≥ 0` of `PiLiPrime` (support `[e^v, e^{v+δ}]`, `∫ w = 1`), Abel summation gives
(`sum_chi_eq_integral`)

  `P_χ = ∫_{(2, e^{v+1}]} w(t) · PiChi(⌊t⌋) dt`.

Since `|race n − PiChi n| ≤ C √n / log n` (`exists_abs_race_sub_PiChi_le`, R1a):

* `prime_side_chi_le`: if `race n ≤ K √n / log n` for all large `n`, then `c_v P_χ ≤ C₀`;
* `prime_side_chi_ge`: if `race n ≥ −K √n / log n` for all large `n`, then `c_v P_χ ≥ −C₀`;

with `C₀` independent of `δ ∈ (0, 1]` and of `v`. No hypothesis on zeros here.
-/

open MeasureTheory Set Filter Topology
open scoped Real ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.ChebyshevMod4

open LeanClassics.PiLiTest
open LeanClassics.PiLiPrime (w w_nonneg w_ne_zero continuousOn_w intervalIntegrable_w integral_w
  hasDerivAt_q_log two_le_exp cv_le_one cv_nonneg)
open ArithmeticFunction (vonMangoldt)

variable {δ v : ℝ}

/-- `Achi(t) = Σ_{k ≤ t} χ₄(k) Λ(k)/log k = PiChi(⌊t⌋)`. -/
def Achi (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c4 k * vonMangoldt k / Real.log k

lemma Achi_eq (t : ℝ) : Achi t = PiChi ⌊t⌋₊ := by
  rw [Achi, PiChi, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ← Finset.Icc_add_one_left_eq_Ioc]
  simp

/-- **Abel summation.** `P_χ = ∫_{(2, X]} w(t) Achi(t) dt`, `X = e^{v+1}`. -/
lemma sum_chi_eq_integral (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) =
      ∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * Achi t := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) X, deriv (fun x => q δ v (Real.log x)) t = -w δ v t :=
    fun t ht => (hasDerivAt_q_log hδ.ne' (by linarith [ht.1])).deriv
  have key := sum_mul_eq_sub_integral_mul₁ (𝕜 := ℝ) (fun k : ℕ => c4 k * vonMangoldt k / Real.log k)
    (f := fun x => q δ v (Real.log x)) (by simp) (by simp) X
    (fun t ht => (hasDerivAt_q_log hδ.ne' (by linarith [ht.1])).differentiableAt)
    (((continuousOn_w.mono fun x hx => by
        simp only [mem_Ioi]; linarith [hx.1]).neg.integrableOn_Icc).congr_fun
      (fun t ht => (hderiv t ht).symm) measurableSet_Icc)
  have hsum : ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) =
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, q δ v (Real.log k) * (c4 k * vonMangoldt k / Real.log k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp
    · have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
      rw [φ, σ_eq_inv (by linarith [Real.log_two_gt_d9])]
      ring
  rw [hsum, key, hXdef, Real.log_exp, q_eq_zero hδ (by linarith), zero_mul, zero_sub,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [hderiv t (Ioc_subset_Icc_self ht), Achi]
  ring

lemma intervalIntegrable_w_mul_Achi (hv : 2 ≤ v) :
    IntervalIntegrable (fun x => w δ v x * Achi x) volume 2 (Real.exp (v + 1)) := by
  have hX : (2 : ℝ) ≤ Real.exp (v + 1) := two_le_exp (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX]
  unfold Achi
  exact integrableOn_mul_sum_Icc (𝕜 := ℝ) (fun k : ℕ => c4 k * vonMangoldt k / Real.log k)
    (m := 0) (by norm_num) ((continuousOn_w.mono fun x hx => by
      simp only [mem_Ioi]; linarith [hx.1]).integrableOn_Icc)

/-- `P_χ` is a `w`-average of `Achi` over `[e^v, e^{v+1}]`: an upper bound for `Achi` there bounds `P_χ`. -/
lemma integral_w_Achi_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {B : ℝ}
    (hB : ∀ x, Real.exp v ≤ x → x ≤ Real.exp (v + 1) → Achi x ≤ B) :
    ∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * Achi t ≤ B := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  rw [← intervalIntegral.integral_of_le hX]
  calc ∫ x in (2 : ℝ)..X, w δ v x * Achi x
      ≤ ∫ x in (2 : ℝ)..X, w δ v x * B := by
        refine intervalIntegral.integral_mono_on hX (intervalIntegrable_w_mul_Achi hv)
          ((intervalIntegrable_w two_pos (by positivity)).mul_const B) fun x hx => ?_
        by_cases hw : w δ v x = 0
        · simp [hw]
        · have hx0 : 0 < x := by linarith [hx.1]
          have h := w_ne_zero hδ hx0 hw
          exact mul_le_mul_of_nonneg_left
            (hB x h.1 (h.2.trans (Real.exp_le_exp.mpr (by linarith)))) (w_nonneg hδ hx0)
    _ = B := by rw [intervalIntegral.integral_mul_const, hXdef, integral_w hδ hδ1 hv, one_mul]

/-- The lower-bound twin of `integral_w_Achi_le`. -/
lemma le_integral_w_Achi (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {B : ℝ}
    (hB : ∀ x, Real.exp v ≤ x → x ≤ Real.exp (v + 1) → B ≤ Achi x) :
    B ≤ ∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * Achi t := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  rw [← intervalIntegral.integral_of_le hX]
  calc B = ∫ x in (2 : ℝ)..X, w δ v x * B := by
        rw [intervalIntegral.integral_mul_const, hXdef, integral_w hδ hδ1 hv, one_mul]
    _ ≤ ∫ x in (2 : ℝ)..X, w δ v x * Achi x := by
        refine intervalIntegral.integral_mono_on hX
          ((intervalIntegrable_w two_pos (by positivity)).mul_const B)
          (intervalIntegrable_w_mul_Achi hv) fun x hx => ?_
        by_cases hw : w δ v x = 0
        · simp [hw]
        · have hx0 : 0 < x := by linarith [hx.1]
          have h := w_ne_zero hδ hx0 hw
          exact mul_le_mul_of_nonneg_left
            (hB x h.1 (h.2.trans (Real.exp_le_exp.mpr (by linarith)))) (w_nonneg hδ hx0)

/-! ### The scale `√n / log n` on `[e^v, e^{v+1}]` -/

/-- For `x ∈ [e^v, e^{v+1}]` and `n = ⌊x⌋`: `n ≥ e^{v/2} ≥ 2`, and `√n / log n ≤ 2 e^{(v+1)/2} / v`. -/
lemma scale_le (hv : 2 ≤ v) {x : ℝ} (hx1 : Real.exp v ≤ x) (hx2 : x ≤ Real.exp (v + 1)) :
    Real.exp (v / 2) ≤ (⌊x⌋₊ : ℝ) ∧ (2 : ℝ) ≤ ⌊x⌋₊ ∧
      √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ ≤ 2 * Real.exp ((v + 1) / 2) / v := by
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := (Real.exp_pos v).le.trans hx1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x - 1 < n := Nat.sub_one_lt_floor x
  have hev2 : (2 : ℝ) ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have hsq : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have hn2 : Real.exp (v / 2) ≤ n := by nlinarith
  have hn2' : (2 : ℝ) ≤ n := hev2.trans hn2
  have hlog : v / 2 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hn2
  have hsqrt : √(n : ℝ) ≤ Real.exp ((v + 1) / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hnx.trans hx2)
  refine ⟨hn2, hn2', ?_⟩
  rw [show 2 * Real.exp ((v + 1) / 2) / v = Real.exp ((v + 1) / 2) / (v / 2) by field_simp]
  exact div_le_div₀ (by positivity) hsqrt (by linarith) hlog

lemma cv_mul_scale (hv : 0 < v) (D : ℝ) :
    cv v * (D * (2 * Real.exp ((v + 1) / 2) / v)) = 2 * D * Real.exp (1 / 2) := by
  have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [← e, cv]; field_simp

/-! ### The two one-sided bounds -/

/-- **Prime side, upper.** If `race n ≤ K √n / log n` for all large `n`, then `c_v P_χ ≤ C₀` for every
`δ ∈ (0, 1]` and every large `v`. -/
theorem prime_side_chi_le {K : ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, race n ≤ K * √(n : ℝ) / Real.log n) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) ≤ C₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_race_sub_PiChi_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and hr)
  refine ⟨2 * (|K| + C) * Real.exp (1 / 2), max 2 (Real.log (N + 1)), le_max_left _ _,
    fun δ v hδ hδ1 hv => ?_⟩
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_chi_eq_integral hδ hδ1 hv2]
  have hP := integral_w_Achi_le hδ hδ1 hv2 (B := (|K| + C) * (2 * Real.exp ((v + 1) / 2) / v))
    fun x hx1 hx2 => by
      obtain ⟨-, hn2, hs⟩ := scale_le hv2 hx1 hx2
      have hNn : N ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
      obtain ⟨h1, h2⟩ := hN _ hNn
      have hl : 0 < Real.log ⌊x⌋₊ := Real.log_pos (by linarith)
      have hsc : 0 ≤ √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ := by positivity
      rw [Achi_eq]
      have e1 : K * √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ ≤ |K| * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hsc
      have e2 : C * √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ = C * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊) := by ring
      have e3 := abs_le.mp h1
      calc PiChi ⌊x⌋₊ ≤ race ⌊x⌋₊ + C * √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ := by linarith [e3.1]
        _ ≤ (|K| + C) * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊) := by rw [e2]; linarith
        _ ≤ (|K| + C) * (2 * Real.exp ((v + 1) / 2) / v) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
  have hvpos : 0 < v := by linarith
  calc cv v * _ ≤ cv v * ((|K| + C) * (2 * Real.exp ((v + 1) / 2) / v)) :=
        mul_le_mul_of_nonneg_left hP (cv_nonneg hvpos.le)
    _ = 2 * (|K| + C) * Real.exp (1 / 2) := cv_mul_scale hvpos _

/-- **Prime side, lower.** If `race n ≥ −K √n / log n` for all large `n`, then `c_v P_χ ≥ −C₀` for every
`δ ∈ (0, 1]` and every large `v`. -/
theorem prime_side_chi_ge {K : ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, -(K * √(n : ℝ) / Real.log n) ≤ race n) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      -C₀ ≤ cv v * ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, c4 k * vonMangoldt k * φ δ v (Real.log k) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_race_sub_PiChi_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and hr)
  refine ⟨2 * (|K| + C) * Real.exp (1 / 2), max 2 (Real.log (N + 1)), le_max_left _ _,
    fun δ v hδ hδ1 hv => ?_⟩
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_chi_eq_integral hδ hδ1 hv2]
  have hP := le_integral_w_Achi hδ hδ1 hv2 (B := -((|K| + C) * (2 * Real.exp ((v + 1) / 2) / v)))
    fun x hx1 hx2 => by
      obtain ⟨-, hn2, hs⟩ := scale_le hv2 hx1 hx2
      have hNn : N ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
      obtain ⟨h1, h2⟩ := hN _ hNn
      have hl : 0 < Real.log ⌊x⌋₊ := Real.log_pos (by linarith)
      have hsc : 0 ≤ √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ := by positivity
      rw [Achi_eq]
      have e1 : K * √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ ≤ |K| * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hsc
      have e2 : C * √(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ = C * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊) := by ring
      have e3 := abs_le.mp h1
      have h4 : -((|K| + C) * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊)) ≤ PiChi ⌊x⌋₊ := by
        rw [e2] at e3; linarith [e3.2]
      have h5 : (|K| + C) * (√(⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊) ≤
          (|K| + C) * (2 * Real.exp ((v + 1) / 2) / v) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      linarith
  have hvpos : 0 < v := by linarith
  have := mul_le_mul_of_nonneg_left hP (cv_nonneg hvpos.le)
  rw [mul_neg, cv_mul_scale hvpos] at this
  exact this

end LeanClassics.ChebyshevMod4
