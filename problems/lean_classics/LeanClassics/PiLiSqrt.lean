import LeanClassics.PiLiIngham
import LeanClassics.PiCriterion

/-!
# `π(x) − Li(x)` is not `O(√x / log x)` on either side

Rung 3a of Littlewood's theorem. Ingham's method of `PiLiIngham` already works at the scale
`√x / log x`: the prime side is normalised by `c_v = v e^{−v/2}`, so a one-sided bound
`π(n) ≤ Li(n) + K √n / log n` only changes the constant `C₀` of `PiLiPrime.prime_side_le`
(`prime_side_le_sqrt`). The mirrored argument (`prime_side_ge_sqrt`, `eventually_re_Zf_le_of_prime`,
`false_of_eventually_re_Zf_le`: the Fejér average at the point `v_D + 1/(2T)` is `≥ N(1, T/2)/(4πT) − C`)
handles the lower side. With `PiLiOmegaPM` for the case that RH fails:

* `primeCounting_sub_Li_sqrt_omega_pm`: for every `K`, `π(n) > Li(n) + K √n / log n` for infinitely many `n`
  and `π(n) < Li(n) − K √n / log n` for infinitely many `n` (unconditional);
* `psi_sub_sqrt_omega_pm`: for every `K`, `ψ(n) > n + K √n` and `ψ(n) < n − K √n`, each for infinitely many
  `n` (unconditional), by partial summation from the `π` statement.

So `limsup (π − Li)(x) log x / √x = +∞`, `liminf = −∞`, and the same for `(ψ(x) − x)/√x`. Littlewood's
rate `√x log log log x / log x` is not proved here.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiSqrt

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open ArithmeticFunction (vonMangoldt)

local notation "𝒵" => zetaZeroConfig.carrier

variable {δ v T : ℝ}

/-! ### The prime side at the scale `√x / log x` -/

lemma Li_sub_le {n : ℕ} {x : ℝ} (hn : (2 : ℝ) ≤ n) (hnx : (n : ℝ) ≤ x) (hxn : x - 1 < n) :
    Li x - Li n ≤ 2 := by
  have hc : ∀ c d : ℝ, 2 ≤ c → 2 ≤ d → IntervalIntegrable (fun t => 1 / Real.log t) volume c d :=
    fun c d hc hd => PiCriterion.intervalIntegrable_inv_log (by linarith) (by linarith)
  have e : Li x - Li n = ∫ t in (n : ℝ)..x, 1 / Real.log t := by
    rw [Li, Li, ← intervalIntegral.integral_add_adjacent_intervals (hc 2 n le_rfl hn)
      (hc n x hn (hn.trans hnx))]
    ring
  rw [e]
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc ∫ t in (n : ℝ)..x, 1 / Real.log t ≤ ∫ t in (n : ℝ)..x, (2 : ℝ) := by
        refine intervalIntegral.integral_mono_on hnx (hc n x hn (hn.trans hnx))
          intervalIntegrable_const fun t ht => ?_
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (hn.trans ht.1)
        rw [div_le_iff₀ (by linarith)]; linarith
    _ = 2 * (x - n) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 2 := by linarith

/-- `A − L ≤ 2D e^{(v+1)/2}/v + C` on `[e^v, e^{v+1}]` when `Π(n) ≤ Li(n) + a + D √n/log n`. -/
lemma A_sub_L_le_sqrt {D a : ℝ} {N : ℕ} (hD : 0 ≤ D)
    (hN : ∀ n : ℕ, N ≤ n → PiLiOmega.Pi n ≤ Li n + a + D * √(n : ℝ) / Real.log n)
    (hv : 2 ≤ v) (hvN : (N : ℝ) + 1 ≤ Real.exp v) {x : ℝ} (hx1 : Real.exp v ≤ x)
    (hx2 : x ≤ Real.exp (v + 1)) :
    A x - L x ≤ 2 * D * Real.exp ((v + 1) / 2) / v + (|L 2| + |a|) := by
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := (Real.exp_pos v).le.trans hx1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x - 1 < n := Nat.sub_one_lt_floor x
  have hNn : N ≤ n := Nat.le_floor (by linarith)
  have hev2 : (2 : ℝ) ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have hsq : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have hn2 : Real.exp (v / 2) ≤ n := by nlinarith
  have hn2' : (2 : ℝ) ≤ n := hev2.trans hn2
  have hlog : v / 2 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hn2
  have hsqrt : √(n : ℝ) ≤ Real.exp ((v + 1) / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hnx.trans hx2)
  have h1 := hN n hNn
  have h3 : D * √(n : ℝ) / Real.log n ≤ 2 * D * Real.exp ((v + 1) / 2) / v := by
    rw [mul_div_assoc, show 2 * D * Real.exp ((v + 1) / 2) / v =
      D * (Real.exp ((v + 1) / 2) / (v / 2)) by field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt (by linarith) hlog) hD
  have h4 := Li_mono hn2' hnx
  rw [A_eq, L_eq x (hn2'.trans hnx)]
  linarith [neg_abs_le (L 2), le_abs_self a]

/-- `A − L ≥ −(2D e^{(v+1)/2}/v + C)` on `[e^v, e^{v+1}]` when `Π(n) ≥ Li(n) − a − D √n/log n`. -/
lemma A_sub_L_ge_sqrt {D a : ℝ} {N : ℕ} (hD : 0 ≤ D)
    (hN : ∀ n : ℕ, N ≤ n → Li n - a - D * √(n : ℝ) / Real.log n ≤ PiLiOmega.Pi n)
    (hv : 2 ≤ v) (hvN : (N : ℝ) + 1 ≤ Real.exp v) {x : ℝ} (hx1 : Real.exp v ≤ x)
    (hx2 : x ≤ Real.exp (v + 1)) :
    -(2 * D * Real.exp ((v + 1) / 2) / v + (|L 2| + |a| + 2)) ≤ A x - L x := by
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := (Real.exp_pos v).le.trans hx1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x - 1 < n := Nat.sub_one_lt_floor x
  have hNn : N ≤ n := Nat.le_floor (by linarith)
  have hev2 : (2 : ℝ) ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have hsq : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have hn2 : Real.exp (v / 2) ≤ n := by nlinarith
  have hn2' : (2 : ℝ) ≤ n := hev2.trans hn2
  have hlog : v / 2 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hn2
  have hsqrt : √(n : ℝ) ≤ Real.exp ((v + 1) / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hnx.trans hx2)
  have h1 := hN n hNn
  have h3 : D * √(n : ℝ) / Real.log n ≤ 2 * D * Real.exp ((v + 1) / 2) / v := by
    rw [mul_div_assoc, show 2 * D * Real.exp ((v + 1) / 2) / v =
      D * (Real.exp ((v + 1) / 2) / (v / 2)) by field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt (by linarith) hlog) hD
  have h4 := Li_sub_le hn2' hnx hxn
  rw [A_eq, L_eq x (hn2'.trans hnx)]
  linarith [le_abs_self (L 2), le_abs_self a]

/-- `P − M ≥ B` when `A − L ≥ B` on `[e^v, e^{v+1}]`. -/
lemma P_sub_M_ge (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {B : ℝ}
    (hB : ∀ x, Real.exp v ≤ x → x ≤ Real.exp (v + 1) → B ≤ A x - L x) :
    B ≤ (∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * A t)
      - ∫ x in (1 : ℝ)..Real.exp (v + 1), w δ v x * L x := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  have hwL : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun x => w δ v x * L x) volume a b :=
    fun a b ha hb => (continuousOn_w.mul continuous_L.continuousOn |>.mono
      fun x hx => (lt_min ha hb).trans_le hx.1 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hM : ∫ x in (1 : ℝ)..X, w δ v x * L x = ∫ x in (2 : ℝ)..X, w δ v x * L x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (hwL 1 2 one_pos two_pos)
      (hwL 2 X two_pos (by positivity))]
    have : ∫ x in (1 : ℝ)..2, w δ v x * L x = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := 2) (μ := volume)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      by_cases hw : w δ v x = 0
      · simp [hw]
      · have := (w_ne_zero hδ (by linarith [hx.1]) hw).1
        linarith [hx.2, Real.add_one_le_exp v]
    rw [this, zero_add]
  have hwA : IntervalIntegrable (fun x => w δ v x * A x) volume 2 X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX]
    unfold A
    exact integrableOn_mul_sum_Icc (𝕜 := ℝ) (fun k : ℕ => vonMangoldt k / Real.log k)
      (m := 0) (by norm_num) ((continuousOn_w.mono fun x hx => by
        simp only [mem_Ioi]; linarith [hx.1]).integrableOn_Icc)
  rw [hM, ← intervalIntegral.integral_of_le hX, ← intervalIntegral.integral_sub hwA
    (hwL 2 X two_pos (by positivity))]
  calc B = ∫ x in (2 : ℝ)..X, w δ v x * B := by
        rw [intervalIntegral.integral_mul_const, hXdef, integral_w hδ hδ1 hv, one_mul]
    _ ≤ ∫ x in (2 : ℝ)..X, w δ v x * A x - w δ v x * L x := by
        refine intervalIntegral.integral_mono_on hX
          ((intervalIntegrable_w two_pos (by positivity)).mul_const B)
          (hwA.sub (hwL 2 X two_pos (by positivity))) fun x hx => ?_
        rw [← mul_sub]
        by_cases hw : w δ v x = 0
        · simp [hw]
        · have hx0 : 0 < x := by linarith [hx.1]
          have h := w_ne_zero hδ hx0 hw
          exact mul_le_mul_of_nonneg_left
            (hB x h.1 (h.2.trans (Real.exp_le_exp.mpr (by linarith)))) (w_nonneg hδ hx0)

/-- **Prime side, upper.** If `π(n) ≤ Li(n) + K √n/log n` for all large `n` (`K ≥ 0`), then
`c_v (P − M) ≤ C₀` for every `δ ∈ (0, 1]` and every large `v`. -/
theorem prime_side_le_sqrt {K : ℝ} (hK : 0 ≤ K)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + K * √(n : ℝ) / Real.log n) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) ≤ C₀ := by
  obtain ⟨C, hC0, hC⟩ := Pi_sub_primeCounting_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and hπ)
  have hN' : ∀ n : ℕ, N ≤ n → PiLiOmega.Pi n ≤ Li n + 0 + (C + K) * √(n : ℝ) / Real.log n := by
    intro n hn
    obtain ⟨h1, h2⟩ := hN n hn
    rw [add_mul, add_div]; linarith
  refine ⟨2 * (C + K) * Real.exp (1 / 2) + |L 2|, max 2 (Real.log (N + 1)),
    le_max_left _ _, fun δ v hδ hδ1 hv => ?_⟩
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_eq_integral hδ hδ1 hv2, integral_exp_mul_φ hδ hδ1 hv2]
  have hPM := P_sub_M_le hδ hδ1 hv2 fun x hx1 hx2 =>
    A_sub_L_le_sqrt (by positivity) hN' hv2 hvN hx1 hx2
  simp only [abs_zero, add_zero] at hPM
  have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hvpos : 0 < v := by linarith
  calc cv v * _ ≤ cv v * (2 * (C + K) * Real.exp ((v + 1) / 2) / v + |L 2|) :=
        mul_le_mul_of_nonneg_left hPM (cv_nonneg hvpos.le)
    _ = 2 * (C + K) * Real.exp (1 / 2) + cv v * |L 2| := by
        rw [mul_add, ← e, cv]; field_simp
    _ ≤ 2 * (C + K) * Real.exp (1 / 2) + |L 2| := by
        have h1 := cv_le_one hvpos.le
        have h2 : 0 ≤ |L 2| := abs_nonneg _
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        linarith

/-- **Prime side, lower.** If `π(n) ≥ Li(n) − K √n/log n` for all large `n` (`K ≥ 0`), then
`c_v (P − M) ≥ −C₀` for every `δ ∈ (0, 1]` and every large `v`. (`Π ≥ π`, so the prime-power
terms only help here.) -/
theorem prime_side_ge_sqrt {K : ℝ} (hK : 0 ≤ K)
    (hπ : ∀ᶠ n : ℕ in atTop, Li n - K * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hπ
  have hN' : ∀ n : ℕ, N ≤ n → Li n - 0 - K * √(n : ℝ) / Real.log n ≤ PiLiOmega.Pi n := by
    intro n hn
    have := hN n hn
    have := PiLiOmegaPM.Pi_sub_primeCounting_nonneg n
    linarith
  refine ⟨2 * K * Real.exp (1 / 2) + (|L 2| + 2), max 2 (Real.log (N + 1)),
    le_max_left _ _, fun δ v hδ hδ1 hv => ?_⟩
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_eq_integral hδ hδ1 hv2, integral_exp_mul_φ hδ hδ1 hv2]
  have hPM := P_sub_M_ge hδ hδ1 hv2 fun x hx1 hx2 => A_sub_L_ge_sqrt hK hN' hv2 hvN hx1 hx2
  simp only [abs_zero, add_zero] at hPM
  have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hvpos : 0 < v := by linarith
  have h1 := mul_le_mul_of_nonneg_left hPM (cv_nonneg hvpos.le)
  have h2 : cv v * -(2 * K * Real.exp ((v + 1) / 2) / v + (|L 2| + 2)) =
      -(2 * K * Real.exp (1 / 2) + cv v * (|L 2| + 2)) := by
    rw [mul_neg, mul_add, ← e, cv]; field_simp
  have h3 := cv_le_one hvpos.le
  have h4 : 0 ≤ |L 2| + 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  rw [h2] at h1
  linarith

/-! ### The explicit formula: the two one-sided conclusions -/

/-- **The upper bound for `Re Z(v)`** in terms of the prime side and three error terms. -/
lemma re_Zf_le (hRH : RiemannHypothesis) {Cσ c C₀ : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v)
    (hP : -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
      - ∫ u, Real.exp u * φ δ v u)) :
    (Zf δ v).re ≤ C₀ + cv v * ‖paperFT (kv δ v) (I / 2)‖ + cv v * ‖Gv δ v‖ + εv Cσ c v * Z₂ := by
  have e := ef_eq hRH hδ hδ1 hv
  set H := paperFT (kv δ v) (I / 2)
  set M := ∫ u, Real.exp u * φ δ v u
  set P := ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
  set R := ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im
  have hZ : Zf δ v = (cv v : ℂ) * (H + (M : ℂ) - (P : ℂ) + Gv δ v) - R := by rw [e]; ring
  have hR : -(εv Cσ c v * Z₂) ≤ R.re := by
    linarith [Complex.abs_re_le_norm R, neg_abs_le R.re, norm_tsum_rterm_le hC hσC hc1 hc hδ hδ1 hv]
  have hcv : 0 ≤ cv v := by unfold cv; have : 0 ≤ v := by linarith
                            positivity
  have hH : H.re ≤ ‖H‖ := Complex.re_le_norm H
  have hG : (Gv δ v).re ≤ ‖Gv δ v‖ := Complex.re_le_norm _
  rw [hZ, Complex.sub_re, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  have h1 := mul_le_mul_of_nonneg_left hH hcv
  have h2 := mul_le_mul_of_nonneg_left hG hcv
  nlinarith

/-- **Under RH, a prime-side upper bound forces `Re Z(v) ≥ −B`** for all large `v`, with `B` independent
of `δ ∈ (0, 1]` (the proof of `PiLiEF.eventually_re_Zf_ge`, from the prime-side bound itself). -/
theorem eventually_re_Zf_ge_of_prime (hRH : RiemannHypothesis)
    (hPr : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) ≤ C₀) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B ≤ (Zf δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := hPr
  obtain ⟨Cσ, hC, hσ, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  refine ⟨C₀ + 1, fun δ hδ hδ1 => ?_⟩
  have hU : Tendsto (fun v => cv v * (Cσ * (v + 1)) +
      (‖paperFT (fRL δ) v‖ + 16 * Cd * L₁ * εv Cσ c v) + εv Cσ c v * Z₂) atTop (𝓝 0) := by
    have h1 := tendsto_cv_mul Cσ
    have h2 := (tendsto_paperFT_atTop (fRL δ)).norm
    have h3 := tendsto_εv Cσ c
    have := (h1.add (h2.add (h3.const_mul (16 * Cd * L₁)))).add (h3.mul_const Z₂)
    simpa using this
  filter_upwards [eventually_ge_atTop V₀, hU.eventually (ge_mem_nhds zero_lt_one)] with v hv hUv
  have hv2 : 2 ≤ v := hV₀.trans hv
  have h := re_Zf_ge hRH hC hσC hc1 hc hδ hδ1 hv2 (hP δ v hδ hδ1 hv)
  have hH := mul_le_mul_of_nonneg_left (norm_paperFT_kv_I_half_le hσ hδ hδ1 hv2)
    (show 0 ≤ cv v by unfold cv; have : 0 ≤ v := by linarith
                      positivity)
  have hΓ := cv_norm_Gv_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  linarith

/-- **Under RH, a prime-side lower bound forces `Re Z(v) ≤ B`** for all large `v`, with `B` independent
of `δ ∈ (0, 1]`. -/
theorem eventually_re_Zf_le_of_prime (hRH : RiemannHypothesis)
    (hPr : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      -C₀ ≤ cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u)) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, (Zf δ v).re ≤ B := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := hPr
  obtain ⟨Cσ, hC, hσ, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  refine ⟨C₀ + 1, fun δ hδ hδ1 => ?_⟩
  have hU : Tendsto (fun v => cv v * (Cσ * (v + 1)) +
      (‖paperFT (fRL δ) v‖ + 16 * Cd * L₁ * εv Cσ c v) + εv Cσ c v * Z₂) atTop (𝓝 0) := by
    have h1 := tendsto_cv_mul Cσ
    have h2 := (tendsto_paperFT_atTop (fRL δ)).norm
    have h3 := tendsto_εv Cσ c
    have := (h1.add (h2.add (h3.const_mul (16 * Cd * L₁)))).add (h3.mul_const Z₂)
    simpa using this
  filter_upwards [eventually_ge_atTop V₀, hU.eventually (ge_mem_nhds zero_lt_one)] with v hv hUv
  have hv2 : 2 ≤ v := hV₀.trans hv
  have h := re_Zf_le hRH hC hσC hc1 hc hδ hδ1 hv2 (hP δ v hδ hδ1 hv)
  have hH := mul_le_mul_of_nonneg_left (norm_paperFT_kv_I_half_le hσ hδ hδ1 hv2)
    (show 0 ≤ cv v by unfold cv; have : 0 ≤ v := by linarith
                      positivity)
  have hΓ := cv_norm_Gv_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  linarith

/-! ### The mirrored Ingham contradiction -/

/-- **Main-term sign, mirrored.** For `|γ| ≤ T`, `δ ≤ 1/(2T)` and `w = 1/(2T)`:
`Re(K̂(γ) e^{iγw} (1/2 − iγ)) ≥ γ²/(πT) − e^{1/2}/2`. -/
lemma re_Khat_mul_ge (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T))
    {γ : ℝ} (hγ : |γ| ≤ T) :
    γ ^ 2 / (π * T) - Real.exp (1 / 2) / 2 ≤
      (Khat δ γ * cexp (I * γ * ((1 / (2 * T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re := by
  rw [re_Khat_mul hδ hδ1]
  have hb : ∀ x, K δ x * (γ ^ 2 / (π * T)) - K δ x * (1 / 2) ≤
      K δ x * (Real.cos (γ * (x + 1 / (2 * T))) / 2 + γ * Real.sin (γ * (x + 1 / (2 * T)))) := by
    intro x
    by_cases hx : x ∈ Icc 0 δ
    · have hK := K_nonneg hδ x
      have hc : -(1 / 2) ≤ Real.cos (γ * (x + 1 / (2 * T))) / 2 := by
        linarith [Real.neg_one_le_cos (γ * (x + 1 / (2 * T)))]
      set a := x + 1 / (2 * T) with ha_def
      have ha : 1 / (2 * T) ≤ a := by linarith [hx.1]
      have ha' : a ≤ 1 / T := by
        have : 1 / (2 * T) + 1 / (2 * T) = 1 / T := by field_simp; ring
        linarith [hx.2]
      have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
      have hga : |γ| * a ≤ 1 := by
        calc |γ| * a ≤ T * (1 / T) := mul_le_mul hγ ha' hapos.le hT.le
          _ = 1 := by field_simp
      have hs : 2 / π * (|γ| * a) ≤ Real.sin (|γ| * a) :=
        Real.mul_le_sin (by positivity) (by linarith [Real.pi_gt_three])
      have hsin : γ * Real.sin (γ * a) = |γ| * Real.sin (|γ| * a) := by
        rcases le_or_gt 0 γ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, show -γ * a = -(γ * a) by ring, Real.sin_neg]; ring
      have hlow : γ ^ 2 / (π * T) ≤ |γ| * Real.sin (|γ| * a) := by
        have h1 : γ ^ 2 / (π * T) ≤ |γ| * (2 / π * (|γ| * a)) := by
          rw [div_le_iff₀ (by positivity)]
          have : |γ| * (2 / π * (|γ| * a)) * (π * T) = 2 * γ ^ 2 * (a * T) := by
            rw [← sq_abs γ]; field_simp
          rw [this]
          have : 1 / 2 ≤ a * T := by
            have := mul_le_mul_of_nonneg_right ha hT.le
            rwa [show 1 / (2 * T) * T = 1 / 2 by field_simp] at this
          nlinarith [sq_nonneg γ]
        exact h1.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg γ))
      rw [hsin]
      nlinarith
    · have h0 : K δ x = 0 := K_eq_zero hδ hx
      simp [h0]
  have hi1 : Integrable fun x =>
      K δ x * (Real.cos (γ * (x + 1 / (2 * T))) / 2 + γ * Real.sin (γ * (x + 1 / (2 * T)))) :=
    (contDiff_K.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      ((Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => K_support hδ hδ1 x
        (by simpa [KC] using hx)).mul_right)
  have hi2 : Integrable fun x => K δ x * (γ ^ 2 / (π * T)) - K δ x * (1 / 2) :=
    ((integrable_K hδ hδ1).mul_const _).sub ((integrable_K hδ hδ1).mul_const _)
  refine le_trans ?_ (integral_mono hi2 hi1 hb)
  rw [integral_sub ((integrable_K hδ hδ1).mul_const _) ((integrable_K hδ hδ1).mul_const _),
    integral_mul_const, integral_mul_const]
  have h1 := one_le_integral_K hδ hδ1
  have h2 := integral_K_le hδ hδ1
  have hg : 0 ≤ γ ^ 2 / (π * T) := by positivity
  nlinarith

/-- `Re ∫ W_T(y) Z(v₁ + y) dy ≤ B + B_δ ∫_{y < V₁ − v₁} W_T` when `Re Z(v) ≤ B` for `v ≥ V₁`. -/
lemma re_integral_le (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {B V₁ v₁ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ v, V₁ ≤ v → (Zf δ v).re ≤ B) :
    (∫ y, (W T y : ℂ) * Zf δ (v₁ + y)).re ≤
      B + Bδ δ * ∫ y, (Iio (V₁ - v₁)).indicator (W T) y := by
  have hc : Continuous fun y => Zf δ (v₁ + y) :=
    (continuous_Zf hδ hδ1).comp (continuous_const.add continuous_id)
  have hint : Integrable fun y => (W T y : ℂ) * Zf δ (v₁ + y) := by
    refine Integrable.mono' ((integrable_W hT).mul_const (Bδ δ))
      ((Complex.measurable_ofReal.comp measurable_W).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
    exact mul_le_mul_of_nonneg_left (norm_Zf_le hδ hδ1 _) (W_nonneg hT y)
  have hre : (∫ y, (W T y : ℂ) * Zf δ (v₁ + y)).re = ∫ y, W T y * (Zf δ (v₁ + y)).re := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1; ext y; rw [Complex.re_ofReal_mul]
  rw [hre]
  have hind : Integrable ((Iio (V₁ - v₁)).indicator (W T)) :=
    (integrable_W hT).indicator measurableSet_Iio
  have hintR : Integrable fun y => W T y * (Zf δ (v₁ + y)).re := by
    refine Integrable.mono' ((integrable_W hT).mul_const (Bδ δ))
      (measurable_W.aestronglyMeasurable.mul (Complex.continuous_re.comp hc).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_Zf_le hδ hδ1 _))
      (W_nonneg hT y)
  have hup : ∀ y, W T y * (Zf δ (v₁ + y)).re ≤
      B * W T y + Bδ δ * (Iio (V₁ - v₁)).indicator (W T) y := by
    intro y
    have hW := W_nonneg hT y
    have hZ : (Zf δ (v₁ + y)).re ≤ Bδ δ := by
      linarith [le_abs_self (Zf δ (v₁ + y)).re, Complex.abs_re_le_norm (Zf δ (v₁ + y)),
        norm_Zf_le hδ hδ1 (v₁ + y)]
    by_cases hy : y ∈ Iio (V₁ - v₁)
    · rw [indicator_of_mem hy]; nlinarith
    · rw [indicator_of_notMem hy]
      have := hB (v₁ + y) (by simp only [mem_Iio, not_lt] at hy; linarith)
      nlinarith
  calc ∫ y, W T y * (Zf δ (v₁ + y)).re
      ≤ ∫ y, (B * W T y + Bδ δ * (Iio (V₁ - v₁)).indicator (W T) y) :=
        integral_mono hintR (((integrable_W hT).const_mul _).add (hind.const_mul _)) hup
    _ = B + Bδ δ * ∫ y, (Iio (V₁ - v₁)).indicator (W T) y := by
        rw [integral_add ((integrable_W hT).const_mul _) (hind.const_mul _), integral_const_mul,
          integral_const_mul, integral_W hT]; ring

lemma re_term_ge (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) {γ vD η : ℝ}
    (hγ : |γ| ≤ T) (hγ0 : γ ≠ 0) (hal : ‖cexp (I * γ * vD) - 1‖ ≤ η) :
    (γ ^ 2 / (π * T) - Real.exp (1 / 2) / 2) / (1 / 4 + γ ^ 2) - η * (Real.exp (1 / 2) / |γ|) ≤
      (zterm δ (vD + 1 / (2 * T)) γ).re := by
  set Y := cexp (I * γ * ((1 / (2 * T) : ℝ) : ℂ)) * Khat δ γ / ((1 / 2 : ℂ) + I * γ) with hYdef
  have hz : zterm δ (vD + 1 / (2 * T)) γ = cexp (I * γ * vD) * Y := by
    simp only [zterm, hYdef]
    rw [show I * (γ : ℂ) * ((vD + 1 / (2 * T) : ℝ) : ℂ) = I * γ * vD + I * γ * ((1 / (2 * T) : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]
    ring
  have hq : (0 : ℝ) < 1 / 4 + γ ^ 2 := by positivity
  have hden : ((1 / 2 : ℂ) + I * γ) * ((1 / 2 : ℂ) - I * γ) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have key : ∀ w : ℝ, cexp (I * γ * (w : ℂ)) * Khat δ γ / ((1 / 2 : ℂ) + I * γ) =
      Khat δ γ * cexp (I * γ * (w : ℂ)) * ((1 / 2 : ℂ) - I * γ) / ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    intro w
    rw [← hden, mul_comm ((1 / 2 : ℂ) + I * γ), ← div_div,
      mul_div_assoc (Khat δ γ * cexp (I * γ * (w : ℂ))),
      div_self (sub_ne_zero.mpr fun h => by
        have := congrArg Complex.re h; simp at this)]
    ring
  have hY : Y = Khat δ γ * cexp (I * γ * ((1 / (2 * T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ) /
      ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    rw [hYdef]; exact key _
  have hYre : (γ ^ 2 / (π * T) - Real.exp (1 / 2) / 2) / (1 / 4 + γ ^ 2) ≤ Y.re := by
    rw [hY, Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (re_Khat_mul_ge hT hδ hδ1 hδT hγ) hq.le
  have hYn : ‖Y‖ ≤ Real.exp (1 / 2) / |γ| := by
    rw [hYdef, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul]
    exact div_le_div₀ (Real.exp_pos _).le (norm_Khat_le hδ hδ1 γ) (abs_pos.mpr hγ0)
      (abs_le_norm_half_add γ)
  have hη : 0 ≤ η := (norm_nonneg _).trans hal
  rw [hz, show cexp (I * γ * vD) * Y = Y + (cexp (I * γ * vD) - 1) * Y by ring, Complex.add_re]
  have h2 : -(η * (Real.exp (1 / 2) / |γ|)) ≤ ((cexp (I * γ * vD) - 1) * Y).re := by
    have h3 : ‖(cexp (I * γ * vD) - 1) * Y‖ ≤ η * (Real.exp (1 / 2) / |γ|) := by
      rw [norm_mul]; exact mul_le_mul hal hYn (norm_nonneg _) hη
    linarith [Complex.abs_re_le_norm ((cexp (I * γ * vD) - 1) * Y),
      neg_abs_le ((cexp (I * γ * vD) - 1) * Y).re]
  linarith

/-- **The aligned sum, mirrored.** If `|e^{iγ v_D} − 1| ≤ η` for every `|γ| < T`, then
`Re Σ_ρ m (1 − |γ|/T)₊ e^{iγ(v_D + 1/(2T))} K̂/(1/2 + iγ) ≥
 (Σ_{1 < γ ≤ T/2} m)/(4πT) − (e^{1/2}/2) Z₂ − η e^{1/2} Σ_{|γ|<T} m/|γ|`. -/
lemma re_sum_ge (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (S : Finset 𝒵)
    (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) {vD η : ℝ}
    (hal : ∀ ρ ∈ S, ‖cexp (I * (ρ : ℂ).im * vD) - 1‖ ≤ η) :
    (∑ ρ ∈ S.filter (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2),
        (zeroMult (ρ : ℂ) : ℝ)) / (4 * π * T)
      - Real.exp (1 / 2) / 2 * Z₂ - η * Real.exp (1 / 2) * ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ≤
    (∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) *
        zterm δ (vD + 1 / (2 * T)) (ρ : ℂ).im).re := by
  rw [tsum_eq_sum (s := S) (fun ρ hρ => by
    rw [tri_eq_zero hT (not_lt.mp ((hS ρ).not.mp hρ))]; simp), Complex.re_sum]
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  have hterm : ∀ ρ ∈ S,
      (if 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2 then (zeroMult (ρ : ℂ) : ℝ) / (4 * π * T) else 0)
        - e / 2 * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2)
        - η * e * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|) ≤
      ((zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) *
        zterm δ (vD + 1 / (2 * T)) (ρ : ℂ).im).re := by
    intro ρ hρ
    set γ := (ρ : ℂ).im
    set m := (zeroMult (ρ : ℂ) : ℝ)
    set t := tri T γ
    have hγT : |γ| < T := (hS ρ).mp hρ
    have hγ0 : γ ≠ 0 := LeanClassics.VonKoch.im_ne_zero ρ
    have hγa : 0 < |γ| := abs_pos.mpr hγ0
    have hγ2 : 0 < γ ^ 2 := by positivity
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := tri_nonneg _
    have ht1 : t ≤ 1 := tri_le_one hT _
    have hη : 0 ≤ η := (norm_nonneg _).trans (hal ρ hρ)
    have hz := re_term_ge hT hδ hδ1 hδT hγT.le hγ0 (hal ρ hρ)
    rw [show ((zeroMult (ρ : ℂ) : ℂ) * (t : ℂ)) = ((m * t : ℝ) : ℂ) by
      rw [Complex.ofReal_mul]; simp only [m, Complex.ofReal_natCast],
      Complex.re_ofReal_mul]
    have hmt : 0 ≤ m * t := mul_nonneg hm ht0
    have h1 := mul_le_mul_of_nonneg_left hz hmt
    have hq : 0 < 1 / 4 + γ ^ 2 := by positivity
    have ha : m * t * (e / 2 / (1 / 4 + γ ^ 2)) ≤ e / 2 * (m / γ ^ 2) := by
      have : t / (1 / 4 + γ ^ 2) ≤ 1 / γ ^ 2 :=
        div_le_div₀ zero_le_one ht1 hγ2 (by linarith)
      calc m * t * (e / 2 / (1 / 4 + γ ^ 2)) = e / 2 * m * (t / (1 / 4 + γ ^ 2)) := by ring
        _ ≤ e / 2 * m * (1 / γ ^ 2) := by gcongr
        _ = e / 2 * (m / γ ^ 2) := by ring
    have hb : m * t * (η * (e / |γ|)) ≤ η * e * (m / |γ|) := by
      have : m * t * (η * (e / |γ|)) = η * e * (m / |γ|) * t := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ht1
    have hc : (if 1 < γ ∧ γ ≤ T / 2 then m / (4 * π * T) else 0) ≤
        m * t * (γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2)) := by
      split_ifs with hγ
      · have ht2 : 1 / 2 ≤ t := by
          have htt : t = 1 - |γ| / T := tri_eq hT hγT.le
          rw [htt, abs_of_pos (by linarith [hγ.1])]
          have : γ / T ≤ 1 / 2 := by rw [div_le_iff₀ hT]; linarith [hγ.2]
          linarith
        have hw : 1 / 2 ≤ γ ^ 2 / (1 / 4 + γ ^ 2) := by
          rw [le_div_iff₀ hq]; nlinarith [hγ.1]
        have hπT : 0 < π * T := by positivity
        calc m / (4 * π * T) = m * (1 / 2) * (1 / 2) / (π * T) := by ring
          _ ≤ m * t * (γ ^ 2 / (1 / 4 + γ ^ 2)) / (π * T) := by gcongr
          _ = m * t * (γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2)) := by ring
      · have : 0 ≤ γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2) := by positivity
        positivity
    have hsplit : (γ ^ 2 / (π * T) - e / 2) / (1 / 4 + γ ^ 2) =
        γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2) - e / 2 / (1 / 4 + γ ^ 2) := by ring
    rw [hsplit] at h1
    nlinarith
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_div]
  have hZ : ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 ≤ Z₂ :=
    summable_m_div_sq.sum_le_tsum S fun ρ _ => by positivity
  have := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ e / 2)
  linarith

/-- **Ingham's contradiction, mirrored.** `Re Z(v) ≤ B` for all large `v`, with `B` independent of
`δ ∈ (0, 1]`, is impossible: at a Dirichlet-aligned point the Fejér average of `Z` is
`≥ N(1, T/2)/(4πT) − C`. -/
theorem false_of_eventually_re_Zf_le
    (hB₀ : ∃ B₀ : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, (Zf δ v).re ≤ B₀) : False := by
  obtain ⟨B₀, hB₀⟩ := hB₀
  obtain ⟨T, hT2, hN⟩ := exists_T (|B₀| + 2 + Real.exp (1 / 2) / 2 * Z₂)
  have hT : 0 < T := by linarith
  have hδ : 0 < 1 / (2 * T) := by positivity
  have hδ1 : 1 / (2 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨V₁, hV₁⟩ := eventually_atTop.mp (hB₀ (1 / (2 * T)) hδ hδ1)
  have hB : ∀ v, V₁ ≤ v → (Zf (1 / (2 * T)) v).re ≤ |B₀| := fun v hv =>
    (hV₁ v hv).trans (le_abs_self B₀)
  have hBδ0 := Bδ_nonneg (δ := 1 / (2 * T))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((tendsto_tail hT).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (Bδ (1 / (2 * T)) + 1) by positivity)))
  have hfin : {ρ : 𝒵 | |(ρ : ℂ).im| < T}.Finite := by
    refine ((zetaZeroConfig.finite_window (-T) T).preimage Subtype.val_injective.injOn).subset ?_
    intro ρ hρ
    have h := abs_lt.mp (show |(ρ : ℂ).im| < T from hρ)
    exact ⟨ρ.2, h.1, h.2.le⟩
  set S := hfin.toFinset
  have hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T := fun ρ => by
    rw [Set.Finite.mem_toFinset]; rfl
  set MS := ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|
  have hMS : 0 ≤ MS := Finset.sum_nonneg fun _ _ => by positivity
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  set Q : ℕ := ⌈2 * π * e * MS⌉₊ + 1 with hQdef
  have hQ : 0 < Q := Nat.succ_pos _
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hηMS : 2 * π / Q * e * MS ≤ 1 := by
    have hQr : 2 * π * e * MS < Q := by
      have := Nat.le_ceil (2 * π * e * MS)
      rw [hQdef]; push_cast; linarith
    rw [show 2 * π / Q * e * MS = (2 * π * e * MS) / Q by ring, div_le_one hQpos]
    exact hQr.le
  set V := |V₁| + |Y₀| + 2
  have hV : 0 < V := by positivity
  set α : Fin S.card → ℝ := fun j => ((S.equivFin.symm j : 𝒵) : ℂ).im * V / (2 * π)
  obtain ⟨d, hd1, -, hd⟩ := LeanClassics.ZetaNearReal.exists_simultaneous_approx α hQ
  have hal : ∀ ρ ∈ S, ‖cexp (I * (ρ : ℂ).im * (((d : ℝ) * V : ℝ) : ℂ)) - 1‖ ≤ 2 * π / Q := by
    intro ρ hρ
    have hj : α (S.equivFin ⟨ρ, hρ⟩) = (ρ : ℂ).im * V / (2 * π) := by
      simp only [α, Equiv.symm_apply_apply]
    have h := hd (S.equivFin ⟨ρ, hρ⟩)
    rw [hj] at h
    set n := round ((d : ℝ) * ((ρ : ℂ).im * V / (2 * π)))
    set ε := (d : ℝ) * ((ρ : ℂ).im * V / (2 * π)) - n with hεdef
    have hx : (ρ : ℂ).im * ((d : ℝ) * V) = 2 * π * ε + 2 * π * n := by
      rw [hεdef]; field_simp; ring
    have hc : I * (((ρ : ℂ).im : ℝ) : ℂ) * (((d : ℝ) * V : ℝ) : ℂ) =
        I * ((2 * π * ε : ℝ) : ℂ) + (n : ℂ) * (2 * π * I) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hx
      push_cast at this ⊢
      linear_combination I * this
    rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    calc 2 * π * |ε| ≤ 2 * π * (1 / Q) := by gcongr
      _ = 2 * π / Q := by ring
  have hv₁ : Y₀ ≤ ((d : ℝ) * V + 1 / (2 * T)) - V₁ := by
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : V ≤ (d : ℝ) * V := by nlinarith
    have h1T : 0 ≤ 1 / (2 * T) := hδ.le
    linarith [le_abs_self V₁, le_abs_self Y₀]
  have hup := re_integral_le hT hδ hδ1 (abs_nonneg B₀) hB (v₁ := (d : ℝ) * V + 1 / (2 * T))
  rw [integral_W_Z hT hδ hδ1] at hup
  have htail := hY₀ _ hv₁
  rw [neg_sub] at htail
  have hlow := re_sum_ge hT hδ hδ1 le_rfl S hS hal
  rw [← Ncount_eq_sum_filter S hS] at hlow
  have hτ0 : 0 ≤ ∫ y, (Iio (V₁ - ((d : ℝ) * V + 1 / (2 * T)))).indicator (W T) y :=
    integral_nonneg fun y => indicator_nonneg (fun y _ => W_nonneg hT y) y
  have hBτ : Bδ (1 / (2 * T)) * ∫ y, (Iio (V₁ - ((d : ℝ) * V + 1 / (2 * T)))).indicator (W T) y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htail
    nlinarith
  have hNT : |B₀| + 2 + e / 2 * Z₂ < (Zeta23.Ncount 1 (T / 2) : ℝ) / (4 * π * T) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hηMS' : 2 * π / Q * e * MS = 2 * π / Q * Real.exp (1 / 2) * MS := rfl
  linarith

/-! ### `π − Li` at the scale `√x / log x` -/

/-- **RH ⇒ `π(n) > Li(n) + K √n/log n` for infinitely many `n`, for every `K`.** -/
theorem frequently_Li_add_sqrt_lt_primeCounting_of_RH (hRH : RiemannHypothesis) (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + |K| * √(n : ℝ) / Real.log n := by
    filter_upwards [hcon, eventually_ge_atTop 2] with n h hn
    have hl : 0 ≤ √(n : ℝ) / Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
      positivity
    have : K * √(n : ℝ) / Real.log n ≤ |K| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hl
    linarith [not_lt.mp h]
  exact false_of_eventually_re_Zf_ge
    (eventually_re_Zf_ge_of_prime hRH (prime_side_le_sqrt (abs_nonneg K) hπ))

/-- **RH ⇒ `π(n) < Li(n) − K √n/log n` for infinitely many `n`, for every `K`.** -/
theorem frequently_primeCounting_lt_Li_sub_sqrt_of_RH (hRH : RiemannHypothesis) (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - K * √(n : ℝ) / Real.log n := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hπ : ∀ᶠ n : ℕ in atTop, Li n - |K| * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ) := by
    filter_upwards [hcon, eventually_ge_atTop 2] with n h hn
    have hl : 0 ≤ √(n : ℝ) / Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
      positivity
    have : K * √(n : ℝ) / Real.log n ≤ |K| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hl
    linarith [not_lt.mp h]
  exact false_of_eventually_re_Zf_le
    (eventually_re_Zf_le_of_prime hRH (prime_side_ge_sqrt (abs_nonneg K) hπ))

/-- `|K| √n / log n ≤ |K| n^θ` for `n ≥ 3` and `θ ≥ 1/2`. -/
lemma sqrt_div_log_le_rpow {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (hθ : 1 / 2 ≤ θ) (K : ℝ) :
    |K| * √(n : ℝ) / Real.log n ≤ |K| * (n : ℝ) ^ θ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs : √(n : ℝ) ≤ (n : ℝ) ^ θ := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 hθ
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- **`π(x) − Li(x)` is not `O(√x/log x)` on either side (unconditional).** For every `K`,
`π(n) > Li(n) + K √n/log n` for infinitely many `n` and `π(n) < Li(n) − K √n/log n` for infinitely
many `n`. If RH holds this is `frequently_Li_add_sqrt_lt_primeCounting_of_RH` and
`frequently_primeCounting_lt_Li_sub_sqrt_of_RH`; if it fails, `π − Li = Ω±(n^θ)` with `θ > 1/2`
(`PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH`). -/
theorem primeCounting_sub_Li_sqrt_omega_pm (K : ℝ) :
    (∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n) ∧
      (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - K * √(n : ℝ) / Real.log n) := by
  by_cases hRH : RiemannHypothesis
  · exact ⟨frequently_Li_add_sqrt_lt_primeCounting_of_RH hRH K,
      frequently_primeCounting_lt_Li_sub_sqrt_of_RH hRH K⟩
  obtain ⟨θ, hθ, h⟩ := LeanClassics.PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH hRH
  have hK : ∀ n : ℕ, 3 ≤ n → K * √(n : ℝ) / Real.log n ≤ |K| * (n : ℝ) ^ θ := fun n hn => by
    have hl : 0 ≤ √(n : ℝ) / Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
      positivity
    have : K * √(n : ℝ) / Real.log n ≤ |K| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hl
    exact this.trans (sqrt_div_log_le_rpow hn hθ.le K)
  refine ⟨((h |K|).1.and_eventually (eventually_ge_atTop 3)).mono fun n hn => ?_,
    ((h |K|).2.and_eventually (eventually_ge_atTop 3)).mono fun n hn => ?_⟩
  · linarith [hK n hn.2, hn.1]
  · linarith [hK n hn.2, hn.1]

/-- **`π(x) − Li(x) ≠ O(√x/log x)`.** -/
theorem primeCounting_sub_Li_not_isBigO :
    ¬ (fun n : ℕ => (Nat.primeCounting n : ℝ) - Li n) =O[atTop]
      fun n : ℕ => √(n : ℝ) / Real.log n := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  have hf := (primeCounting_sub_Li_sqrt_omega_pm (|c| + 1)).1
  refine (hf.and_eventually (hc.and (eventually_ge_atTop 2))).exists.elim fun n ⟨h1, h2, hn⟩ => ?_
  have hl : 0 ≤ √(n : ℝ) / Real.log n := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl] at h2
  have h3 : c * (√(n : ℝ) / Real.log n) ≤ |c| * (√(n : ℝ) / Real.log n) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hl
  have h4 : (|c| + 1) * √(n : ℝ) / Real.log n = |c| * (√(n : ℝ) / Real.log n) + √(n : ℝ) / Real.log n := by
    ring
  have hpos : 0 < √(n : ℝ) / Real.log n := by
    have h2n : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have := Real.log_pos h2n
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < n by linarith)
    positivity
  linarith [le_abs_self ((Nat.primeCounting n : ℝ) - Li n)]

end LeanClassics.PiLiSqrt
