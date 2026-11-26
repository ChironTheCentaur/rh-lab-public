import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# `ψ(ζ) − Log ζ → 0` high in the upper half-plane

The one asymptotic fact about `Γ` that Dobner's saddle-point argument (arXiv:2005.05142, Lemma
`gapproxlemma`, there via Stirling) needs: for every `a`, the digamma function satisfies

  `‖ψ(ζ) − Log ζ‖ ≤ C / Im ζ`  for `Re ζ ≥ a`, `Im ζ ≥ 2`.

Proof: with `D = ψ − Log`, the recurrence `ψ(w+1) = ψ(w) + 1/w` gives
`D(w) − D(w+1) = Log(1 + 1/w) − 1/w = O(|w|^{−2})`; the series for `ψ` (PNT+'s `hasSum_digamma`)
gives `D(ζ + N) → 0`; telescoping gives `|D(ζ)| ≤ ∑_k 2/(k + Im ζ)² ≤ 4/Im ζ` on `Re ζ ≥ 0`.
Negative `a` reduces to `a = 0` by the recurrence.
-/

open Complex Filter Topology

namespace DbnConverse.Dobner

/-- `Log(w + r) = Log w + Log(1 + r/w)` for `Im w > 0`, `r ≥ 0`. -/
lemma log_add_real {w : ℂ} (hw : 0 < w.im) {r : ℝ} (hr : 0 ≤ r) :
    log (w + r) = log w + log (1 + r / w) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  rcases hr.lt_or_eq with hr | rfl
  swap
  · simp
  have hprod : w * (1 + r / w) = w + r := by field_simp
  have him : (1 + (r : ℂ) / w).im < 0 := by
    have : (1 + (r : ℂ) / w).im = -(r * w.im) / Complex.normSq w := by
      simp [Complex.div_im]; ring
    rw [this]
    exact div_neg_of_neg_of_pos (by nlinarith) (Complex.normSq_pos.mpr hw0)
  have hy0 : (1 + (r : ℂ) / w) ≠ 0 := fun h => by rw [h] at him; simp at him
  rw [← hprod, (log_mul_eq_add_log_iff hw0 hy0).mpr]
  have h1 : 0 ≤ arg w := arg_nonneg_iff.mpr hw.le
  have h2 : arg w ≤ Real.pi := arg_le_pi w
  have h3 : arg (1 + (r : ℂ) / w) < 0 := arg_neg_iff.mpr him
  constructor <;> linarith [neg_pi_lt_arg (1 + (r : ℂ) / w)]

/-- `ψ` and `Log` minus each other: `D(w) = ψ(w) − Log w`. -/
noncomputable def digammaDefect (w : ℂ) : ℂ := digamma w - log w

lemma not_mem_neg_nat {w : ℂ} (hw : w.im ≠ 0) : ∀ m : ℕ, w ≠ -(m : ℂ) := by
  intro m h; apply hw; rw [h]; simp

/-- One step of the recurrence: `D(w) − D(w+1) = Log(1 + 1/w) − 1/w`, so `‖·‖ ≤ ‖w‖⁻²` once `‖w‖ ≥ 2`. -/
lemma norm_defect_step {w : ℂ} (hw : 0 < w.im) (hw2 : 2 ≤ ‖w‖) :
    ‖digammaDefect w - digammaDefect (w + 1)‖ ≤ ‖w‖⁻¹ ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hrec := digamma_apply_add_one w (fun m h => not_mem_neg_nat hw.ne' m h)
  have hlog := log_add_real hw (r := 1) zero_le_one
  push_cast at hlog
  have e : digammaDefect w - digammaDefect (w + 1) = log (1 + w⁻¹) - w⁻¹ := by
    unfold digammaDefect; rw [hrec, hlog, one_div]; ring
  rw [e]
  have hu : ‖w⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h := norm_log_one_add_sub_self_le (z := w⁻¹) (by linarith)
  rw [norm_inv] at hu h
  have h1 : (1 - ‖w‖⁻¹)⁻¹ / 2 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖log (1 + w⁻¹) - w⁻¹‖ ≤ ‖w‖⁻¹ ^ 2 * (1 - ‖w‖⁻¹)⁻¹ / 2 := by simpa [norm_inv] using h
    _ = ‖w‖⁻¹ ^ 2 * ((1 - ‖w‖⁻¹)⁻¹ / 2) := by ring
    _ ≤ ‖w‖⁻¹ ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

/-- `∑_{k<N} (k + q)^{-2} ≤ 1/(q − 1)` for `q > 1`. -/
lemma sum_inv_sq_le {q : ℝ} (hq : 1 < q) (N : ℕ) :
    ∑ k ∈ Finset.range N, (((k : ℝ) + q) ^ 2)⁻¹ ≤ 1 / (q - 1) := by
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℝ) + q) ^ 2)⁻¹ ≤ 1 / (q - 1) - 1 / (N + q - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 0 < (n : ℝ) + q - 1 := by linarith
      have h2 : 0 < (n : ℝ) + q := by linarith
      have : (((n : ℝ) + q) ^ 2)⁻¹ ≤ 1 / ((n : ℝ) + q - 1) - 1 / (((n + 1 : ℕ) : ℝ) + q - 1) := by
        push_cast
        rw [show (n : ℝ) + 1 + q - 1 = n + q by ring, div_sub_div _ _ h1.ne' h2.ne']
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hpos : 0 ≤ 1 / ((N : ℝ) + q - 1) := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact div_nonneg zero_le_one (by linarith)
  linarith [key N]

/-- `ψ(ζ + N) − Log(ζ + N) → 0` as `N → ∞` (`Re ζ ≥ 0`). -/
lemma tendsto_defect_add_nat {ζ : ℂ} (hre : 0 ≤ ζ.re) (him : 0 < ζ.im) :
    Tendsto (fun N : ℕ => digammaDefect (ζ + N)) atTop (𝓝 0) := by
  -- three pieces: ψ(ζ+N) − ψ(N+1), (H_N − γ) − log N, log N − Log(ζ+N)
  have hpos : ∀ N : ℕ, 0 < (ζ + N).im := fun N => by simpa using him
  have hA : ∀ N : ℕ, 1 ≤ N → ‖digamma (ζ + N) - digamma ((N : ℂ) + 1)‖ ≤ ‖ζ - 1‖ / N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := hasSum_digamma (z := ζ + N) (not_mem_neg_nat (hpos N).ne')
    have h2 := hasSum_digamma (z := (N : ℂ) + 1) (by
      intro m h
      have := congrArg Complex.re h
      simp at this
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    have h3 := h1.sub h2
    have e : digamma (ζ + N) + Real.eulerMascheroniConstant -
        (digamma ((N : ℂ) + 1) + Real.eulerMascheroniConstant) =
        digamma (ζ + N) - digamma ((N : ℂ) + 1) := by ring
    rw [e] at h3
    -- majorant: ‖ζ − 1‖ (1/(n+N) − 1/(n+N+1)), summing to ‖ζ − 1‖/N
    set a : ℕ → ℝ := fun n => ‖ζ - 1‖ / ((n : ℝ) + N)
    have ha0 : Tendsto a atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => (n : ℝ) + N) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop this
    have hnn : ∀ n, 0 ≤ a n - a (n + 1) := by
      intro n
      simp only [a]; push_cast
      have : (0 : ℝ) < n + N := by positivity
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_left (norm_nonneg _) this (by linarith)
    have hsum : Summable fun n => a n - a (n + 1) := by
      refine summable_of_sum_range_le hnn (c := a 0) fun n => ?_
      rw [Finset.sum_range_sub']
      have : 0 ≤ a n := div_nonneg (norm_nonneg _) (by positivity)
      linarith
    have hS := hasSum_sub_succ_of_tendsto_zero ha0 hsum
    have ha00 : a 0 = ‖ζ - 1‖ / N := by simp [a]
    rw [ha00] at hS
    refine h3.norm_le_of_bounded hS fun n => ?_
    simp only [a]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd1 : 0 < (n : ℝ) + N := by positivity
    have hd2 : ‖(n : ℂ) + (ζ + N)‖ ≥ (n : ℝ) + N := by
      have : ((n : ℂ) + (ζ + N)).re = n + N + ζ.re := by simp; ring
      calc ‖(n : ℂ) + (ζ + N)‖ ≥ |((n : ℂ) + (ζ + N)).re| := abs_re_le_norm _
        _ ≥ ((n : ℂ) + (ζ + N)).re := le_abs_self _
        _ ≥ (n : ℝ) + N := by rw [this]; linarith
    have hne1 : (n : ℂ) + (ζ + N) ≠ 0 := fun h => by
      rw [h, norm_zero] at hd2; linarith
    have hne2 : (n : ℂ) + ((N : ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have eq : 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + (ζ + N)) -
        (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + ((N : ℂ) + 1))) =
        (ζ - 1) / (((n : ℂ) + (ζ + N)) * ((n : ℂ) + ((N : ℂ) + 1))) := by
      field_simp; ring
    rw [eq, norm_div, norm_mul]
    have hn2 : ‖(n : ℂ) + ((N : ℂ) + 1)‖ = (n : ℝ) + N + 1 := by
      rw [show (n : ℂ) + ((N : ℂ) + 1) = ((n + N + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [hn2]
    have : ((n + 1 : ℕ) : ℝ) + N = n + N + 1 := by push_cast; ring
    rw [this, div_sub_div _ _ hd1.ne' (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hz : 0 ≤ ‖ζ - 1‖ := norm_nonneg _
    have hR : (‖ζ - 1‖ * ((n : ℝ) + N + 1) - ((n : ℝ) + N) * ‖ζ - 1‖) *
        (‖(n : ℂ) + (ζ + N)‖ * ((n : ℝ) + N + 1)) =
        ‖ζ - 1‖ * (‖(n : ℂ) + (ζ + N)‖ * ((n : ℝ) + N + 1)) := by ring
    rw [hR]
    have : ((n : ℝ) + N) * ((n : ℝ) + N + 1) ≤ ‖(n : ℂ) + (ζ + N)‖ * ((n : ℝ) + N + 1) := by
      gcongr
    exact mul_le_mul_of_nonneg_left this hz
  have hA' : Tendsto (fun N : ℕ => digamma (ζ + N) - digamma ((N : ℂ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := ‖ζ - 1‖)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN using hA N hN
  -- harmonic − log → γ
  have hB : Tendsto (fun N : ℕ => digamma ((N : ℂ) + 1) - ((Real.log N : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := Real.tendsto_harmonic_sub_log
    have : Tendsto (fun N : ℕ => (((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant : ℝ) : ℂ))
        atTop (𝓝 ((0 : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      simpa using h.sub_const Real.eulerMascheroniConstant
    simp only [ofReal_zero] at this
    refine this.congr fun N => ?_
    rw [digamma_nat_add_one]; push_cast; ring
  -- log N − Log(ζ + N) → 0
  have hC : Tendsto (fun N : ℕ => ((Real.log N : ℝ) : ℂ) - log (ζ + N)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have hz : Tendsto (fun N : ℕ => 1 + ζ / N) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := ζ)).mul hinv
      have := (tendsto_const_nhds (x := (1 : ℂ))).add this
      simp only [mul_zero, add_zero] at this
      refine this.congr fun N => ?_
      push_cast; ring
    have hlog : Tendsto (fun N : ℕ => log (1 + ζ / N)) atTop (𝓝 0) := by
      have hc : ContinuousAt log 1 := continuousAt_clog (by simp)
      have := hc.tendsto.comp hz
      simpa [Function.comp_def] using this
    refine (hlog.neg.congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hne : 1 + ζ / N ≠ 0 := by
      intro h; have := congrArg Complex.re h
      simp [Complex.div_re] at this
      have : 0 ≤ ζ.re * N / (N * N) := by positivity
      linarith
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have e : ζ + N = ((N : ℝ) : ℂ) * (1 + ζ / N) := by
      push_cast; field_simp; ring
    rw [e, log_ofReal_mul hNpos hne]; ring
  have := (hA'.add hB).add hC
  simp only [add_zero] at this
  refine this.congr fun N => ?_
  unfold digammaDefect; ring

/-- **`‖ψ(ζ) − Log ζ‖ ≤ 4 / Im ζ`** for `Re ζ ≥ 0`, `Im ζ ≥ 2`. -/
theorem norm_digamma_sub_log_le {ζ : ℂ} (hre : 0 ≤ ζ.re) (him : 2 ≤ ζ.im) :
    ‖digamma ζ - log ζ‖ ≤ 4 / ζ.im := by
  set q := ζ.im
  have hq : 0 < q := by linarith
  have hstep : ∀ k : ℕ, ‖digammaDefect (ζ + k) - digammaDefect (ζ + k + 1)‖ ≤
      2 * (((k : ℝ) + q) ^ 2)⁻¹ := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hnorm : ((k : ℝ) + q) ^ 2 ≤ 2 * ‖ζ + k‖ ^ 2 := by
      have h1 : ‖ζ + k‖ ^ 2 = (ζ.re + k) ^ 2 + q ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [h1]
      have : (k : ℝ) ^ 2 ≤ (ζ.re + k) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((k : ℝ) - q)]
    have hbig : 2 ≤ ‖ζ + k‖ := by
      calc (2 : ℝ) ≤ q := him
        _ = |(ζ + k).im| := by simp [q, abs_of_pos hq]
        _ ≤ ‖ζ + k‖ := abs_im_le_norm _
    have h := norm_defect_step (w := ζ + k) (by simpa using hq) hbig
    refine h.trans ?_
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have hpos : 0 < ‖ζ + k‖ ^ 2 := by positivity
    rw [mul_inv_le_iff₀ hpos]; linarith
  have hbound : ∀ N : ℕ, ‖digammaDefect ζ‖ ≤ 2 / (q - 1) + ‖digammaDefect (ζ + N)‖ := by
    intro N
    have htel : digammaDefect ζ = ∑ k ∈ Finset.range N,
        (digammaDefect (ζ + k) - digammaDefect (ζ + k + 1)) + digammaDefect (ζ + N) := by
      have h := Finset.sum_range_sub' (fun k : ℕ => digammaDefect (ζ + k)) N
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h
      rw [h]; ring
    rw [htel]
    have hs : ‖∑ k ∈ Finset.range N, (digammaDefect (ζ + k) - digammaDefect (ζ + k + 1))‖ ≤
        2 / (q - 1) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => (by
        exact hstep k)).trans ?_
      rw [← Finset.mul_sum]
      have := sum_inv_sq_le (q := q) (by linarith) N
      calc 2 * ∑ k ∈ Finset.range N, (((k : ℝ) + q) ^ 2)⁻¹ ≤ 2 * (1 / (q - 1)) := by gcongr
        _ = 2 / (q - 1) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hlim := tendsto_defect_add_nat hre hq
  have h2 : ‖digammaDefect ζ‖ ≤ 2 / (q - 1) := by
    refine ge_of_tendsto ((hlim.norm.const_add (2 / (q - 1))).trans (by simp)) ?_
    exact Eventually.of_forall hbound
  have : 2 / (q - 1) ≤ 4 / q := by
    rw [div_le_div_iff₀ (by linarith) hq]; linarith
  exact (show ‖digamma ζ - log ζ‖ = ‖digammaDefect ζ‖ from rfl) ▸ h2.trans this

/-- **`ψ(ζ) − Log ζ = O(1/Im ζ)` on every right half-plane, high up.** -/
theorem exists_norm_digamma_sub_log_le (a : ℝ) :
    ∃ C Y : ℝ, 0 < C ∧ 0 < Y ∧ ∀ ζ : ℂ, a ≤ ζ.re → Y ≤ ζ.im → ‖digamma ζ - log ζ‖ ≤ C / ζ.im := by
  set m : ℕ := ⌈-a⌉₊
  have hm : -a ≤ m := Nat.le_ceil _
  refine ⟨4 + m + 3 / 2 * m, 2 + 2 * m, by positivity, by positivity, fun ζ hre him => ?_⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set q := ζ.im
  have hq : 2 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hζ0 : ζ ≠ 0 := fun h => by simp [q, h] at hqpos
  have hnorm : q ≤ ‖ζ‖ := (le_abs_self _).trans (abs_im_le_norm ζ)
  have hrec := digamma_apply_add_nat (not_mem_neg_nat hqpos.ne') m
  have hlog := log_add_real (w := ζ) hqpos (r := m) hm0
  have hmain := norm_digamma_sub_log_le (ζ := ζ + m) (by simp; linarith) (by simpa using hq)
  have e : digamma ζ - log ζ = (digamma (ζ + m) - log (ζ + (m : ℝ))) -
      ∑ k ∈ Finset.range m, (ζ + k)⁻¹ + log (1 + (m : ℝ) / ζ) := by
    rw [hrec, hlog]; ring
  have hsum : ‖∑ k ∈ Finset.range m, (ζ + k)⁻¹‖ ≤ m / q := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.range m, ‖(ζ + k)⁻¹‖ ≤ 1 / q := by
      intro k _
      rw [norm_inv, ← one_div]
      apply one_div_le_one_div_of_le hqpos
      calc q = |(ζ + k).im| := by simp [q, abs_of_pos hqpos]
        _ ≤ ‖ζ + k‖ := abs_im_le_norm _
    refine (Finset.sum_le_sum this).trans ?_
    simp [div_eq_mul_inv]
  have hu : ‖((m : ℝ) : ℂ) / ζ‖ ≤ m / q := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm0]
    exact div_le_div_of_nonneg_left hm0 hqpos hnorm
  have hu2 : ‖((m : ℝ) : ℂ) / ζ‖ ≤ 1 / 2 := by
    refine hu.trans ?_
    rw [div_le_iff₀ hqpos]; linarith
  have hlog1 := norm_log_one_add_half_le_self hu2
  rw [e]
  have hmain' : ‖digamma (ζ + m) - log (ζ + (m : ℝ))‖ ≤ 4 / q := by
    simpa using hmain
  calc ‖digamma (ζ + m) - log (ζ + (m : ℝ)) - ∑ k ∈ Finset.range m, (ζ + k)⁻¹ +
        log (1 + (m : ℝ) / ζ)‖
      ≤ ‖digamma (ζ + m) - log (ζ + (m : ℝ)) - ∑ k ∈ Finset.range m, (ζ + k)⁻¹‖ +
        ‖log (1 + (m : ℝ) / ζ)‖ := norm_add_le _ _
    _ ≤ ‖digamma (ζ + m) - log (ζ + (m : ℝ))‖ + ‖∑ k ∈ Finset.range m, (ζ + k)⁻¹‖ +
        ‖log (1 + (m : ℝ) / ζ)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 4 / q + m / q + 3 / 2 * (m / q) := by gcongr; exact hlog1.trans (by gcongr)
    _ = (4 + m + 3 / 2 * m) / q := by ring

end DbnConverse.Dobner
