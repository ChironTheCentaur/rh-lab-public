import DbnConverse.HeatFlowPerturb

/-
**Heat-flow rung D4c-4b: the perturbation sums against HB's `δ_j` (before the integral test).**

HB arXiv:2610.12803 (not refereed), main.tex sha256 143b57ba, main.tex:1033-1040 and 1112-1121. The
coefficients of `P_N − ζ` are split at `N₁`: for `n ≤ N₁` the bound `(e^{t⁺ log² n/4} − 1) n^{-u}`
(`finPart`); for `N₁ < n ≤ N` the heat gain `h_n n^{-Re s_B} ≤ n^{-u₈}`; for `n > N` the zeta tail
`n^{-Re s_B} ≤ n^{-u₈}`; the last two share one tail `Σ_{n>N₁} (log n)^k n^{-u₈}` (`tailPart`), so there
is no omitted zeta tail.

* `norm_term_iter`, `tc`, `finPart`, `tailPart`, `one_le_hw`, `rpow_neg_anti`;
* `A_le`: `Σ |pc_n| (log n)^k n^{-σ} ≤ finPart + tailPart` for every `k`;
* `perturb_delta`: the three bounds of `perturb_bounds` with `finPart + tailPart` in place of `A_j`.

No `sorry`. The heat-gain condition `t log n / 4 ≤ Re s_B − u₈` for `N₁ < n ≤ N(z₀)` is a hypothesis of
`A_le`/`perturb_delta`, discharged in D4c-5 from `Re s_B ≥ σ_p + tL/4` (`re_α_wOf_ge`) and
`N(z₀)² ≤ Q + t/16`. Still open: `tailPart ≤` HB's integral (D4c-4c), `R`, Lemma approx, assembly.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace DbnConverse.HeatFlow.Perturb

/-- `‖term (log^k · c) σ n‖ = |c n| (log n)^k n^{-σ}` for `n ≥ 1`, every `k`. -/
lemma norm_term_iter (c : ℕ → ℂ) (σ : ℝ) (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ‖term (logMul^[k] c) σ n‖ = ‖c n‖ * Real.log n ^ k * (n : ℝ) ^ (-σ) := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog : ‖Complex.log (n : ℂ)‖ = Real.log n := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), norm_real,
      Real.norm_of_nonneg hl]
  have hc : ∀ k, ‖(logMul^[k] c) n‖ = ‖c n‖ * Real.log n ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', logMul, norm_mul, hlog, ih]; ring
  have hp : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
  rw [term_of_ne_zero hn, norm_div, hc, hp, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- Indicator of `n > N₁`: the coefficients of HB's single integral tail (main.tex:1116-1119). -/
def tc (N1 : ℕ) (n : ℕ) : ℂ := if N1 < n then 1 else 0

/-- HB's finite part of `δ_j` (main.tex:1039): `(e^{t⁺ log² n/4} − 1)(log n)^j n^{-u}` for `n ≤ N₁`
(the `n = 1` term is `0`; HB starts at `n = 2`). -/
def finPart (tp u : ℝ) (N1 k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N1, (Real.exp (tp * Real.log n ^ 2 / 4) - 1) * Real.log n ^ k * (n : ℝ) ^ (-u)

lemma one_le_hw {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 1 ≤ hw t n :=
  Real.one_le_exp (by have := sq_nonneg (Real.log n); positivity)

lemma rpow_neg_anti {n : ℕ} (hn : n ≠ 0) {a b : ℝ} (hab : a ≤ b) : (n : ℝ) ^ (-b) ≤ (n : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by linarith)

/-- **`A_j ≤ δ_j` before the integral test** (HB main.tex:1112-1121). With cutoff `N ≥ N₁`,
`0 ≤ t ≤ t⁺`, `u, u₈ ≤ σ`, `u₈ > 1`, and the heat gain `t log n / 4 ≤ σ − u₈` for `N₁ < n ≤ N`:
`Σ |pc_n| (log n)^k n^{-σ} ≤ finPart + Σ_{n > N₁} (log n)^k n^{-u₈}`. -/
theorem A_le {t tp u u8 σ : ℝ} {N N1 : ℕ} (k : ℕ) (ht : 0 ≤ t) (htp : t ≤ tp) (hu : u ≤ σ)
    (hu8 : u8 ≤ σ) (h1 : 1 < u8) (hN : N1 ≤ N)
    (hgain : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ σ - u8) :
    ∑' n, ‖term (logMul^[k] (pc t N)) σ n‖ ≤
      finPart tp u N1 k + ∑' n, ‖term (logMul^[k] (tc N1)) u8 n‖ := by
  have absc : ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → abscissaOfAbsConv (logMul^[k] c) ≤ 1 := by
    intro c hc
    induction k with
    | zero =>
      apply LSeries.abscissaOfAbsConv_le_one_of_isBigO_one
      exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => by simpa using hc n)
    | succ k ih => rw [Function.iterate_succ_apply', LSeries.abscissaOfAbsConv_logMul]; exact ih
  have hpc1 : abscissaOfAbsConv (logMul^[k] (pc t N)) ≤ 1 := by
    clear hgain absc
    induction k with
    | zero => exact abscissa_pc_le t N
    | succ k ih => rw [Function.iterate_succ_apply', LSeries.abscissaOfAbsConv_logMul]; exact ih
  have htc1 : abscissaOfAbsConv (logMul^[k] (tc N1)) ≤ 1 :=
    absc _ fun n => by unfold tc; split_ifs <;> simp
  have sL : Summable fun n => ‖term (logMul^[k] (pc t N)) σ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (hpc1.trans_lt (by simp only [ofReal_re]; exact_mod_cast (h1.trans_le hu8))))
  have sT : Summable fun n => ‖term (logMul^[k] (tc N1)) u8 n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (htc1.trans_lt (by simp only [ofReal_re]; exact_mod_cast h1)))
  set fin : ℕ → ℝ := fun n => if 1 ≤ n ∧ n ≤ N1 then
    (Real.exp (tp * Real.log n ^ 2 / 4) - 1) * Real.log n ^ k * (n : ℝ) ^ (-u) else 0 with hfin
  have finsupp : ∀ n ∉ Finset.Icc 1 N1, fin n = 0 := by
    intro n hn; simp only [Finset.mem_Icc] at hn; simp [hfin, hn]
  have sF : Summable fin := summable_of_ne_finset_zero finsupp
  have hF : ∑' n, fin n = finPart tp u N1 k := by
    rw [tsum_eq_sum finsupp, finPart]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn; simp [hfin, hn]
  rw [← hF, ← Summable.tsum_add sF sT]
  refine Summable.tsum_le_tsum (fun n => ?_) sL (sF.add sT)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [hfin]
  have hn : n ≠ 0 := hn0.ne'
  rw [norm_term_iter _ _ _ hn, norm_term_iter _ _ _ hn]
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlk : 0 ≤ Real.log n ^ k := pow_nonneg hl k
  have hrp : ∀ a : ℝ, 0 ≤ (n : ℝ) ^ a := fun a => Real.rpow_nonneg (Nat.cast_nonneg n) a
  have hw1 := one_le_hw ht n
  by_cases h1n : n ≤ N1
  · -- finite part
    have hnN : n ≤ N := h1n.trans hN
    have hpc : ‖pc t N n‖ = hw t n - 1 := by
      simp only [pc, hnN, ite_true, norm_real, Real.norm_eq_abs]; exact abs_of_nonneg (by linarith)
    have htc : ‖tc N1 n‖ = 0 := by simp [tc, not_lt.mpr h1n]
    have hfn : fin n = (Real.exp (tp * Real.log n ^ 2 / 4) - 1) * Real.log n ^ k * (n : ℝ) ^ (-u) := by
      simp [hfin, h1n, Nat.one_le_iff_ne_zero.mpr hn]
    rw [hpc, htc, hfn, zero_mul, zero_mul, add_zero]
    have he : hw t n ≤ Real.exp (tp * Real.log n ^ 2 / 4) := by
      unfold hw; gcongr
    have hr := rpow_neg_anti hn hu
    have h0 : 0 ≤ hw t n - 1 := by linarith
    calc (hw t n - 1) * Real.log n ^ k * (n : ℝ) ^ (-σ)
        ≤ (Real.exp (tp * Real.log n ^ 2 / 4) - 1) * Real.log n ^ k * (n : ℝ) ^ (-σ) := by
          gcongr
      _ ≤ _ := by
          have h0' : 0 ≤ Real.exp (tp * Real.log n ^ 2 / 4) - 1 := by linarith
          exact mul_le_mul_of_nonneg_left hr (mul_nonneg h0' hlk)
  · have hfn : fin n = 0 := by simp [hfin, h1n]
    have htc : ‖tc N1 n‖ = 1 := by simp [tc, not_le.mp h1n]
    rw [hfn, htc, zero_add, one_mul]
    by_cases hnN : n ≤ N
    · -- heat-gain range N₁ < n ≤ N
      have hpc : ‖pc t N n‖ ≤ hw t n := by
        simp only [pc, hnN, ite_true, norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith)]; linarith
      have hg := hgain n (not_le.mp h1n) hnN
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have key : hw t n * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-u8) := by
        rw [Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos hnpos, hw, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hg hl]
      calc ‖pc t N n‖ * Real.log n ^ k * (n : ℝ) ^ (-σ)
          ≤ hw t n * Real.log n ^ k * (n : ℝ) ^ (-σ) := by gcongr
        _ = Real.log n ^ k * (hw t n * (n : ℝ) ^ (-σ)) := by ring
        _ ≤ Real.log n ^ k * (n : ℝ) ^ (-u8) := by gcongr
    · -- zeta tail n > N
      have hpc : ‖pc t N n‖ = 1 := by simp [pc, hnN]
      rw [hpc, one_mul]
      exact mul_le_mul_of_nonneg_left (rpow_neg_anti hn hu8) hlk

/-- `δ`-form of the HB tail sum: `Σ_{n > N₁} (log n)^k n^{-u₈}` (before the integral test). -/
def tailPart (u8 : ℝ) (N1 k : ℕ) : ℝ := ∑' n, ‖term (logMul^[k] (tc N1)) u8 n‖

/-- **`|P − ζ(s_B)|^{(j)}` against HB's `δ_j`, integral test still open** (main.tex:1112-1124):
with `d_k = finPart + tailPart`, `|P−ζ| ≤ d₀`, `|(P−ζ)'| ≤ c₁d₁`, `|(P−ζ)''| ≤ c₂d₂ + κd₁` at `z₀`. -/
theorem perturb_delta {t tp u u8 : ℝ} {N N1 : ℕ} {s : ℂ → ℂ} {z₀ : ℂ} {c1 c2 κ : ℝ}
    (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (ht : 0 ≤ t) (htp : t ≤ tp)
    (hu : u ≤ (s z₀).re) (hu8 : u8 ≤ (s z₀).re) (h1 : 1 < u8) (hN : N1 ≤ N)
    (hgain : ∀ n : ℕ, N1 < n → n ≤ N → t * Real.log n / 4 ≤ (s z₀).re - u8)
    (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) :
    ‖PN t N (s z₀) - riemannZeta (s z₀)‖ ≤ finPart tp u N1 0 + tailPart u8 N1 0 ∧
    ‖deriv (fun z => PN t N (s z) - riemannZeta (s z)) z₀‖ ≤
      c1 * (finPart tp u N1 1 + tailPart u8 N1 1) ∧
    ‖deriv (deriv fun z => PN t N (s z) - riemannZeta (s z)) z₀‖ ≤
      c2 * (finPart tp u N1 2 + tailPart u8 N1 2) + κ * (finPart tp u N1 1 + tailPart u8 N1 1) := by
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans hs1
  have hc2 : 0 ≤ c2 := (pow_nonneg (norm_nonneg _) 2).trans hs1sq
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hs2
  obtain ⟨b0, b1, b2⟩ := perturb_bounds (t := t) (N := N) hs (h1.trans_le hu8) le_rfl hs1 hs1sq hs2
  have a0 := A_le 0 ht htp hu hu8 h1 hN hgain
  have a1 := A_le 1 ht htp hu hu8 h1 hN hgain
  have a2 := A_le 2 ht htp hu hu8 h1 hN hgain
  simp only [Function.iterate_zero, id, Function.iterate_one] at a0 a1
  have a2' : ∑' n, ‖term (logMul (logMul (pc t N))) (s z₀).re n‖ ≤
      finPart tp u N1 2 + tailPart u8 N1 2 := a2
  refine ⟨b0.trans a0, b1.trans (mul_le_mul_of_nonneg_left a1 hc1), b2.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left a2' hc2) (mul_le_mul_of_nonneg_left a1 hκ)

end DbnConverse.HeatFlow.Perturb
