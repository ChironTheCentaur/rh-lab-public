import Robin1984.NicolasLandau.NicolasLandauRobinBridge

/-!
# Washington–Yang, converse half: the odd inequality for `n ≥ c₀` implies RH

Source: L. C. Washington, A. Yang, *Analogues of the Robin–Lagarias criteria for the Riemann hypothesis*,
arXiv:2008.04787 (Int. J. Number Theory), Theorem 1.2 (= Theorem 3.6): "The Riemann hypothesis is equivalent to the
statement that σ(n)/(n log log n) < e^γ/2 for all odd n ≥ c_0 = 18565284664427130919514350125
= 3^4 · 5^3 · 7^2 · 11 · 13 ⋯ 67."

This file proves the direction **odd inequality ⇒ RH**, unconditionally (no RH, no hypothesis beyond the
inequality), in the slightly stronger form with `≤` in the hypothesis (the paper's proof of Theorem 3.6 also
assumes `≤`). The direction RH ⇒ odd inequality is NOT proved here.

`RiemannHypothesis` is Mathlib's. `σ` is `ArithmeticFunction.sigma 1`, `γ` is `Real.eulerMascheroniConstant`,
`log` is `Real.log`.

Proof (the paper's, with the Robin violators taken at `lcm(1..P)`): if RH fails, Robin1984's
`arbitrarilyLarge_lcmUpto_robinCounterexample_of_nicolasOmegaMinus` gives `P ≥ 125` with Robin's inequality false
at `L = lcm(1..P)`. Write `L = 2^k m`, `m` odd. Every prime power in `c₀` is at most `125`, so `c₀ ∣ m` and
`m ≥ c₀`. Then `σ(L) = σ(2^k) σ(m) < 2^{k+1} σ(m) ≤ 2^{k+1} (e^γ/2) m log log m ≤ e^γ L log log L`, a contradiction.
-/

open Real
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow sigma_pos)

noncomputable section

namespace WashingtonYang

/-- `c₀ = 3^4 · 5^3 · 7^2 · 11 · 13 ⋯ 67` (Washington–Yang, Theorem 1.2). -/
def c0 : ℕ := 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * ∏ p ∈ (Finset.Icc 11 67).filter Nat.Prime, p

/-- The decimal value printed in the paper. -/
theorem c0_eq : c0 = 18565284664427130919514350125 := by decide +kernel

theorem c0_odd : Odd c0 := by rw [c0_eq]; decide

/-- The Washington–Yang inequality at `n`: `σ(n) < (e^γ/2) n log log n`. -/
def OddIneq (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) < exp eulerMascheroniConstant / 2 * (n : ℝ) * log (log (n : ℝ))

/-- The non-strict form `σ(n) ≤ (e^γ/2) n log log n`. -/
def OddIneqWeak (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) ≤ exp eulerMascheroniConstant / 2 * (n : ℝ) * log (log (n : ℝ))

/-- Washington–Yang's statement: the inequality for every odd `n ≥ c₀`. -/
def Statement : Prop := ∀ n : ℕ, Odd n → c0 ≤ n → OddIneq n

/-- The non-strict statement. -/
def StatementWeak : Prop := ∀ n : ℕ, Odd n → c0 ≤ n → OddIneqWeak n

theorem statementWeak_of_statement (h : Statement) : StatementWeak :=
  fun n hn hc => (h n hn hc).le

theorem c0_dvd_lcmUpto_125 : c0 ∣ Nat.lcmUpto 125 := by decide +kernel

theorem lcmUpto_dvd_lcmUpto {P Q : ℕ} (h : P ≤ Q) : Nat.lcmUpto P ∣ Nat.lcmUpto Q := by
  unfold Nat.lcmUpto
  exact Finset.lcm_mono (Finset.Icc_subset_Icc_right h)

theorem sigma_two_pow_lt (k : ℕ) : sigma 1 (2 ^ k) < 2 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  exact Nat.geomSum_lt (le_refl 2) (fun i hi => Finset.mem_range.mp hi)

/-- If the odd part `m` of `L = 2^k m` satisfies the non-strict Washington–Yang inequality and `m ≥ c₀`, then
Robin's inequality holds at `L`. -/
theorem nativeRobin_of_oddPart {L k m : ℕ} (hL : L = 2 ^ k * m) (hm : Odd m) (hc : c0 ≤ m)
    (h : OddIneqWeak m) : Robin1984.Core.NativeRobinInequality L := by
  have hm0 : 0 < m := hm.pos
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  have hmul : sigma 1 L = sigma 1 (2 ^ k) * sigma 1 m := by
    rw [hL]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have h2 : (sigma 1 (2 ^ k) : ℝ) < 2 * 2 ^ k := by
    have := sigma_two_pow_lt k
    rw [pow_succ] at this
    exact_mod_cast (by omega : sigma 1 (2 ^ k) < 2 * 2 ^ k)
  have hB : (0 : ℝ) < sigma 1 m := by exact_mod_cast sigma_pos 1 m hm0.ne'
  have hc3 : (3 : ℝ) ≤ m := by
    have : 3 ≤ c0 := by rw [c0_eq]; norm_num
    exact_mod_cast le_trans this hc
  have hmL : (m : ℝ) ≤ L := by
    rw [hL]; push_cast
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hlogm : 1 < log (m : ℝ) := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos 1) (lt_of_lt_of_le (by linarith [exp_one_lt_d9]) hc3)
  have hloglog : log (log (m : ℝ)) ≤ log (log (L : ℝ)) :=
    log_le_log (by linarith) (log_le_log (by linarith) hmL)
  have hll0 : 0 < log (log (m : ℝ)) := log_pos hlogm
  have he : 0 < exp eulerMascheroniConstant := exp_pos _
  unfold Robin1984.Core.NativeRobinInequality Robin1984.Core.sigmaOneNat
  unfold OddIneqWeak at h
  rw [hmul]; push_cast
  have hLr : (L : ℝ) = 2 ^ k * m := by rw [hL]; push_cast; ring
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  calc (sigma 1 (2 ^ k) : ℝ) * sigma 1 m < 2 * 2 ^ k * sigma 1 m := by nlinarith
    _ ≤ 2 * 2 ^ k * (exp eulerMascheroniConstant / 2 * (m : ℝ) * log (log (m : ℝ))) := by gcongr
    _ = exp eulerMascheroniConstant * (2 ^ k * (m : ℝ)) * log (log (m : ℝ)) := by ring
    _ = exp eulerMascheroniConstant * (L : ℝ) * log (log (m : ℝ)) := by rw [hLr]
    _ ≤ exp eulerMascheroniConstant * (L : ℝ) * log (log (L : ℝ)) := by gcongr

/-- **Washington–Yang, Theorem 1.2, direction ⇐ (unconditional).** If `σ(n) ≤ (e^γ/2) n log log n` for every odd
`n ≥ c₀`, then the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_statementWeak (h : StatementWeak) : RiemannHypothesis := by
  by_contra hNotRH
  obtain ⟨b, _hb0, hbHalf, hJ⟩ := Robin1984.exists_nicolasJ_omegaMinus_of_not_riemannHypothesis hNotRH
  have hbOne : b < 1 := lt_trans hbHalf (by norm_num)
  obtain ⟨P, hP, _hCut, hNot⟩ :=
    Robin1984.arbitrarilyLarge_lcmUpto_robinCounterexample_of_nicolasOmegaMinus hbHalf
      (Robin1984.nicolasLogMertensOscillation_omegaMinus_of_J_proved_upper hbOne hJ) 125
  obtain ⟨k, m, hm, hL⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.lcmUpto_pos P).ne'
  have hdvd : c0 ∣ 2 ^ k * m := hL ▸ c0_dvd_lcmUpto_125.trans (lcmUpto_dvd_lcmUpto hP)
  have hcop : Nat.Coprime c0 (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr c0_odd)
  have hcm : c0 ∣ m := hcop.dvd_of_dvd_mul_left hdvd
  have hc : c0 ≤ m := Nat.le_of_dvd hm.pos hcm
  exact hNot (nativeRobin_of_oddPart hL hm hc (h m hm hc))

/-- The strict form, as stated in the paper. -/
theorem riemannHypothesis_of_statement (h : Statement) : RiemannHypothesis :=
  riemannHypothesis_of_statementWeak (statementWeak_of_statement h)

end WashingtonYang
