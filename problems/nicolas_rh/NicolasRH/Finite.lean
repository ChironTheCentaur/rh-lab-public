import Robin1984.Analytic.PrimeProductBlocks
import PrimeNumberTheoremAnd.EulerMascheroniBounds
import Mathlib.NumberTheory.Primorial

/-!
# Nicolas's inequality at the primorials of every `m ≤ 1096`, by a kernel-checked certificate

`finite_check`: for `3 ≤ m ≤ 1096`, `e^γ log log m# < m#/φ(m#)`. With `nicolasIneq_iff` this is
`f(x) < 1` for `3 ≤ x < 1097`, the range below the analytic cut-off `e⁷ ≈ 1096.6`.

Certificate (`cond N F`, with `N = m#`, `F = φ(m#)`): put `A = ⌊10⁸ N/(178115 F)⌋`, so `A/1000 ≤ c`
where `c = N/(1.78115 F)`, and `M = ⌊(1 + A/(1000 n))ⁿ⌋` with `n = 1024`, so `M ≤ exp(A/1000)`.
The check is `N · 1000^M < 2718^M`, i.e. `N < 2.718^M < e^M`. Then `log N < M ≤ exp c`, so
`log log N < c`, and `e^γ < 1.78115` (from PNT+'s `γ ≤ 0.577216`) gives the inequality.
`run` walks `m` upward, multiplying in each prime (tested by Robin1984's `RobinPrimeTrial`, proved
equivalent to `Nat.Prime` below 100000) and checking `cond` at every `m`; `decide +kernel` evaluates it.
-/

open Real Finset

noncomputable section

namespace NicolasRH

/-- The certificate condition for one `m`: `N = m#`, `F = φ(m#)`. -/
def cond (N F : ℕ) : Bool :=
  let A := (N * 10 ^ 8) / (178115 * F)
  let M := (1024000 + A) ^ 1024 / 1024000 ^ 1024
  decide (N * 1000 ^ M < 2718 ^ M)

/-- Walk `m` upward from `m₀` for `fuel` steps, carrying `N = m#` and `F = φ(m#)`. -/
def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, m, N, F =>
    let p := decide (Robin1984.RobinPrimeTrial (m + 1))
    let N' := if p then N * (m + 1) else N
    let F' := if p then F * m else F
    cond N' F' && run fuel (m + 1) N' F'

/-- The certificate: every `m` with `3 ≤ m ≤ 1096` passes, starting from `2# = 2`, `φ(2) = 1`. -/
theorem run_ok : run 1094 2 2 1 = true := by decide +kernel

lemma primorial_succ' (m : ℕ) :
    primorial (m + 1) = if (m + 1).Prime then primorial m * (m + 1) else primorial m := by
  rw [primorial, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]; rfl
  · rfl

lemma totient_primorial_succ (m : ℕ) :
    (primorial (m + 1)).totient =
      if (m + 1).Prime then (primorial m).totient * m else (primorial m).totient := by
  rw [primorial_succ']
  split_ifs with h
  · have hcop : Nat.Coprime (primorial m) (m + 1) := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd h, h.dvd_primorial_iff]
      omega
    rw [Nat.totient_mul hcop, Nat.totient_prime h]
    rfl
  · rfl

/-- `e^γ < 1.78115`. -/
theorem exp_eulerMascheroniConstant_lt : exp eulerMascheroniConstant < 1.78115 := by
  have hm : exp eulerMascheroniConstant < exp (2309 / 4000) :=
    exp_lt_exp.mpr (by linarith [hγ_hi])
  have h := Real.exp_bound' (x := 2309 / 4000) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `(1 + a/n)ⁿ ≤ exp a` for `a ≥ 0`. -/
lemma one_add_div_pow_le_exp {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    (1 + a / n) ^ n ≤ exp a := by
  have h := Real.add_one_le_exp (a / n)
  calc (1 + a / n) ^ n ≤ (exp (a / n)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = exp a := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- Soundness of one certificate. -/
theorem cond_sound {N F : ℕ} (hN : 2 ≤ N) (hF : 0 < F) (h : cond N F = true) :
    exp eulerMascheroniConstant * log (log N) < (N : ℝ) / F := by
  simp only [cond, decide_eq_true_eq] at h
  have hA1' := Nat.div_mul_le_self (N * 10 ^ 8) (178115 * F)
  generalize (N * 10 ^ 8) / (178115 * F) = A at h hA1'
  have hM1' := Nat.div_mul_le_self ((1024000 + A) ^ 1024) (1024000 ^ 1024)
  generalize (1024000 + A) ^ 1024 / 1024000 ^ 1024 = M at h hM1'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  -- `A / 1000 ≤ N / (1.78115 F)`
  have hA1 : (A : ℝ) * (178115 * F) ≤ N * 10 ^ 8 := by exact_mod_cast hA1'
  -- `M ≤ exp (A / 1000)`
  have hM1 : (M : ℝ) * 1024000 ^ 1024 ≤ (1024000 + A) ^ 1024 := by exact_mod_cast hM1'
  have hM2 : (M : ℝ) ≤ exp ((A : ℝ) / 1000) := by
    have he := one_add_div_pow_le_exp (a := (A : ℝ) / 1000) (by positivity) 1024 (by norm_num)
    have : (1 + (A : ℝ) / 1000 / (1024 : ℕ)) ^ 1024 = ((1024000 + A) ^ 1024 : ℝ) / 1024000 ^ 1024 := by
      rw [← div_pow]; congr 1; push_cast; field_simp; ring
    rw [this] at he
    have hM3 : (M : ℝ) ≤ ((1024000 + A) ^ 1024 : ℝ) / 1024000 ^ 1024 := by
      rw [le_div_iff₀ (by positivity)]; exact hM1
    exact hM3.trans he
  -- `log N < M`
  have hlogN : log N < M := by
    have h' : (N : ℝ) * 1000 ^ M < 2718 ^ M := by exact_mod_cast h
    have h2718 : (2718 : ℝ) / 1000 < exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have hNlt : (N : ℝ) < exp M := by
      have : (N : ℝ) < (2718 / 1000) ^ M := by
        rw [div_pow, lt_div_iff₀ (by positivity)]; exact h'
      calc (N : ℝ) < (2718 / 1000) ^ M := this
        _ ≤ (exp 1) ^ M := pow_le_pow_left₀ (by norm_num) h2718.le M
        _ = exp M := by rw [← Real.exp_nat_mul, mul_one]
    exact (Real.log_lt_iff_lt_exp hNpos).mpr hNlt
  have hlogpos : 0 < log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLL : log (log N) < (A : ℝ) / 1000 :=
    (Real.log_lt_iff_lt_exp hlogpos).mpr (lt_of_lt_of_le hlogN hM2)
  have hc : (A : ℝ) / 1000 * 1.78115 ≤ N / F := by
    rw [le_div_iff₀ hFpos]
    have e : (A : ℝ) / 1000 * 1.78115 * F = (A * (178115 * F)) / 10 ^ 8 := by ring
    rw [e, div_le_iff₀ (by norm_num)]
    exact hA1
  have hE := exp_eulerMascheroniConstant_lt
  have hE0 := exp_pos eulerMascheroniConstant
  rcases le_or_gt (log (log N)) 0 with hneg | hpos
  · have : exp eulerMascheroniConstant * log (log N) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hE0.le hneg
    have : (0 : ℝ) < N / F := div_pos hNpos hFpos
    linarith
  · calc exp eulerMascheroniConstant * log (log N) < 1.78115 * log (log N) :=
          mul_lt_mul_of_pos_right hE hpos
      _ ≤ 1.78115 * ((A : ℝ) / 1000) := mul_le_mul_of_nonneg_left hLL.le (by norm_num)
      _ ≤ N / F := by linarith

/-- Soundness of the walk. -/
theorem run_sound : ∀ (fuel m : ℕ), 2 ≤ m → m + fuel ≤ 100000 →
    run fuel m (primorial m) (primorial m).totient = true →
      ∀ j, m < j → j ≤ m + fuel →
        exp eulerMascheroniConstant * log (log (primorial j)) <
          (primorial j : ℝ) / (primorial j).totient := by
  intro fuel
  induction fuel with
  | zero => intro m _ _ _ j h1 h2; omega
  | succ fuel ih =>
    intro m hm hbound h j h1 h2
    have hp : decide (Robin1984.RobinPrimeTrial (m + 1)) = decide (m + 1).Prime :=
      decide_eq_decide.mpr (Robin1984.robinPrimeTrial_iff (by omega))
    simp only [run, hp, decide_eq_true_eq, ← primorial_succ', ← totient_primorial_succ,
      Bool.and_eq_true] at h
    rcases Nat.lt_or_ge (m + 1) j with hj | hj
    · exact ih (m + 1) (by omega) (by omega) h.2 j hj (by omega)
    · obtain rfl : j = m + 1 := by omega
      exact cond_sound (le_trans (by omega) le_primorial_self)
        (Nat.totient_pos.mpr (primorial_pos _)) h.1

/-- **Finite range**: Nicolas's inequality at `m#` for `3 ≤ m ≤ 1096`. -/
theorem finite_check {m : ℕ} (h3 : 3 ≤ m) (h : m ≤ 1096) :
    exp eulerMascheroniConstant * log (log (primorial m)) <
      (primorial m : ℝ) / (primorial m).totient :=
  run_sound 1094 2 le_rfl (by norm_num) (by rw [primorial_two, Nat.totient_two]; exact run_ok) m (by omega) (by omega)

end NicolasRH
