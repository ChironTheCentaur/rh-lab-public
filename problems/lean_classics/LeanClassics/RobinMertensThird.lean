import LeanClassics.RobinMertensExplicit
import LeanClassics.DHEvalCore

/-!
# Explicit Mertens third theorem, upper half (rung R2, session 3)

`LR n := ∑_{p ≤ n} log (p/(p−1))` (the log of `∏_{p ≤ n} p/(p−1)`). Main result:

* `logR_le`: `LR n ≤ log log n + 83/100` for every `n ≥ 1000`.

Proof. `Φ n := LR n − A n / log n − log log n + (2/5)/log n + 1/n` (`A n = ∑_{p ≤ n} log p / p`) is antitone on
`n ≥ 1000` (`phi_succ_le`: discrete partial summation; uses `A n ≤ log n + 2/5`, `sum_log_div_prime_le`, and
`1 − x/y ≤ log (y/x)`, `log (1 + 1/n) ≤ 1/n`), so `Φ n ≤ Φ 1000 ≤ −17/100` (`phi_thousand_le`, certified rational
arithmetic: `A 1000 ≥ 5.6095` and `LR 1000 ≤ 2.5138` summed over the primes `≤ 1000` with LeanCert's checked
`logPointComputable` enclosures, `decide +kernel`; `log log 1000 ≥ 1.9326`). Then `LR n ≤ Φ n + (log n + 2/5)/log n
+ log log n − (2/5)/log n`.

Prime test: trial division by `d ≤ 45` (`PT`, valid for `n < 2116`), the same pattern as Robin1984's
`robinPrimeTrial_iff`.
-/

open Real Finset LeanCert.Core LeanCert.Core.IntervalRat LeanClassics.DavenportHeilbronn.Eval

noncomputable section

namespace LeanClassics.RobinMertensThird

/-! ### Definitions -/

/-- `A n = ∑_{p ≤ n} log p / p`. -/
def A (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, log p / p

/-- `LR n = ∑_{p ≤ n} log (p / (p − 1))`. -/
def LR (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, log ((p : ℝ) / (p - 1))

/-- The partial-summation potential. -/
def Φ (n : ℕ) : ℝ := LR n - A n / log n - log (log n) + (2 / 5) / log n + 1 / n

/-! ### The monotonicity step -/

lemma core_ineq {a c x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : a ≤ x + c) :
    (a - c) * (1 / x - 1 / y) ≤ log y - log x := by
  have hy : 0 < y := hx.trans_le hxy
  have hd : 0 ≤ 1 / x - 1 / y := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hx hxy
  have h1 : (a - c) * (1 / x - 1 / y) ≤ x * (1 / x - 1 / y) :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have h2 : x * (1 / x - 1 / y) = 1 - x / y := by field_simp
  have h3 := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h3
  linarith

lemma A_succ (n : ℕ) :
    A (n + 1) = A n + if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold A
  rw [Nat.primesLE_succ]
  split_ifs
  · rw [sum_insert (Nat.notMem_primesLE n), add_comm]
  · simp

lemma LR_succ (n : ℕ) :
    LR (n + 1) = LR n + if (n + 1).Prime then log (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) - 1)) else 0 := by
  unfold LR
  rw [Nat.primesLE_succ]
  split_ifs
  · rw [sum_insert (Nat.notMem_primesLE n), add_comm]
  · simp

theorem phi_succ_le {n : ℕ} (hn : 1000 ≤ n) : Φ (n + 1) ≤ Φ n := by
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set x := log (n : ℝ) with hxdef
  set y := log ((n + 1 : ℕ) : ℝ) with hydef
  have hx : 0 < x := log_pos (by linarith)
  have hxy : x ≤ y := log_le_log hn0 (by push_cast; linarith)
  have hy : 0 < y := hx.trans_le hxy
  have hA : A n ≤ x + 2 / 5 := RobinMertensExplicit.sum_log_div_prime_le hn
  have hcore := core_ineq hx hxy hA
  have hlogx : 0 < log x := by
    apply log_pos
    have : log (1000 : ℝ) ≤ x := log_le_log (by norm_num) hnr
    have h2 : (1 : ℝ) < log 1000 := by
      rw [lt_log_iff_exp_lt (by norm_num)]
      linarith [exp_one_lt_d9]
    linarith
  have hll : log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) = log y - log x := rfl
  have hinv : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn0 (by push_cast; linarith)
  have hn1 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  unfold Φ
  rw [A_succ, LR_succ]
  split_ifs with hp
  · -- prime step
    have hg : log (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) - 1)) ≤ 1 / n := by
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) - 1) by
        rw [hn1, add_sub_cancel_right]; positivity)
      have : ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) - 1) - 1 = 1 / n := by
        rw [hn1, add_sub_cancel_right]; field_simp; ring
      linarith
    have hsplit : (A n + log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) / y =
        A n / y + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [← hydef]; field_simp
    rw [hsplit]
    have e1 : (A n - 2 / 5) * (1 / x - 1 / y) = A n / x - A n / y - (2 / 5) / x + (2 / 5) / y := by ring
    rw [← hydef, ← hxdef]
    linarith
  · have e1 : (A n - 2 / 5) * (1 / x - 1 / y) = A n / x - A n / y - (2 / 5) / x + (2 / 5) / y := by ring
    rw [← hydef, ← hxdef]
    simp only [add_zero]
    linarith

theorem phi_le_phi_thousand {n : ℕ} (hn : 1000 ≤ n) : Φ n ≤ Φ 1000 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (phi_succ_le hk).trans ih

/-! ### Certified numerics at `n = 1000` -/

/-- Trial division by `2 ≤ d ≤ 45`; equals primality for `n < 2116` (`PT_iff`). -/
def PT (n : ℕ) : Prop := 2 ≤ n ∧ ∀ d : Fin 46, 2 ≤ d.val → d.val * d.val ≤ n → ¬ d.val ∣ n

instance (n : ℕ) : Decidable (PT n) := inferInstanceAs (Decidable (_ ∧ _))

theorem PT_iff {n : ℕ} (hn : n < 2116) : PT n ↔ n.Prime := by
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h.1, fun d hd hds => ?_⟩
    have hs : Nat.sqrt n < 46 := Nat.sqrt_lt.mpr (by omega)
    exact h.2 ⟨d, lt_of_le_of_lt hds hs⟩ hd (Nat.le_sqrt.mp hds)
  · intro h
    exact ⟨h.two_le, fun d hd hsq => (Nat.prime_def_le_sqrt.mp h).2 d.val hd (Nat.le_sqrt.mpr hsq)⟩

/-- A rational lower bound for `log p / p`. -/
def aTerm (p : ℕ) : ℚ := (⌊(logN p).lo / p * 2 ^ 40⌋ : ℚ) / 2 ^ 40

/-- A rational upper bound for `log p − log (p − 1)`. -/
def rTerm (p : ℕ) : ℚ := (⌈((logN p).hi - (logN (p - 1)).lo) * 2 ^ 40⌉ : ℚ) / 2 ^ 40

def aSumN : ℕ → ℚ
  | 0 => 0
  | c + 1 => aSumN c + (if PT c then aTerm c else 0)

def rSumN : ℕ → ℚ
  | 0 => 0
  | c + 1 => rSumN c + (if PT c then rTerm c else 0)

lemma aTerm_le {p : ℕ} (hp : p.Prime) : (aTerm p : ℝ) ≤ log p / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h0 : aTerm p ≤ (logN p).lo / p := floor_div_le _ 40
  have h1 : (aTerm p : ℝ) ≤ (((logN p).lo / p : ℚ) : ℝ) := by exact_mod_cast h0
  have h2 := ((mem_def _ _).mp (mem_logN hp.one_lt.le)).1
  have h3 : (((logN p).lo / p : ℚ) : ℝ) = ((logN p).lo : ℝ) / p := by push_cast; rfl
  rw [h3] at h1
  exact h1.trans (div_le_div_of_nonneg_right h2 hp0.le)

lemma le_rTerm {p : ℕ} (hp : p.Prime) : log ((p : ℝ) / (p - 1)) ≤ (rTerm p : ℝ) := by
  have hp2 := hp.two_le
  have hp1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hhi := ((mem_def _ _).mp (mem_logN (n := p) (by omega))).2
  have hlo := ((mem_def _ _).mp (mem_logN (n := p - 1) (by omega))).1
  have h0 : (logN p).hi - (logN (p - 1)).lo ≤ rTerm p := le_ceil_div _ 40
  have h1 : ((((logN p).hi - (logN (p - 1)).lo : ℚ)) : ℝ) ≤ (rTerm p : ℝ) := by exact_mod_cast h0
  push_cast at h1
  rw [log_div hpr.ne' (by linarith), ← hcast]
  linarith

lemma aSumN_le (c : ℕ) (hc : c ≤ 2116) :
    (aSumN c : ℝ) ≤ ∑ i ∈ range c, if i.Prime then log i / i else 0 := by
  induction c with
  | zero => simp [aSumN]
  | succ c ih =>
    rw [aSumN, sum_range_succ]
    push_cast
    have ih' := ih (by omega)
    by_cases hp : c.Prime
    · have hpt : PT c := (PT_iff (by omega)).mpr hp
      simp only [hpt, ite_true, hp]
      linarith [aTerm_le hp]
    · have hpt : ¬ PT c := fun h => hp ((PT_iff (by omega)).mp h)
      simp only [hpt, ite_false, hp]
      push_cast
      linarith

lemma le_rSumN (c : ℕ) (hc : c ≤ 2116) :
    ∑ i ∈ range c, (if i.Prime then log ((i : ℝ) / (i - 1)) else 0) ≤ (rSumN c : ℝ) := by
  induction c with
  | zero => simp [rSumN]
  | succ c ih =>
    rw [rSumN, sum_range_succ]
    push_cast
    have ih' := ih (by omega)
    by_cases hp : c.Prime
    · have hpt : PT c := (PT_iff (by omega)).mpr hp
      simp only [hpt, ite_true, hp]
      linarith [le_rTerm hp]
    · have hpt : ¬ PT c := fun h => hp ((PT_iff (by omega)).mp h)
      simp only [hpt, ite_false, hp]
      push_cast
      linarith

lemma A_eq_range (n : ℕ) : A n = ∑ i ∈ range (n + 1), if i.Prime then log i / i else 0 := by
  rw [A, Nat.primesLE_eq_filter_range, sum_filter]

lemma LR_eq_range (n : ℕ) :
    LR n = ∑ i ∈ range (n + 1), if i.Prime then log ((i : ℝ) / (i - 1)) else 0 := by
  rw [LR, Nat.primesLE_eq_filter_range, sum_filter]

theorem aSum_cert : (56095 : ℚ) / 10000 ≤ aSumN 1001 := by decide +kernel

theorem rSum_cert : rSumN 1001 ≤ (25138 : ℚ) / 10000 := by decide +kernel

theorem A_thousand_ge : (56095 / 10000 : ℝ) ≤ A 1000 := by
  rw [A_eq_range]
  have h := aSumN_le 1001 (by norm_num)
  have hc : ((56095 / 10000 : ℚ) : ℝ) ≤ (aSumN 1001 : ℝ) := by exact_mod_cast aSum_cert
  push_cast at hc
  linarith

theorem LR_thousand_le : LR 1000 ≤ 25138 / 10000 := by
  rw [LR_eq_range]
  have h := le_rSumN 1001 (by norm_num)
  have hc : (rSumN 1001 : ℝ) ≤ ((25138 / 10000 : ℚ) : ℝ) := by exact_mod_cast rSum_cert
  push_cast at hc
  linarith

theorem log_thousand_bounds : (69077 / 10000 : ℝ) ≤ log 1000 ∧ log 1000 ≤ 69078 / 10000 := by
  have : log (1000 : ℝ) = 3 * (log 2 + log 5) := by
    rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [this]
  constructor <;> linarith [log_two_lt_d9, log_two_gt_d9, log_five_lt_d9, log_five_gt_d9]

theorem loglog_thousand_ge : (19326 / 10000 : ℝ) ≤ log (log 1000) := by
  have hq : (0 : ℚ) < 69077 / 10000 := by norm_num
  have hm := ((mem_def _ _).mp (mem_logPointComputable hq 20)).1
  have hc : (19326 / 10000 : ℚ) ≤ (logPointComputable (69077 / 10000) 20).lo := by decide +kernel
  have hc' : ((19326 / 10000 : ℚ) : ℝ) ≤ ((logPointComputable (69077 / 10000) 20).lo : ℝ) := by
    exact_mod_cast hc
  have hmono : log (((69077 / 10000 : ℚ) : ℝ)) ≤ log (log 1000) := by
    apply log_le_log (by norm_num)
    push_cast; exact log_thousand_bounds.1
  push_cast at hc' hm hmono ⊢
  linarith

theorem phi_thousand_le : Φ 1000 ≤ -17 / 100 := by
  have hA := A_thousand_ge
  have hR := LR_thousand_le
  obtain ⟨hL1, hL2⟩ := log_thousand_bounds
  have hLL := loglog_thousand_ge
  unfold Φ
  have hc : ((1000 : ℕ) : ℝ) = 1000 := by norm_num
  rw [hc]
  have hL0 : (0 : ℝ) < log 1000 := by linarith
  have hA0 : (0 : ℝ) ≤ A 1000 := by linarith
  have h1 : (56095 / 10000 : ℝ) / (69078 / 10000) ≤ A 1000 / log 1000 :=
    div_le_div₀ hA0 hA hL0 hL2
  have h2 : (2 / 5 : ℝ) / log 1000 ≤ (2 / 5) / (69077 / 10000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL1
  norm_num at h1 h2 ⊢
  linarith

/-! ### Main bound -/

/-- **Explicit Mertens third theorem (upper half)**: `∑_{p ≤ n} log (p/(p−1)) ≤ log log n + 0.83` for `n ≥ 1000`. -/
theorem logR_le {n : ℕ} (hn : 1000 ≤ n) : LR n ≤ log (log n) + 83 / 100 := by
  have hΦ := (phi_le_phi_thousand hn).trans phi_thousand_le
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < log (n : ℝ) := log_pos (by linarith)
  have hA : A n ≤ log n + 2 / 5 := RobinMertensExplicit.sum_log_div_prime_le hn
  have h1 : A n / log n ≤ (log n + 2 / 5) / log n := div_le_div_of_nonneg_right hA hx.le
  have h2 : (log n + 2 / 5) / log (n : ℝ) = 1 + (2 / 5) / log n := by field_simp
  have h3 : (0 : ℝ) ≤ 1 / n := by positivity
  unfold Φ at hΦ
  linarith

end LeanClassics.RobinMertensThird
