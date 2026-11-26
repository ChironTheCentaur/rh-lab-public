import NicolasRH.Statement
import NicolasRH.Analytic
import NicolasRH.Finite

/-!
# Nicolas's criterion, the RH direction: `RiemannHypothesis → NicolasStatement`

`nicolasStatement_of_riemannHypothesis`: under RH, `N_k/φ(N_k) > e^γ log log N_k` for every `k ≥ 1`,
where `N_k` is the product of the first `k` primes (Nicolas 1983, Théorème 2(a)).

By `nicolasStatement_iff` it suffices to show `f(x) < 1` for every `x ≥ 2`:
* `x ≥ e⁷`: `nicolasLogMertensOscillation_neg` (RH, through Robin1984's explicit tail bounds);
* `2 ≤ x < e⁷`: `⌊x⌋ ≤ 1096`, and `finite_check` (kernel-checked certificate), with `x < 3` by hand.

The converse (`NicolasStatement → RiemannHypothesis`) is **not** proved here.
-/

open Real Finset

noncomputable section

namespace NicolasRH

/-- Our `nicolasFunction` (copied from `LeanClassics.Nicolas`) is Robin1984's. -/
lemma nicolasFunction_eq_robin (x : ℝ) : nicolasFunction x = Robin1984.nicolasFunction x := by
  rw [nicolasFunction, Robin1984.nicolasFunction, Robin1984.nicolasMertensProduct,
    Chebyshev.mertensProduct, filter_Icc_eq_primesLE]

/-- `f(x) < 1` iff Nicolas's inequality holds at `⌊x⌋#`. -/
lemma nicolasFunction_lt_one_iff (x : ℝ) :
    nicolasFunction x < 1 ↔
      exp eulerMascheroniConstant * log (log (primorial ⌊x⌋₊)) <
        (primorial ⌊x⌋₊ : ℝ) / (primorial ⌊x⌋₊).totient := by
  rw [← nicolasIneq_iff, NicolasIneq, primorial_eq_primorialK]

lemma exp_seven_lt : exp 7 < 1097 := by
  have h := Real.exp_one_lt_d9
  have : (exp 1) ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := pow_le_pow_left₀ (exp_pos 1).le h.le 7
  rw [← Real.exp_nat_mul] at this
  norm_num at this ⊢; linarith

/-- **Nicolas (1983): the Riemann hypothesis implies `N_k/φ(N_k) > e^γ log log N_k` for all `k ≥ 1`.** -/
theorem nicolasStatement_of_riemannHypothesis (hRH : RiemannHypothesis) : NicolasStatement := by
  rw [nicolasStatement_iff]
  intro x hx
  rcases le_or_gt (exp 7) x with hbig | hsmall
  · -- the analytic range
    have hx3 : (3 : ℝ) ≤ x := le_trans (by linarith [exp_seven_ge]) hbig
    have hneg := nicolasLogMertensOscillation_neg hRH hbig
    rw [nicolasFunction_eq_robin]
    have hpos : 0 < Robin1984.nicolasFunction x := by
      unfold Robin1984.nicolasFunction
      have hθ := Robin1984.one_lt_chebyshevTheta_of_three_le hx3
      exact mul_pos (mul_pos (exp_pos _) (Real.log_pos hθ)) (Robin1984.nicolasMertensProduct_pos x)
    exact (Real.log_neg_iff hpos).mp hneg
  · -- the finite range
    rw [nicolasFunction_lt_one_iff]
    have hm2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hm : ⌊x⌋₊ ≤ 1096 := by
      have : x < 1097 := hsmall.trans exp_seven_lt
      have := Nat.floor_lt' (n := 1097) (by norm_num) |>.mpr (by exact_mod_cast this)
      omega
    rcases Nat.lt_or_ge ⌊x⌋₊ 3 with h3 | h3
    · obtain h2 : ⌊x⌋₊ = 2 := by omega
      rw [h2, primorial_two, Nat.totient_two]
      have hl2 : log (log ((2 : ℕ) : ℝ)) < 0 := by
        push_cast
        exact Real.log_neg (Real.log_pos (by norm_num))
          (by linarith [Real.log_two_lt_d9])
      have : exp eulerMascheroniConstant * log (log ((2 : ℕ) : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (exp_pos _) hl2
      norm_num at this ⊢
      linarith
    · exact finite_check h3 hm

end NicolasRH
