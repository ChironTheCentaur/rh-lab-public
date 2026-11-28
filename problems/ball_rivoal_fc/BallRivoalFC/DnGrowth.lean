import BallRivoalFC.PartialFrac
import LeanClassics.PNT
import Mathlib.NumberTheory.Chebyshev

/-!
# Rung R5a: growth of `d_n = lcm(1, …, n)`

Sprang, arXiv:1802.09410v1, §3 p. 10: "The prime number theorem guarantees `lim d_n^{1/n} = e`", used to make
`d_n^s r̂_n → 0` once `g_D(x_0(s), s) < e^{−s}`. What R6 consumes is an eventual bound `d_n ≤ C^n` for some fixed
`C < 4` (the threshold of `g_D = O(4^{−s})`; Mathlib's `Chebyshev.psi_le` gives only `C = 4·e^{o(1)}`, not enough).

* `dn_eq_lcmUpto`, `log_dn`: `d_n` is Mathlib's `Nat.lcmUpto n`, and `log d_n = ψ(n)`
  (`Chebyshev.psi_eq_log_lcmUpto`).
* `tendsto_psi_div`: `ψ(n)/n → 1` (from `LeanClassics.PNT.psi_isEquivalent : ψ ~ id`).
* `eventually_dn_le_exp`: for `ε > 0`, eventually `d_n ≤ e^{(1+ε) n}`.
* `eventually_dn_le_pow`: for `C > e`, eventually `d_n ≤ C^n` (the form R6 uses, e.g. `C = 3`).
* `tendsto_dn_root`: `d_n^{1/n} → e` (Sprang's printed statement).

No hypotheses beyond `ψ ~ x`, which `LeanClassics.PNT` proves (sorry-free, standard axioms; see `AxiomAudit.lean`).
-/

namespace BallRivoalFC

open Filter Topology

lemma dn_eq_lcmUpto (n : ℕ) : dn n = Nat.lcmUpto n := rfl

lemma dn_pos (n : ℕ) : 0 < dn n := Nat.lcmUpto_pos n

/-- `log d_n = ψ(n)`. -/
theorem log_dn (n : ℕ) : Real.log (dn n) = Chebyshev.psi n :=
  (Chebyshev.psi_eq_log_lcmUpto n).symm

/-- `d_n = e^{ψ(n)}`. -/
theorem dn_eq_exp_psi (n : ℕ) : (dn n : ℝ) = Real.exp (Chebyshev.psi n) := by
  rw [← log_dn, Real.exp_log (by exact_mod_cast dn_pos n)]

/-- `ψ(n)/n → 1` along the naturals. -/
theorem tendsto_psi_div : Tendsto (fun n : ℕ => Chebyshev.psi n / n) atTop (𝓝 1) := by
  have hz : ∀ᶠ n : ℕ in atTop, (id ∘ ((↑) : ℕ → ℝ)) n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp, id]; exact_mod_cast (by omega : n ≠ 0)
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp
    (LeanClassics.PNT.psi_isEquivalent.comp_tendsto tendsto_natCast_atTop_atTop)
  exact h

/-- **`d_n ≤ e^{(1+ε)n}` eventually.** -/
theorem eventually_dn_le_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (dn n : ℝ) ≤ Real.exp ((1 + ε) * n) := by
  have h := (tendsto_order.1 tendsto_psi_div).2 (1 + ε) (by linarith)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [dn_eq_exp_psi, Real.exp_le_exp]
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- **`d_n ≤ C^n` eventually, for every `C > e`.** -/
theorem eventually_dn_le_pow {C : ℝ} (hC : Real.exp 1 < C) :
    ∀ᶠ n : ℕ in atTop, (dn n : ℝ) ≤ C ^ n := by
  have hC0 : 0 < C := (Real.exp_pos 1).trans hC
  have hlog : 1 < Real.log C := by
    rwa [Real.lt_log_iff_exp_lt hC0]
  filter_upwards [eventually_dn_le_exp (sub_pos.2 hlog)] with n hn
  calc (dn n : ℝ) ≤ Real.exp ((1 + (Real.log C - 1)) * n) := hn
    _ = C ^ n := by
      rw [show (1 + (Real.log C - 1)) * (n : ℝ) = n * Real.log C by ring, Real.exp_nat_mul,
        Real.exp_log hC0]

/-- **`d_n^{1/n} → e`** (Sprang §3, "the prime number theorem guarantees …"). -/
theorem tendsto_dn_root : Tendsto (fun n : ℕ => (dn n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 (Real.exp 1)) := by
  have h := (Real.continuous_exp.tendsto 1).comp tendsto_psi_div
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos (by exact_mod_cast dn_pos n), log_dn]
  ring_nf

end BallRivoalFC
