import LeanClassics.CoprimeRootSum

/-!
# `c_q(n)` is multiplicative in `q`

Here `c q n = ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q)` (the file's own `c`).

`c_eq_mul_apply`: `c q n = (μ * g_n)(q)` for every `q` and `n`, where `*` is Dirichlet convolution
and `g_n(e) = e` if `e ∣ n`, `0` otherwise (the file's own `g`).

`c_mul_of_coprime`: if `gcd(q₁, q₂) = 1`, then `c (q₁ q₂) n = c q₁ n · c q₂ n`.

Proof. `CoprimeRootSum.sum_coprime_exp` gives `c q n = ∑_{e ∣ q} μ(q/e) g_n(e)`; `μ` and `g_n` are
multiplicative, hence so is `μ * g_n` (Mathlib's `IsMultiplicative.mul`).
-/

open Finset Complex ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.CoprimeRootSumMul

/-- `c q n = ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q)`. -/
def c (q n : ℕ) : ℂ := ∑ k ∈ range q with k.Coprime q, exp (2 * π * I * k * n / q)

/-- `g n e = e` if `e ∣ n`, `0` otherwise. -/
def g (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun e => if e ∣ n then (e : ℂ) else 0, by simp⟩

lemma g_apply (n e : ℕ) : g n e = if e ∣ n then (e : ℂ) else 0 := rfl

lemma isMultiplicative_g (n : ℕ) : (g n).IsMultiplicative := by
  refine ⟨by simp [g_apply], fun {a b} hab => ?_⟩
  rw [g_apply, g_apply, g_apply]
  by_cases ha : a ∣ n
  · by_cases hb : b ∣ n
    · rw [if_pos (hab.mul_dvd_of_dvd_of_dvd ha hb), if_pos ha, if_pos hb, Nat.cast_mul]
    · rw [if_neg (fun h => hb ((Dvd.intro_left a rfl).trans h)), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha ((Dvd.intro b rfl).trans h)), if_neg ha, zero_mul]

/-- `c q n = (μ * g_n)(q)`. -/
theorem c_eq_mul_apply (q n : ℕ) : c q n = ((μ : ArithmeticFunction ℂ) * g n) q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [c]
  rw [c, LeanClassics.CoprimeRootSum.sum_coprime_exp hq n, mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => (μ : ArithmeticFunction ℂ) a * g n b), sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [g_apply, intCoe_apply]
  split_ifs <;> simp

/-- `c (q₁ q₂) n = c q₁ n · c q₂ n` when `gcd(q₁, q₂) = 1`. -/
theorem c_mul_of_coprime {q₁ q₂ : ℕ} (h : q₁.Coprime q₂) (n : ℕ) :
    c (q₁ * q₂) n = c q₁ n * c q₂ n := by
  rw [c_eq_mul_apply, c_eq_mul_apply, c_eq_mul_apply]
  exact (isMultiplicative_moebius.intCast.mul (isMultiplicative_g n)).map_mul_of_coprime h

end LeanClassics.CoprimeRootSumMul
