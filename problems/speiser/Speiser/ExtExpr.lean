/-
The exterior bound `Re L(k + i τ) ≤ P_k(τ)` as a LeanCert expression, `var 0 = k`, `var 1 = τ`.
-/
import Speiser.Exprs

open LeanCert LeanCert.Core Complex

namespace Speiser.E

/-- `n^{-k} cos(τ log n - 2π m)` with an integer shift `m = ms n` (any choice is sound; a good one
keeps the cosine argument in `[-π, π]` so its Taylor enclosure is tight). -/
def fE (k : ℕ) (ms : ℕ → ℤ) (n : ℕ) : Expr :=
  .mul (c (1 / (n : ℚ) ^ k))
    (.cos (.add (.mul (.var 1) (.log (c n))) (.mul (c (-2 * ms n)) (.namedConst .pi))))

theorem cos_shift (x : ℝ) (m : ℤ) : Real.cos (x + ((-2 * m : ℤ) : ℚ) * Real.pi) = Real.cos x := by
  have : x + ((-2 * m : ℤ) : ℚ) * Real.pi = x + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [this, Real.cos_add_int_mul_two_pi]

/-- `Σ_{n ≤ 30} Λ(n) n^{-k} cos(τ log n)`, grouped by prime as in `sum_range_31_vonMangoldt`. -/
def vmE (k : ℕ) (ms : ℕ → ℤ) : Expr :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add
    (.mul (.log (c 2)) (.add (.add (.add (fE k ms 2) (fE k ms 4)) (fE k ms 8)) (fE k ms 16)))
    (.mul (.log (c 3)) (.add (.add (fE k ms 3) (fE k ms 9)) (fE k ms 27))))
    (.mul (.log (c 5)) (.add (fE k ms 5) (fE k ms 25))))
    (.mul (.log (c 7)) (fE k ms 7)))
    (.mul (.log (c 11)) (fE k ms 11)))
    (.mul (.log (c 13)) (fE k ms 13)))
    (.mul (.log (c 17)) (fE k ms 17)))
    (.mul (.log (c 19)) (fE k ms 19)))
    (.mul (.log (c 23)) (fE k ms 23)))
    (.mul (.log (c 29)) (fE k ms 29))

/-- `tailT 31 / 31^(k-3)`. -/
def tailE (k : ℕ) : Expr :=
  .mul (c (1 / 31 ^ (k - 3)))
    (.add (dv (sub (.log (c 31)) (c 1)) (c (2 * 30 ^ 2))) (c (1 / (31 * 30))))

/-- The exterior majorant of `Re L(k + i τ)`. -/
def exprP (k : ℕ) (ms : ℕ → ℤ) : Expr := .add (.add (.add (.neg (vmE k ms)) (tailE k)) exprA) exprEps

theorem re_L_le_exprP (k : ℕ) (hk : 3 ≤ k) (ms : ℕ → ℤ) (τ : ℝ) :
    (L ((k : ℂ) + τ * I)).re ≤ Expr.eval (env2 k τ) (exprP k ms) := by
  set s : ℂ := (k : ℂ) + τ * I with hs
  have hre : s.re = k := by simp [hs]
  have him : s.im = τ := by simp [hs]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 < s.re := by rw [hre]; linarith
  have hL := L_eq_of_one_lt_re h1
  have hz := re_logDeriv_zeta_le k hk τ 30
  have ht := tail_le k hk 31 (by norm_num)
  have hG := abs_re_Gf_sub_Aval_le s (by rw [hre]; linarith)
  rw [hre, him] at hG
  have hG' := (abs_le.mp hG).2
  have e : ∑ n ∈ Finset.range (30 + 1), ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) ^ k) *
      Real.cos (τ * Real.log n) = ∑ n ∈ Finset.range 31, ArithmeticFunction.vonMangoldt n *
      (fun n : ℕ => 1 / (n : ℝ) ^ k * Real.cos (τ * Real.log n)) n := by
    simp only [mul_assoc]
  rw [e, sum_range_31_vonMangoldt] at hz
  simp only [show (30 : ℕ) + 1 = 31 from rfl] at hz
  have hP : Expr.eval (env2 k τ) (exprP k ms) =
      -(Real.log 2 * (1 / (2 : ℝ) ^ k * Real.cos (τ * Real.log 2) +
            1 / (4 : ℝ) ^ k * Real.cos (τ * Real.log 4) +
            1 / (8 : ℝ) ^ k * Real.cos (τ * Real.log 8) +
            1 / (16 : ℝ) ^ k * Real.cos (τ * Real.log 16)) +
          Real.log 3 * (1 / (3 : ℝ) ^ k * Real.cos (τ * Real.log 3) +
            1 / (9 : ℝ) ^ k * Real.cos (τ * Real.log 9) +
            1 / (27 : ℝ) ^ k * Real.cos (τ * Real.log 27)) +
          Real.log 5 * (1 / (5 : ℝ) ^ k * Real.cos (τ * Real.log 5) +
            1 / (25 : ℝ) ^ k * Real.cos (τ * Real.log 25)) +
          Real.log 7 * (1 / (7 : ℝ) ^ k * Real.cos (τ * Real.log 7)) +
          Real.log 11 * (1 / (11 : ℝ) ^ k * Real.cos (τ * Real.log 11)) +
          Real.log 13 * (1 / (13 : ℝ) ^ k * Real.cos (τ * Real.log 13)) +
          Real.log 17 * (1 / (17 : ℝ) ^ k * Real.cos (τ * Real.log 17)) +
          Real.log 19 * (1 / (19 : ℝ) ^ k * Real.cos (τ * Real.log 19)) +
          Real.log 23 * (1 / (23 : ℝ) ^ k * Real.cos (τ * Real.log 23)) +
          Real.log 29 * (1 / (29 : ℝ) ^ k * Real.cos (τ * Real.log 29))) +
        tailT 31 / (31 : ℝ) ^ (k - 3) + (Aval k τ + epsG k) := by
    rw [← eval_exprA k τ, ← eval_exprEps k τ]
    simp only [exprP, vmE, tailE, fE, Expr.eval, eval_sub, eval_dv, eval_c, env2, tailT,
      ↓reduceIte, MathConst.toReal]
    simp only [show ∀ (n : ℕ), ((-2 * (ms n : ℚ) : ℚ) : ℝ) = (((-2 * ms n : ℤ) : ℚ) : ℝ) from
      fun n => by push_cast; ring, cos_shift]
    push_cast
    ring
  rw [hP, hL, Complex.add_re]
  push_cast at hz ht
  have hGre : (Gf s).re ≤ Aval k τ + epsG k := by linarith
  linarith

end Speiser.E
