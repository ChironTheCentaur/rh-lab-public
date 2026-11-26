/-
LeanCert expression trees for the elementary bounds, with their evaluation lemmas.

Variables: `var 0 = σ`, `var 1 = t` (region checks) or `var 0 = w = 1/|γ|` (per-zero checks).
-/
import LeanCert.API.Bounds
import Speiser.Check
import Speiser.GBounds
import Speiser.Exterior

open LeanCert LeanCert.Core

namespace Speiser.E

def sub (a b : Expr) : Expr := .add a (.neg b)
def dv (a b : Expr) : Expr := .mul a (.inv b)
def sq (a : Expr) : Expr := .mul a a
def c (q : ℚ) : Expr := .const q

/-- `Σ_{k < n} f k`. -/
def sumE (f : ℕ → Expr) : ℕ → Expr
  | 0 => .const 0
  | n + 1 => .add (sumE f n) (f n)

section
variable (ρ : ℕ → ℝ)

@[simp] theorem eval_sub (a b : Expr) : Expr.eval ρ (sub a b) = Expr.eval ρ a - Expr.eval ρ b := by
  simp [sub, Expr.eval, sub_eq_add_neg]
@[simp] theorem eval_dv (a b : Expr) : Expr.eval ρ (dv a b) = Expr.eval ρ a / Expr.eval ρ b := by
  simp [dv, Expr.eval, div_eq_mul_inv]
@[simp] theorem eval_sq (a : Expr) : Expr.eval ρ (sq a) = Expr.eval ρ a ^ 2 := by
  simp [sq, pow_two]
@[simp] theorem eval_c (q : ℚ) : Expr.eval ρ (c q) = (q : ℝ) := rfl
@[simp] theorem eval_sumE (f : ℕ → Expr) (n : ℕ) :
    Expr.eval ρ (sumE f n) = ∑ k ∈ Finset.range n, Expr.eval ρ (f k) := by
  induction n with
  | zero => simp [sumE]
  | succ n ih => simp [sumE, ih, Finset.sum_range_succ]
end

/-! ### The gamma factor -/

/-- `Aval` with `σ = var 0`, `t = var 1`. -/
def exprA : Expr :=
  let σ := Expr.var 0
  let t := Expr.var 1
  .add (sub (dv (sub σ (c 1)) (.add (sq (sub σ (c 1))) (sq t)))
      (.mul (c (1 / 2)) (.log (.namedConst .pi))))
    (.mul (c (1 / 2))
      (sub (.mul (c (1 / 2)) (.log (.add (sq (.add (.mul (c (1 / 2)) σ) (c (1 + 50))))
          (sq (.mul (c (1 / 2)) t)))))
        (sumE (fun k => dv (.add (.mul (c (1 / 2)) σ) (c (1 + k)))
          (.add (sq (.add (.mul (c (1 / 2)) σ) (c (1 + k)))) (sq (.mul (c (1 / 2)) t)))) 50)))

/-- `Bval` with `σ = var 0`, `t = var 1`. -/
def exprB : Expr :=
  let σ := Expr.var 0
  let t := Expr.var 1
  let A := Expr.add (.mul (c (1 / 2)) σ) (c (1 + 50))
  .add (dv (.neg t) (.add (sq (sub σ (c 1))) (sq t)))
    (.mul (c (1 / 2))
      (.add (dv (.mul (c (1 / 2)) t) (.add A (dv (sq (.mul (c (1 / 2)) t)) (.mul (c 2) A))))
        (sumE (fun k => dv (.mul (c (1 / 2)) t)
          (.add (sq (.add (.mul (c (1 / 2)) σ) (c (1 + k)))) (sq (.mul (c (1 / 2)) t)))) 50)))

/-- `epsG` with `σ = var 0`. -/
def exprEps : Expr := .inv (.mul (c 2) (.add (.mul (c (1 / 2)) (.var 0)) (c 50)))

theorem eval_exprA (σ t : ℝ) : Expr.eval (env2 σ t) exprA = Aval σ t := by
  unfold exprA Aval
  simp only [Msh, Expr.eval, eval_sub, eval_dv, eval_sq, eval_c, eval_sumE, env2,
    MathConst.toReal, ↓reduceIte, one_ne_zero]
  push_cast
  ring_nf

theorem eval_exprB (σ t : ℝ) : Expr.eval (env2 σ t) exprB = Bval σ t := by
  unfold exprB Bval
  simp only [Msh, Expr.eval, eval_sub, eval_dv, eval_sq, eval_c, eval_sumE, env2,
    ↓reduceIte, one_ne_zero]
  push_cast
  ring_nf

theorem eval_exprEps (σ t : ℝ) : Expr.eval (env2 σ t) exprEps = epsG σ := by
  unfold exprEps epsG
  simp only [Msh, Expr.eval, eval_c, env2, ↓reduceIte]
  push_cast
  ring

end Speiser.E
