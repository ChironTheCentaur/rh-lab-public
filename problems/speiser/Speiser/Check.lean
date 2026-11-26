/-
Bisection checkers over LeanCert's checked interval evaluator, with soundness theorems.

`lowerOK e box c` asks LeanCert's `checkLowerBoundBox` whether `c ≤ e` on `box`.
`low1` and `low2` bisect a 1-D interval or quadrisect a 2-D rectangle up to a given depth,
accepting a cell as soon as LeanCert certifies it. Every accepted run is closed by
`decide +kernel`, so the only trust is Lean's kernel (no `native_decide`).
-/
import LeanCert.API.Bounds

open LeanCert LeanCert.Core LeanCert.API.Bounds

namespace Speiser

/-- A rational interval with endpoints in either order. -/
def ival (a b : ℚ) : IntervalRat := ⟨min a b, max a b, min_le_max⟩

/-- LeanCert certifies `c ≤ e` on `box`. -/
def lowerOK (e : Expr) (box : List IntervalRat) (c : ℚ) (o : EvalOptions := {}) : Bool :=
  match checkLowerBoundBox e box c o with
  | .ok o => o.verified
  | .error _ => false

theorem lowerOK_sound {e : Expr} {box : List IntervalRat} {c : ℚ} {o : EvalOptions}
    (h : lowerOK e box c o = true) : ∀ rho, BoxEnvMem rho box → (c : ℝ) ≤ Expr.eval rho e := by
  unfold lowerOK at h
  split at h
  · next o ho => exact verifyLowerBoundBox ho h
  · contradiction

/-- One-variable environment. -/
noncomputable def env1 (x : ℝ) : ℕ → ℝ := fun i => if i = 0 then x else 0

/-- Two-variable environment. -/
noncomputable def env2 (x y : ℝ) : ℕ → ℝ := fun i => if i = 0 then x else if i = 1 then y else 0

theorem mem_ival {a b : ℚ} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) : x ∈ ival a b := by
  rw [IntervalRat.mem_def]
  simp only [ival, Rat.cast_min, Rat.cast_max]
  exact ⟨le_trans (min_le_left _ _) ha, le_trans hb (le_max_right _ _)⟩

theorem mem_singleton_zero : (0 : ℝ) ∈ IntervalRat.singleton 0 := by
  rw [IntervalRat.mem_def]; simp [IntervalRat.singleton]

theorem boxEnvMem_env1 {a b : ℚ} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) :
    BoxEnvMem (env1 x) [ival a b] := by
  intro i
  rcases i with _ | i
  · simpa [env1] using mem_ival ha hb
  · simpa [env1] using mem_singleton_zero

theorem boxEnvMem_env2 {a b a' b' : ℚ} {x y : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b)
    (ha' : (a' : ℝ) ≤ y) (hb' : y ≤ b') :
    BoxEnvMem (env2 x y) [ival a b, ival a' b'] := by
  intro i
  rcases i with _ | _ | i
  · simpa [env2] using mem_ival ha hb
  · simpa [env2] using mem_ival ha' hb'
  · simpa [env2] using mem_singleton_zero

/-- 1-D bisection to depth `n`. -/
def low1 (e : Expr) (c : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, a, b => lowerOK e [ival a b] c
  | n + 1, a, b => lowerOK e [ival a b] c ||
      (low1 e c n a ((a + b) / 2) && low1 e c n ((a + b) / 2) b)

theorem low1_sound (e : Expr) (c : ℚ) :
    ∀ n a b, low1 e c n a b = true → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b →
      (c : ℝ) ≤ Expr.eval (env1 x) e := by
  intro n
  induction n with
  | zero =>
    intro a b h x ha hb
    exact lowerOK_sound h _ (boxEnvMem_env1 ha hb)
  | succ n ih =>
    intro a b h x ha hb
    simp only [low1, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact lowerOK_sound h _ (boxEnvMem_env1 ha hb)
    · rcases le_total x (((a + b) / 2 : ℚ) : ℝ) with hx | hx
      · exact ih _ _ h1 x ha hx
      · exact ih _ _ h2 x hx hb

/-- 2-D quadrisection to depth `n`. -/
def low2 (e : Expr) (c : ℚ) : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0, a, b, a', b' => lowerOK e [ival a b, ival a' b'] c
  | n + 1, a, b, a', b' => lowerOK e [ival a b, ival a' b'] c ||
      (low2 e c n a ((a + b) / 2) a' ((a' + b') / 2) &&
        low2 e c n ((a + b) / 2) b a' ((a' + b') / 2) &&
        low2 e c n a ((a + b) / 2) ((a' + b') / 2) b' &&
        low2 e c n ((a + b) / 2) b ((a' + b') / 2) b')

theorem low2_sound (e : Expr) (c : ℚ) :
    ∀ n a b a' b', low2 e c n a b a' b' = true → ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ b →
      (a' : ℝ) ≤ y → y ≤ b' → (c : ℝ) ≤ Expr.eval (env2 x y) e := by
  intro n
  induction n with
  | zero =>
    intro a b a' b' h x y ha hb ha' hb'
    exact lowerOK_sound h _ (boxEnvMem_env2 ha hb ha' hb')
  | succ n ih =>
    intro a b a' b' h x y ha hb ha' hb'
    simp only [low2, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact lowerOK_sound h _ (boxEnvMem_env2 ha hb ha' hb')
    · rcases le_total x (((a + b) / 2 : ℚ) : ℝ) with hx | hx <;>
      rcases le_total y (((a' + b') / 2 : ℚ) : ℝ) with hy | hy
      · exact ih _ _ _ _ h1 x y ha hx ha' hy
      · exact ih _ _ _ _ h3 x y ha hx hy hb'
      · exact ih _ _ _ _ h2 x y hx hb ha' hy
      · exact ih _ _ _ _ h4 x y hx hb hy hb'

end Speiser
