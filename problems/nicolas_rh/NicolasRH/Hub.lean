import NicolasRH.Extraordinary
import NicolasRH.SolePlanat
import Robin1984.Lagarias.Theorem
import LeanClassics.RobinFinite

/-!
# Robin's exception list, and the arithmetic criteria tied to the zero-free half-plane hub

The master statement in `problems/lean_classics` (`LeanClassics.Abscissa`, `LeanClassics.Unify`) is
"ζ has no zero with Re s > b", `ZeroFreeRight b`, for every real b; RH is `ZeroFreeRight (1/2)`. This package
is on another toolchain (Lean v4.33.1, for kimihiro64/Robin1984) and cannot import it, so `ZeroFreeRight` is
restated here **verbatim** (`LeanClassics.SBMGen.ZeroFreeRight`, `problems/lean_classics/LeanClassics/SBMGenBase.lean`)
with a Mathlib-only proof of `ZeroFreeRight (1/2) ↔ RiemannHypothesis`.

* `zeroFreeRight_half_iff_robinStatement`, `..._lagariasStatement`, `..._nicolasStatement`: Robin
  (n > 5040), Lagarias (n ≥ 1) and Nicolas (k ≥ 1) are each equivalent to `ZeroFreeRight (1/2)`.
  The analytic content is Robin1984's (`riemannHypothesis_iff_nativeRobinInequalityAll`,
  `riemannHypothesis_iff_lagariasElementaryCriterion`) and this package's Nicolas criterion.
* **What replaces Robin's 26 exceptions.** The list is not a hypothesis that can be dropped: it is
  exactly where Robin's inequality fails below 5041, unconditionally (`LeanClassics.Robin.robinIneq_iff_of_le_5040`).
  Two exception-free forms:
  - `zeroFreeRight_half_iff_robin_failure_set`: RH iff the set of n ≥ 3 where Robin's inequality fails
    is exactly the 26-element list. The list moves from the hypothesis to the conclusion.
  - `zeroFreeRight_half_iff_lagariasStatement`: Lagarias's harmonic form holds for every n ≥ 1 with no
    exception and no threshold (`LeanClassics.Robin.lagariasIneq_of_le_5040` checks n ≤ 5040).
  - Nicolas's primorial form has no exception, and its threshold k ≥ 1 is removable too:
    `zeroFreeRight_half_iff_eventually_nicolasIneq`: RH iff N_k/φ(N_k) > e^γ log log N_k for all
    sufficiently large k (off RH it fails for infinitely many k, `Converse.frequently_not_nicolasIneq_of_zero`).
-/

open Filter Real
open ArithmeticFunction (sigma)

noncomputable section

namespace NicolasRH.Hub

open LeanClassics.Robin LeanClassics.RobinFinite

/-- ζ has no zero with real part greater than `b` (verbatim from `LeanClassics.SBMGen.ZeroFreeRight`). -/
def ZeroFreeRight (b : ℝ) : Prop := ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b

/-- `ZeroFreeRight (1/2)` is RH (Mathlib-only proof; the lean_classics proof uses zeta23). -/
theorem riemannHypothesis_iff_zeroFreeRight_half : RiemannHypothesis ↔ ZeroFreeRight (1 / 2) := by
  constructor
  · intro hRH s hz
    by_contra h
    push_neg at h
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at h
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    have := hRH s hz htriv h1
    linarith
  · intro hH
    by_contra hNot
    obtain ⟨rho, hZero, hHalf, -⟩ :=
      Robin1984.exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis hNot
    exact absurd (hH rho hZero) (not_le.2 hHalf)

/-- Lagarias' inequality for every `n ≥ 1` (Lagarias 2002, Theorem 1.1). -/
def LagariasStatement : Prop := ∀ n : ℕ, 1 ≤ n → LagariasIneq n

/-- rh-lab's `LagariasStatement` is Robin1984's `LagariasElementaryCriterion`, by unfolding. -/
theorem lagariasStatement_iff_elementary :
    LagariasStatement ↔ Robin1984.LagariasElementaryCriterion :=
  Iff.rfl

/-! ### The three arithmetic criteria at the hub -/

/-- Robin's criterion at the hub: no zero right of 1/2 iff σ(n) < e^γ n log log n for every n > 5040. -/
theorem zeroFreeRight_half_iff_robinStatement : ZeroFreeRight (1 / 2) ↔ RobinStatement :=
  riemannHypothesis_iff_zeroFreeRight_half.symm.trans Extraordinary.riemannHypothesis_iff_robinStatement

/-- Lagarias's criterion at the hub: no zero right of 1/2 iff σ(n) ≤ H_n + exp(H_n) log H_n for every
n ≥ 1 (no exception, no threshold). -/
theorem zeroFreeRight_half_iff_lagariasStatement : ZeroFreeRight (1 / 2) ↔ LagariasStatement :=
  riemannHypothesis_iff_zeroFreeRight_half.symm.trans
    (Robin1984.riemannHypothesis_iff_lagariasElementaryCriterion.trans
      lagariasStatement_iff_elementary.symm)

/-- Nicolas's criterion at the hub: no zero right of 1/2 iff N_k/φ(N_k) > e^γ log log N_k for every k ≥ 1. -/
theorem zeroFreeRight_half_iff_nicolasStatement : ZeroFreeRight (1 / 2) ↔ NicolasStatement :=
  riemannHypothesis_iff_zeroFreeRight_half.symm.trans riemannHypothesis_iff_nicolasStatement

theorem robinStatement_iff_lagariasStatement : RobinStatement ↔ LagariasStatement :=
  zeroFreeRight_half_iff_robinStatement.symm.trans zeroFreeRight_half_iff_lagariasStatement

theorem robinStatement_iff_nicolasStatement : RobinStatement ↔ NicolasStatement :=
  zeroFreeRight_half_iff_robinStatement.symm.trans zeroFreeRight_half_iff_nicolasStatement

/-! ### What replaces Robin's finite list -/

/-- **Robin's criterion with the exception list as the conclusion.** No zero right of 1/2 iff, for every
n ≥ 3, Robin's inequality fails at n exactly when n is one of the 26 listed numbers. -/
theorem zeroFreeRight_half_iff_robin_failure_set :
    ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, 3 ≤ n → (¬ RobinIneq n ↔ n ∈ exceptions) := by
  rw [zeroFreeRight_half_iff_robinStatement, robinStatement_iff]
  constructor
  · intro h n h3
    exact ⟨fun hn => by_contra fun hx => hn (h n h3 hx), fun hx => not_robinIneq_of_mem_exceptions hx⟩
  · intro h n h3 hx
    by_contra hn
    exact hx ((h n h3).1 hn)

/-- **Nicolas's criterion with no threshold.** No zero right of 1/2 iff N_k/φ(N_k) > e^γ log log N_k for
every sufficiently large k. -/
theorem zeroFreeRight_half_iff_eventually_nicolasIneq :
    ZeroFreeRight (1 / 2) ↔ ∀ᶠ k : ℕ in atTop, NicolasIneq k := by
  rw [← riemannHypothesis_iff_zeroFreeRight_half]
  constructor
  · intro hRH
    exact eventually_atTop.2 ⟨1, fun k hk => nicolasStatement_of_riemannHypothesis hRH k hk⟩
  · intro h
    by_contra hNot
    exact (Converse.frequently_not_nicolasIneq_of_not_riemannHypothesis hNot).and_eventually h
      |>.exists.elim fun _ hk => hk.1 hk.2

end NicolasRH.Hub
