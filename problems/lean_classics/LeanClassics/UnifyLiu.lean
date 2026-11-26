/-
**The unified theorem at Liu's half-plane.** `UnifyMaster.master_tfae_full b` says thirty conditions are equivalent
for every real b. Here they are all TRUE at b = `QuasiRH.bLiu` (Liu's B_new rounded up), given Liu's zero-free
half-plane (`QuasiRH.LiuHalfPlane`, the statement of `liu_zeta_halfplane`), and with it the prime-gap theorem of
`PrimeGapsB` at that b. `problems/qrh1_liu_uncond` discharges the hypothesis with Liu's Lean proof.

`masterRows b` is the list of `master_tfae_full b`, copied from `UnifyMaster.lean` by a script (not retyped); the
proof of `master_rows_of_zeroFreeRight` only typechecks if it is definitionally that list.
Nothing here is new mathematics: every implication is classical and the half-plane is Liu's.
-/
import LeanClassics.QuasiRH
import LeanClassics.PrimeGapsB

open Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.UnifyLiu

open LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify LeanClassics.UnifyMaster
open LeanClassics.Lagarias (ξ)

/-- The thirty rows of `UnifyMaster.master_tfae_full b`, in order. -/
def masterRows (b : ℝ) : List Prop :=
  [ZeroFreeRight b,
     zeroAbscissa ≤ b,
     ∀ s : ℂ, b < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re,
     ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b),
     ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧ ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹,
     ∀ σ : ℝ, b < σ → 0 < σ → σ < 1 → Salem.SalemCondition σ,
     ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) =O[atTop]
       fun N : ℕ => (N : ℝ) ^ (b + ε),
     ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop]
       fun n : ℕ => (n : ℝ) ^ (b + ε),
     ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧
       ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹,
     ∀ σ : ℝ, b < σ → ∃ L : ℝ,
       Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L),
     ∀ σ : ℝ, b < σ → ∃ L : ℝ,
       Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ)
         atTop (𝓝 L),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
       fun N : ℕ => (N : ℝ) ^ (b - 1 + ε),
     ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε),
     ∀ ε > 0, BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε),
     ∀ ε > 0, HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ (b / 2 - 1 / 2 + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / n)
       =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε),
     ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε),
     ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ (b + ε),
     ∀ ε > 0, (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
       =O[atTop] fun x : ℝ => x ^ (b + ε),
     ∀ ε : ℝ, 0 < ε → (fun x : ℝ => PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + 1 + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - MertensFirstRH.E)
         =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε → (fun x : ℝ => MertensSecondRH.P x - Real.log (Real.log x) - MertensSecondRH.B)
       =O[atTop] fun x : ℝ => x ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun x : ℝ => Real.log (MertensThirdRH.Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
         =O[atTop] fun x : ℝ => x ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun x : ℝ => MertensThirdRH.Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
         =O[atTop] fun x : ℝ => x ^ (b - 1 + ε),
     ∀ ε : ℝ, 0 < ε → (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (2 * b - 2 + ε),
     ∀ ε > 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε),
     ∀ ε : ℝ, 0 < ε →
       (fun N : ℕ => Amoroso.height (Amoroso.F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε),
     1 / 2 ≤ b ∧ BagchiRecurrence.StronglyRecurrent b,
     1 / 2 ≤ b ∧ BagchiSupport.EulerDense b]

/-- `master_tfae_full` is a statement about `masterRows`. -/
theorem master_tfae_rows (b : ℝ) : List.TFAE (masterRows b) := master_tfae_full b

/-- A zero-free half-plane Re s > b makes every row true. -/
theorem master_rows_of_zeroFreeRight {b : ℝ} (hb : ZeroFreeRight b) : ∀ p ∈ masterRows b, p :=
  fun p hp => (master_tfae_rows b (ZeroFreeRight b) List.mem_cons_self p hp).1 hb

/-- **All thirty rows hold at bLiu**, given Liu's half-plane. -/
theorem master_rows_of_liu (H : QuasiRH.LiuHalfPlane) : ∀ p ∈ masterRows QuasiRH.bLiu, p :=
  master_rows_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_liu H)

/-- **Prime gaps at bLiu**: a prime in (x, x + C x^bLiu log² x] for every large x, given Liu's half-plane. -/
theorem prime_gap_of_liu (H : QuasiRH.LiuHalfPlane) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x ^ QuasiRH.bLiu * Real.log x ^ 2) :=
  PrimeGapsB.exists_prime_between_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_liu H)
    (by norm_num [QuasiRH.bLiu])

end LeanClassics.UnifyLiu
