import XiJensenLarge

/-!
PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement (12 of them) and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them.
-/

open Polynomial Filter Topology Asymptotics JensenPolya XiJensenLarge

namespace StatementPlant

/-- The Hermite recurrence with the wrong sign. -/
theorem hcSign (m : ℕ) : hc (m + 2) = 2 * ((m : ℝ) + 1) * hc m := hc_add_two m

/-- The coefficient formula shifted by one. -/
theorem coeffShift (d i : ℕ) : (herm d).coeff i = (d.choose i : ℝ) * hc (d - i + 1) := coeff_herm d i

/-- One sign point too many. -/
theorem tooManySignPoints (d : ℕ) : ∃ t : ℕ → ℝ, (∀ i < d + 1, t i < t (i + 1)) ∧
    ∀ k ≤ d + 1, 0 < (-1) ^ (d + 1 - k) * (herm d).eval (t k) := herm_sign_points d

/-- `X² + 1` is not hyperbolic; the Hermite proof must not prove it. -/
theorem xSqPlusOne (z : ℂ) (hz : aeval z (X ^ 2 + 1 : ℝ[X]) = 0) : z.im = 0 := herm_hyperbolic 2 z hz

/-- `Δ^m x^m = (m+1)!` instead of `m!`. -/
theorem fdXWrong (m : ℕ) (x : ℝ) : fdX m m x = (-1) ^ m * ((m + 1).factorial : ℝ) := fdX_self m x

/-- The binomial swap with `u + 1`. -/
theorem swapPlus (r : ℕ → ℝ) (d : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * r j * (u + 1) ^ j =
      ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * u ^ i * fdv (d - i) r i := binomial_swap r d u

/-- Sign changes at `N + 1` points do not control a polynomial of degree `N + 1`. -/
theorem degreeTooBig {p : ℝ[X]} {N : ℕ} (hdeg : p.natDegree ≤ N + 1) {t : ℕ → ℝ}
    (ht : ∀ i < N, t i < t (i + 1)) (hs : ∀ k ≤ N, 0 < (-1) ^ (N - k) * p.eval (t k)) (z : ℂ)
    (hz : aeval z p = 0) : z.im = 0 := isHyperbolic_of_sign_changes hdeg ht hs z hz

/-- The renormalisation identity without `α(n) ≠ 0`. -/
theorem renormNoAlpha (α A δ : ℕ → ℝ) (d n : ℕ) (hδ : δ n ≠ 0) :
    renormJensen α A δ d n = qpoly α A δ d n := renormJensen_eq α A δ d n hδ

/-- GORZ Theorem 3 with the wrong limit `H_{d+1}`. -/
theorem wrongLimit {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ) {A δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0)
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) - (A n * j - δ n ^ 2 * j ^ 2)) =o[atTop]
        (fun n => δ n ^ d)) (i : ℕ) :
    Tendsto (fun n => (renormJensen α A δ d n).coeff i) atTop (𝓝 ((herm (d + 1)).coeff i)) :=
  gorz_theorem3 hα d hδ hδ0 hexp i

/-- GORZ Theorem 3 with the error only `o(δ^(d-1))`. -/
theorem weakError {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ) {A δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0)
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) - (A n * j - δ n ^ 2 * j ^ 2)) =o[atTop]
        (fun n => δ n ^ (d - 1))) (i : ℕ) :
    Tendsto (fun n => (renormJensen α A δ d n).coeff i) atTop (𝓝 ((herm d).coeff i)) :=
  gorz_theorem3 hα d hδ hδ0 hexp i

/-- Eventual hyperbolicity without `δ → 0`. -/
theorem noDeltaLimit {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (d : ℕ) {A δ : ℕ → ℝ}
    (hδ0 : ∀ n, δ n ≠ 0) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i ∈ Finset.Icc 3 d, (fun n => g i n) =o[atTop] (fun n => δ n ^ i))
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d)) :
    ∀ᶠ n in atTop, IsHyperbolic (jensenPoly α d n) :=
  gorz_eventually_isHyperbolic hα d hδ0 hg hexp

/-- The Ξ corollary for every `n`, not eventually. -/
theorem xiAllN {d : ℕ} (h : HasGORZExpansion xiGamma d) (n : ℕ) :
    IsHyperbolic (jensenPoly xiGamma d n) :=
  xiGamma_eventually_isHyperbolic_of_expansion h n

end StatementPlant
