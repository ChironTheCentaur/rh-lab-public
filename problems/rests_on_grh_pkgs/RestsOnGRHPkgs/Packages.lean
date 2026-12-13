import DeBruijnNewman
import DbnConverse
import Speiser.Main
import Speiser.Eta
import RhKPowers.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# RestsOnGRHPkgs: RH ⇒ X theorems from packages outside LeanClassics, resting on grh-lean (RESTS_ON_GRH)

G3 (2026-11-26). Each theorem applies a `RiemannHypothesis → X` theorem of `problems/debruijn_newman`,
`problems/dbn_converse`, `problems/speiser` or `problems/rh_kpowers` to grh-lean's `riemannHypothesis`. Statements are
copied from the conditional theorems with the RH binder removed (other hypotheses kept), so a transcription error fails
to elaborate. The source theorems are unchanged and stay conditional. None of these is "unconditional".

This is a sibling of `problems/rests_on_grh`, not part of it: upstream PNT+ (required by speiser and dbn_converse) and
Zeta23's vendored `Zeta23.FromPNTPlus.*` (inside LeanClassics) declare the same root names, so no module can import both.

`deBruijnNewmanConstant_eq_zero_onGRH` uses `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero`, whose
`Λ ≥ 0` half is Rodgers–Tao (Dobner's proof, `DbnConverse.Dobner.newmanConjecture`) with no hypothesis; only the
`Λ ≤ 0` half uses RH.
-/

open Complex

namespace RestsOnGRH

/-- de Bruijn–Newman: `Λ ≤ 0`. -/
theorem deBruijnNewmanConstant_le_zero_onGRH : DeBruijnNewman.deBruijnNewmanConstant ≤ 0 :=
  DeBruijnNewman.deBruijnNewmanConstant_le_zero OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- de Bruijn–Newman: `Λ = 0` (with Rodgers–Tao `Λ ≥ 0`, which needs no hypothesis). -/
theorem deBruijnNewmanConstant_eq_zero_onGRH : DeBruijnNewman.deBruijnNewmanConstant = 0 :=
  DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero.mp OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Speiser: `ζ'(s) ≠ 0` for `0 < Re s < 1/2`. -/
theorem deriv_riemannZeta_ne_zero_onGRH :
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0 :=
  Speiser.riemannHypothesis_imp_deriv_riemannZeta_ne_zero OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- `|ζ(σ + it)|` strictly decreasing on `σ < 1/2` for `|t| ≥ 8`. -/
theorem strictAntiOn_norm_zeta_onGRH {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) :=
  Speiser.Horizontal.strictAntiOn_norm_zeta_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis ht

/-- `|ζ(σ + it)|` strictly decreasing on `σ ≤ 1/2` for `|t| ≥ 8`. -/
theorem strictAntiOn_norm_zeta_Iic_onGRH {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) :=
  Speiser.Eta.strictAntiOn_norm_zeta_Iic_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis ht

/-- `|η(σ + it)|` strictly decreasing on `σ ≤ 1/2` for `|t| ≥ 8`. -/
theorem strictAntiOn_norm_eta_onGRH {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖Speiser.Eta.dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) :=
  Speiser.Eta.strictAntiOn_norm_eta_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis ht

/-- A prime `p` with `n ^ 29 < p ^ 10 < (n + 1) ^ 29` for every `n ≥ 1`. -/
theorem exists_prime_pow_between_onGRH (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 29 < p ^ 10 ∧ p ^ 10 < (n + 1) ^ 29 :=
  RhKPowers.exists_prime_pow_between_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis n hn

/-- A prime in `(n ^ 2.9, (n + 1) ^ 2.9)` for every `n ≥ 1`. -/
theorem exists_prime_between_rpow_onGRH (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (29 / 10 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (29 / 10 : ℝ) :=
  RhKPowers.exists_prime_between_rpow_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis n hn

end RestsOnGRH
