/- rh-lab attribution notice: this file contains text from another repository.
* two definitions, verbatim: from AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit a4fb6989b07e9c76b511807ae93e33e25b820e9b,
  file `PrimeNumberTheoremAnd/Defs.lean`.
  Copyright its contributors (the PrimeNumberTheoremAnd project). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import Mathlib

/-!
# Definitions for the vendored Ramanujan criterion (rung L1)

PNT+ (`PrimeNumberTheoremAnd.Defs`, commit a4fb698) defines
`pi x := Nat.primeCounting ⌊x⌋₊` and `Li x := ∫ t in 2..x, 1 / log t`, and writes `θ` for Mathlib's
`Chebyshev.theta` (`open scoped Chebyshev`). We restate the two definitions verbatim here, so that
`LeanClassics.RamanujanCriterion` and `LeanClassics.RamanujanCalc` need no PNT+ dependency, and give the bridge
lemmas to the forms used elsewhere in lean_classics.
-/

open Real

noncomputable section

namespace LeanClassics.Ramanujan

/-- The prime-counting function on the reals: the number of primes `≤ x` (PNT+ `pi`, verbatim). -/
def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

/-- `Li x = ∫_2^x dt / log t` (PNT+ `Li`, verbatim). -/
def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / log t

/-- Bridge: our `pi` is `Nat.primeCounting ⌊x⌋₊` cast to `ℝ` (definitional). -/
theorem pi_eq_primeCounting (x : ℝ) : pi x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := rfl

/-- Bridge: at a natural number, `pi n = π(n)`. -/
theorem pi_natCast (n : ℕ) : pi n = (Nat.primeCounting n : ℝ) := by
  simp [pi]

theorem pi_nonneg (x : ℝ) : 0 ≤ pi x := by
  unfold pi; exact_mod_cast Nat.zero_le _

end LeanClassics.Ramanujan
