/- rh-lab attribution notice: this file contains text from another repository.
* definitions and their `Decidable` instances, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjecturesForMathlib/Data/Nat/Full.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import Mathlib

/-!
# `Nat.Full` and `Nat.Powerful`, copied from formal-conjectures

Verbatim from google-deepmind/formal-conjectures `FormalConjecturesForMathlib/Data/Nat/Full.lean`
(commit `ea8e3e19`): the definitions and their `Decidable` instances only. formal-conjectures is on another toolchain and cannot be imported,
so the statement is checked by text (`controls/powerful_fc_fidelity.py`).
-/

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

instance Powerful.decide : ∀ n, Decidable (Powerful n) := by
  intro n
  dsimp [Powerful, Full]
  apply Finset.decidableDforallFinset

end Nat
