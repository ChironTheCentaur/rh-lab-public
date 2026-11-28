/- rh-lab attribution notice: this file contains text from another repository.
* four definitions, bodies verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import Mathlib

/-!
# formal-conjectures definitions, copied verbatim

The four definitions below are copied byte for byte (bodies; docstrings shortened) from google-deepmind/formal-conjectures
`FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean` at commit `ea8e3e19` (Apache-2.0, The Formal Conjectures
Authors). formal-conjectures is on another Lean toolchain and cannot be imported here.
`controls/ca_ratios_fc_fidelity.py` checks the copies against that commit.
-/

open scoped ArithmeticFunction.sigma

namespace CARatiosFC

/-- formal-conjectures' `ColossallyAbundantNumber.IsColossallyAbundant`, copied verbatim. -/
def IsColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

/-- formal-conjectures' `ColossallyAbundantNumber.AreConsecutiveColossallyAbundant`, copied verbatim. -/
def AreConsecutiveColossallyAbundant (m n : ℕ) : Prop :=
  m < n ∧ IsColossallyAbundant m ∧ IsColossallyAbundant n ∧
    ∀ k : ℕ, m < k → k < n → ¬ IsColossallyAbundant k

/-- formal-conjectures' `ColossallyAbundantNumber.IsAlaogluErdosColossallyAbundant`, copied verbatim. -/
def IsAlaogluErdosColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    (∀ m : ℕ, 1 ≤ m → m < n →
      (σ 1 m : ℝ) / (m : ℝ) ^ (1 + ε) < (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) ∧
    (∀ m : ℕ, n < m →
      (σ 1 m : ℝ) / (m : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε))

/-- formal-conjectures' `ColossallyAbundantNumber.AreConsecutiveAlaogluErdosColossallyAbundant`, copied verbatim. -/
def AreConsecutiveAlaogluErdosColossallyAbundant (m n : ℕ) : Prop :=
  m < n ∧ IsAlaogluErdosColossallyAbundant m ∧ IsAlaogluErdosColossallyAbundant n ∧
    ∀ k : ℕ, m < k → k < n → ¬ IsAlaogluErdosColossallyAbundant k

end CARatiosFC
