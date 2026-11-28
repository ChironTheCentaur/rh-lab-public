/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `no_three_consecutive_refactorable`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/RefactorableNumber.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import RefactorableFC.Ljunggren.Main

/-!
# No three consecutive refactorable numbers, unconditionally

formal-conjectures' `no_three_consecutive_refactorable` (`ea8e3e19`), statement copied token for token, proved by
discharging the Ljunggren hypothesis of `no_three_consecutive_refactorable_of_ljunggren` with
`LjunggrenProof.ljunggren` (Luo–Lin's elementary proof, `RefactorableFC/Ljunggren/`).
-/

namespace RefactorableFC

/-- **Zelinsky's Theorem (2002)**: three consecutive integers cannot all be refactorable. -/
theorem no_three_consecutive_refactorable (n : ℕ) :
    ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 2).IsRefactorable) := by
  exact no_three_consecutive_refactorable_of_ljunggren LjunggrenProof.ljunggren n

end RefactorableFC
