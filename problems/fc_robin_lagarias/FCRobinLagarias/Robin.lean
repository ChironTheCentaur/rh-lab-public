/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `robin_criterion` and its `open` line, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  file `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.FCRHDefs
import Robin1984.Equivalence.Equivalence

/-!
# formal-conjectures' `robin_criterion`, proved for its exact statement

formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (pin 9097e2f9):

```
theorem robin_criterion :
    RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)
```

The statement below is that text verbatim (`problems/lean_classics/scripts/fc_verbatim_check.py`), under FC's own
`open Real` and `open scoped ArithmeticFunction.sigma`. `RiemannHypothesis` is Mathlib's.

**Incumbent.** Both directions are kimihiro64/Robin1984's `riemannHypothesis_iff_nativeRobinInequalityAll`
(public, Lean), here through our port `problems/robin1984_v435` (acab1a3 on Lean v4.35.0 / Mathlib 56a00585). This
file adds only the bridge from Robin1984's `NativeRobinInequalityAll` (`sigmaOneNat n`, `5040 < n`) to FC's text
(`σ 1 n`, `n > 5040`); the two are definitionally equal. Not proved here: `robin_criterion_rhs` (no hypothesis), which
is equivalent to RH (only available as RESTS_ON_GRH, `problems/rests_on_grh`).
-/

namespace LeanClassics.FCRH

-- FC-VERBATIM-BEGIN opens_robin
open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff
-- FC-VERBATIM-END

namespace RiemannHypothesis

-- FC-VERBATIM-BEGIN robin_criterion
theorem robin_criterion :
    RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) := by
-- FC-VERBATIM-END
  rw [Robin1984.riemannHypothesis_iff_nativeRobinInequalityAll]
  rfl

end RiemannHypothesis

end LeanClassics.FCRH
