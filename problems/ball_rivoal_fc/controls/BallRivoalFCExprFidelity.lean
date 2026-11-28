import BallRivoalFC
/-! Expression-level fidelity (R8 review nit 1). Elaborates formal-conjectures' statement text of
`RiemannZetaValues.infinite_irrational_at_odd` (at `ea8e3e1`) in FC's own context (namespace `RiemannZetaValues`, no
`open`) and requires the type of our constant to be the identical `Expr`; this catches shadowing, opens and coercions,
which the textual `ball_rivoal_fc_fidelity.py` cannot see. Planted control: the same text with `2 * n + 3` must elaborate
to a DIFFERENT `Expr`. Both are `throwError`s, so `lake env lean controls/BallRivoalFCExprFidelity.lean` exits nonzero
on either failure. Fidelity is against this package's Mathlib (`56a00585`, Lean v4.35.0), not FC's own pin. -/
open Lean Elab Command Term Meta

namespace RiemannZetaValues
#eval show CommandElabM Unit from do
  let c ← getConstInfo ``RiemannZetaValues.infinite_irrational_at_odd
  let fc ← liftTermElabM do
    instantiateMVars (← elabTerm (← `({ n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite)) none)
  let plant ← liftTermElabM do
    instantiateMVars (← elabTerm (← `({ n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 3) = x }.Infinite)) none)
  unless c.type == fc do throwError "FIDELITY FAIL: our type differs from FC's statement"
  if c.type == plant then throwError "CONTROL BROKEN: the planted 2 * n + 3 statement compared equal"
  logInfo "FIDELITY EXPR-EQUAL (and planted 2 * n + 3 differs: RED AS PLANTED)"
end RiemannZetaValues
