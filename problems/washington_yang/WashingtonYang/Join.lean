import WashingtonYang.Converse
import WashingtonYang.LargeHeight
import WashingtonYang.Finite

/-!
# Washington–Yang, the join (W4): RH ⇔ the odd inequality for odd `n ≥ c₀`

Source: L. C. Washington, A. Yang, *Analogues of the Robin–Lagarias criteria for the Riemann hypothesis*,
arXiv:2008.04787 (Int. J. Number Theory), Theorem 1.2 (= Theorem 3.6): "The Riemann hypothesis is equivalent to the
statement that σ(n)/(n log log n) < e^γ/2 for all odd n ≥ c_0 = 18565284664427130919514350125
= 3^4 · 5^3 · 7^2 · 11 · 13 ⋯ 67."

* RH ⇒ statement: split at `log n = 100000`. Above, `oddIneq_of_RH_large_log` (W2, uses RH); below,
  `oddIneq_of_finite` (W3, unconditional, `c₀ ≤ n`).
* statement ⇒ RH: `riemannHypothesis_of_statement` (W1, unconditional).

This is an RH-EQUIVALENCE: neither side is proved here. `RiemannHypothesis` is Mathlib's.
-/

namespace WashingtonYang

/-- **RH ⇒ Washington–Yang statement.** -/
theorem statement_of_riemannHypothesis (hRH : RiemannHypothesis) : Statement := fun _ hodd hc =>
  (le_or_gt 100000 (Real.log _)).elim (oddIneq_of_RH_large_log hRH hodd) (oddIneq_of_finite hodd hc)

/-- **Washington–Yang, Theorem 1.2.** RH holds iff `σ(n) < (e^γ/2) n log log n` for every odd `n ≥ c₀`. -/
theorem riemannHypothesis_iff_statement : RiemannHypothesis ↔ Statement :=
  ⟨statement_of_riemannHypothesis, riemannHypothesis_of_statement⟩

/-- The same with `≤`: RH holds iff `σ(n) ≤ (e^γ/2) n log log n` for every odd `n ≥ c₀`. -/
theorem riemannHypothesis_iff_statementWeak : RiemannHypothesis ↔ StatementWeak :=
  ⟨fun h => statementWeak_of_statement (statement_of_riemannHypothesis h), riemannHypothesis_of_statementWeak⟩

end WashingtonYang
