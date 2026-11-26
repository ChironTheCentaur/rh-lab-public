import LeanClassics.DHEval

/-!
# The evaluation points for `DHEvalCertS1` / `DHEvalCertS2`

`s₁ = σ1 + t1 i` is the mpmath zero `0.808517182456637 + 85.699348485377592 i` of `dh` as exact rationals;
`s₂ = σ2 + t1 i = s₁ + 1/1000`. `eps1` and `delta2` were chosen by `scripts/DHEvalGen.lean` from the evaluator's own
total box with a 1% margin.
-/

namespace LeanClassics.DavenportHeilbronn.Eval

def σ1 : ℚ := 808517182456637 / 1000000000000000
def t1 : ℚ := 85699348485377592 / 1000000000000000
def σ2 : ℚ := σ1 + 1 / 1000
def Mc : ℕ := 100
def eps1 : ℚ := 11/25000
def delta2 : ℚ := 533/250000

end LeanClassics.DavenportHeilbronn.Eval
