import Mathlib

/-!
# Littlewood's lemma, log form: the left-hand side

For `f : ℂ → ℂ` and a rectangle `[a, b] × [c, d]`, `Littlewood.lhs f a b c d` is the boundary
expression of Littlewood's lemma written with `log ‖f‖` and `f' / f = logDeriv f` only, so no
branch of `log f` is chosen anywhere:

  ∫_c^d log‖f(a+it)‖ dt − ∫_c^d log‖f(b+it)‖ dt + (b − a) ∫_c^d Re (f'/f)(b+it) dt
    − ∫_a^b (x − a) Im (f'/f)(x+id) dx + ∫_a^b (x − a) Im (f'/f)(x+ic) dx.

It is Green's identity on the rectangle for `u = log‖f‖` and the weight `φ = x − a`.
-/

open Complex

namespace Littlewood

/-- The boundary side of Littlewood's lemma (log form) for `f` on `[a, b] × [c, d]`. -/
noncomputable def lhs (f : ℂ → ℂ) (a b c d : ℝ) : ℝ :=
  (∫ t in c..d, Real.log ‖f (a + t * I)‖) - (∫ t in c..d, Real.log ‖f (b + t * I)‖)
    + (b - a) * (∫ t in c..d, (logDeriv f (b + t * I)).re)
    - (∫ x in a..b, (x - a) * (logDeriv f (x + d * I)).im)
    + (∫ x in a..b, (x - a) * (logDeriv f (x + c * I)).im)

end Littlewood
