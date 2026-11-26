import Mathlib

/-!
# Compatibility shim: OpenAI's Mathlib (d13f23b7) names on lean_classics' Mathlib (51e6992e)

`Asymptotics.IsBigO.fun_sum` is the newer name of 51e6992e's `Asymptotics.IsBigO.sum`
(same statement: a finite sum of `O(g)` functions is `O(g)`). Nothing else is added.
-/

namespace Asymptotics

-- `IsBigO.fun_sum` is in Mathlib d13f23b7 itself.

end Asymptotics
