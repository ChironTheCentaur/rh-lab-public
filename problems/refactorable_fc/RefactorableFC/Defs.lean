import Mathlib

/-!
# formal-conjectures' refactorable and density definitions, copied verbatim

`Nat.IsRefactorable` (FC `FormalConjecturesForMathlib/NumberTheory/Refactorable.lean`) and `Set.partialDensity`,
`Set.HasDensity` (FC `FormalConjecturesForMathlib/Data/Set/Density.lean`), commit `ea8e3e19`, Apache-2.0,
The Formal Conjectures Authors. They are declared in the same namespaces (`Nat`, `Set`) as upstream, so the theorem
statements in this package are token-for-token FC's. formal-conjectures is on another Lean toolchain and cannot be
imported; this package must not be imported together with it.
-/

open Filter
open scoped Topology

namespace Nat

/-- FC's `Nat.IsRefactorable`, verbatim. -/
def IsRefactorable (n : ℕ) : Prop :=
  1 ≤ n ∧ n.divisors.card ∣ n

instance instDecidablePredIsRefactorable : DecidablePred IsRefactorable :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Nat

namespace Set

/-- FC's `Set.partialDensity`, verbatim. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- FC's `Set.HasDensity`, verbatim. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set
