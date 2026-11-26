import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod

/-!
# The number of `k`-dimensional subspaces of `𝔽_q^n` (Gaussian binomial coefficients)

Let `K` be a finite field with `q` elements and `V` an `n`-dimensional `K`-vector space. The number
of `k`-dimensional subspaces of `V` is the Gaussian binomial coefficient
`[n choose k]_q = ∏_{i<k} (q^n - q^i) / ∏_{i<k} (q^k - q^i)` (Gauss; see Stanley, *Enumerative
Combinatorics* Vol. 1, Prop. 1.7.2). Mathlib counts the linearly independent `k`-tuples
(`card_linearIndependent`) and the general linear group; this file counts the subspaces.

* `GraphClassics.GaussianBinomial.card_subspaces_mul`: for `k ≤ n`,
  `#{W : finrank W = k} · ∏_{i<k} (q^k - q^i) = ∏_{i<k} (q^n - q^i)`, stated with natural-number
  subtraction exactly as Mathlib's `card_linearIndependent`.
* `GraphClassics.GaussianBinomial.card_lines_mul`: for `n ≥ 1` the lines number
  `(q^n - 1) / (q - 1)`, in the form `#lines · (q - 1) = q^n - 1`.
* `GraphClassics.GaussianBinomial.lines_example`: `𝔽₂³` has `7` lines (the Fano plane's points).
* `GraphClassics.GaussianBinomial.lines_control`: `𝔽₂²` has `3` lines, not `C(2, 1) = 2`, so the
  count is the `q`-analogue and not the ordinary binomial coefficient.

## Proof

Send a linearly independent `k`-tuple to its span, a `k`-dimensional subspace `W`. The tuples
over a fixed `W` are exactly the linearly independent `k`-tuples of `W` itself (any such tuple
spans `W`, since `dim W = k`), and there are `∏_{i<k} (q^k - q^i)` of them by Mathlib's count
applied to `W`. Summing over `W` gives `card_linearIndependent` for `V`.
-/

open Module Submodule

namespace GraphClassics.GaussianBinomial

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- The span of a linearly independent `k`-tuple, as a `k`-dimensional subspace. -/
noncomputable def spanMap (k : ℕ) (s : {s : Fin k → V // LinearIndependent K s}) :
    {W : Submodule K V // finrank K W = k} :=
  ⟨span K (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩

/-- The tuples spanning a fixed `k`-dimensional `W` are the linearly independent `k`-tuples of
`W`. -/
noncomputable def fiberEquiv (k : ℕ) (W : {W : Submodule K V // finrank K W = k}) :
    {x : {s : Fin k → V // LinearIndependent K s} // spanMap k x = W} ≃
      {t : Fin k → W.1 // LinearIndependent K t} where
  toFun x := ⟨fun i => ⟨x.1.1 i, by
      have h : span K (Set.range x.1.1) = W.1 := congrArg Subtype.val x.2
      rw [← h]; exact subset_span ⟨i, rfl⟩⟩,
    LinearIndependent.of_comp W.1.subtype x.1.2⟩
  invFun t := ⟨⟨fun i => (t.1 i : V), t.2.map' W.1.subtype W.1.ker_subtype⟩, by
    have : FiniteDimensional K W.1 := Module.Finite.of_finite
    apply Subtype.ext
    change span K (Set.range (W.1.subtype ∘ t.1)) = W.1
    rw [Set.range_comp, Submodule.span_image,
      t.2.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, W.2]),
      Submodule.map_subtype_top]⟩
  left_inv x := rfl
  right_inv t := rfl

/-- **Gauss.** `#{k-dimensional subspaces} · ∏_{i<k} (q^k - q^i) = ∏_{i<k} (q^n - q^i)`. -/
theorem card_subspaces_mul {k : ℕ} (hk : k ≤ finrank K V) :
    Nat.card {W : Submodule K V // finrank K W = k} *
        ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) =
      ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) := by
  classical
  have : Finite (Submodule K V) := Finite.of_injective (fun W : Submodule K V => (W : Set V))
    SetLike.coe_injective
  have : Fintype {W : Submodule K V // finrank K W = k} := Fintype.ofFinite _
  rw [← card_linearIndependent hk,
    Nat.card_congr (Equiv.sigmaFiberEquiv (spanMap (K := K) (V := V) k)).symm, Nat.card_sigma]
  have hW : ∀ W : {W : Submodule K V // finrank K W = k},
      Nat.card {x : {s : Fin k → V // LinearIndependent K s} // spanMap k x = W} =
        ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) := by
    intro W
    rw [Nat.card_congr (fiberEquiv k W)]
    have := card_linearIndependent (K := K) (V := W.1) (k := k) (by rw [W.2])
    rwa [W.2] at this
  rw [Fintype.sum_congr _ _ hW, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- The lines of `V`: `#lines · (q - 1) = q^n - 1`. -/
theorem card_lines_mul (hn : 1 ≤ finrank K V) :
    Nat.card {W : Submodule K V // finrank K W = 1} * (Fintype.card K - 1) =
      Fintype.card K ^ finrank K V - 1 := by
  simpa using card_subspaces_mul (K := K) (V := V) hn

/-- Example: `𝔽₂³` has `7` lines. -/
theorem lines_example :
    Nat.card {W : Submodule (ZMod 2) (Fin 3 → ZMod 2) // finrank (ZMod 2) W = 1} = 7 := by
  have := card_lines_mul (K := ZMod 2) (V := Fin 3 → ZMod 2) (by simp)
  simp only [ZMod.card, Module.finrank_fin_fun] at this
  omega

/-- Control: `𝔽₂²` has `3` lines, which is not the binomial coefficient `C(2, 1) = 2`. -/
theorem lines_control :
    Nat.card {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) // finrank (ZMod 2) W = 1} = 3 ∧
      Nat.choose 2 1 ≠ 3 := by
  refine ⟨?_, by decide⟩
  have := card_lines_mul (K := ZMod 2) (V := Fin 2 → ZMod 2) (by simp)
  simp only [ZMod.card, Module.finrank_fin_fun] at this
  omega

end GraphClassics.GaussianBinomial
