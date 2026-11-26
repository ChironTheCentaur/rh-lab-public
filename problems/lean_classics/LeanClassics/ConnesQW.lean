import LeanClassics.WeilConverse

/-!
# Connes' matrix `QW_λ^N` as the Weil form on the trigonometric basis; RH ⇒ `QW_λ^N` positive semidefinite

Connes–Consani–Moscovici (arXiv:2511.22755, "CCM") restrict Weil's quadratic form to the span of the
trigonometric basis of `L²([λ⁻¹, λ], d*u)`:
`V_n(u) = U_n(log(λu))`, `U_n(y) = L^{-1/2} e^{2πiny/L}` on `[0, L]`, `L = 2 log λ` (so `x = λ² = e^L`), `|n| ≤ N`.
In the additive variable `y = log u ∈ [−L/2, L/2]` this is
`trigBasis L n y = L^{-1/2} e^{2πin(y + L/2)/L}` on `[−L/2, L/2]` and `0` outside (the phase `e^{iπn} = (−1)^n`
is CCM's; `problems/connes_approximants/qw_literature_check.py` shows that without it the entries with `n + m` odd
change sign against the certified W1 matrix).

Weil's form is `QW(f, g) = weilDistribution (f ⋆ g̃)` (`g̃(u) = conj g(−u)`; `weilDistribution` is the arithmetic side
of the explicit formula, `LeanClassics.Weil.weilDistribution` = zeta23's `literatureRHS`, Iwaniec–Kowalski Thm 5.12).
`QW L N` is its Gram matrix, entry `(n, m) = QW(U_m, U_n)`, so that `star x ⬝ᵥ (QW L N *ᵥ x) = QW(F, F)` for
`F = Σ_m x_m U_m`.

## What is proved

* `W_self_nonneg`: under RH, `0 ≤ Z.W f f` for EVERY `f : ℝ → ℂ` (no regularity: the zero side
  `Σ_ρ m_ρ |h_f(γ_ρ)|²` is a sum of nonnegative reals, and a non-summable `tsum` is `0`).
* `star_dotProduct_QW_mulVec`: under `TrigWindowEF L`, `star x ⬝ᵥ (QW L N *ᵥ x) = Z.W F F`, `F = trigComb L N x`.
* `QW_isHermitian`: under `TrigWindowEF L`, `QW L N` is Hermitian.
* `QW_posSemidef_of_RH`: **RH ⇒ `(QW L N).PosSemidef`** for every `L` and `N`, under `TrigWindowEF L`.

## The hypothesis (a named `Prop`, NOT proved here)

`TrigWindowEF L`: for all `m n : ℤ`, the zero sum `Σ_ρ Wsummand U_m U_n ρ` is summable and Weil's explicit formula
`weilDistribution (U_m ⋆ Ũ_n) = Z.W U_m U_n` holds. This is the explicit formula for the test function
`k = U_m ⋆ Ũ_n`, which is Lipschitz, piecewise smooth, supported in `[−L, L]`, but NOT `C²` (it has corners at
`0, ±L`): zeta23's `WeilEF.EF_lit_zetaZeroConfig` covers only `C²_c`, so this regularity step is the open rung.
Weil's explicit formula is classical for this class (Weil 1952; Barner 1981 for test functions of bounded
variation); it is not formalised here.

Not touched: the identification of `QW L N` with CvS's form (11) (`q_ii = a_i`, `q_ij = (b_i − b_j)/(i − j)`, CCM
Lemma 2.3), which would join this file to `problems/connes_cvs`.
-/

noncomputable section

open Complex MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder Real

namespace LeanClassics.ConnesQW

open Zeta23 Zeta23.EF LeanClassics.Weil

/-- CCM's trigonometric basis in the additive variable `y = log u`:
`U_n(y) = L^{-1/2} e^{2πin(y + L/2)/L}` on `[−L/2, L/2]`, `0` outside. -/
def trigBasis (L : ℝ) (n : ℤ) : ℝ → ℂ :=
  Set.indicator (Set.Icc (-(L / 2)) (L / 2))
    (fun y => ((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * π * I * n * ((y : ℂ) + L / 2) / L))

/-- The index set `{n : ℤ | −N ≤ n ≤ N}`. -/
abbrev Idx (N : ℕ) := {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) N}

/-- Weil's quadratic form `QW(f, g) = W(f ⋆ g̃)` (CCM (3.12): `QW(f, g) = Ψ(f ⋆ g*)`). -/
def weilForm (f g : ℝ → ℂ) : ℂ := weilDistribution (weilTest f g)

/-- **Connes' matrix `QW_λ^N`**: the Gram matrix of Weil's form on `U_{−N}, …, U_N`, entry `(n, m) = QW(U_m, U_n)`. -/
def QW (L : ℝ) (N : ℕ) : Matrix (Idx N) (Idx N) ℂ :=
  fun n m => weilForm (trigBasis L m) (trigBasis L n)

/-- `F = Σ_m x_m U_m`. -/
def trigComb (L : ℝ) (N : ℕ) (x : Idx N → ℂ) : ℝ → ℂ :=
  fun y => ∑ m, x m * trigBasis L m y

/-- **Hypothesis (regularity rung, open)**: Weil's explicit formula, with an absolutely summable zero side, for the
test functions `U_m ⋆ Ũ_n` of the window of length `L`. -/
def TrigWindowEF (L : ℝ) : Prop :=
  ∀ m n : ℤ, Summable (fun ρ : Z.carrier => Z.Wsummand (trigBasis L m) (trigBasis L n) ρ) ∧
    weilForm (trigBasis L m) (trigBasis L n) = Z.W (trigBasis L m) (trigBasis L n)

/-! ### The basis is integrable against `e^{izu}` -/

lemma integrable_trigBasis_mul_cexp (L : ℝ) (n : ℤ) (z : ℂ) :
    Integrable (fun u : ℝ => trigBasis L n u * cexp (I * z * u)) := by
  have hc : Continuous (fun u : ℝ =>
      ((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * π * I * n * ((u : ℂ) + L / 2) / L) * cexp (I * z * u)) := by
    fun_prop
  have h : (fun u : ℝ => trigBasis L n u * cexp (I * z * u)) = Set.indicator (Set.Icc (-(L / 2)) (L / 2))
      (fun u : ℝ => ((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * π * I * n * ((u : ℂ) + L / 2) / L) * cexp (I * z * u)) := by
    funext u
    simp only [trigBasis, Set.indicator]
    split_ifs <;> simp
  rw [h, integrable_indicator_iff measurableSet_Icc]
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

lemma paperFT_trigComb (L : ℝ) (N : ℕ) (x : Idx N → ℂ) (z : ℂ) :
    paperFT (trigComb L N x) z = ∑ m, x m * paperFT (trigBasis L m) z := by
  simp only [paperFT, trigComb, Finset.sum_mul]
  rw [integral_finsetSum _ (fun m _ => by
    simpa [mul_assoc] using (integrable_trigBasis_mul_cexp L m z).const_mul (x m))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1; funext u; ring

/-! ### RH ⇒ the zero side of Weil's form is nonnegative, for every `f` -/

/-- Under RH, `Z.W f f = Σ_ρ m_ρ |h_f(γ_ρ)|²` is real and `≥ 0`, for every `f : ℝ → ℂ`. -/
theorem W_self_nonneg (hRH : RiemannHypothesis) (f : ℝ → ℂ) : 0 ≤ Z.W f f := by
  rw [ZeroConfig.W]
  have hterm : ∀ ρ : Z.carrier, Z.Wsummand f f ρ
      = (((Z.mult ρ : ℝ) * Complex.normSq (paperFT f (gammaOf ρ)) : ℝ) : ℂ) := by
    intro ρ
    rw [ZeroConfig.Wsummand, conj_gammaOf_of_re (re_eq_half_of_RH hRH ρ), mul_assoc, Complex.mul_conj]
    push_cast
    ring
  rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.zero_le_real.2 (tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))

/-! ### The quadratic form of `QW L N` is Weil's form of `F = Σ x_m U_m` -/

lemma Wsummand_trigComb (L : ℝ) (N : ℕ) (x : Idx N → ℂ) (ρ : ℂ) :
    Z.Wsummand (trigComb L N x) (trigComb L N x) ρ
      = ∑ n : Idx N, conj (x n) * ∑ m : Idx N, Z.Wsummand (trigBasis L m) (trigBasis L n) ρ * x m := by
  simp only [ZeroConfig.Wsummand, paperFT_trigComb, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Under `TrigWindowEF L`, the quadratic form of `QW L N` at `x` is `Z.W F F`, `F = Σ_m x_m U_m`. -/
theorem star_dotProduct_QW_mulVec {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) (x : Idx N → ℂ) :
    star x ⬝ᵥ (QW L N *ᵥ x) = Z.W (trigComb L N x) (trigComb L N x) := by
  have hQ : ∀ n m : Idx N, QW L N n m = ∑' ρ : Z.carrier, Z.Wsummand (trigBasis L m) (trigBasis L n) ρ :=
    fun n m => (hEF m n).2
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, hQ]
  rw [ZeroConfig.W]
  simp_rw [Wsummand_trigComb]
  have hs : ∀ n m : Idx N, Summable (fun ρ : Z.carrier =>
      Z.Wsummand (trigBasis L m) (trigBasis L n) ρ * x m) := fun n m => ((hEF m n).1).mul_right _
  rw [Summable.tsum_finsetSum (fun (n : Idx N) _ => (summable_sum fun (m : Idx N) _ => hs n m).mul_left _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun (m : Idx N) _ => hs n m)]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_mul_right]

/-- Under `TrigWindowEF L`, `QW L N` is Hermitian (from `W(g, f) = conj W(f, g)`, `Weil.W_swap`). -/
theorem QW_isHermitian {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) : (QW L N).IsHermitian := by
  ext n m
  simp only [Matrix.conjTranspose_apply, QW, RCLike.star_def]
  rw [(hEF n m).2, (hEF m n).2, W_swap]
  simp

/-- **RH ⇒ Connes' matrix `QW_λ^N` is positive semidefinite**, for every window length `L` and every `N`, given the
explicit formula for the window's basis test functions (`TrigWindowEF L`). -/
theorem QW_posSemidef_of_RH (hRH : RiemannHypothesis) {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) :
    (QW L N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (QW_isHermitian hEF N) fun x => ?_
  rw [star_dotProduct_QW_mulVec hEF]
  exact W_self_nonneg hRH _

end LeanClassics.ConnesQW
