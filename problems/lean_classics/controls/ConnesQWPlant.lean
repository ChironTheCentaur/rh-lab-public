import LeanClassics.ConnesQW
-- Control for LeanClassics.ConnesQW: every example in part A MUST fail, with its (only) error on the line marked
-- `expect-error`; controls/plant_connes_qw.sh compares the SET of error lines with the set of marked lines. Every
-- example in part B (the true statements, retyped) MUST be accepted.
open Complex Matrix Zeta23 Zeta23.EF LeanClassics.Weil LeanClassics.ConnesQW
open scoped ComplexConjugate ComplexOrder

-- A. Near misses (each is false, or not what is proved).
-- A1. PSD without RH.
example {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) : (QW L N).PosSemidef :=
  QW_posSemidef_of_RH (by assumption) hEF N -- expect-error
-- A2. PSD without the explicit-formula hypothesis.
example (hRH : RiemannHypothesis) {L : ℝ} (N : ℕ) : (QW L N).PosSemidef :=
  QW_posSemidef_of_RH hRH (by assumption) N -- expect-error
-- A3. Positive DEFINITE (false in general: not proved, and CCM's ground state eigenvalue is tiny).
example (hRH : RiemannHypothesis) {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) : (QW L N).PosDef :=
  QW_posSemidef_of_RH hRH hEF N -- expect-error
-- A4. Strict positivity of the zero side (false: f = 0).
example (hRH : RiemannHypothesis) (f : ℝ → ℂ) : 0 < Z.W f f := W_self_nonneg hRH f -- expect-error
-- A5. The quadratic form against conj x in place of x.
example {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) (x : Idx N → ℂ) :
    star x ⬝ᵥ (QW L N *ᵥ x) = Z.W (trigComb L N (star x)) (trigComb L N (star x)) :=
  star_dotProduct_QW_mulVec hEF N x -- expect-error
-- A6. Entry (n, m) as QW(U_n, U_m) (the transposed Gram convention).
example (L : ℝ) (N : ℕ) (n m : Idx N) :
    QW L N n m = weilForm (trigBasis L n) (trigBasis L m) := rfl -- expect-error
-- A7. Hermitian without the hypothesis.
example (L : ℝ) (N : ℕ) : (QW L N).IsHermitian := QW_isHermitian (by assumption) N -- expect-error

-- B. Positive controls: the true statements and definitions, retyped, are accepted.
example (hRH : RiemannHypothesis) {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) : (QW L N).PosSemidef :=
  QW_posSemidef_of_RH hRH hEF N
example (hRH : RiemannHypothesis) (f : ℝ → ℂ) : 0 ≤ Z.W f f := W_self_nonneg hRH f
example {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) (x : Idx N → ℂ) :
    star x ⬝ᵥ (QW L N *ᵥ x) = Z.W (trigComb L N x) (trigComb L N x) :=
  star_dotProduct_QW_mulVec hEF N x
example (L : ℝ) (N : ℕ) (n m : Idx N) :
    QW L N n m = weilForm (trigBasis L m) (trigBasis L n) := rfl
example (L : ℝ) (n : ℤ) : trigBasis L n = Set.indicator (Set.Icc (-(L / 2)) (L / 2))
    (fun y => ((Real.sqrt L)⁻¹ : ℂ) * cexp (2 * Real.pi * I * n * ((y : ℂ) + L / 2) / L)) := rfl
example (f g : ℝ → ℂ) : weilForm f g = weilDistribution (weilTest f g) := rfl
