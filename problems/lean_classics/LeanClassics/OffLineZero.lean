import LeanClassics.UnifyMaster
import LeanClassics.LiWeak
import LeanClassics.LiFormula
import LeanClassics.LiSymmetric

/-!
# What one zero off the critical line forces (working backwards from a counterexample to RH)

Fix a nontrivial zero ρ = β + iγ of ζ with β > 1/2 (`ρ : StripZero`, `1/2 < ρ.1.re`). This file collects, as
Lean theorems, what such a zero forces through results already in the library. It proves nothing about
whether such a zero exists.

* `riemannHypothesis_iff_forall_re_le_half`: RH holds iff the class is empty, i.e. every zero in the strip has
  Re ρ ≤ 1/2. So a constraint empties the class exactly when it implies RH.
* `quadruple`: ρ̄, 1 − ρ and 1 − ρ̄ are zeros too (conjugation and the functional equation).
* `re_le_zeroAbscissa`, `not_zeroFreeRight`: Θ ≥ β, so ζ has a zero right of every line b < β.
* `not_psi_row`, `not_mertens_row`, `not_piLi_row`, `not_redheffer_row`, `not_bagchi_row`: for every b < β the
  rows of `UnifyMaster.master_tfae_full b` fail; five are spelled out (every row fails, by `tfae_forall_not`).
* `one_lt_liRate`: the Li rate |ρ|/|1 − ρ| is > 1 exactly because β > 1/2.
* `liCoeff_le_neg_liRate_pow`: λ_n ≤ −(|ρ|/|1 − ρ|)ⁿ/4 for arbitrarily large n. The rate is ρ's own:
  (|ρ|/|1 − ρ|)² = 1 + (2β − 1)/((1 − β)² + γ²), so a zero high up is seen by Li's coefficients only at
  exponentially small relative rate ≈ (2β − 1)/(2γ²) per step.

Proof of the last: apply `Li.exists_liCoeff_le_neg_pow_ge` to the reflected zero ρ' = 1 − ρ̄ (Re ρ' < 1/2), whose
rate is |1 − 1/ρ'| = |−ρ̄/(1 − ρ̄)| = |ρ|/|1 − ρ|, and use Mⁿ ≥ (|ρ|/|1 − ρ|)ⁿ.
-/

open Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.OffLine

open LeanClassics.ZeroSum LeanClassics.Li LeanClassics.Abscissa LeanClassics.UnifyMaster LeanClassics.SBMGen

/-- In a TFAE list, one false member makes every member false. -/
theorem tfae_forall_not {l : List Prop} (h : l.TFAE) {p : Prop} (hp : p ∈ l) (hn : ¬p) :
    ∀ q ∈ l, ¬q :=
  fun q hq hq' => hn ((h p hp q hq).2 hq')

/-- **The counterexample class is empty iff RH.** -/
theorem riemannHypothesis_iff_forall_re_le_half :
    RiemannHypothesis ↔ ∀ ρ : StripZero, ρ.1.re ≤ 1 / 2 := by
  rw [riemannHypothesis_iff_zeroAbscissa_eq_half]
  constructor
  · intro h ρ
    rw [← h]
    exact nontrivial_re_le zeroFreeRight_zeroAbscissa ρ.2
  · intro h
    have hz : ZeroFreeRight (1 / 2) := zeroFreeRight_of_nontrivial fun ρ hρ => h ⟨ρ, hρ⟩
    exact le_antisymm ((zeroFreeRight_iff_zeroAbscissa_le _).1 hz) half_le_zeroAbscissa

variable (ρ : StripZero)

/-- ρ̄, 1 − ρ and 1 − ρ̄ are zeros in the strip as well. -/
theorem quadruple :
    riemannZeta ((starRingEnd ℂ) ρ.1) = 0 ∧ riemannZeta (1 - ρ.1) = 0 ∧
      riemannZeta (1 - (starRingEnd ℂ) ρ.1) = 0 := by
  refine ⟨(conjZ ρ).2.1, ?_, (reflZ ρ).2.1⟩
  have h := (reflZ (conjZ ρ)).2.1
  simpa [reflZ, conjZ] using h

/-- Θ ≥ Re ρ. -/
theorem re_le_zeroAbscissa : ρ.1.re ≤ zeroAbscissa :=
  nontrivial_re_le zeroFreeRight_zeroAbscissa ρ.2

/-- ζ has a zero right of every line b < Re ρ. -/
theorem not_zeroFreeRight {b : ℝ} (hb : b < ρ.1.re) : ¬ZeroFreeRight b :=
  fun h => absurd (nontrivial_re_le h ρ.2) (not_le.2 hb)

theorem not_zeroAbscissa_le {b : ℝ} (hb : b < ρ.1.re) : ¬zeroAbscissa ≤ b :=
  fun h => not_zeroFreeRight ρ hb ((zeroFreeRight_iff_zeroAbscissa_le b).2 h)

/-- von Koch row (18) fails below Re ρ. -/
theorem not_psi_row {b : ℝ} (hb : b < ρ.1.re) :
    ¬∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  fun h => not_zeroAbscissa_le ρ hb (((master_tfae_full b).out 2 18).2 h)

/-- Mertens row (7) fails below Re ρ. -/
theorem not_mertens_row {b : ℝ} (hb : b < ρ.1.re) :
    ¬∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b + ε) :=
  fun h => not_zeroAbscissa_le ρ hb (((master_tfae_full b).out 2 7).2 h)

/-- π − Li row (20) fails below Re ρ. -/
theorem not_piLi_row {b : ℝ} (hb : b < ρ.1.re) :
    ¬∀ ε > 0, (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  fun h => not_zeroAbscissa_le ρ hb (((master_tfae_full b).out 2 20).2 h)

/-- Redheffer row (9) fails below Re ρ. -/
theorem not_redheffer_row {b : ℝ} (hb : b < ρ.1.re) :
    ¬∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b + ε) :=
  fun h => not_zeroAbscissa_le ρ hb (((master_tfae_full b).out 2 9).2 h)

/-- Bagchi row (29): ζ is not strongly recurrent on any strip b < Re s < 1 with 1/2 ≤ b < Re ρ. -/
theorem not_bagchi_row {b : ℝ} (hb : b < ρ.1.re) :
    ¬(1 / 2 ≤ b ∧ BagchiRecurrence.StronglyRecurrent b) :=
  fun h => not_zeroAbscissa_le ρ hb (((master_tfae_full b).out 2 29).2 h)

/-- The Li rate of ρ, |ρ|/|1 − ρ|. -/
def liRate : ℝ := ‖ρ.1‖ / ‖1 - ρ.1‖

lemma one_sub_ne_zero : 1 - ρ.1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [ρ.2.2.2]

/-- (|ρ|/|1 − ρ|)² = 1 + (2β − 1)/((1 − β)² + γ²). -/
theorem liRate_sq : liRate ρ ^ 2 = 1 + (2 * ρ.1.re - 1) / ((1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2) := by
  have hpos : 0 < (1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by
    have : 0 < 1 - ρ.1.re := by linarith [ρ.2.2.2]
    positivity
  have h1 : ‖1 - ρ.1‖ ^ 2 = (1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h0 : ‖ρ.1‖ ^ 2 = ρ.1.re ^ 2 + ρ.1.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [liRate, div_pow, h1, h0]
  field_simp
  ring

/-- The rate exceeds 1 exactly when Re ρ > 1/2. -/
theorem one_lt_liRate (h : 1 / 2 < ρ.1.re) : 1 < liRate ρ := by
  have hpos : 0 < (1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by
    have : 0 < 1 - ρ.1.re := by linarith [ρ.2.2.2]
    positivity
  have hsq : 1 < liRate ρ ^ 2 := by
    rw [liRate_sq]
    have : 0 < (2 * ρ.1.re - 1) / ((1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2) := div_pos (by linarith) hpos
    linarith
  have h0 : 0 ≤ liRate ρ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- The reflected zero 1 − ρ̄ has Li rate |1 − 1/(1 − ρ̄)| = |ρ|/|1 − ρ|. -/
lemma norm_w_reflZ : ‖1 - 1 / (reflZ ρ).1‖ = liRate ρ := by
  have hne : (1 : ℂ) - (starRingEnd ℂ) ρ.1 ≠ 0 := by
    have := one_sub_ne_zero ρ
    intro h; apply this
    have h' := congrArg (starRingEnd ℂ) h
    simpa using h'
  have e : (1 : ℂ) - 1 / (reflZ ρ).1 = -((starRingEnd ℂ) ρ.1 / (1 - (starRingEnd ℂ) ρ.1)) := by
    show (1 : ℂ) - 1 / (1 - (starRingEnd ℂ) ρ.1) = _
    field_simp
    ring
  have e2 : (1 : ℂ) - (starRingEnd ℂ) ρ.1 = (starRingEnd ℂ) (1 - ρ.1) := by simp
  rw [e, norm_neg, norm_div, e2, Complex.norm_conj, Complex.norm_conj, liRate]

/-- **Li's coefficients see an off-line zero at its own rate:** λ_n ≤ −(|ρ|/|1 − ρ|)ⁿ/4 for arbitrarily
large n. -/
theorem liCoeff_le_neg_liRate_pow (h : 1 / 2 < ρ.1.re) :
    ∀ L : ℕ, ∃ n ≥ L, liCoeff n ≤ -(liRate ρ ^ n / 4) := by
  have hre : (reflZ ρ).1.re < 1 / 2 := by
    show (1 - (starRingEnd ℂ) ρ.1).re < 1 / 2
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  obtain ⟨M, -, hM, hneg⟩ := exists_liCoeff_le_neg_pow_ge hre
  rw [norm_w_reflZ] at hM
  intro L
  obtain ⟨n, hn, hle⟩ := hneg L
  refine ⟨n, hn, le_trans hle ?_⟩
  have h0 : 0 ≤ liRate ρ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have := pow_le_pow_left₀ h0 hM n
  linarith

end LeanClassics.OffLine
