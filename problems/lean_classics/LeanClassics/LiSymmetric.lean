import LeanClassics.LiCriterion

/-
Li's coefficients as Li's symmetric complex sum (X.-J. Li, J. Number Theory 65 (1997) 325–333;
E. Bombieri and J. C. Lagarias, J. Number Theory 77 (1999) 274–287):

  λ_n = lim_{T → ∞} ∑_{|Im ρ| ≤ T} m_ρ (1 − (1 − 1/ρ)ⁿ),

the sum over the distinct nontrivial zeros ρ of ζ with |Im ρ| ≤ T, each weighted by its multiplicity
m_ρ = `(analyticOrderAt riemannZeta ρ).toNat`. `LiCriterion.lean` defines λ_n (`liCoeff`) as the
absolutely convergent sum of the REAL parts m_ρ Re(1 − (1 − 1/ρ)ⁿ); this file identifies the two.

Proof. ζ(s̄) = conj ζ(s) (Mathlib `riemannZeta_conj`) and the order of vanishing is conjugation-invariant
(zeta23 `analyticOrderAt_zeta_conj`), so ρ ↦ ρ̄ is a multiplicity-preserving involution of each window
{|Im ρ| ≤ T}. The summand at ρ̄ is the conjugate of the summand at ρ, so every window sum is real
(`liSymSum_im`), and its real part is a finite partial sum of the absolutely summable series defining
λ_n. The windows exhaust the zeros, so the partial sums tend to λ_n (`tendsto_liSymSum`).
-/

open Complex Filter Topology

noncomputable section

namespace LeanClassics.Li

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.ZeroSum

/-- The conjugate of a nontrivial zero is a nontrivial zero. -/
def conjZ (ρ : StripZero) : StripZero :=
  ⟨(starRingEnd ℂ) ρ.1, by rw [_root_.riemannZeta_conj, ρ.2.1, map_zero], by
    simpa using ρ.2.2.1, by simpa using ρ.2.2.2⟩

@[simp] lemma conjZ_val (ρ : StripZero) : (conjZ ρ).1 = (starRingEnd ℂ) ρ.1 := rfl

@[simp] lemma conjZ_conjZ (ρ : StripZero) : conjZ (conjZ ρ) = ρ :=
  Subtype.ext (by simp)

lemma ne_one (ρ : StripZero) : ρ.1 ≠ 1 := by
  intro h; have := ρ.2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this

/-- Conjugation preserves multiplicities. -/
lemma mult_conjZ (ρ : StripZero) : mult (conjZ ρ) = mult ρ := by
  simp only [mult, conjZ_val, Zeta23.analyticOrderAt_zeta_conj (ne_one ρ)]

lemma finite_absIm_le (T : ℝ) : {ρ : StripZero | |ρ.1.im| ≤ T}.Finite := by
  have hw := zetaZeroConfig.finite_window (-T - 1) T
  refine (hw.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  have hρ' : |ρ.1.im| ≤ T := hρ
  refine ⟨ρ.2, ?_, ?_⟩ <;> [linarith [neg_abs_le ρ.1.im]; linarith [le_abs_self ρ.1.im]]

/-- The zeros with |Im ρ| ≤ T. -/
def window (T : ℝ) : Finset StripZero := (finite_absIm_le T).toFinset

lemma mem_window {T : ℝ} {ρ : StripZero} : ρ ∈ window T ↔ |ρ.1.im| ≤ T := by
  simp [window]

lemma conjZ_mem_window {T : ℝ} {ρ : StripZero} (h : ρ ∈ window T) : conjZ ρ ∈ window T := by
  rw [mem_window] at h ⊢
  simpa using h

/-- **Li's symmetric sum** ∑_{|Im ρ| ≤ T} m_ρ (1 − (1 − 1/ρ)ⁿ), a complex number. -/
def liSymSum (n : ℕ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ window T, ((mult ρ : ℝ) : ℂ) * (1 - (1 - 1 / ρ.1) ^ n)

/-- The summand at ρ̄ is the conjugate of the summand at ρ. -/
lemma summand_conjZ (n : ℕ) (ρ : StripZero) :
    ((mult (conjZ ρ) : ℝ) : ℂ) * (1 - (1 - 1 / (conjZ ρ).1) ^ n)
      = (starRingEnd ℂ) (((mult ρ : ℝ) : ℂ) * (1 - (1 - 1 / ρ.1) ^ n)) := by
  rw [mult_conjZ, conjZ_val]
  simp [map_mul, map_sub, map_pow]

/-- Every window sum is fixed by complex conjugation. -/
lemma conj_liSymSum (n : ℕ) (T : ℝ) : (starRingEnd ℂ) (liSymSum n T) = liSymSum n T := by
  rw [liSymSum, map_sum]
  refine Finset.sum_nbij' conjZ conjZ (fun ρ h => conjZ_mem_window h)
    (fun ρ h => conjZ_mem_window h) (fun ρ _ => conjZ_conjZ ρ) (fun ρ _ => conjZ_conjZ ρ) ?_
  intro ρ _
  rw [summand_conjZ]

/-- Li's symmetric window sums are real. -/
theorem liSymSum_im (n : ℕ) (T : ℝ) : (liSymSum n T).im = 0 :=
  Complex.conj_eq_iff_im.1 (conj_liSymSum n T)

lemma liSymSum_re (n : ℕ) (T : ℝ) :
    (liSymSum n T).re = ∑ ρ ∈ window T, mult ρ * term n ρ.1 := by
  rw [liSymSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Complex.re_ofReal_mul, term]

lemma liSymSum_eq_ofReal (n : ℕ) (T : ℝ) :
    liSymSum n T = ((∑ ρ ∈ window T, mult ρ * term n ρ.1 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, liSymSum_re]
  · rw [Complex.ofReal_im, liSymSum_im]

lemma tendsto_window : Tendsto window atTop atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun s => ?_
  refine ⟨∑ ρ ∈ s, |ρ.1.im|, fun T hT ρ hρ => ?_⟩
  rw [mem_window]
  exact (Finset.single_le_sum (f := fun ρ : StripZero => |ρ.1.im|) (fun _ _ => abs_nonneg _) hρ).trans hT

/-- **Li's coefficients as Li's symmetric sum**: for every n,
  ∑_{|Im ρ| ≤ T} m_ρ (1 − (1 − 1/ρ)ⁿ) → λ_n as T → ∞,
where λ_n = `liCoeff n` is the absolutely convergent sum of the real parts. -/
theorem tendsto_liSymSum (n : ℕ) : Tendsto (liSymSum n) atTop (𝓝 (liCoeff n : ℂ)) := by
  have h : Tendsto (fun T => ∑ ρ ∈ window T, mult ρ * term n ρ.1) atTop (𝓝 (liCoeff n)) :=
    (hasSum_li n).comp tendsto_window
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h
  refine h2.congr fun T => ?_
  simp only [Function.comp_apply]
  rw [liSymSum_eq_ofReal]

end LeanClassics.Li
