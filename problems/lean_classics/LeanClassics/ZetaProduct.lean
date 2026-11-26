/-
Hadamard's product for ζ (Davenport, Multiplicative Number Theory, ch. 12, (11)): for every s ≠ 1,

  ζ(s) = e^{bs} / (2(s − 1) Γ(s/2 + 1)) · ∏_ρ (1 − s/ρ) e^{s/ρ},   b = log 2π − 1 − γ/2,

the product over the nontrivial zeros of ζ repeated according to multiplicity (convergent for every s by
`hasProd_xi`). With Mathlib's convention 1/Γ = 0 at the poles of Γ, the identity also holds at the trivial
zeros s = −2, −4, …

Proof: ξ(s) = s(s − 1)/2 · π^{−s/2} Γ(s/2) ζ(s) and s/2 · Γ(s/2) = Γ(s/2 + 1), with the product for ξ
(`hasProd_xi`, ∏ = 2ξ(s)e^{(1 + γ/2 − ½ log 4π)s}); the cases s = 0 and s = −2n are checked directly.
-/
import LeanClassics.HadamardProduct
import LeanClassics.ZetaPartialFractions

open Complex Filter Topology

noncomputable section

namespace LeanClassics.ZeroSum

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- The constant b = log 2π − 1 − γ/2. -/
def bconst : ℝ := Real.log (2 * Real.pi) - 1 - Real.eulerMascheroniConstant / 2

lemma bconst_eq : bconst = -dav + Real.log Real.pi / 2 := by
  have h4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have h2 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  rw [bconst, dav, h4, h2]; ring

lemma P_zero : P 0 = 1 := by simp [P, fac]

lemma zeta_product_generic {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hg : Gammaℝ s ≠ 0) :
    riemannZeta s = cexp (bconst * s) / (2 * (s - 1)) * (Gamma (s / 2 + 1))⁻¹ * P s := by
  rw [riemannZeta_eq_xi h0 h1]
  have hPQ : P s = Q s := congrFun P_eq_Q s
  rw [hPQ, Q]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG2 : Gamma (s / 2) ≠ 0 := by
    intro e; apply hg; rw [Gammaℝ_def, e, mul_zero]
  have hGa : Gamma (s / 2 + 1) = s / 2 * Gamma (s / 2) := Gamma_add_one _ (by simpa using h0)
  have hcp : (Real.pi : ℂ) ^ (-s / 2) = cexp (-(Real.log Real.pi * (s / 2))) := by
    rw [cpow_def_of_ne_zero hpi, Complex.ofReal_log Real.pi_pos.le]; congr 1; ring
  have hb : cexp (bconst * s) = cexp (-(dav * s)) * cexp (Real.log Real.pi * (s / 2)) := by
    rw [← Complex.exp_add, bconst_eq]; push_cast; ring_nf
  rw [Gammaℝ_def, hcp, hGa, hb, Complex.exp_neg, Complex.exp_neg]
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hE := Complex.exp_ne_zero ((dav : ℂ) * s)
  have hL := Complex.exp_ne_zero ((Real.log Real.pi : ℂ) * (s / 2))
  field_simp

/-- **Hadamard's product for ζ** (Davenport ch. 12 (11)): for every s ≠ 1,
  ζ(s) = e^{bs}/(2(s − 1)) · Γ(s/2 + 1)⁻¹ · ∏_ρ (1 − s/ρ)e^{s/ρ},  b = log 2π − 1 − γ/2,
the product over the zeros of ζ in the open critical strip, each repeated (analyticOrderAt ζ ρ) times
(it converges for every s: `hasProd_xi`). -/
theorem riemannZeta_eq_hadamard_product {s : ℂ} (h1 : s ≠ 1) :
    riemannZeta s =
      cexp (((Real.log (2 * Real.pi) - 1 - Real.eulerMascheroniConstant / 2 : ℝ) : ℂ) * s)
        / (2 * (s - 1)) * (Gamma (s / 2 + 1))⁻¹ *
        ∏' k : Σ ρ : StripZero, Fin (analyticOrderAt riemannZeta ρ.1).toNat,
          (1 - s / k.1.1) * cexp (s / k.1.1) := by
  show riemannZeta s = cexp (bconst * s) / (2 * (s - 1)) * (Gamma (s / 2 + 1))⁻¹ * P s
  by_cases h0 : s = 0
  · subst h0
    rw [P_zero, riemannZeta_zero]; norm_num [Gamma_one]
  by_cases hg : Gammaℝ s = 0
  · obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    rcases n with _ | n
    · exact absurd (by simpa using hn) h0
    · have hz : riemannZeta s = 0 := by
        rw [hn]; convert riemannZeta_neg_two_mul_nat_add_one n using 2; push_cast; ring
      have hΓ : Gamma (s / 2 + 1) = 0 := by
        rw [hn]
        convert Gamma_neg_nat_eq_zero n using 2; push_cast; ring
      rw [hz, hΓ, inv_zero, mul_zero, zero_mul]
  exact zeta_product_generic h0 h1 hg

end LeanClassics.ZeroSum
