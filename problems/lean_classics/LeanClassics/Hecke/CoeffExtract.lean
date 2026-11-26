import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Complex.Exponential

/-!
# H-23 rung 5b: coefficients of a generating function `∑ Aᵢ e^{Bᵢ t}`

Rung 5 reads the harmonic theta series `∑_z z^ℓ e^{-π x |z|²}` off the generating function
`t ↦ ∑_z e^{-π x |z|²} e^{-π x z t}` as its `ℓ`-th derivative at `t = 0`. This file proves the generic step: for a
family with `∑ ‖Aᵢ‖ e^{‖Bᵢ‖ R} < ∞` for every `R`, the series `t ↦ ∑ Aᵢ e^{Bᵢ t}` may be differentiated term by
term any number of times:

  `iteratedDeriv k (fun t => ∑' i, A i * cexp (B i * t)) t₀ = ∑' i, A i * B i ^ k * cexp (B i * t₀)`.

From Mathlib's `iteratedDerivWithin_tsum` on `univ`, with the bound
`‖Aᵢ Bᵢ^k e^{Bᵢ t}‖ ≤ k! ‖Aᵢ‖ e^{‖Bᵢ‖ (R + 1)}` for `‖t‖ ≤ R`.
-/

namespace HeckeInfType

open Complex

noncomputable section

lemma norm_coeff_term_le {A B t : ℂ} {R : ℝ} (ht : ‖t‖ ≤ R) (k : ℕ) :
    ‖A * B ^ k * cexp (B * t)‖ ≤ (k.factorial : ℝ) * (‖A‖ * Real.exp (‖B‖ * (R + 1))) := by
  have hB : ‖B‖ ^ k ≤ k.factorial * Real.exp ‖B‖ := by
    have := Real.pow_div_factorial_le_exp (x := ‖B‖) (norm_nonneg B) k
    rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos : (0 : ℝ) < k.factorial)] at this
    linarith
  have hE : ‖cexp (B * t)‖ ≤ Real.exp (‖B‖ * R) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (B * t).re ≤ ‖B * t‖ := Complex.re_le_norm _
      _ = ‖B‖ * ‖t‖ := norm_mul _ _
      _ ≤ ‖B‖ * R := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_pow]
  have h2 : Real.exp (‖B‖ * (R + 1)) = Real.exp ‖B‖ * Real.exp (‖B‖ * R) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  calc ‖A‖ * ‖B‖ ^ k * ‖cexp (B * t)‖ ≤ ‖A‖ * (k.factorial * Real.exp ‖B‖) * Real.exp (‖B‖ * R) := by
        gcongr
    _ = _ := by ring

lemma iteratedDeriv_coeff_term (A B : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => A * cexp (B * t)) = fun t => A * B ^ k * cexp (B * t) := by
  funext t
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  ring

/-- **Term-by-term differentiation of `∑ Aᵢ e^{Bᵢ t}`.** -/
theorem iteratedDeriv_tsum_coeff {ι : Type*} (A B : ι → ℂ)
    (hA : ∀ R : ℝ, Summable fun i => ‖A i‖ * Real.exp (‖B i‖ * R)) (k : ℕ) (t₀ : ℂ) :
    iteratedDeriv k (fun t => ∑' i, A i * cexp (B i * t)) t₀ =
      ∑' i, A i * B i ^ k * cexp (B i * t₀) := by
  have hit : ∀ i m, iteratedDerivWithin m (fun z => A i * cexp (B i * z)) Set.univ =
      fun t => A i * B i ^ m * cexp (B i * t) := by
    intro i m
    rw [iteratedDerivWithin_univ, iteratedDeriv_coeff_term]
  rw [← iteratedDerivWithin_univ]
  rw [iteratedDerivWithin_tsum k isOpen_univ (Set.mem_univ t₀)]
  · exact tsum_congr (fun i => by rw [hit])
  · intro t _
    refine Summable.of_norm_bounded ((hA (‖t‖ + 1)).mul_left (Nat.factorial 0 : ℝ)) (fun i => ?_)
    simpa using norm_coeff_term_le (A := A i) (B := B i) (le_refl ‖t‖) 0
  · intro m _ _
    simp_rw [hit]
    refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ (fun K _ hK => ?_)
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    exact ⟨fun i => (m.factorial : ℝ) * (‖A i‖ * Real.exp (‖B i‖ * (R + 1))),
      (hA (R + 1)).mul_left _, fun i t ht => norm_coeff_term_le (hR t ht) m⟩
  · intro i m r _ _
    rw [hit]
    fun_prop

/-- The `k`-th coefficient at `t = 0`. -/
theorem iteratedDeriv_tsum_coeff_zero {ι : Type*} (A B : ι → ℂ)
    (hA : ∀ R : ℝ, Summable fun i => ‖A i‖ * Real.exp (‖B i‖ * R)) (k : ℕ) :
    iteratedDeriv k (fun t => ∑' i, A i * cexp (B i * t)) 0 = ∑' i, A i * B i ^ k := by
  rw [iteratedDeriv_tsum_coeff A B hA k 0]
  simp

end

end HeckeInfType
