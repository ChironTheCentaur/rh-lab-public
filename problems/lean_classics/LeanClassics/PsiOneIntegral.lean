import LeanClassics.PsiOne

/-!
# ψ₁(x) = ∫₀ˣ ψ(t) dt, and RH ⇔ ∫₀ˣ ψ(t) dt = x²/2 + O(x^{3/2+ε})

`psi1_eq_integral`: for `x ≥ 0`, `∑_{n ≤ x} Λ(n)(x − n) = ∫₀ˣ ψ(t) dt`. On `(0, x]`,
`ψ(t) = ∑_{n ≤ x} Λ(n)·1_{t ≥ n}`, and `∫_{(0, x]} 1_{t ≥ n} dt = |[n, x]| = x − n` for
`1 ≤ n ≤ x`.

`riemannHypothesis_iff_integral_psi_bound`: `PsiOne.riemannHypothesis_iff_psi1_bound` with `ψ₁`
written as the integral.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.PsiOneIntegral

open PsiOne (psi1)

lemma psi_eq_sum {x t : ℝ} (ht : t ∈ Set.Ioc 0 x) :
    Chebyshev.psi t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ => Λ n) t := by
  have ht0 : 0 ≤ t := ht.1.le
  have hI : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by ext k; simp; omega
  rw [Chebyshev.psi, hI]
  have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor ht.2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0).1 (Finset.mem_Icc.1 hn).2
    rw [Set.indicator_of_mem (Set.mem_Ici.2 this)]
  · intro n hn hn'
    have hlt : ⌊t⌋₊ < n := by
      by_contra h
      exact hn' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, by omega⟩)
    have : t < n := Nat.lt_of_floor_lt hlt
    rw [Set.indicator_of_notMem (by simpa using this)]

lemma integral_indicator_Ici {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (c : ℝ) :
    ∫ t in Set.Ioc 0 x, (Set.Ici (n : ℝ)).indicator (fun _ => c) t = c * (x - n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    setIntegral_const]
  have hset : Set.Ici (n : ℝ) ∩ Set.Ioc 0 x = Set.Icc (n : ℝ) x := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [hset, Real.volume_real_Icc_of_le hnx, smul_eq_mul, mul_comm]

/-- **`ψ₁(x) = ∑_{n ≤ x} Λ(n)(x − n) = ∫₀ˣ ψ(t) dt`** for `x ≥ 0`. -/
theorem psi1_eq_integral {x : ℝ} (hx : 0 ≤ x) : psi1 x = ∫ t in (0 : ℝ)..x, Chebyshev.psi t := by
  rw [intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc
    fun t ht => psi_eq_sum ht]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Icc.1 hn
    rw [integral_indicator_Ici hn'.1 ((Nat.le_floor_iff hx).1 hn'.2)]
  · intro n _
    exact (integrableOn_const (by simp)).indicator measurableSet_Ici

/-- **RH ⇔ `∫₀ˣ ψ(t) dt = x²/2 + O(x^{3/2+ε})` for every `ε > 0`.** -/
theorem riemannHypothesis_iff_integral_psi_bound :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => (∫ t in (0 : ℝ)..x, Chebyshev.psi t) - x ^ 2 / 2) =O[atTop]
        fun x : ℝ => x ^ ((3 : ℝ) / 2 + ε) := by
  rw [PsiOne.riemannHypothesis_iff_psi1_bound]
  have he : (fun x : ℝ => psi1 x - x ^ 2 / 2) =ᶠ[atTop]
      fun x : ℝ => (∫ t in (0 : ℝ)..x, Chebyshev.psi t) - x ^ 2 / 2 := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [psi1_eq_integral hx]
  exact forall₂_congr fun ε _ => isBigO_congr he EventuallyEq.rfl

end LeanClassics.PsiOneIntegral
