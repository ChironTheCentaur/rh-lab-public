import LeanClassics.PsiOmegaPM
import LeanClassics.MertensOmegaPM

/-!
# Ω± from any zero: `ψ(x) − x` and `M(x)` are `Ω±(x^θ)` for every `θ < Re ρ`

`psi_sub_omega_pm_of_zero`, `mertens_omega_pm_of_zero`: if `ζ(ρ) = 0` and `0 ≤ θ < Re ρ`, then for
every real `c`, `ψ(n) − n` (resp. `M(n)`) exceeds `c n^θ` for infinitely many `n` and is below
`−c n^θ` for infinitely many `n`. `PsiOmegaPM` and `MertensOmegaPM` are the case of a zero on
`Re s = 1/2`; here any zero with `Re ρ > θ` is used, so a zero off the critical line would give
`Ω±(x^θ)` for every `θ < Re ρ`.

Proof. A one-sided bound `c n^θ + ε A(n) ≥ 0` for `n ≥ N₀` rules out zeros with `Re s > θ`
(`PsiOmegaPM.riemannZeta_ne_zero`, `MertensOmegaPM.riemannZeta_ne_zero`, which need `θ < 1`; here
`θ < Re ρ < 1` since ζ has no zeros on `Re s ≥ 1`).
-/

open Filter
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.OmegaOfZero

lemma re_lt_one {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ

lemma ne_one {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ ≠ 1 := by
  rintro rfl; exact riemannZeta_one_ne_zero hρ

/-- A zero `ρ` with `Re ρ > θ ≥ 0` rules out `c n^θ + ε (ψ(n) − n) ≥ 0` for all `n ≥ N₀`. -/
theorem psi_not_eventually_bound_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ c : ℝ} {N₀ : ℕ}
    {ε : ℝ} (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < ρ.re)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + ε * (Chebyshev.psi n - n)) : False := by
  have hb : ∀ n, 0 ≤ PsiOmegaPM.b θ c N₀ ε n := by
    intro n
    simp only [PsiOmegaPM.b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  exact PsiOmegaPM.riemannZeta_ne_zero θ c N₀ ε hε hθ0 (hθ.trans (re_lt_one hρ)) hb hθ
    (ne_one hρ) hρ

/-- A zero `ρ` with `Re ρ > θ ≥ 0` rules out `c n^θ + ε M(n) ≥ 0` for all `n ≥ N₀`. -/
theorem mertens_not_eventually_bound_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ c : ℝ}
    {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < ρ.re)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + ε * ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) : False := by
  have hb : ∀ n, 0 ≤ MertensOmegaPM.b θ c N₀ ε n := by
    intro n
    simp only [MertensOmegaPM.b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  exact MertensOmegaPM.riemannZeta_ne_zero θ c N₀ ε hε hθ0 (hθ.trans (re_lt_one hρ)) hb hθ
    (ne_one hρ) hρ

/-- **`ψ(x) − x = Ω±(x^θ)` for every `θ < Re ρ`**, `ρ` any zero of ζ. -/
theorem psi_sub_omega_pm_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < ρ.re) (c : ℝ) :
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < Chebyshev.psi n - n) ∧
      (∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ)) := by
  constructor
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine psi_not_eventually_bound_of_zero hρ (c := c) (N₀ := N₀ + 1) (ε := -1) (by norm_num)
      hθ0 hθ fun n hn => ?_
    have : ¬ c * (n : ℝ) ^ θ < Chebyshev.psi n - n := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | c * (n : ℝ) ^ θ < Chebyshev.psi n - n} from hlt); omega
    linarith [not_lt.mp this]
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine psi_not_eventually_bound_of_zero hρ (c := c) (N₀ := N₀ + 1) (ε := 1) one_ne_zero
      hθ0 hθ fun n hn => ?_
    have : ¬ Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ)} from hlt); omega
    linarith [not_lt.mp this]

/-- **`M(x) = Ω±(x^θ)` for every `θ < Re ρ`**, `ρ` any zero of ζ. -/
theorem mertens_omega_pm_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < ρ.re) (c : ℝ) :
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) ∧
      (∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < -(c * (n : ℝ) ^ θ)) := by
  constructor
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine mertens_not_eventually_bound_of_zero hρ (c := c) (N₀ := N₀ + 1) (ε := -1)
      (by norm_num) hθ0 hθ fun n hn => ?_
    have : ¬ c * (n : ℝ) ^ θ < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | c * (n : ℝ) ^ θ < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)}
        from hlt); omega
    linarith [not_lt.mp this]
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine mertens_not_eventually_bound_of_zero hρ (c := c) (N₀ := N₀ + 1) (ε := 1) one_ne_zero
      hθ0 hθ fun n hn => ?_
    have : ¬ ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < -(c * (n : ℝ) ^ θ) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < -(c * (n : ℝ) ^ θ)}
        from hlt); omega
    linarith [not_lt.mp this]

end LeanClassics.OmegaOfZero
