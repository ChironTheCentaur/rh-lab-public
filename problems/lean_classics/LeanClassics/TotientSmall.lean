import LeanClassics.AbundancyMono
import LeanClassics.SigmaTotientBounds

/-!
# `σ(n)/n` is unbounded along every tail, and `φ(n)/n` gets arbitrarily small along every tail

`exists_ge_sigma_one_gt`: for every real `C` and natural `N` there is `n ≥ N` with `σ(n) > C n`,
where `σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

`exists_ge_totient_lt`: for every real `ε > 0` and natural `N` there is `n ≥ N` with `φ(n) < ε n`.

Proof. `AbundancyUnbounded.exists_sigma_one_gt` gives `n ≥ 1` with `σ(n) > C n`, and
`AbundancyMono.sigma_one_div_le_of_dvd` moves it to the multiple `N n ≥ N`. For `φ`, take
`σ(n) > n/ε`; then `SigmaTotientBounds.sigma_mul_totient_le` (`σ(n) φ(n) ≤ n²`) gives
`φ(n) < ε n`.
-/

noncomputable section

namespace LeanClassics.TotientSmall

/-- For every `C` and `N` there is `n ≥ N` with `σ(n) > C n`. -/
theorem exists_ge_sigma_one_gt (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ C * n < (ArithmeticFunction.sigma 1 n : ℝ) := by
  obtain ⟨n, hn, hC⟩ := LeanClassics.AbundancyUnbounded.exists_sigma_one_gt C
  set m := (N + 1) * n
  have hm : m ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero N) (by omega)
  have hmN : N ≤ m := by
    calc N ≤ N + 1 := Nat.le_succ N
      _ ≤ (N + 1) * n := Nat.le_mul_of_pos_right _ hn
  refine ⟨m, hmN, Nat.one_le_iff_ne_zero.mpr hm, ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : C < (ArithmeticFunction.sigma 1 n : ℝ) / n := by rwa [lt_div_iff₀ hnr]
  have h2 := LeanClassics.AbundancyMono.sigma_one_div_le_of_dvd (Dvd.intro_left (N + 1) rfl) hm
  rw [← lt_div_iff₀ hmr]
  linarith

/-- For every `ε > 0` and `N` there is `n ≥ N` with `φ(n) < ε n`. -/
theorem exists_ge_totient_lt {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ (n.totient : ℝ) < ε * n := by
  obtain ⟨n, hnN, hn, hσ⟩ := exists_ge_sigma_one_gt ε⁻¹ N
  refine ⟨n, hnN, hn, ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hle := LeanClassics.SigmaTotientBounds.sigma_mul_totient_le n
  have hσpos : (0 : ℝ) < ArithmeticFunction.sigma 1 n := by
    have : (0 : ℝ) < ε⁻¹ * n := by positivity
    linarith
  have hφ : (0 : ℝ) ≤ n.totient := Nat.cast_nonneg _
  by_contra hcon
  have hcon' : ε * n ≤ (n.totient : ℝ) := not_lt.mp hcon
  have h1 : ε⁻¹ * n * (ε * n) < (ArithmeticFunction.sigma 1 n : ℝ) * n.totient :=
    mul_lt_mul hσ hcon' (by positivity) hσpos.le
  have h2 : ε⁻¹ * n * (ε * n) = (n : ℝ) ^ 2 := by field_simp
  linarith

end LeanClassics.TotientSmall
