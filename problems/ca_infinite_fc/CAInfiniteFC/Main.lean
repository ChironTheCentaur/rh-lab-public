import Mathlib
import LeanClassics.AbundancyUnbounded

/-!
# Infinitely many colossally abundant numbers (Alaoglu–Erdős 1944), in formal-conjectures' wording

`CAInfiniteFC.infinite_colossallyAbundant` is, token for token, the statement of
`ColossallyAbundantNumber.infinite_colossallyAbundant` in google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`, commit `ea8e3e19`, category research solved,
proof `sorry`), with their `IsColossallyAbundant` read as `CAInfiniteFC.IsColossallyAbundant`, whose body is copied
verbatim below (Apache-2.0, The Formal Conjectures Authors). formal-conjectures is on another Lean toolchain and
cannot be imported here.

Proof (unconditional, elementary). Write `f ε k = σ(k) / k^(1+ε)`.

* `σ(k)/k ≤ 1 + log k` for `k ≥ 1` (`σ(k)/k = ∑_{d ∣ k} 1/d ≤ H(k) ≤ 1 + log k`).
* Decay: for `ε > 0`, `f ε k ≤ (1 + 2/ε) / k^(ε/2)` (from `log x ≤ x^(ε/2) / (ε/2)`), so `f ε k` is eventually
  below any `c > 0`, in particular below `f ε 2 = 3 / 2^(1+ε)`.
* Hence for every `ε > 0` the maximum of `f ε` over `k > 1` is attained (finite search below the decay point).
* Given `N`, let `A = 1 + log (max N 1)`, so `σ(k)/k ≤ A` for `1 ≤ k ≤ N`. `σ(n)/n` is unbounded
  (`LeanClassics.AbundancyUnbounded.exists_sigma_one_gt`), so some `m` has `σ(m)/m = r A` with `r > 1`.
  With `ε = log r / (2 log m)`, `m^ε = √r < r`, so `f ε m > A ≥ f ε k` for every `1 < k ≤ N`.
  A maximizer `n` of `f ε` therefore has `n > N`, and it is colossally abundant at `ε`.
-/

open scoped ArithmeticFunction.sigma
open Finset Filter

noncomputable section

namespace CAInfiniteFC

/-- formal-conjectures' `ColossallyAbundantNumber.IsColossallyAbundant`, copied verbatim (Apache-2.0,
The Formal Conjectures Authors). -/
def IsColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

/-- The quantity maximized: `σ(k) / k^(1+ε)`. -/
def f (ε : ℝ) (k : ℕ) : ℝ := (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε)

lemma f_nonneg (ε : ℝ) (k : ℕ) : 0 ≤ f ε k := by
  unfold f; positivity

/-- `σ(k)/k ≤ 1 + log k` for `k ≥ 1`. -/
theorem sigma_div_le_one_add_log {k : ℕ} (hk : 1 ≤ k) :
    (σ 1 k : ℝ) / k ≤ 1 + Real.log k := by
  rw [LeanClassics.AbundancyUnbounded.sigma_one_div_eq (by omega)]
  refine le_trans ?_ (harmonic_le_one_add_log k)
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [← one_div]
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => by positivity
  have hd' := Nat.mem_divisors.mp hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd'.1 (by omega), Nat.le_of_dvd (by omega) hd'.1⟩

/-- `f ε k = (σ(k)/k) / k^ε` for `k ≥ 1`. -/
lemma f_eq {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    f ε k = ((σ 1 k : ℝ) / k) / (k : ℝ) ^ ε := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold f
  rw [Real.rpow_add hkpos, Real.rpow_one, div_div]

/-- For `ε ≥ 0` and `k ≥ 1`, `f ε k ≤ σ(k)/k`. -/
lemma f_le_sigma_div {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    f ε k ≤ (σ 1 k : ℝ) / k := by
  rw [f_eq hk]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ ε := Real.one_le_rpow hk1 hε
  exact div_le_self (by positivity) h1

/-- Decay: for `ε > 0` and `k ≥ 1`, `f ε k ≤ (1 + 2/ε) / k^(ε/2)`. -/
theorem f_le_decay {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    f ε k ≤ (1 + 2 / ε) / (k : ℝ) ^ (ε / 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set y := (k : ℝ) ^ (ε / 2) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hk1 (by linarith)
  have hypos : 0 < y := by linarith
  have hsq : (k : ℝ) ^ ε = y * y := by
    rw [hy, ← Real.rpow_add hkpos]; ring_nf
  have hlog : Real.log k ≤ y / (ε / 2) := Real.log_le_rpow_div hkpos.le (by linarith)
  have hlog' : Real.log k ≤ 2 / ε * y := by
    rw [div_div_eq_mul_div] at hlog; linarith [show y * 2 / ε = 2 / ε * y by ring]
  rw [f_eq hk, hsq]
  have hs := sigma_div_le_one_add_log hk
  have hnum : (σ 1 k : ℝ) / k ≤ (1 + 2 / ε) * y := by
    have : 1 ≤ y := hy1
    nlinarith [show (0 : ℝ) < 2 / ε by positivity]
  rw [div_le_div_iff₀ (by positivity) hypos]
  nlinarith

/-- For `ε > 0` and `c > 0`, `f ε k ≤ c` for all large `k`. -/
theorem eventually_f_le {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℕ, ∀ k : ℕ, B ≤ k → f ε k ≤ c := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually_ge_atTop ((1 + 2 / ε) / c))
  refine ⟨max B 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hyk := hB k (le_trans (le_max_left _ _) hk)
  have hC : 0 < 1 + 2 / ε := by positivity
  have hy : 0 < (k : ℝ) ^ (ε / 2) := lt_of_lt_of_le (by positivity) hyk
  refine le_trans (f_le_decay hε hk1) ?_
  rw [div_le_iff₀ hy]
  rw [div_le_iff₀ hc] at hyk
  linarith

lemma f_two_pos (ε : ℝ) : 0 < f ε 2 := by
  unfold f
  rw [show σ 1 2 = 3 by decide]
  positivity

/-- For every `ε > 0`, `f ε` attains its maximum over `k > 1`. -/
theorem exists_maximizer {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, 1 < k → f ε k ≤ f ε n := by
  obtain ⟨B, hB⟩ := eventually_f_le hε (f_two_pos ε)
  have hne : (Icc 2 (max B 2)).Nonempty := ⟨2, mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  obtain ⟨n, hn, hmax⟩ := exists_max_image (Icc 2 (max B 2)) (f ε) hne
  refine ⟨n, by have := (mem_Icc.mp hn).1; omega, fun k hk => ?_⟩
  by_cases hkB : k ≤ max B 2
  · exact hmax k (mem_Icc.mpr ⟨hk, hkB⟩)
  · have h2 := hmax 2 (mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩)
    exact le_trans (hB k (by omega)) h2

/-- For every `N` there is `ε > 0` and `m > 1` with `f ε m > f ε k` for every `1 < k ≤ N`. -/
theorem exists_eps_beat (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m : ℕ, 1 < m ∧ ∀ k : ℕ, 1 < k → k ≤ N → f ε k < f ε m := by
  set A : ℝ := 1 + Real.log (max N 1 : ℕ) with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ Real.log (max N 1 : ℕ) := Real.log_nonneg (by exact_mod_cast le_max_right N 1)
    linarith
  have hApos : 0 < A := by linarith
  -- every `1 ≤ k ≤ N` has `σ(k)/k ≤ A`
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ N → (σ 1 k : ℝ) / k ≤ A := by
    intro k hk1 hkN
    refine le_trans (sigma_div_le_one_add_log hk1) ?_
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have : Real.log k ≤ Real.log (max N 1 : ℕ) :=
      Real.log_le_log hkpos (by exact_mod_cast le_trans hkN (le_max_left N 1))
    linarith
  obtain ⟨m, hm1, hmA⟩ := LeanClassics.AbundancyUnbounded.exists_sigma_one_gt A
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set s : ℝ := (σ 1 m : ℝ) / m with hs
  have hsA : A < s := by rw [hs, lt_div_iff₀ hmpos]; exact hmA
  -- `m ≠ 1` since `σ(1)/1 = 1 ≤ A`
  have hm2 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · have hm : m = 1 := le_antisymm h hm1
      subst hm
      simp [hs] at hsA
      linarith
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm2)
  set r : ℝ := s / A with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hApos]; linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  set ε : ℝ := Real.log r / (2 * Real.log m) with hε
  have hεpos : 0 < ε := by positivity
  -- `m^ε = exp(log r / 2) < r`
  have hmε : (m : ℝ) ^ ε < r := by
    rw [Real.rpow_def_of_pos hmpos]
    have : Real.log m * ε = Real.log r / 2 := by
      rw [hε]; field_simp
    rw [this]
    calc Real.exp (Real.log r / 2) < Real.exp (Real.log r) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = r := Real.exp_log (by linarith)
  have hfm : A < f ε m := by
    rw [f_eq hm1, ← hs, lt_div_iff₀ (Real.rpow_pos_of_pos hmpos ε)]
    calc A * (m : ℝ) ^ ε < A * r := mul_lt_mul_of_pos_left hmε hApos
      _ = s := by rw [hr]; field_simp
  refine ⟨ε, hεpos, m, hm2, fun k hk hkN => ?_⟩
  exact lt_of_le_of_lt (le_trans (f_le_sigma_div hεpos.le (by omega)) (hsmall k (by omega) hkN)) hfm

/-- **Alaoglu–Erdős (1944)**: infinitely many integers satisfy `IsColossallyAbundant`. formal-conjectures'
`ColossallyAbundantNumber.infinite_colossallyAbundant`, token for token. -/
theorem infinite_colossallyAbundant :
    {n : ℕ | IsColossallyAbundant n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨ε, hε, m, hm, hbeat⟩ := exists_eps_beat N
  obtain ⟨n, hn, hmax⟩ := exists_maximizer hε
  refine ⟨n, ⟨hn, ε, hε, fun k hk => hmax k hk⟩, ?_⟩
  by_contra hnN'
  have hnN : n ≤ N := not_lt.mp hnN'
  have h1 := hbeat n hn hnN
  have h2 := hmax m hm
  linarith

end CAInfiniteFC
