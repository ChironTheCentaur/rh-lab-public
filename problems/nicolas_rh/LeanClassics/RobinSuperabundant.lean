import LeanClassics.RobinFinite
import LeanClassics.RobinFiniteE

/-!
# Robin's inequality reduces to superabundant numbers

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

* `IsSuperabundant n`: `0 < n` and `σ(k)/k < σ(n)/n` for every `0 < k < n` (Alaoglu–Erdős).
* `robinIneq_of_le_5759`: `RobinIneq n` for `5040 < n ≤ 5759` (chunks of `RobinFiniteE`).
* `sigma_div_lt_of_le_5040`: `σ(m)/m < 19345/5040` for `0 < m ≤ 5040` (`σ(5040)/5040 = 19344/5040`
  is the largest value there).
* `robinStatement_iff_superabundant`: `RobinStatement` holds iff `RobinIneq n` holds for every
  superabundant `n > 5040`.

Proof of the reduction. Let `n > 5040` fail Robin's inequality. By the finite checks `n ≥ 5760`,
so `σ(n)/n ≥ e^γ log log n > 3.843 > 19345/5040`. Let `m` be the least positive integer with
`σ(m)/m ≥ σ(n)/n`. Then `m ≤ n`, `m` is superabundant, and `m > 5040` by the bound above; and
`σ(m)/m ≥ σ(n)/n ≥ e^γ log log n ≥ e^γ log log m`, so `m` fails Robin's inequality too.

This is a reduction only: it does not prove Robin's inequality for any superabundant number, and
it does not prove Robin's criterion (`RobinStatement ↔ RH`).
-/

open Real Finset LeanClassics.EulerGammaBounds LeanClassics.Robin LeanClassics.RobinCheck
open ArithmeticFunction (sigma)

namespace LeanClassics.RobinFinite

/-- `n` is superabundant: `σ(k)/k < σ(n)/n` for every `0 < k < n`. -/
def IsSuperabundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ k : ℕ, 0 < k → k < n → (sigma 1 k : ℝ) / k < (sigma 1 n : ℝ) / n

/-- Robin's inequality for `5040 < n ≤ 5759`. -/
theorem robinIneq_of_le_5759 {n : ℕ} (h1 : 5040 < n) (h2 : n ≤ 5759) : RobinIneq n := by
  rcases Nat.lt_or_ge 5670 n with h | h
  · exact robin_chunk_5671_5759 n h h2
  · exact robin_chunk_5041_5670 n h1 h

/-- `σ(m)/m < 19345/5040` for `0 < m ≤ 5040`. -/
theorem sigma_div_lt_of_le_5040 {m : ℕ} (h0 : 0 < m) (h : m ≤ 5040) :
    (sigma 1 m : ℝ) / m < 19345 / 5040 := by
  have hn : sigma 1 m * 5040 < 19345 * m := by
    rcases Nat.lt_or_ge 2520 m with h' | h'
    · exact abundancy_chunk_2521_5040 m h' h
    · exact abundancy_chunk_1_2520 m h0 h'
  have hm : (0 : ℝ) < m := by exact_mod_cast h0
  have hr : (sigma 1 m : ℝ) * 5040 < 19345 * m := by exact_mod_cast hn
  rw [div_lt_div_iff₀ hm (by norm_num)]
  linarith

/-- `e^γ log log n > 3.843` for `n ≥ 5760`. -/
lemma exp_mul_log_log_gt {n : ℕ} (hn : 5760 ≤ n) :
    (3843 / 1000 : ℝ) < exp eulerMascheroniConstant * log (log n) := by
  have hl := log_smooth 7 2 1 0
  norm_num at hl
  have hlog : (8658 / 1000 : ℝ) ≤ log n := by
    have : log 5760 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  have hll : (2158 / 1000 : ℝ) ≤ log (log n) := by
    have h := log_add_series_le_log (c := 8) (L := 8658 / 1000) (by norm_num) (by norm_num) 3
    have hm := log_le_log (by norm_num) hlog
    norm_num [Finset.sum_range_succ] at h
    linarith [log_two_gt_d9, log_eight_eq]
  have hE := exp_eulerMascheroniConstant_gt
  nlinarith

/-- `log log m ≤ log log n` for `3 ≤ m ≤ n`. -/
lemma log_log_le_log_log {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    log (log (m : ℝ)) ≤ log (log n) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm : 0 < log (m : ℝ) := log_pos (by linarith)
  exact log_le_log hlm (log_le_log (by linarith) (by exact_mod_cast hmn))

/-- `RobinStatement` holds iff Robin's inequality holds at every superabundant `n > 5040`. -/
theorem robinStatement_iff_superabundant :
    RobinStatement ↔ ∀ n : ℕ, IsSuperabundant n → 5040 < n → RobinIneq n := by
  refine ⟨fun h n _ hn => h n hn, fun h => ?_⟩
  intro n hn
  by_contra hfail
  -- `n ≥ 5760` by the finite check
  have hn' : 5760 ≤ n := by
    by_contra hlt
    exact hfail (robinIneq_of_le_5759 hn (by omega))
  have hnr : (0 : ℝ) < n := by positivity
  unfold RobinIneq at hfail
  push Not at hfail
  -- `σ(n)/n ≥ e^γ log log n`
  have hσn : exp eulerMascheroniConstant * log (log n) ≤ (sigma 1 n : ℝ) / n := by
    rw [le_div_iff₀ hnr]; linarith
  -- the least `m > 0` with `σ(m)/m ≥ σ(n)/n`
  have hex : ∃ m : ℕ, 0 < m ∧ (sigma 1 n : ℝ) / n ≤ (sigma 1 m : ℝ) / m :=
    ⟨n, by omega, le_rfl⟩
  classical
  set m := Nat.find hex with hmdef
  obtain ⟨hm0, hmσ⟩ := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex ⟨by omega, le_rfl⟩
  have hsa : IsSuperabundant m := by
    refine ⟨hm0, fun k hk hkm => ?_⟩
    have := Nat.find_min hex hkm
    push Not at this
    exact (this hk).trans_le hmσ
  have h3844 := exp_mul_log_log_gt hn'
  have hm5040 : 5040 < m := by
    by_contra hle
    have := sigma_div_lt_of_le_5040 hm0 (by omega)
    linarith
  have hR := h m hsa hm5040
  unfold RobinIneq at hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hll := log_log_le_log_log (m := m) (n := n) (by omega) hmn
  have hE := exp_pos eulerMascheroniConstant
  have : (sigma 1 m : ℝ) / m < exp eulerMascheroniConstant * log (log n) := by
    rw [div_lt_iff₀ hmr]
    calc (sigma 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m) := hR
      _ ≤ exp eulerMascheroniConstant * m * log (log n) := by gcongr
      _ = exp eulerMascheroniConstant * log (log n) * m := by ring
  linarith

end LeanClassics.RobinFinite
