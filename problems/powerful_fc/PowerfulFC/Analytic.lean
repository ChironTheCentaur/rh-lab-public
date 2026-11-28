import PowerfulFC.Count

/-!
# The two real estimates behind Erdős–Szekeres

* `sqrt_floor_div_cube`: with `N = ⌊x⌋₊` and `b ≥ 1`, `⌊√(N / b³)⌋ ≤ √x / (b √b) ≤ ⌊√(N / b³)⌋ + 1`.
* `tail_le`: `∑_{b > K} g(b) ≤ 2 / √K` for `0 ≤ g(b) ≤ 1 / (b √b)` and `K ≥ 1`, by telescoping
  `1 / ((m+1) √(m+1)) ≤ 2 (1/√m − 1/√(m+1))`.
-/

open Finset Real

namespace PowerfulFC

lemma sqrt_floor_div_cube {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : 0 < b) :
    (Nat.sqrt (⌊x⌋₊ / b ^ 3) : ℝ) ≤ √x / (b * √b) ∧
      √x / (b * √b) ≤ (Nat.sqrt (⌊x⌋₊ / b ^ 3) : ℝ) + 1 := by
  set N := ⌊x⌋₊
  set f := Nat.sqrt (N / b ^ 3)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : 0 < (b : ℝ) * √b := mul_pos hbR (Real.sqrt_pos.2 hbR)
  have hc2 : ((b : ℝ) * √b) ^ 2 = (b : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hbR.le]; ring
  have hb3 : 0 < b ^ 3 := pow_pos hb 3
  constructor
  · rw [le_div_iff₀ hc]
    have hf0 : (0 : ℝ) ≤ f * (b * √b) := by positivity
    rw [Real.le_sqrt hf0 hx, mul_pow, hc2]
    have h1 : f ^ 2 * b ^ 3 ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self N (b ^ 3))
    have h2 : ((f ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le hx)
  · rw [div_le_iff₀ hc]
    have hf0 : (0 : ℝ) ≤ (f + 1) * (b * √b) := by positivity
    rw [Real.sqrt_le_left hf0, mul_pow, hc2]
    have h1 : N / b ^ 3 + 1 ≤ (f + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h2 : N < (N / b ^ 3 + 1) * b ^ 3 := by
      have := Nat.lt_div_mul_add (a := N) hb3
      linarith
    have h3 : N + 1 ≤ (f + 1) ^ 2 * b ^ 3 :=
      h2.trans_le (Nat.mul_le_mul_right _ h1)
    have h4 : ((N + 1 : ℕ) : ℝ) ≤ (((f + 1) ^ 2 * b ^ 3 : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    exact (Nat.lt_floor_add_one x).le.trans h4

lemma telescope_step {m : ℝ} (hm : 1 ≤ m) :
    1 / ((m + 1) * √(m + 1)) ≤ 2 * (1 / √m - 1 / √(m + 1)) := by
  have hm0 : 0 < m := by linarith
  set s := √m with hs
  set t := √(m + 1) with ht
  have hs0 : 0 < s := Real.sqrt_pos.2 hm0
  have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm0.le
  have ht2 : t ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hm1 : m + 1 = t ^ 2 := ht2.symm
  rw [hm1]
  have e : 2 * (1 / s - 1 / t) = 2 * (t - s) / (s * t) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  -- 1 * (s t) ≤ 2 (t - s) t² t, using (t - s)(t + s) = 1
  have hdiff : (t - s) * (t + s) = 1 := by nlinarith
  have htms : 0 < t - s := by nlinarith
  nlinarith [mul_pos hs0 ht0, mul_pos htms ht0, mul_pos (mul_pos htms ht0) ht0]

lemma tail_le {g : ℕ → ℝ} (hg0 : ∀ b, 0 ≤ g b) (hg : ∀ b, 0 < b → g b ≤ 1 / (b * √b))
    {K : ℕ} (hK : 1 ≤ K) : ∑' i, g (i + (K + 1)) ≤ 2 / √K := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set u : ℕ → ℝ := fun i => 1 / √((i : ℝ) + K)
  have hstep : ∀ i, g (i + (K + 1)) ≤ 2 * (u i - u (i + 1)) := by
    intro i
    have h1 := hg (i + (K + 1)) (by omega)
    have h2 := telescope_step (m := (i : ℝ) + K) (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith)
    simp only [u]
    push_cast at h1 h2 ⊢
    have e1 : (i : ℝ) + (K + 1) = (i : ℝ) + K + 1 := by ring
    have e2 : ((i : ℝ) + 1 + K) = (i : ℝ) + K + 1 := by ring
    rw [e1] at h1; rw [e2]; linarith
  refine Real.tsum_le_of_sum_range_le (fun i => hg0 _) fun n => ?_
  calc ∑ i ∈ range n, g (i + (K + 1)) ≤ ∑ i ∈ range n, 2 * (u i - u (i + 1)) :=
        sum_le_sum fun i _ => hstep i
    _ = 2 * (u 0 - u n) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 2 * u 0 := by
        have : 0 ≤ u n := by simp only [u]; positivity
        linarith
    _ = 2 / √K := by simp [u, div_eq_mul_inv]

end PowerfulFC
