import BallRivoalFC.SprangL15

/-!
# Rung R5b: the Hurwitz sum `∑_{j=1}^{u} ζ(i, j/u) = u^i ζ(i)`

Sprang, arXiv:1802.09410v1, §3 p. 9: `∑_{j=1}^{D−1} ζ(i, j/D) = (D^i − 1) ζ(i)`, and for `d ∣ D`,
`∑_{j=1}^{D/d−1} ζ(i, jd/D) = ((D/d)^i − 1) ζ(i)`. Mathlib only; hypotheses `2 ≤ i` (summability) and `1 ≤ u`.

* `sum_hurwitzR_Icc`: `∑_{j=1}^{u} hurwitzR i (j/u) = u^i · zetaR i` (reindex `N = m u + j` by
  `Nat.divModEquiv u : ℕ ≃ ℕ × Fin u`).
* `hurwitzR_one`: `hurwitzR i 1 = zetaR i` (`zetaR`'s `n = 0` term is `1/0^i = 0`, `1 ≤ i`).
* `sum_hurwitzR_Ico`: `∑_{j=1}^{u−1} hurwitzR i (j/u) = (u^i − 1) · zetaR i`.
* `sum_hurwitzR_divisor`: Sprang's divisor form, `d ∣ D`, `1 ≤ D`.
* `sum_hurwitzR_sprang`: the form R8 consumes. With `D = 2^{m+1}` and `d = 2^{m−β}` (`β ≤ m`), the arguments
  `d j / D` and the weight `((2^i)^{β+1} − 1)` are exactly `Endgame.form`'s.
-/

namespace BallRivoalFC

open Finset

lemma zetaR_eq_tsum_succ {i : ℕ} (hi : 1 ≤ i) : zetaR i = ∑' N : ℕ, 1 / ((N : ℝ) + 1) ^ i := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ i) ∨ ¬ Summable (fun n : ℕ => 1 / (n : ℝ) ^ i) := em _
  unfold zetaR
  rcases hs with hs | hs
  · rw [hs.tsum_eq_zero_add]
    simp [zero_pow (by omega : i ≠ 0)]
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable]
    intro h
    apply hs
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ i) 1).mp
    exact this (by simpa using h)

/-- `ζ(i, 1) = ζ(i)`. -/
theorem hurwitzR_one {i : ℕ} (hi : 1 ≤ i) : hurwitzR i 1 = zetaR i := by
  rw [zetaR_eq_tsum_succ hi]; rfl

lemma summable_succ_pow {i : ℕ} (hi : 2 ≤ i) : Summable (fun N : ℕ => 1 / ((N : ℝ) + 1) ^ i) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ i) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega))
  simpa using h

/-- One residue class: `ζ(i, (k+1)/u) = u^i ∑_m 1/(m u + k + 1)^i`. -/
lemma hurwitzR_succ_div {i u k : ℕ} (hu : 1 ≤ u) :
    hurwitzR i (((k : ℝ) + 1) / u) = (u : ℝ) ^ i * ∑' m : ℕ, 1 / (((m * u + k : ℕ) : ℝ) + 1) ^ i := by
  unfold hurwitzR
  rw [← tsum_mul_left]
  congr 1
  funext m
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  have : (m : ℝ) + ((k : ℝ) + 1) / u = ((((m * u + k : ℕ) : ℝ) + 1)) / u := by
    push_cast; field_simp; ring
  rw [this, div_pow, one_div_div, mul_one_div]

/-- **Hurwitz sum.** `∑_{j=1}^{u} ζ(i, j/u) = u^i ζ(i)` for `i ≥ 2`, `u ≥ 1`. -/
theorem sum_hurwitzR_Icc {i u : ℕ} (hi : 2 ≤ i) (hu : 1 ≤ u) :
    ∑ j ∈ Icc 1 u, hurwitzR i ((j : ℝ) / u) = (u : ℝ) ^ i * zetaR i := by
  have : NeZero u := ⟨by omega⟩
  set g : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1) ^ i with hg
  have hsum : Summable g := summable_succ_pow hi
  have hzeta : zetaR i = ∑' N, g N := zetaR_eq_tsum_succ (by omega)
  -- reindex `N = m u + r`
  have hre : ∑' N, g N = ∑ r : Fin u, ∑' m : ℕ, g (m * u + r) := by
    rw [← (Nat.divModEquiv u).symm.tsum_eq g]
    have hs' : Summable (g ∘ (Nat.divModEquiv u).symm) :=
      hsum.comp_injective (Nat.divModEquiv u).symm.injective
    rw [Summable.tsum_prod (f := fun c => g ((Nat.divModEquiv u).symm c)) hs']
    simp only [Nat.divModEquiv_symm_apply, tsum_fintype]
    rw [Summable.tsum_finsetSum]
    intro r _
    exact hsum.comp_injective (fun a b h => by
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) (by omega))
  have hshift : ∑ j ∈ Icc 1 u, hurwitzR i ((j : ℝ) / u) = ∑ k ∈ range u, hurwitzR i (((k : ℝ) + 1) / u) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring_nf
  rw [hshift, hzeta, hre, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hurwitzR_succ_div hu]

/-- `∑_{j=1}^{u−1} ζ(i, j/u) = (u^i − 1) ζ(i)`. -/
theorem sum_hurwitzR_Ico {i u : ℕ} (hi : 2 ≤ i) (hu : 1 ≤ u) :
    ∑ j ∈ Ico 1 u, hurwitzR i ((j : ℝ) / u) = ((u : ℝ) ^ i - 1) * zetaR i := by
  have h := sum_hurwitzR_Icc hi hu
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hu] at h
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  rw [div_self hu0, hurwitzR_one (by omega)] at h
  linarith

/-- Sprang's divisor form: for `d ∣ D`, `∑_{j=1}^{D/d−1} ζ(i, dj/D) = ((D/d)^i − 1) ζ(i)`. -/
theorem sum_hurwitzR_divisor {i D d : ℕ} (hi : 2 ≤ i) (hD : 1 ≤ D) (hd : d ∣ D) :
    ∑ j ∈ Ico 1 (D / d), hurwitzR i (((d * j : ℕ) : ℝ) / D) = (((D / d : ℕ) : ℝ) ^ i - 1) * zetaR i := by
  obtain ⟨u, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have hu : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  rw [Nat.mul_div_cancel_left _ hd0, ← sum_hurwitzR_Ico hi hu]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  push_cast
  rw [mul_div_mul_left _ _ this]

/-- The form R8 uses: `D = 2^{m+1}`, `d = 2^{m−β}`, `β ≤ m`; weight `(2^i)^{β+1} − 1` as in `Endgame.form`. -/
theorem sum_hurwitzR_sprang {i m β : ℕ} (hi : 2 ≤ i) (hβ : β ≤ m) :
    ∑ j ∈ Ico 1 (2 ^ (β + 1)), hurwitzR i (((2 ^ (m - β) * j : ℕ) : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) =
      (((2 : ℝ) ^ i) ^ (β + 1) - 1) * zetaR i := by
  have hdvd : 2 ^ (m - β) ∣ 2 ^ (m + 1) := pow_dvd_pow 2 (by omega)
  have hq : 2 ^ (m + 1) / 2 ^ (m - β) = 2 ^ (β + 1) := by
    rw [Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
  have h := sum_hurwitzR_divisor hi (Nat.one_le_two_pow) hdvd
  rw [hq] at h
  rw [h]
  push_cast
  rw [← pow_mul, ← pow_mul]
  ring_nf

end BallRivoalFC
