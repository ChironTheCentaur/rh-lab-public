import BallRivoalFC.SprangR

/-!
# Rung R4a: Sprang Lemma 1.4, corrected range

Sprang, arXiv:1802.09410v1, §1 p. 5. Mathlib only; no hypotheses beyond `1 ≤ D`, `3D ≤ s`, `1 ≤ n`.

**As printed** (`k, l ≤ n`, `1 ≤ j ≤ D`) the lemma is false at `k = 0, l = n` (`controls/sprangR_examples.py`;
`exR_lemma14_printed_false` below). **What Lemma 1.5 uses** is the range `l ≤ k`, proved here:

* `sprang_lemma14`: for every expansion `R_n^{(D)}(t) = ∑_{i=1}^{s} ∑_{k=0}^{n} a_{i,k}/(t+k)^i`, and
  `k ≤ n`, `l ≤ k`, `1 ≤ j ≤ D`: `d_n^s ∑_{i=1}^{s} a_{i,k}/(l + j/D)^i ∈ ℤ`.

Proof, one prime `p` at a time, in the `p`-adic norm `|·|` with `N = |d_n|`. Put `x = l + j/D`.
* `|x| ≥ N`: each term `a_{i,k}/x^i` has `|·| ≤ N^{−(s−i)} N^{−i} = N^{−s}` (Lemma 1.3 integrality).
* `|x| < N`: `t₀ = x − k` is a zero of the numerator `∏_{m=0}^{3Dn} (t − n + m/D)` (at `m = D(n+k−l) − j`, which is
  in range exactly because `l ≤ k` and `n ≥ 1`), and a good point: for `k' ≠ k`, `|x + (k' − k)| ≥ |k' − k| ≥ N`
  (ultrametric, `k' − k ∣ d_n`). So `0 = ∑_{k'} ∑_i a_{i,k'}/(x + k' − k)^i`; isolating `k' = k` writes the target
  as minus the other rows, each term of which has `|·| ≤ N^{−s}` by the same bound.
* `isZ_of_padicNorm_le_one`: a rational with `|q|_p ≤ 1` at every prime is an integer.
-/

namespace BallRivoalFC

open Finset

/-- A rational number whose `p`-adic norm is at most `1` at every prime is an integer. -/
theorem isZ_of_padicNorm_le_one {q : ℚ} (h : ∀ p : ℕ, p.Prime → padicNorm p q ≤ 1) : IsZ q := by
  by_cases hden : q.den = 1
  · exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  exfalso
  set p := q.den.minFac
  have hp : p.Prime := Nat.minFac_prime hden
  have := Fact.mk hp
  have hpd : p ∣ q.den := Nat.minFac_dvd _
  have hpn : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 hpd
    rw [q.reduced] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have h1 : padicNorm p (q.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hpn
  have h2 : padicNorm p (q.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
  have h3 : 0 < padicNorm p (q.den : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (by exact_mod_cast q.den_nz)))
  have hq : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  have := h p hp
  rw [hq, h1, div_le_one h3] at this
  linarith

section padic

variable {p : ℕ} [Fact p.Prime]

lemma padicNorm_pow' (y : ℚ) : ∀ i : ℕ, padicNorm p (y ^ i) = padicNorm p y ^ i
  | 0 => by simp
  | i + 1 => by rw [pow_succ, padicNorm.mul, padicNorm_pow' y i, pow_succ]

lemma dn_ne_zero (n : ℕ) : dn n ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Icc 1 n) (f := id)).mp h
  simp only [id] at hx0
  subst hx0
  simp at hx

/-- `|d_n|_p ≤ |m|_p` for `1 ≤ m ≤ n`, since `m ∣ d_n`. -/
lemma padicNorm_dn_le {n m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) :
    padicNorm p (dn n : ℚ) ≤ padicNorm p (m : ℚ) := by
  obtain ⟨c, hc⟩ := dvd_dn h1 h2
  rw [hc, Nat.cast_mul, padicNorm.mul]
  calc padicNorm p (m : ℚ) * padicNorm p (c : ℚ) ≤ padicNorm p (m : ℚ) * 1 :=
        mul_le_mul_of_nonneg_left (padicNorm.of_nat c) (padicNorm.nonneg _)
    _ = _ := mul_one _

/-- `|d_n|_p ≤ |k' − k|_p` for distinct `k, k' ≤ n`. -/
lemma padicNorm_dn_le_sub {n k k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n) (hne : k' ≠ k) :
    padicNorm p (dn n : ℚ) ≤ padicNorm p ((k' : ℚ) - k) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show (k' : ℚ) - k = -((k - k' : ℕ) : ℚ) by rw [Nat.cast_sub h.le]; ring, padicNorm.neg]
    exact padicNorm_dn_le (by omega) (by omega)
  · rw [← Nat.cast_sub h.le]
    exact padicNorm_dn_le (by omega) (by omega)

/-- One term: if `N^{s−i} |α| ≤ 1` and `|y| ≥ N > 0` then `|α / y^i| ≤ N^{−s}`. -/
lemma padicNorm_term_le {N : ℚ} (hN : 0 < N) {s i : ℕ} (hi : i ≤ s) {α y : ℚ}
    (hα : N ^ (s - i) * padicNorm p α ≤ 1) (hy : N ≤ padicNorm p y) :
    padicNorm p (α / y ^ i) ≤ (N ^ s)⁻¹ := by
  have hNi : 0 < N ^ i := pow_pos hN i
  have hyi : N ^ i ≤ padicNorm p y ^ i := pow_le_pow_left₀ hN.le hy i
  rw [padicNorm.div, padicNorm_pow', ← one_div, le_div_iff₀ (pow_pos hN s)]
  have hsplit : N ^ s = N ^ (s - i) * N ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hsplit]
  calc padicNorm p α / padicNorm p y ^ i * (N ^ (s - i) * N ^ i)
      ≤ padicNorm p α / N ^ i * (N ^ (s - i) * N ^ i) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (padicNorm.nonneg _) hNi hyi
    _ = N ^ (s - i) * padicNorm p α := by field_simp
    _ ≤ 1 := hα

end padic

/-- **Sprang Lemma 1.4, corrected range `l ≤ k`.** For `D ≥ 1`, `s ≥ 3D`, `n ≥ 1` and every expansion
`R_n^{(D)}(t) = ∑_{i=1}^{s} ∑_{k=0}^{n} a_{i,k}/(t+k)^i`:
`d_n^s ∑_{i=1}^{s} a_{i,k} / (l + j/D)^i ∈ ℤ` for `k ≤ n`, `l ≤ k`, `1 ≤ j ≤ D`. -/
theorem sprang_lemma14 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) (hn : 1 ≤ n) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {k l j : ℕ} (hk : k ≤ n) (hl : l ≤ k)
    (hj : 1 ≤ j) (hjD : j ≤ D) :
    IsZ ((dn n : ℚ) ^ s * ∑ i ∈ Icc 1 s, a i k / ((l : ℚ) + j / D) ^ i) := by
  have hint := sprang_lemma13_integral hD hs ha
  set x : ℚ := (l : ℚ) + j / D with hx
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hxpos : 0 < x := by
    have : (0 : ℚ) < j := by exact_mod_cast hj
    positivity
  apply isZ_of_padicNorm_le_one
  intro p hp
  have := Fact.mk hp
  set N := padicNorm p (dn n : ℚ) with hNdef
  have hN : 0 < N :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (by exact_mod_cast dn_ne_zero n)))
  have hcoef : ∀ i ∈ Icc 1 s, ∀ k' ∈ range (n + 1), N ^ (s - i) * padicNorm p (a i k') ≤ 1 := by
    intro i hi k' hk'
    obtain ⟨z, hz⟩ := hint i hi k' hk'
    have := padicNorm.of_int (p := p) z
    rwa [← hz, padicNorm.mul, padicNorm_pow'] at this
  rw [padicNorm.mul, padicNorm_pow', mul_comm, ← le_div_iff₀ (pow_pos hN s), one_div]
  have hNs : (0 : ℚ) ≤ (N ^ s)⁻¹ := by positivity
  by_cases hcase : N ≤ padicNorm p x
  · exact padicNorm.sum_le' (fun i hi => padicNorm_term_le hN (mem_Icc.1 hi).2
      (hcoef i hi k (mem_range.2 (by omega))) hcase) hNs
  rw [not_le] at hcase
  -- the other rows are far from `0` in `|·|`
  have hfar : ∀ k' ∈ range (n + 1), k' ≠ k → N ≤ padicNorm p (x + ((k' : ℚ) - k)) := by
    intro k' hk' hne
    have h1 : N ≤ padicNorm p ((k' : ℚ) - k) :=
      padicNorm_dn_le_sub hk (by have := mem_range.1 hk'; omega) hne
    have h2 := padicNorm.sub (p := p) (q := x + ((k' : ℚ) - k)) (r := x)
    rw [show x + ((k' : ℚ) - k) - x = (k' : ℚ) - k by ring] at h2
    rcases le_max_iff.1 (h1.trans h2) with h | h
    · exact h
    · exact absurd h (not_le.2 hcase)
  have hne0 : ∀ k' ∈ range (n + 1), x + ((k' : ℚ) - k) ≠ 0 := by
    intro k' hk' h0
    by_cases hkk : k' = k
    · subst hkk; simp at h0; exact hxpos.ne' h0
    · have := hfar k' hk' hkk
      rw [h0, padicNorm.zero] at this
      exact absurd this (not_le.2 hN)
  -- `t₀ = x − k` is a good zero of `R`
  have hgood : Good n ((x : ℝ) - k) := by
    intro k' hk'
    have := hne0 k' hk'
    rw [show (x : ℝ) - k + k' = ((x + ((k' : ℚ) - k) : ℚ) : ℝ) by push_cast; ring]
    exact_mod_cast this
  have hR : sprangR D n s ((x : ℝ) - k) = 0 := by
    have hm1 : D ≤ D * (n + k - l) := Nat.le_mul_of_pos_right _ (by omega)
    have hm2 : D * (n + k - l) ≤ D * (2 * n) := Nat.mul_le_mul_left _ (by omega)
    have hm3 : D * (2 * n) + D * n = 3 * D * n := by ring
    have hmem : D * (n + k - l) - j ∈ range (3 * D * n + 1) := mem_range.2 (by omega)
    unfold sprangR
    rw [prod_eq_zero hmem]
    · simp
    · have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, hx]
      push_cast
      field_simp
      ring
  have hzero : ∑ k' ∈ range (n + 1), ∑ i ∈ Icc 1 s, a i k' / (x + ((k' : ℚ) - k)) ^ i = 0 := by
    have h := ha _ hgood
    rw [hR, pfEval, Finset.sum_comm] at h
    have : ((∑ k' ∈ range (n + 1), ∑ i ∈ Icc 1 s, a i k' / (x + ((k' : ℚ) - k)) ^ i : ℚ) : ℝ) = 0 := by
      rw [← h]
      push_cast
      refine sum_congr rfl fun k' _ => sum_congr rfl fun i _ => ?_
      rw [show (x : ℝ) + ((k' : ℝ) - k) = (x : ℝ) - k + k' by ring]
    exact_mod_cast this
  have hsplit : ∑ i ∈ Icc 1 s, a i k / x ^ i =
      -∑ k' ∈ (range (n + 1)).erase k, ∑ i ∈ Icc 1 s, a i k' / (x + ((k' : ℚ) - k)) ^ i := by
    rw [← Finset.add_sum_erase _ _ (mem_range.2 (by omega : k < n + 1))] at hzero
    simp only [sub_self, add_zero] at hzero
    linarith
  rw [hsplit, padicNorm.neg]
  refine padicNorm.sum_le' (fun k' hk' => padicNorm.sum_le' (fun i hi => ?_) hNs) hNs
  exact padicNorm_term_le hN (mem_Icc.1 hi).2 (hcoef i hi k' (mem_of_mem_erase hk'))
    (hfar k' (mem_of_mem_erase hk') (ne_of_mem_erase hk'))

/-! ## Worked example (`exR`: `D = 1, n = 2, s = 3`): the corrected range holds, the printed one fails -/

/-- Lemma 1.4 on the example at `k = 2, l = 2, j = 1`: `d_2^3 ∑_i a_{i,2}/3^i = 284 ∈ ℤ`. -/
theorem exR_lemma14 :
    IsZ ((dn 2 : ℚ) ^ 3 * ∑ i ∈ Icc 1 3, exR i 2 / (((2 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) ^ i) :=
  sprang_lemma14 (D := 1) (n := 2) (s := 3) le_rfl (by norm_num) (by norm_num) exR_expansion
    (k := 2) (l := 2) (j := 1) le_rfl le_rfl le_rfl le_rfl

/-- Lemma 1.4 **as printed** fails on the example at `k = 0, l = n = 2, j = 1`:
`d_2^3 ∑_i a_{i,0}/3^i = 2036/9 ∉ ℤ`. -/
theorem exR_lemma14_printed_false :
    ¬ IsZ ((dn 2 : ℚ) ^ 3 * ∑ i ∈ Icc 1 3, exR i 0 / (((2 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) ^ i) := by
  rintro ⟨z, hz⟩
  rw [dn_two, show Icc 1 3 = {1, 2, 3} by decide] at hz
  norm_num [exR] at hz
  have : (9 : ℚ) * z = 2036 := by linarith
  have : (9 : ℤ) * z = 2036 := by exact_mod_cast this
  omega

end BallRivoalFC
