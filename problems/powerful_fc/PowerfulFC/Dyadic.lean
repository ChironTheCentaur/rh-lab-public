import PowerfulFC.PsiSum

/-!
# Bateman–Grosswald rung BG3: dyadic bounds for the two ψ-sums

BG1 (`PowerfulFC.BG1.abs_S_sub_main_le_two`) leaves two ψ-sums, with `Z = ⌊y^{1/5}⌋`:

* `Ψ₁(y) = ∑_{b ∈ [1, Z]} ψ(√(y/b³))`,
* `Ψ₂(y) = ∑_{a ∈ [1, Z]} ψ((y/a²)^{1/3})`.

Here we prove, unconditionally, `|Ψ₁(y)| ≤ C₁ y^{1/7}` (`abs_Psi1_le`) and `|Ψ₂(y)| ≤ C₂ y^{2/15}`
(`abs_Psi2_le`) for `y ≥ 1`.

Method. Both summands are `ψ(A t^{-γ})` (`A = √y, γ = 3/2` and `A = y^{1/3}, γ = 2/3`), a convex function of
`t`. Split `[L, Z]` into the doubling blocks `[L 2^k, L 2^{k+1}) ∩ [L, Z]` (`sum_blocks`); on a block starting at
`M`, `f''` lies in `[λ, 2^{γ+2} λ]` with `λ = f''(2M)`, and BG2's van der Corput bound
`PowerfulFC.BG2.abs_sum_psi_le` gives `≤ C₁ A^{1/3} M^{(1-γ)/3} + C₂ A^{-1/2} M^{(γ+2)/2}` (`block_bound`). The block
bounds are geometric in `k` (`geom_neg`, `geom_pos`). For `Ψ₁` the first exponent `-1/6` is negative, so the blocks
start at `L = ⌊y^{1/7}⌋ + 1` and the first `⌊y^{1/7}⌋` terms are bounded trivially by `1/2` each.
-/

open Finset Real

namespace PowerfulFC.BG3

open PowerfulFC.BG1 (ψ)

/-- Telescoping a sum over `[a 0, a K)` into the blocks `[a k, a (k+1))`. -/
lemma sum_blocks (g : ℕ → ℝ) (a : ℕ → ℕ) (ha : Monotone a) (K : ℕ) :
    ∑ k ∈ range K, ∑ n ∈ Ico (a k) (a (k + 1)), g n = ∑ n ∈ Ico (a 0) (a K), g n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Finset.sum_Ico_consecutive _ (ha (Nat.zero_le K)) (ha (Nat.le_succ K))]

lemma abs_sum_psi_le_card {ι : Type*} (s : Finset ι) (h : ι → ℝ) :
    |∑ n ∈ s, ψ (h n)| ≤ s.card / 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have := sum_le_sum (s := s) (fun n _ => PowerfulFC.BG1.abs_psi_le (h n))
  simpa [div_eq_mul_inv] using this

lemma mul_two_pow_rpow (L : ℕ) (u : ℝ) (k : ℕ) :
    ((L : ℝ) * 2 ^ k) ^ u = (L : ℝ) ^ u * ((2 : ℝ) ^ u) ^ k := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) u, mul_comm]

/-- Geometric sum, decreasing ratio. -/
lemma geom_neg (L : ℕ) (u : ℝ) (hu : u < 0) (K : ℕ) :
    ∑ k ∈ range K, ((L : ℝ) * 2 ^ k) ^ u ≤ (L : ℝ) ^ u / (1 - (2 : ℝ) ^ u) := by
  simp_rw [mul_two_pow_rpow, ← mul_sum]
  have hr0 : 0 < (2 : ℝ) ^ u := by positivity
  have hr1 : (2 : ℝ) ^ u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hu
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - (2 : ℝ) ^ u := by linarith
  have hK : 0 ≤ ((2 : ℝ) ^ u) ^ K := by positivity
  have heq : (((2 : ℝ) ^ u) ^ K - 1) / ((2 : ℝ) ^ u - 1) = (1 - ((2 : ℝ) ^ u) ^ K) / (1 - (2 : ℝ) ^ u) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  calc (L : ℝ) ^ u * ((((2 : ℝ) ^ u) ^ K - 1) / ((2 : ℝ) ^ u - 1))
      = (L : ℝ) ^ u * ((1 - ((2 : ℝ) ^ u) ^ K) / (1 - (2 : ℝ) ^ u)) := by rw [heq]
    _ ≤ (L : ℝ) ^ u * (1 / (1 - (2 : ℝ) ^ u)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h1r.le) (by positivity)
    _ = _ := by ring

/-- Geometric sum, increasing ratio: bounded by a constant times the top term. -/
lemma geom_pos (L : ℕ) (u : ℝ) (hu : 0 < u) (K : ℕ) :
    ∑ k ∈ range (K + 1), ((L : ℝ) * 2 ^ k) ^ u
      ≤ (2 : ℝ) ^ u / ((2 : ℝ) ^ u - 1) * ((L : ℝ) * 2 ^ K) ^ u := by
  simp_rw [mul_two_pow_rpow, ← mul_sum]
  have hr1 : 1 < (2 : ℝ) ^ u := Real.one_lt_rpow (by norm_num) hu
  rw [geom_sum_eq hr1.ne']
  have hL : 0 ≤ (L : ℝ) ^ u := by positivity
  have hK : 0 ≤ ((2 : ℝ) ^ u) ^ K := by positivity
  have hd : 0 < (2 : ℝ) ^ u - 1 := by linarith
  rw [pow_succ]
  have : (((2 : ℝ) ^ u) ^ K * (2 : ℝ) ^ u - 1) / ((2 : ℝ) ^ u - 1)
      ≤ (2 : ℝ) ^ u / ((2 : ℝ) ^ u - 1) * ((2 : ℝ) ^ u) ^ K := by
    rw [div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ u)]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  calc (L : ℝ) ^ u * ((((2 : ℝ) ^ u) ^ K * (2 : ℝ) ^ u - 1) / ((2 : ℝ) ^ u - 1))
      ≤ (L : ℝ) ^ u * ((2 : ℝ) ^ u / ((2 : ℝ) ^ u - 1) * ((2 : ℝ) ^ u) ^ K) :=
        mul_le_mul_of_nonneg_left this hL
    _ = _ := by ring

/-- `L 2^{⌊log₂(Z/L)⌋} ≤ Z < L 2^{⌊log₂(Z/L)⌋+1}`. -/
lemma log_facts (L Z : ℕ) (hL : 1 ≤ L) (hLZ : L ≤ Z) :
    L * 2 ^ Nat.log 2 (Z / L) ≤ Z ∧ Z < L * 2 ^ (Nat.log 2 (Z / L) + 1) := by
  have hq : Z / L ≠ 0 := (Nat.div_pos hLZ hL).ne'
  constructor
  · exact (Nat.mul_le_mul_left L (Nat.pow_log_le_self 2 hq)).trans (Nat.mul_div_le Z L)
  · calc Z < L * (Z / L + 1) := Nat.lt_mul_div_succ Z hL
      _ ≤ L * 2 ^ (Nat.log 2 (Z / L) + 1) :=
        Nat.mul_le_mul_left L (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _))

/-- **Block lemma.** For `M ≥ 1`, `N ≤ M`: `|∑_{i<N} ψ(A (M+i)^{-γ})| ≤ C₁ A^{1/3} M^{(1-γ)/3} + C₂ A^{-1/2}
M^{(γ+2)/2}`, constants depending on `γ` only. From `PowerfulFC.BG2.abs_sum_psi_le` with `λ = f''(2M)`,
`α = 2^{γ+2}`. -/
theorem block_bound (γ : ℝ) (hγ : 0 < γ) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ A : ℝ, 0 < A → ∀ M N : ℕ, 1 ≤ M → N ≤ M →
      |∑ i ∈ range N, ψ (A * ((M : ℝ) + i) ^ (-γ))|
        ≤ C1 * A ^ (1 / 3 : ℝ) * (M : ℝ) ^ ((1 - γ) / 3) + C2 * A ^ (-1 / 2 : ℝ) * (M : ℝ) ^ ((γ + 2) / 2) := by
  set g := γ * (γ + 1) with hg
  have hg0 : 0 < g := by positivity
  refine ⟨(1 / 2 + 4 * 2 ^ (γ + 2)) * g ^ (1 / 3 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (1 / 3)),
    7 * g ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (-1 / 2)), by positivity, by positivity, ?_⟩
  intro A hA M N hM hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast hN
  set c := A * g with hc
  have hc0 : 0 < c := by positivity
  set lam := c * (2 * (M : ℝ)) ^ (-γ - 2) with hlam_def
  have hlam : 0 < lam := by positivity
  have h2pos : (0 : ℝ) < 2 ^ (γ + 2) := by positivity
  -- the interval
  have hI : ∀ t ∈ Set.Icc ((M : ℤ) : ℝ) ((M : ℤ) + N - 1), 0 < t ∧ (M : ℝ) ≤ t ∧ t ≤ 2 * M := by
    intro t ht
    simp only [Int.cast_natCast] at ht
    exact ⟨by linarith [ht.1], ht.1, by linarith [ht.2]⟩
  have hf'' : ∀ t : ℝ, A * (-γ * ((-γ - 1) * t ^ (-γ - 1 - 1))) = c * t ^ (-γ - 2) := by
    intro t
    rw [show -γ - 1 - 1 = -γ - 2 by ring, hc, hg]; ring
  have key := PowerfulFC.BG2.abs_sum_psi_le (fun t => A * t ^ (-γ)) (fun t => A * (-γ * t ^ (-γ - 1)))
    (fun t => A * (-γ * ((-γ - 1) * t ^ (-γ - 1 - 1)))) (M : ℤ) N lam (2 ^ (γ + 2)) hlam
    (fun t ht => ((Real.hasDerivAt_rpow_const (Or.inl (hI t ht).1.ne')).const_mul A))
    (fun t ht => (((Real.hasDerivAt_rpow_const (Or.inl (hI t ht).1.ne')).const_mul (-γ)).const_mul A))
    (by
      intro t ht
      obtain ⟨h0, -, h2⟩ := hI t ht
      simp only [hf'']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h0 h2 (by linarith)) hc0.le)
    (by
      intro t ht
      obtain ⟨h0, h1, -⟩ := hI t ht
      simp only [hf'']
      have hsplit : (2 * (M : ℝ)) ^ (-γ - 2) = (2 : ℝ) ^ (-γ - 2) * (M : ℝ) ^ (-γ - 2) :=
        Real.mul_rpow (by norm_num) hM0.le
      have h22 : (2 : ℝ) ^ (γ + 2) * (2 : ℝ) ^ (-γ - 2) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have : t ^ (-γ - 2) ≤ (M : ℝ) ^ (-γ - 2) := Real.rpow_le_rpow_of_nonpos hM0 h1 (by linarith)
      rw [hlam_def, hsplit]
      calc c * t ^ (-γ - 2) ≤ c * (M : ℝ) ^ (-γ - 2) := mul_le_mul_of_nonneg_left this hc0.le
        _ = 2 ^ (γ + 2) * (c * ((2 : ℝ) ^ (-γ - 2) * (M : ℝ) ^ (-γ - 2))) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm _ c, mul_assoc c, h22]; ring)
  simp only [Int.cast_natCast] at key
  -- powers of λ
  have hpow : ∀ e : ℝ, lam ^ e
      = A ^ e * g ^ e * (2 : ℝ) ^ ((-γ - 2) * e) * (M : ℝ) ^ ((-γ - 2) * e) := by
    intro e
    have h2M : (2 * (M : ℝ)) ^ (-γ - 2) = (2 : ℝ) ^ (-γ - 2) * (M : ℝ) ^ (-γ - 2) :=
      Real.mul_rpow (by norm_num) hM0.le
    rw [hlam_def, h2M, Real.mul_rpow hc0.le (by positivity),
      Real.mul_rpow (x := (2 : ℝ) ^ (-γ - 2)) (y := (M : ℝ) ^ (-γ - 2)) (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hM0.le, hc, Real.mul_rpow hA.le hg0.le]
    ring
  have hsqrt : 7 / √lam = 7 * lam ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hlam.le, div_eq_mul_inv]
  have hM13 : (M : ℝ) ^ ((1 - γ) / 3) = M * (M : ℝ) ^ ((-γ - 2) * (1 / 3)) := by
    rw [show (1 - γ) / 3 = 1 + (-γ - 2) * (1 / 3) by ring, Real.rpow_add hM0, Real.rpow_one]
  have hM12 : (M : ℝ) ^ ((γ + 2) / 2) = (M : ℝ) ^ ((-γ - 2) * (-1 / 2)) := by
    congr 1; ring
  rw [hsqrt, hpow, hpow] at key
  refine key.trans ?_
  rw [hM13, hM12]
  have hl3 : 0 ≤ A ^ (1 / 3 : ℝ) * g ^ (1 / 3 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (1 / 3))
      * (M : ℝ) ^ ((-γ - 2) * (1 / 3)) := by positivity
  have h1 : (1 / 2 + 4 * 2 ^ (γ + 2)) * N * (A ^ (1 / 3 : ℝ) * g ^ (1 / 3 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (1 / 3))
      * (M : ℝ) ^ ((-γ - 2) * (1 / 3)))
      ≤ (1 / 2 + 4 * 2 ^ (γ + 2)) * M * (A ^ (1 / 3 : ℝ) * g ^ (1 / 3 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (1 / 3))
      * (M : ℝ) ^ ((-γ - 2) * (1 / 3))) := by
    gcongr
  have h2 : (1 / 2 + 4 * 2 ^ (γ + 2)) * M * (A ^ (1 / 3 : ℝ) * g ^ (1 / 3 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (1 / 3))
      * (M : ℝ) ^ ((-γ - 2) * (1 / 3)))
      + 7 * (A ^ (-1 / 2 : ℝ) * g ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (-1 / 2))
      * (M : ℝ) ^ ((-γ - 2) * (-1 / 2)))
      = (1 / 2 + 4 * 2 ^ (γ + 2)) * g ^ (1 / 3 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (1 / 3)) * A ^ (1 / 3 : ℝ)
          * (M * (M : ℝ) ^ ((-γ - 2) * (1 / 3)))
        + 7 * g ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ ((-γ - 2) * (-1 / 2)) * A ^ (-1 / 2 : ℝ)
          * (M : ℝ) ^ ((-γ - 2) * (-1 / 2)) := by ring
  linarith

/-- **Dyadic assembly.** For `1 ≤ L ≤ Z`, the ψ-sum over `[L, Z]` is at most the sum of the block bounds over the
`⌊log₂(Z/L)⌋ + 1` doubling blocks starting at `L 2^k`. -/
theorem sum_Ico_bound (γ : ℝ) (hγ : 0 < γ) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ A : ℝ, 0 < A → ∀ L Z : ℕ, 1 ≤ L → L ≤ Z →
      |∑ n ∈ Ico L (Z + 1), ψ (A * (n : ℝ) ^ (-γ))|
        ≤ ∑ k ∈ range (Nat.log 2 (Z / L) + 1),
            (C1 * A ^ (1 / 3 : ℝ) * ((L : ℝ) * 2 ^ k) ^ ((1 - γ) / 3)
              + C2 * A ^ (-1 / 2 : ℝ) * ((L : ℝ) * 2 ^ k) ^ ((γ + 2) / 2)) := by
  obtain ⟨C1, C2, hC1, hC2, hB⟩ := block_bound γ hγ
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro A hA L Z hL hLZ
  obtain ⟨hlo, hhi⟩ := log_facts L Z hL hLZ
  set K := Nat.log 2 (Z / L) with hK
  set a : ℕ → ℕ := fun k => min (L * 2 ^ k) (Z + 1) with ha
  have hmono : Monotone a := fun i j h =>
    min_le_min_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h))
  have ha0 : a 0 = L := by simp [ha]; omega
  have haK : a (K + 1) = Z + 1 := by simp only [ha]; omega
  have hsum := sum_blocks (fun n => ψ (A * (n : ℝ) ^ (-γ))) a hmono (K + 1)
  rw [ha0, haK] at hsum
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hMZ : L * 2 ^ k ≤ Z :=
    (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by norm_num) hkK)).trans hlo
  have hak : a k = L * 2 ^ k := by simp only [ha]; omega
  have hak1 : a (k + 1) ≤ 2 * (L * 2 ^ k) := by
    simp only [ha]; rw [pow_succ]
    exact (min_le_left _ _).trans (by ring_nf; exact le_rfl)
  have hle : a k ≤ a (k + 1) := hmono (Nat.le_succ k)
  rw [hak] at hle ⊢
  rw [Finset.sum_Ico_eq_sum_range]
  have hM1 : 1 ≤ L * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have := hB A hA (L * 2 ^ k) (a (k + 1) - L * 2 ^ k) hM1 (by omega)
  push_cast at this ⊢
  exact this

/-- `√(y/b³) = √y · b^{-3/2}`. -/
lemma sqrt_div_cube_eq (y : ℝ) (b : ℝ) (hb : 0 < b) :
    √(y / b ^ 3) = √y * b ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_div' _ (by positivity), Real.rpow_neg hb.le, div_eq_mul_inv]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  norm_num

/-- `(y/a²)^{1/3} = y^{1/3} · a^{-2/3}`. -/
lemma cbrt_div_sq_eq (y : ℝ) (hy : 0 ≤ y) (a : ℝ) (ha : 0 < a) :
    (y / a ^ 2) ^ ((1 : ℝ) / 3) = y ^ ((1 : ℝ) / 3) * a ^ (-(2 / 3 : ℝ)) := by
  rw [Real.div_rpow hy (by positivity), Real.rpow_neg ha.le, div_eq_mul_inv]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

/-- **BG3, first sum.** `|Ψ₁(y)| ≤ C y^{1/7}` for `y ≥ 1`. -/
theorem abs_Psi1_le : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    |∑ b ∈ Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ (√(y / (b : ℝ) ^ 3))| ≤ C * y ^ ((1 : ℝ) / 7) := by
  obtain ⟨C1, C2, hC1, hC2, hS⟩ := sum_Ico_bound (3 / 2) (by norm_num)
  set r := (2 : ℝ) ^ (7 / 4 : ℝ)
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq1 : (2 : ℝ) ^ (-1 / 6 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set c1 := C1 / (1 - (2 : ℝ) ^ (-1 / 6 : ℝ))
  set c2 := C2 * (r / (r - 1))
  have hc1 : 0 ≤ c1 := div_nonneg hC1 (by linarith)
  have hc2 : 0 ≤ c2 := mul_nonneg hC2 (div_nonneg (by linarith) (by linarith))
  refine ⟨1 / 2 + c1 + c2, ?_⟩
  intro y hy
  have hy0 : 0 ≤ y := by linarith
  set Z := ⌊y ^ ((1 : ℝ) / 5)⌋₊ with hZ
  set T := ⌊y ^ ((1 : ℝ) / 7)⌋₊ with hT
  have hy7 : 1 ≤ y ^ ((1 : ℝ) / 7) := Real.one_le_rpow hy (by norm_num)
  have hTle : (T : ℝ) ≤ y ^ ((1 : ℝ) / 7) := Nat.floor_le (by linarith)
  have hTlt : y ^ ((1 : ℝ) / 7) < T + 1 := Nat.lt_floor_add_one _
  have hZle : (Z : ℝ) ≤ y ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hterm : ∀ b ∈ Icc 1 Z, ψ (√(y / (b : ℝ) ^ 3)) = ψ (√y * (b : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro b hb
    have : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.mp hb).1
    rw [sqrt_div_cube_eq y b this]
  rw [sum_congr rfl hterm, show Icc 1 Z = Ico 1 (Z + 1) by rfl]
  have hpos : 0 ≤ c1 * y ^ ((1 : ℝ) / 7) + c2 * y ^ ((1 : ℝ) / 7) := by positivity
  rcases lt_or_ge Z (T + 1) with hZT | hZT
  · -- every term trivially
    refine (abs_sum_psi_le_card _ _).trans ?_
    simp only [Nat.card_Ico, Nat.add_sub_cancel]
    have : (Z : ℝ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.mp hZT
    nlinarith
  · rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ T + 1 by omega) (show T + 1 ≤ Z + 1 by omega)]
    refine (abs_add_le _ _).trans ?_
    have hhead := abs_sum_psi_le_card (Ico 1 (T + 1)) (fun n => √y * (n : ℝ) ^ (-(3 / 2 : ℝ)))
    simp only [Nat.card_Ico, Nat.add_sub_cancel] at hhead
    have htail := hS (√y) (by positivity) (T + 1) Z (by omega) hZT
    set K := Nat.log 2 (Z / (T + 1))
    have hK := (log_facts (T + 1) Z (by omega) hZT).1
    rw [show (-(3 / 2 : ℝ)) = -(3 / 2) from rfl] at htail
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at htail
    norm_num at htail
    -- exponents: (1 - 3/2)/3 = -1/6, (3/2 + 2)/2 = 7/4
    have hA3 : (√y) ^ (1 / 3 : ℝ) = y ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy0]; norm_num
    have hA2 : (√y) ^ (-(1 / 2) : ℝ) = y ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy0]; norm_num
    have g1 := geom_neg (T + 1) (-1 / 6) (by norm_num) (K + 1)
    have g2 := geom_pos (T + 1) (7 / 4) (by norm_num) K
    -- L^{-1/6} ≤ y^{-1/42}
    have hL : ((T + 1 : ℕ) : ℝ) ^ (-1 / 6 : ℝ) ≤ y ^ (-1 / 42 : ℝ) := by
      have : y ^ (-1 / 42 : ℝ) = (y ^ ((1 : ℝ) / 7)) ^ (-1 / 6 : ℝ) := by
        rw [← Real.rpow_mul hy0]; norm_num
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
    have hZ74 : (((T + 1 : ℕ) : ℝ) * 2 ^ K) ^ (7 / 4 : ℝ) ≤ y ^ (7 / 20 : ℝ) := by
      have : y ^ (7 / 20 : ℝ) = (y ^ ((1 : ℝ) / 5)) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_mul hy0]; norm_num
      rw [this]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      refine le_trans ?_ hZle
      exact_mod_cast hK
    have e1 : y ^ (1 / 6 : ℝ) * y ^ (-1 / 42 : ℝ) = y ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have e2 : y ^ (-1 / 4 : ℝ) * y ^ (7 / 20 : ℝ) = y ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h10 : y ^ (1 / 10 : ℝ) ≤ y ^ ((1 : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    have hy16 : 0 ≤ y ^ (1 / 6 : ℝ) := by positivity
    have hy14 : 0 ≤ y ^ (-1 / 4 : ℝ) := by positivity
    have t1 : C1 * y ^ (1 / 6 : ℝ) * ∑ k ∈ range (K + 1), (((T + 1 : ℕ) : ℝ) * 2 ^ k) ^ (-1 / 6 : ℝ)
        ≤ c1 * y ^ ((1 : ℝ) / 7) := by
      calc _ ≤ C1 * y ^ (1 / 6 : ℝ) * (y ^ (-1 / 42 : ℝ) / (1 - (2 : ℝ) ^ (-1 / 6 : ℝ))) := by
            gcongr
            exact g1.trans (div_le_div_of_nonneg_right hL (by linarith))
        _ = c1 * y ^ ((1 : ℝ) / 7) := by rw [← e1]; ring
    have t2 : C2 * y ^ (-1 / 4 : ℝ) * ∑ k ∈ range (K + 1), (((T + 1 : ℕ) : ℝ) * 2 ^ k) ^ (7 / 4 : ℝ)
        ≤ c2 * y ^ ((1 : ℝ) / 7) := by
      calc _ ≤ C2 * y ^ (-1 / 4 : ℝ) * (r / (r - 1) * y ^ (7 / 20 : ℝ)) := by
            gcongr
            exact g2.trans (mul_le_mul_of_nonneg_left hZ74 (div_nonneg (by linarith) (by linarith)))
        _ = c2 * (y ^ (-1 / 4 : ℝ) * y ^ (7 / 20 : ℝ)) := by ring
        _ ≤ c2 * y ^ ((1 : ℝ) / 7) := by rw [e2]; exact mul_le_mul_of_nonneg_left h10 hc2
    simp only [hA3, hA2] at htail
    have hT2 : (T : ℝ) / 2 ≤ 1 / 2 * y ^ ((1 : ℝ) / 7) := by linarith
    push_cast at htail t1 t2
    norm_num at htail t1 t2
    linarith

/-- **BG3, second sum.** `|Ψ₂(y)| ≤ C y^{2/15}` for `y ≥ 1`. -/
theorem abs_Psi2_le : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    |∑ a ∈ Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3))| ≤ C * y ^ ((2 : ℝ) / 15) := by
  obtain ⟨C1, C2, hC1, hC2, hS⟩ := sum_Ico_bound (2 / 3) (by norm_num)
  set r1 := (2 : ℝ) ^ (1 / 9 : ℝ)
  set r2 := (2 : ℝ) ^ (4 / 3 : ℝ)
  have hr1 : 1 < r1 := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr2 : 1 < r2 := Real.one_lt_rpow (by norm_num) (by norm_num)
  set c1 := C1 * (r1 / (r1 - 1))
  set c2 := C2 * (r2 / (r2 - 1))
  have hc1 : 0 ≤ c1 := mul_nonneg hC1 (div_nonneg (by linarith) (by linarith))
  have hc2 : 0 ≤ c2 := mul_nonneg hC2 (div_nonneg (by linarith) (by linarith))
  refine ⟨c1 + c2, ?_⟩
  intro y hy
  have hy0 : 0 ≤ y := by linarith
  set Z := ⌊y ^ ((1 : ℝ) / 5)⌋₊ with hZ
  have hy5 : 1 ≤ y ^ ((1 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  have hZ1 : 1 ≤ Z := Nat.le_floor (by exact_mod_cast hy5)
  have hZle : (Z : ℝ) ≤ y ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hterm : ∀ a ∈ Icc 1 Z, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3))
      = ψ (y ^ ((1 : ℝ) / 3) * (a : ℝ) ^ (-(2 / 3 : ℝ))) := by
    intro a ha
    have : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
    rw [cbrt_div_sq_eq y hy0 a this]
  rw [sum_congr rfl hterm, show Icc 1 Z = Ico 1 (Z + 1) by rfl]
  have htail := hS (y ^ ((1 : ℝ) / 3)) (by positivity) 1 Z le_rfl hZ1
  set K := Nat.log 2 (Z / 1)
  have hK := (log_facts 1 Z le_rfl hZ1).1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at htail
  norm_num at htail
  have hA3 : (y ^ ((1 : ℝ) / 3)) ^ (1 / 3 : ℝ) = y ^ (1 / 9 : ℝ) := by
    rw [← Real.rpow_mul hy0]; norm_num
  have hA2 : (y ^ ((1 : ℝ) / 3)) ^ (-(1 / 2) : ℝ) = y ^ (-1 / 6 : ℝ) := by
    rw [← Real.rpow_mul hy0]; norm_num
  have g1 := geom_pos 1 (1 / 9) (by norm_num) K
  have g2 := geom_pos 1 (4 / 3) (by norm_num) K
  have hZu : ∀ u : ℝ, 0 < u → (((1 : ℕ) : ℝ) * 2 ^ K) ^ u ≤ y ^ (u / 5) := by
    intro u hu
    have : y ^ (u / 5) = (y ^ ((1 : ℝ) / 5)) ^ u := by
      rw [← Real.rpow_mul hy0]; ring_nf
    rw [this]
    refine Real.rpow_le_rpow (by positivity) ?_ hu.le
    refine le_trans ?_ hZle
    exact_mod_cast hK
  have e1 : y ^ (1 / 9 : ℝ) * y ^ ((1 / 9 : ℝ) / 5) = y ^ ((2 : ℝ) / 15) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have e2 : y ^ (-1 / 6 : ℝ) * y ^ ((4 / 3 : ℝ) / 5) = y ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h10 : y ^ (1 / 10 : ℝ) ≤ y ^ ((2 : ℝ) / 15) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have t1 : C1 * y ^ (1 / 9 : ℝ) * ∑ k ∈ range (K + 1), (((1 : ℕ) : ℝ) * 2 ^ k) ^ (1 / 9 : ℝ)
      ≤ c1 * y ^ ((2 : ℝ) / 15) := by
    calc _ ≤ C1 * y ^ (1 / 9 : ℝ) * (r1 / (r1 - 1) * y ^ ((1 / 9 : ℝ) / 5)) := by
          gcongr
          exact g1.trans (mul_le_mul_of_nonneg_left (hZu _ (by norm_num))
            (div_nonneg (by linarith) (by linarith)))
      _ = c1 * y ^ ((2 : ℝ) / 15) := by rw [← e1]; ring
  have t2 : C2 * y ^ (-1 / 6 : ℝ) * ∑ k ∈ range (K + 1), (((1 : ℕ) : ℝ) * 2 ^ k) ^ (4 / 3 : ℝ)
      ≤ c2 * y ^ ((2 : ℝ) / 15) := by
    calc _ ≤ C2 * y ^ (-1 / 6 : ℝ) * (r2 / (r2 - 1) * y ^ ((4 / 3 : ℝ) / 5)) := by
          gcongr
          exact g2.trans (mul_le_mul_of_nonneg_left (hZu _ (by norm_num))
            (div_nonneg (by linarith) (by linarith)))
      _ = c2 * (y ^ (-1 / 6 : ℝ) * y ^ ((4 / 3 : ℝ) / 5)) := by ring
      _ ≤ c2 * y ^ ((2 : ℝ) / 15) := by rw [e2]; exact mul_le_mul_of_nonneg_left h10 hc2
  simp only [hA3, hA2] at htail
  push_cast at htail t1 t2
  norm_num at htail t1 t2
  linarith

end PowerfulFC.BG3
