import RefactorableFC.Ljunggren.Jacobi
import RefactorableFC.Ljunggren.Seven
import RefactorableFC.NoThree

/-!
# Ljunggren's theorem (rung L4b): assembly

Luo–Lin Lemma 4.2, Corollary 4.3, and the final deduction: the only solutions of `P n = □`
with `n` odd are `n = ±1, ±7`, so `x ^ 2 + 1 = 2 y ^ 4` forces `x ∈ {1, 239}`.
-/

namespace RefactorableFC.LjunggrenProof

/-- Luo–Lin Lemma 4.2. -/
lemma split {n : ℤ} (h1 : n % 840 = 1) (hne : n ≠ 1) :
    ∃ m k : ℤ, n = 1 + (24 * m - 8) * k ∧ 0 < k ∧ k % 12 = 9 := by
  obtain ⟨t, ht⟩ : ∃ t, n - 1 = 840 * t := ⟨(n - 1) / 840, by omega⟩
  have ht0 : t.natAbs ≠ 0 := by omega
  obtain ⟨e, w, hw, hsw⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 3 (by norm_num)
  set X : ℤ := 3 ^ e with hX
  have hXodd : X % 2 = 1 := by
    rw [hX, ← Int.odd_iff]; exact Odd.pow (by decide)
  have hXpos : 0 < X := by positivity
  have hw3 : (w : ℤ) % 3 ≠ 0 := by
    intro h; exact hw (by exact_mod_cast Int.dvd_of_emod_eq_zero h)
  obtain ⟨w', hw', htw⟩ : ∃ w' : ℤ, w' % 3 ≠ 0 ∧ t = w' * X := by
    rcases Int.natAbs_eq t with h | h
    · exact ⟨w, hw3, by rw [h, hsw]; push_cast; ring⟩
    · exact ⟨-w, by omega, by rw [h, hsw]; push_cast; ring⟩
  have hn : n = 1 + 840 * (w' * X) := by rw [← htw]; omega
  have hX4 : X % 4 = 1 ∨ X % 4 = 3 := by omega
  have hl : (8 * w') % 24 = 8 ∨ (8 * w') % 24 = 16 := by omega
  rcases hX4 with hX4 | hX4 <;> rcases hl with hl | hl
  · -- l = 5 l0, k = 7 (3 X)
    refine ⟨(5 * (8 * w') + 8) / 24, 7 * (3 * X), ?_, by omega, by omega⟩
    rw [show 24 * ((5 * (8 * w') + 8) / 24) - 8 = 5 * (8 * w') by omega, hn]; ring
  · -- l = l0, k = 35 (3 X)
    refine ⟨(8 * w' + 8) / 24, 35 * (3 * X), ?_, by omega, by omega⟩
    rw [show 24 * ((8 * w' + 8) / 24) - 8 = 8 * w' by omega, hn]; ring
  · -- l = 35 l0, k = 3 X
    refine ⟨(35 * (8 * w') + 8) / 24, 3 * X, ?_, by omega, by omega⟩
    rw [show 24 * ((35 * (8 * w') + 8) / 24) - 8 = 35 * (8 * w') by omega, hn]; ring
  · -- l = 7 l0, k = 5 (3 X)
    refine ⟨(7 * (8 * w') + 8) / 24, 5 * (3 * X), ?_, by omega, by omega⟩
    rw [show 24 * ((7 * (8 * w') + 8) / 24) - 8 = 7 * (8 * w') by omega, hn]; ring

/-- Luo–Lin Corollary 4.3, the `n ≡ 1 (mod 840)` half. -/
lemma cor_4_3 {n : ℤ} (h1 : n % 840 = 1) (hsq : IsSquare (P n)) : n = 1 := by
  by_contra hne
  obtain ⟨m, k, rfl, hk0, hk⟩ := split h1 hne
  have hJ := theorem_1_1 (m := m) hk0 hk
  obtain ⟨y, hy⟩ := hsq
  rw [hy, ← sq, jacobiSym.pow_left] at hJ
  nlinarith [sq_nonneg (jacobiSym y (8 * P k ^ 2 - 4 * P k - 1).toNat)]

lemma P_neg_odd {n : ℤ} (h : Odd n) : P (-n) = P n := by
  rw [P_neg, sgn_odd h]; ring

/-- All odd `n` with `P n` a square: `n = ±1, ±7`. -/
theorem P_sq {n : ℤ} (hodd : Odd n) (hsq : IsSquare (P n)) :
    n = 1 ∨ n = -1 ∨ n = 7 ∨ n = -7 := by
  rcases sieve hodd hsq with h | h | h | h
  · exact Or.inl (cor_4_3 h hsq)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    have hm : Odd m := by rcases hodd with ⟨j, hj⟩; exact Int.odd_iff.2 (by omega)
    rcases seven hm hsq with rfl | rfl <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    have hm : Odd m := by rcases hodd with ⟨j, hj⟩; exact Int.odd_iff.2 (by omega)
    rcases seven hm hsq with rfl | rfl <;> simp
  · have h' : (-n) % 840 = 1 := by omega
    have := cor_4_3 h' (by rwa [P_neg_odd hodd])
    omega

lemma Q_seven : Q 7 = 239 := by
  simp only [show (7 : ℤ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num, Q_add_one, P_add_one,
    Q_zero, P_zero]
  norm_num

/-- **Ljunggren's theorem** (1942), by the elementary method of Luo–Lin (Proc. AMS 154 (2026)). -/
theorem ljunggren : RefactorableFC.Ljunggren := by
  intro x y h
  have h' : (x : ℤ) ^ 2 - 2 * ((y : ℤ) ^ 2) ^ 2 = -1 := by
    have : ((x ^ 2 + 1 : ℕ) : ℤ) = ((2 * y ^ 4 : ℕ) : ℤ) := by rw [h]
    push_cast at this; linear_combination this
  obtain ⟨n, hodd, hx, hy⟩ := neg_pell_classify (by positivity) (by positivity) h'
  have hsq : IsSquare (P n) := ⟨(y : ℤ), by rw [← hy]; ring⟩
  have hs1 := sgn_odd (show Odd (1 : ℤ) by decide)
  have hs7 := sgn_odd (show Odd (7 : ℤ) by decide)
  rcases P_sq hodd hsq with rfl | rfl | rfl | rfl
  · left; rw [Q_one] at hx; exact_mod_cast hx
  · exfalso; rw [Q_neg, hs1, Q_one] at hx; omega
  · right; rw [Q_seven] at hx; exact_mod_cast hx
  · exfalso; rw [Q_neg, hs7, Q_seven] at hx; omega

end RefactorableFC.LjunggrenProof
