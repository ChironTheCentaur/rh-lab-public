import RefactorableFC.Ljunggren.Pell
import Mathlib.Tactic.NormNum.Prime
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# `P n = □` with `n ≡ ±7 (mod 840)` (rung L4a)

Luo–Lin, Lemmas 5.1 and 5.2.
-/

namespace RefactorableFC.LjunggrenProof

/-- Luo–Lin Lemma 5.1, even case: `x ^ 6 + 5 x ^ 4 + 6 x ^ 2 + 1 = s ^ 2` with `x = 2 z`, `z ≥ 1`,
forces `z = 1`. -/
lemma sextic {z s : ℤ} (hz : 1 ≤ z) (hs : 0 ≤ s)
    (h : (2 * z) ^ 6 + 5 * (2 * z) ^ 4 + 6 * (2 * z) ^ 2 + 1 = s ^ 2) : z = 1 := by
  set A := 8 * z ^ 3 + 5 * z with hA
  have hf : s ^ 2 = A ^ 2 - z ^ 2 + 1 := by rw [← h, hA]; ring
  have hA1 : 1 ≤ A := by nlinarith
  have hlo : (A - 1) ^ 2 < s ^ 2 := by rw [hf]; nlinarith
  have hhi : s ^ 2 ≤ A ^ 2 := by rw [hf]; nlinarith
  have h1 : A - 1 < s := by
    by_contra hc; push Not at hc; nlinarith
  have h2 : s ≤ A := by
    by_contra hc; push Not at hc; nlinarith
  have hsA : s = A := by omega
  rw [hsA] at hf
  nlinarith

lemma three_le_Q_nat (n : ℕ) (hn : 2 ≤ n) : 3 ≤ Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · omega
      · have h1 := Q_add_one 1
        rw [Q_one, P_one] at h1
        push_cast; rw [show (1 : ℤ) + 1 = 2 by norm_num] at h1; norm_num; omega
    · have := ih h
      have h1 := Q_add_one (n : ℤ)
      have := (pos_nat n).2.1
      push_cast; omega

/-- `|Q m| = 1` with `m` odd forces `m = ±1`. -/
lemma eq_one_of_Q {m : ℤ} (h : Q m = 1 ∨ Q m = -1) : m = 1 ∨ m = -1 ∨ m = 0 := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · interval_cases m <;> simp
    · have := three_le_Q_nat m h2; omega
  · have hm' : 0 ≤ -m := by omega
    have hq := Q_neg (-m)
    rw [neg_neg] at hq
    lift (-m) to ℕ using hm' with k hk
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k <;> omega
    · have := three_le_Q_nat k h2
      have hs := sgn_sq (k : ℤ)
      have : sgn (k : ℤ) = 1 ∨ sgn (k : ℤ) = -1 := by
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (k : ℤ)) with h | h <;> simp [sgn, h]
      rcases this with h3 | h3 <;> rw [h3] at hq <;> omega

lemma P_seven_mul (m : ℤ) :
    P (7 * m) = P m * (7 * Q m ^ 6 + 70 * Q m ^ 4 * P m ^ 2 + 84 * Q m ^ 2 * P m ^ 4
      + 8 * P m ^ 6) := by
  rw [show 7 * m = m + (m + (m + (m + (m + (m + m))))) by ring]
  simp only [Q_add, P_add]
  ring

/-- Luo–Lin Lemma 5.2: `n = 7 m`, `m` odd, `P n` a square ⇒ `m = ±1`. -/
theorem seven {m : ℤ} (hm : Odd m) (hsq : IsSquare (P (7 * m))) : m = 1 ∨ m = -1 := by
  have e := Q_sq_sub m
  rw [sgn_odd hm] at e
  set q := Q m
  set p := P m
  set S := 7 * q ^ 6 + 70 * q ^ 4 * p ^ 2 + 84 * q ^ 2 * p ^ 4 + 8 * p ^ 6 with hS
  have hp1 : 1 ≤ p := P_pos_of_odd hm
  have hSpos : 0 < S := by positivity
  have h7 : ¬ (7 : ℤ) ∣ p := by
    rintro ⟨c, hc⟩
    have : q ^ 2 % 7 = 6 := by
      have : q ^ 2 = 7 * (14 * c ^ 2) - 1 := by rw [hc] at e; linear_combination e
      omega
    have h := Int.emod_emod_of_dvd q (by norm_num : (7 : ℤ) ∣ 7)
    have : q ^ 2 % 7 = (q % 7) ^ 2 % 7 := by rw [sq, sq, Int.mul_emod]
    have hq7 : 0 ≤ q % 7 ∧ q % 7 < 7 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    obtain ⟨h0, h6⟩ := hq7
    interval_cases hr : q % 7 <;> omega
  have hcop : IsCoprime p S := by
    -- S ≡ -7 (mod p) and 7 ∤ p, 7 prime
    have hSmod : S = 7 * q ^ 6 + p * (70 * q ^ 4 * p + 84 * q ^ 2 * p ^ 3 + 8 * p ^ 5) := by
      rw [hS]; ring
    have hq6 : IsCoprime p q := by
      refine ⟨2 * p, -q, ?_⟩; linear_combination (-1 : ℤ) * e
    have h7p : IsCoprime p 7 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hd : Int.gcd p 7 ∣ 7 := by
        have := Int.gcd_dvd_right (a := p) (b := 7); exact_mod_cast this
      have h7' : Nat.Prime 7 := by norm_num
      rcases (Nat.dvd_prime h7').1 hd with h | h
      · exact h
      · exfalso; apply h7
        have := Int.gcd_dvd_left (a := p) (b := 7)
        rw [h] at this; exact_mod_cast this
    have : IsCoprime p (7 * q ^ 6) := h7p.mul_right (hq6.pow_right)
    rw [hSmod]
    exact this.add_mul_left_right _
  obtain ⟨y, hy⟩ := hsq
  rw [P_seven_mul] at hy
  obtain ⟨s0, hs0⟩ := Int.sq_of_isCoprime hcop.symm (by rw [mul_comm, hy, sq])
  have hSsq : S = |s0| ^ 2 := by
    rcases hs0 with h | h
    · rw [h, sq_abs]
    · exfalso; have := sq_nonneg s0; linarith
  have hqne : q ≠ 0 := by rintro hq; rw [hq] at e; nlinarith
  have hz : 1 ≤ |q| := Int.one_le_abs hqne
  have hf : (2 * |q|) ^ 6 + 5 * (2 * |q|) ^ 4 + 6 * (2 * |q|) ^ 2 + 1 = |s0| ^ 2 := by
    rw [← hSsq, hS]
    have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
    have e2 : (2 * |q|) ^ 6 + 5 * (2 * |q|) ^ 4 + 6 * (2 * |q|) ^ 2 + 1
        = 64 * (q ^ 2) ^ 3 + 80 * (q ^ 2) ^ 2 + 24 * q ^ 2 + 1 := by rw [← hq2]; ring
    rw [e2]
    linear_combination (4 * p ^ 4 + 44 * p ^ 2 * q ^ 2 + 2 * p ^ 2 + 57 * q ^ 4
      + 23 * q ^ 2 + 1) * e
  have h1 := sextic hz (abs_nonneg s0) hf
  have hq1 : q = 1 ∨ q = -1 := by
    rcases abs_eq (zero_le_one) |>.1 h1 with h | h <;> simp [h]
  rcases eq_one_of_Q hq1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h] at hm; exact absurd hm (by decide)

end RefactorableFC.LjunggrenProof
