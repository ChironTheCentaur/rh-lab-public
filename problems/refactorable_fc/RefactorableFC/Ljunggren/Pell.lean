import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Pell sequences for Ljunggren's theorem (rung L1)

`Q n + P n √2 = (1 + √2) ^ n` for `n : ℤ`, following Luo–Lin, Proc. AMS 154 (2026), §2.
-/

namespace RefactorableFC.LjunggrenProof

open Zsqrtd

/-- The unit `1 + √2` of `ℤ√2`. -/
def u : (ℤ√2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by ext <;> simp, by ext <;> simp⟩

/-- `Q n` is the rational part of `(1 + √2) ^ n`. -/
def Q (n : ℤ) : ℤ := ((u ^ n : (ℤ√2)ˣ) : ℤ√2).re

/-- `P n` is the `√2` part of `(1 + √2) ^ n`. -/
def P (n : ℤ) : ℤ := ((u ^ n : (ℤ√2)ˣ) : ℤ√2).im

/-- The sign `(-1) ^ n` for `n : ℤ`, as an integer. -/
def sgn (n : ℤ) : ℤ := (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)

lemma coe_u_zpow (n : ℤ) : ((u ^ n : (ℤ√2)ˣ) : ℤ√2) = ⟨Q n, P n⟩ := by ext <;> rfl

lemma Q_zero : Q 0 = 1 := by simp [Q]
lemma P_zero : P 0 = 0 := by simp [P]

lemma Q_add_one (n : ℤ) : Q (n + 1) = Q n + 2 * P n := by
  have h : ((u ^ (n + 1) : (ℤ√2)ˣ) : ℤ√2) = ((u ^ n : (ℤ√2)ˣ) : ℤ√2) * ⟨1, 1⟩ := by
    rw [zpow_add_one]; rfl
  have := congrArg Zsqrtd.re h
  rw [coe_u_zpow, coe_u_zpow] at this
  simpa [Q, mul_comm] using this

lemma P_add_one (n : ℤ) : P (n + 1) = Q n + P n := by
  have h : ((u ^ (n + 1) : (ℤ√2)ˣ) : ℤ√2) = ((u ^ n : (ℤ√2)ˣ) : ℤ√2) * ⟨1, 1⟩ := by
    rw [zpow_add_one]; rfl
  have := congrArg Zsqrtd.im h
  rw [coe_u_zpow, coe_u_zpow] at this
  simpa using this

lemma Q_one : Q 1 = 1 := by simpa [Q_zero, P_zero] using Q_add_one 0
lemma P_one : P 1 = 1 := by simpa [Q_zero, P_zero] using P_add_one 0

lemma P_add_two (n : ℤ) : P (n + 2) = 2 * P (n + 1) + P n := by
  rw [show n + 2 = n + 1 + 1 by ring, P_add_one, Q_add_one, P_add_one]; ring

lemma Q_add_two (n : ℤ) : Q (n + 2) = 2 * Q (n + 1) + Q n := by
  rw [show n + 2 = n + 1 + 1 by ring, Q_add_one, Q_add_one, P_add_one]; ring

lemma sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  simp [sgn, zpow_add]

lemma sgn_sq (n : ℤ) : sgn n * sgn n = 1 := by
  rw [← sgn_add]; simp only [sgn]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with h | h
  · rw [← two_mul, mul_comm, zpow_mul, h]; simp
  · rw [← two_mul, mul_comm, zpow_mul, h]; simp

lemma sgn_odd {n : ℤ} (h : Odd n) : sgn n = -1 := by simp [sgn, h.neg_one_zpow]
lemma sgn_even {n : ℤ} (h : Even n) : sgn n = 1 := by simp [sgn, h.neg_one_zpow]

/-- (2.2) -/
lemma Q_sq_sub (n : ℤ) : Q n ^ 2 - 2 * P n ^ 2 = sgn n := by
  have hu : Units.map (Zsqrtd.normMonoidHom (d := 2)) u = -1 := by
    ext; show Zsqrtd.norm (⟨1, 1⟩ : ℤ√2) = -1; simp [Zsqrtd.norm_def]
  have h := congrArg Units.val (map_zpow (Units.map (Zsqrtd.normMonoidHom (d := 2))) u n)
  rw [hu] at h
  unfold sgn; rw [← h]
  show _ = Zsqrtd.norm ((u ^ n : (ℤ√2)ˣ) : ℤ√2)
  rw [coe_u_zpow, Zsqrtd.norm_def]; ring

lemma Q_add (m n : ℤ) : Q (m + n) = Q m * Q n + 2 * (P m * P n) := by
  have h := congrArg Zsqrtd.re (congrArg Units.val (zpow_add u m n))
  rw [Units.val_mul, coe_u_zpow, coe_u_zpow, coe_u_zpow] at h
  simp at h; rw [h]; ring

lemma P_add (m n : ℤ) : P (m + n) = Q m * P n + P m * Q n := by
  have h := congrArg Zsqrtd.im (congrArg Units.val (zpow_add u m n))
  rw [Units.val_mul, coe_u_zpow, coe_u_zpow, coe_u_zpow] at h
  simpa using h

/-- (2.1) -/
lemma Q_two_mul (n : ℤ) : Q (2 * n) = Q n ^ 2 + 2 * P n ^ 2 := by
  rw [two_mul, Q_add]; ring

/-- (2.1) -/
lemma P_two_mul (n : ℤ) : P (2 * n) = 2 * P n * Q n := by
  rw [two_mul, P_add]; ring

lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  have h := sgn_add n (-n)
  rw [add_neg_cancel] at h
  have h0 : sgn 0 = 1 := by simp [sgn]
  linear_combination (-(sgn (-n))) * sgn_sq n - sgn n * (h0.symm.trans h)

lemma Q_neg_P_neg (n : ℤ) : Q (-n) = sgn n * Q n ∧ P (-n) = -(sgn n * P n) := by
  have e1 := Q_add n (-n)
  have e2 := P_add n (-n)
  rw [add_neg_cancel, Q_zero] at e1
  rw [add_neg_cancel, P_zero] at e2
  have e3 := Q_sq_sub n
  have e4 := sgn_sq n
  constructor
  · linear_combination (-(Q (-n))) * e4 + sgn n * (-(Q n) * e1 + 2 * P n * e2 - Q (-n) * e3)
  · linear_combination (-(P (-n))) * e4 + sgn n * (P n * e1 - Q n * e2 - P (-n) * e3)

/-- (2.3) -/
lemma P_neg (n : ℤ) : P (-n) = -(sgn n * P n) := (Q_neg_P_neg n).2

lemma Q_neg (n : ℤ) : Q (-n) = sgn n * Q n := (Q_neg_P_neg n).1

/-- (2.5), `P` half. -/
lemma Q_dvd_P_add (n k : ℤ) : Q k ∣ P (n + 2 * k) + sgn k * P n := by
  refine ⟨2 * Q n * P k + 2 * P n * Q k, ?_⟩
  rw [P_add, Q_two_mul, P_two_mul]
  linear_combination (-P n) * Q_sq_sub k

/-- (2.5), `Q` half. -/
lemma Q_dvd_Q_add (n k : ℤ) : Q k ∣ Q (n + 2 * k) + sgn k * Q n := by
  refine ⟨2 * Q n * Q k + 4 * P n * P k, ?_⟩
  rw [Q_add, Q_two_mul, P_two_mul]
  linear_combination (-Q n) * Q_sq_sub k

lemma pos_nat (n : ℕ) : 1 ≤ Q n ∧ 0 ≤ P n ∧ (1 ≤ n → 1 ≤ P n) := by
  induction n with
  | zero => simp [Q_zero, P_zero]
  | succ n ih =>
    push_cast
    rw [Q_add_one, P_add_one]
    omega

lemma P_pos_of_odd {n : ℤ} (h : Odd n) : 1 ≤ P n := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact (pos_nat n).2.2 (by rcases h with ⟨k, hk⟩; omega)
  · have := (pos_nat (-n).toNat).2.2 (by omega)
    rw [Int.toNat_of_nonneg (by omega), P_neg, sgn_odd h] at this
    linarith

/-- The fundamental solution `3 + 2√2` of `x ^ 2 - 2 y ^ 2 = 1`. -/
def f : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

lemma f_isFundamental : Pell.IsFundamental f := by
  refine ⟨by simp [f], by simp [f], fun {b} hb => ?_⟩
  have hp := b.prop
  simp only [f, Pell.Solution₁.x_mk]
  by_contra hlt
  have hx : b.x = 2 := by omega
  rw [hx] at hp
  omega

lemma coe_u_sq : ((u : ℤ√2)) ^ 2 = ⟨3, 2⟩ := by
  ext <;> simp [u, sq]

/-- Every nonnegative solution of `a ^ 2 - 2 b ^ 2 = -1` is `(Q n, P n)` with `n` odd. -/
theorem neg_pell_classify {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 - 2 * b ^ 2 = -1) :
    ∃ n : ℤ, Odd n ∧ a = Q n ∧ b = P n := by
  set s : Pell.Solution₁ 2 := Pell.Solution₁.mk (a + 2 * b) (a + b) (by linear_combination -h)
  obtain ⟨m, hm⟩ := f_isFundamental.eq_pow_of_nonneg (a := s)
    (by simp [s]; nlinarith) (by simp [s]; omega)
  have hc : ((u ^ (2 * (m : ℤ)) : (ℤ√2)ˣ) : ℤ√2) = ⟨a + 2 * b, a + b⟩ := by
    have h1 := congrArg (fun t : Pell.Solution₁ 2 => (t : ℤ√2)) hm
    simp only [s, Pell.Solution₁.coe_mk] at h1
    rw [h1, zpow_mul, zpow_natCast, zpow_two]
    push_cast
    rw [← sq, coe_u_sq]
    rfl
  rw [coe_u_zpow] at hc
  have hQ := congrArg Zsqrtd.re hc
  have hP := congrArg Zsqrtd.im hc
  simp only at hQ hP
  have h2 : 2 * (m : ℤ) = (2 * m - 1) + 1 := by ring
  rw [h2, Q_add_one] at hQ
  rw [h2, P_add_one] at hP
  exact ⟨2 * m - 1, ⟨m - 1, by ring⟩, by omega, by omega⟩

end RefactorableFC.LjunggrenProof
