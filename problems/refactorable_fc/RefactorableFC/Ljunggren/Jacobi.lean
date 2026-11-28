import RefactorableFC.Ljunggren.Sieve
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Luo–Lin Theorem 1.1 (rung L3)

If `n = 1 + λ k` with `k > 0`, `k ≡ 9 (mod 12)` and `λ ≡ -8 (mod 24)`, then
`J(P n | R k) = -1`, where `R k = 8 P k ^ 2 - 4 P k - 1`.
-/

namespace RefactorableFC.LjunggrenProof

/-- Residues of `Q k`, `P k`, `P (k + 1)` for `k ≡ 9 (mod 12)`, read off the period 24 mod 40. -/
lemma res40 {k : ℤ} (hk : k % 12 = 9) :
    Q k % 8 = 1 ∧ P k % 2 = 1 ∧ P (k + 1) % 4 = 2 ∧ P (k + 1) % 5 = 3 := by
  have hT : qp 40 24 = (1 % 40, 0) := by decide +kernel
  have h1 := QP_mod hT (by decide) (by norm_num) k
  have h2 := QP_mod hT (by decide) (by norm_num) (k + 1)
  simp only [Nat.cast_ofNat] at h1 h2
  have hk24 : k % 24 = 9 ∨ k % 24 = 21 := by omega
  rcases hk24 with h | h
  · have h' : (k + 1) % 24 = 10 := by omega
    rw [h] at h1; rw [h'] at h2
    have a1 := cast_mod h1.1; have a2 := cast_mod h1.2; have a3 := cast_mod h2.2
    have c1 : (qp 40 9).1 % 8 = 1 := by decide +kernel
    have c2 : (qp 40 9).2 % 2 = 1 := by decide +kernel
    have c3 : (qp 40 10).2 % 4 = 2 := by decide +kernel
    have c4 : (qp 40 10).2 % 5 = 3 := by decide +kernel
    simp only [show ((9 : ℤ)).toNat = 9 from rfl, show ((10 : ℤ)).toNat = 10 from rfl] at a1 a2 a3
    omega
  · have h' : (k + 1) % 24 = 22 := by omega
    rw [h] at h1; rw [h'] at h2
    have a1 := cast_mod h1.1; have a2 := cast_mod h1.2; have a3 := cast_mod h2.2
    have c1 : (qp 40 21).1 % 8 = 1 := by decide +kernel
    have c2 : (qp 40 21).2 % 2 = 1 := by decide +kernel
    have c3 : (qp 40 22).2 % 4 = 2 := by decide +kernel
    have c4 : (qp 40 22).2 % 5 = 3 := by decide +kernel
    simp only [show ((21 : ℤ)).toNat = 21 from rfl, show ((22 : ℤ)).toNat = 22 from rfl] at a1 a2 a3
    omega

lemma J_congr {a b R : ℤ} {Rn : ℕ} (hR : (Rn : ℤ) = R) (h : R ∣ a - b) :
    jacobiSym a Rn = jacobiSym b Rn :=
  jacobiSym.mod_left' (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hR ▸ h)))

lemma J_sq_one {a x : ℤ} {Rn : ℕ} (hR : 0 < (Rn : ℤ)) (h : (Rn : ℤ) ∣ a - x ^ 2)
    (hc : IsCoprime x Rn) : jacobiSym a Rn = 1 := by
  rw [J_congr rfl h]
  exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hc)

/-- `R k ∣ P (n) + P (1 + 4 k)` for `n = 1 + (24 m - 8) k`. -/
lemma R_dvd {k m : ℤ} (hk : Odd k) :
    (8 * P k ^ 2 - 4 * P k - 1) ∣ P (1 + (24 * m - 8) * k) + P (1 + 4 * k) := by
  set R := 8 * P k ^ 2 - 4 * P k - 1 with hR
  have e := Q_sq_sub k
  rw [sgn_odd hk] at e
  have h6 : R ∣ Q (6 * k) := by
    have h1 : Q (6 * k) = Q (2 * k) * (Q (2 * k) ^ 2 + 6 * P (2 * k) ^ 2) := by
      rw [show 6 * k = 2 * k + 2 * (2 * k) by ring, Q_add, Q_two_mul (2 * k),
        P_two_mul (2 * k)]; ring
    have hfac : Q (2 * k) ^ 2 + 6 * P (2 * k) ^ 2 = (8 * P k ^ 2 + 4 * P k - 1) * R := by
      rw [Q_two_mul, P_two_mul, hR]
      linear_combination (30 * P k ^ 2 + Q k ^ 2 - 1) * e
    rw [h1, hfac]; exact ⟨Q (2 * k) * (8 * P k ^ 2 + 4 * P k - 1), by ring⟩
  have hstep : ∀ x, R ∣ P (x + 12 * k) + P x := by
    intro x
    have := Q_dvd_P_add x (6 * k)
    rw [sgn_even ⟨3 * k, by ring⟩, one_mul, show x + 2 * (6 * k) = x + 12 * k by ring] at this
    exact h6.trans this
  have h24 : ∀ y, R ∣ P (y + 24 * k) - P y := by
    intro y
    have a := hstep (y + 12 * k)
    have b := hstep y
    rw [show y + 12 * k + 12 * k = y + 24 * k by ring] at a
    have := dvd_sub a b
    rwa [show P (y + 24 * k) + P (y + 12 * k) - (P (y + 12 * k) + P y)
      = P (y + 24 * k) - P y by ring] at this
  have hj : ∀ j : ℤ, ∀ x, R ∣ P (x + 24 * k * j) - P x := by
    intro j
    induction j using Int.induction_on with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      have := dvd_add (h24 (x + 24 * k * j)) (ih x)
      rwa [show x + 24 * k * j + 24 * k = x + 24 * k * (j + 1) by ring, sub_add_sub_cancel]
        at this
    | pred j ih =>
      intro x
      have h := h24 (x + 24 * k * (-j - 1))
      rw [show x + 24 * k * (-j - 1) + 24 * k = x + 24 * k * -j by ring] at h
      convert dvd_sub (ih x) h using 1; ring
  have a := hj (m - 1) (1 + 4 * k + 12 * k)
  have b := hstep (1 + 4 * k)
  rw [show 1 + 4 * k + 12 * k + 24 * k * (m - 1) = 1 + (24 * m - 8) * k by ring] at a
  convert dvd_add a b using 1; ring

/-- The pure algebra of Theorem 1.1, after the Pell sequences are named. -/
lemma theorem_1_1_core {q p q' p' Pn P14 : ℤ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hq8 : q % 8 = 1) (hp2 : p % 2 = 1) (hp4 : p' % 4 = 2) (hp5 : p' % 5 = 3)
    (e : q ^ 2 - 2 * p ^ 2 = -1) (e' : q' ^ 2 - 2 * p' ^ 2 = 1)
    (hp' : p' = q + p) (hq' : q' = q + 2 * p)
    (hP14 : P14 = (q ^ 2 + 2 * p ^ 2) ^ 2 + 2 * (2 * p * q) ^ 2
      + 2 * (2 * p * q) * (q ^ 2 + 2 * p ^ 2))
    (hdvd : (8 * p ^ 2 - 4 * p - 1) ∣ Pn + P14) :
    jacobiSym Pn (8 * p ^ 2 - 4 * p - 1).toNat = -1 := by
  have hR0 : 0 < 8 * p ^ 2 - 4 * p - 1 := by nlinarith
  set Rn := (8 * p ^ 2 - 4 * p - 1).toNat with hRndef
  have hRn : (Rn : ℤ) = 8 * p ^ 2 - 4 * p - 1 := Int.toNat_of_nonneg hR0.le
  have hR8 : Rn % 8 = 3 := by
    have hpj : p = 2 * (p / 2) + 1 := by omega
    have : (Rn : ℤ) = 8 * (4 * (p / 2) ^ 2 + 3 * (p / 2)) + 3 := by
      rw [hRn]; nth_rw 1 [hpj]; nth_rw 2 [hpj]; ring
    omega
  have hRodd : Odd Rn := Nat.odd_iff.2 (by omega)
  -- step 1: `P n ≡ T0 (mod R)`
  set T0 := -4 * p ^ 2 + 2 * p - q * (2 * p + 1) with hT0
  have s1 : jacobiSym Pn Rn = jacobiSym T0 Rn := by
    refine J_congr hRn ?_
    have h2 : (8 * p ^ 2 - 4 * p - 1) ∣ P14 + T0 :=
      ⟨-(-4 * p ^ 2 - 2 * p * q - 2 * p - q + 1), by
        rw [hP14, hT0]
        linear_combination (-(-14 * p ^ 2 - 4 * p * q - q ^ 2 + 1)) * e⟩
    convert dvd_sub hdvd h2 using 1; ring
  -- step 2: `J(-2 | R) = 1`
  have hneg2 : jacobiSym (-2) Rn = 1 := by
    rw [jacobiSym.at_neg_two hRodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    have : Rn % 2 = 1 := by omega
    simp [hR8, this]
  have s2 : jacobiSym T0 Rn = jacobiSym (1 + q * (4 * p + 2)) Rn := by
    rw [show jacobiSym T0 Rn = jacobiSym (-2) Rn * jacobiSym T0 Rn by rw [hneg2, one_mul],
      ← jacobiSym.mul_left]
    exact J_congr hRn ⟨1, by rw [hT0]; ring⟩
  -- Lemma 4.1, first half: `J(Q k | R k) = 1`
  have hq0 : 0 ≤ q := by omega
  set qn := q.toNat with hqndef
  have hqn : (qn : ℤ) = q := Int.toNat_of_nonneg hq0
  have L41a : jacobiSym q Rn = 1 := by
    rw [← hqn, jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hRodd, hRn]
    refine J_sq_one (x := 2 * p - 1) (by omega) ⟨2 * q, by rw [hqn]; linear_combination (-2) * e⟩
      ⟨2 * p + 1, -2 * q, by rw [hqn]; linear_combination (-2) * e⟩
  -- step 4
  set N := p' - 1 with hN
  have hN0 : 0 < N := by omega
  set Nn := N.toNat with hNndef
  have hNn : (Nn : ℤ) = N := Int.toNat_of_nonneg hN0.le
  have hN4 : Nn % 4 = 1 := by omega
  have hN5 : Nn % 5 = 2 := by omega
  have s4 : jacobiSym (1 + q * (4 * p + 2)) Rn = jacobiSym N Rn := by
    rw [show jacobiSym (1 + q * (4 * p + 2)) Rn = jacobiSym q Rn * jacobiSym (1 + q * (4 * p + 2)) Rn
      by rw [L41a, one_mul], ← jacobiSym.mul_left]
    exact J_congr hRn ⟨p + 1, by rw [hN, hp']; linear_combination (4 * p + 2) * e⟩
  -- step 5: reciprocity
  have s5 : jacobiSym N Rn = jacobiSym (8 * p ^ 2 - 4 * p - 1) Nn := by
    rw [← hNn, jacobiSym.quadratic_reciprocity_one_mod_four hN4 hRodd, hRn]
  -- step 6: `R ≡ 5 (7 - 4 Q_{k+1}) (mod N)`
  have hpq : p = q' - p' := by omega
  have s6 : jacobiSym (8 * p ^ 2 - 4 * p - 1) Nn = jacobiSym 5 Nn * jacobiSym (7 - 4 * q') Nn := by
    rw [← jacobiSym.mul_left]
    exact J_congr hNn ⟨24 * p' - 16 * q' + 28, by rw [hpq, hN]; linear_combination 8 * e'⟩
  -- Lemma 4.1, second half
  have L41b : jacobiSym (7 - 4 * q') Nn = 1 :=
    J_sq_one (x := q' - 2) (by omega) ⟨-(2 * p' + 2), by rw [hNn, hN]; linear_combination (-1) * e'⟩
      ⟨-(q' + 2), 2 * p' + 2, by rw [hNn, hN]; linear_combination (-1) * e'⟩
  -- step 7
  have s7 : jacobiSym 5 Nn = -1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := Nn) (by norm_num)
      (Nat.odd_iff.2 (by omega))
    push_cast at h
    rw [h, jacobiSym.mod_left, show ((Nn : ℤ) % ((5 : ℕ) : ℤ)) = 2 by omega]
    norm_num
  rw [s1, s2, s4, s5, s6, L41b, s7]; norm_num

/-- Luo–Lin Theorem 1.1. -/
theorem theorem_1_1 {k m : ℤ} (hk0 : 0 < k) (hk : k % 12 = 9) :
    jacobiSym (P (1 + (24 * m - 8) * k)) (8 * P k ^ 2 - 4 * P k - 1).toNat = -1 := by
  have hko : Odd k := Int.odd_iff.2 (by omega)
  have hk1e : Even (k + 1) := Int.even_iff.2 (by omega)
  obtain ⟨hq8, hp2, hp4, hp5⟩ := res40 hk
  have hpos : 1 ≤ Q k ∧ 1 ≤ P k := by
    have := pos_nat k.toNat
    rw [Int.toNat_of_nonneg hk0.le] at this
    exact ⟨this.1, this.2.2 (by omega)⟩
  have e := Q_sq_sub k
  rw [sgn_odd hko] at e
  have e' := Q_sq_sub (k + 1)
  rw [sgn_even hk1e] at e'
  have hP14 : P (1 + 4 * k) = (Q k ^ 2 + 2 * P k ^ 2) ^ 2 + 2 * (2 * P k * Q k) ^ 2
      + 2 * (2 * P k * Q k) * (Q k ^ 2 + 2 * P k ^ 2) := by
    rw [show 1 + 4 * k = 2 * (2 * k) + 1 by ring, P_add_one]
    simp only [Q_two_mul, P_two_mul]
  exact theorem_1_1_core hpos.2 hpos.1 hq8 hp2 hp4 hp5 e e' (P_add_one k) (Q_add_one k) hP14
    (R_dvd hko)

end RefactorableFC.LjunggrenProof
