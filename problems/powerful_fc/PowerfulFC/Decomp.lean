import PowerfulFC.Defs

/-!
# Powerful numbers are exactly `a² b³` with `b` squarefree, uniquely
-/

namespace PowerfulFC

lemma powerful_sq_mul_cube (a b : ℕ) : (a ^ 2 * b ^ 3).Powerful := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
  · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) 2) _
  · refine Dvd.dvd.mul_left ?_ _
    exact (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) 3)

/-- The exponent of `p` in `m² s` with `s` squarefree has parity `s.factorization p`. -/
lemma factorization_sq_mul_sqfree {m s : ℕ} (hm : m ≠ 0) (hs : Squarefree s) (p : ℕ) :
    s.factorization p = (m ^ 2 * s).factorization p % 2 := by
  have hs0 : s ≠ 0 := hs.ne_zero
  rw [Nat.factorization_mul (pow_ne_zero 2 hm) hs0, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : s.factorization p ≤ 1 := hs.natFactorization_le_one p
  omega

lemma sqfree_unique {m s m' s' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) (hs : Squarefree s)
    (hs' : Squarefree s') (h : m ^ 2 * s = m' ^ 2 * s') : s = s' := by
  apply Nat.eq_of_factorization_eq hs.ne_zero hs'.ne_zero
  intro p
  rw [factorization_sq_mul_sqfree hm hs, factorization_sq_mul_sqfree hm' hs', h]

lemma decomp_unique {a b c d : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hb : Squarefree b) (hd : Squarefree d)
    (h : a ^ 2 * b ^ 3 = c ^ 2 * d ^ 3) : a = c ∧ b = d := by
  have hb0 : b ≠ 0 := hb.ne_zero
  have hd0 : d ≠ 0 := hd.ne_zero
  have hbd : b = d := by
    refine sqfree_unique (m := a * b) (m' := c * d) (mul_ne_zero ha hb0) (mul_ne_zero hc hd0) hb hd ?_
    calc (a * b) ^ 2 * b = a ^ 2 * b ^ 3 := by ring
      _ = c ^ 2 * d ^ 3 := h
      _ = (c * d) ^ 2 * d := by ring
  subst hbd
  refine ⟨?_, rfl⟩
  have h2 : a ^ 2 = c ^ 2 := Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hb0) 3) h
  exact Nat.pow_left_injective (by norm_num) h2

lemma exists_decomp {n : ℕ} (hn : n ≠ 0) (hP : n.Powerful) :
    ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = n := by
  obtain ⟨s, m, hs0, hm0, hmn, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  -- every prime factor of `s` divides `m`
  have hsm : s ∣ m := by
    rw [← Nat.factorization_le_iff_dvd hs0.ne' hm0.ne']
    intro p
    have h1 : s.factorization p ≤ 1 := hs.natFactorization_le_one p
    rcases Nat.lt_or_ge (s.factorization p) 1 with h0 | h0
    · omega
    · have hps : p ∣ s := Nat.dvd_of_factorization_pos (by omega)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization s ▸
        Finsupp.mem_support_iff.2 (by omega))
      have hpn : p ∣ n := hmn ▸ Dvd.dvd.mul_left hps _
      have hp2 : p ^ 2 ∣ m ^ 2 * s := hmn ▸ hP p (Nat.mem_primeFactors.2 ⟨hpp, hpn, hn⟩)
      have hpm : p ∣ m := by
        by_contra hpm
        have hcop : (p ^ 2).Coprime (m ^ 2) :=
          Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpm)
        have : p * p ∣ s := by
          rw [← pow_two]; exact hcop.dvd_of_dvd_mul_left hp2
        exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (hs p this))
      have := (Nat.Prime.factorization_pos_of_dvd hpp hm0.ne' hpm)
      omega
  obtain ⟨c, rfl⟩ := hsm
  refine ⟨c, s, Nat.pos_of_ne_zero (by rintro rfl; simp at hm0), hs, ?_⟩
  rw [← hmn]; ring

end PowerfulFC
