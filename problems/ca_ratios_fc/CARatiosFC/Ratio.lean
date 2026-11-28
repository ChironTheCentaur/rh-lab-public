/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `alaoglu_erdos_prime_or_semiprime_ratio`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import Mathlib
import CARatiosFC.Defs
import CARatiosFC.Local

/-!
# R4: formal-conjectures' `alaoglu_erdos_prime_or_semiprime_ratio`

Write `A_p(ε) = topExp ε p` (R2) and `crit p a = log_p (p + 1/σ(p^a)) - 1`, the `ε` at which
`δ(ε, p) σ(p^a) = 1`. Then `a < A_p(ε) ↔ ε < crit p a` (`lt_topExp_iff`), `crit p` is strictly decreasing, and a
tie at `p` is exactly `ε = crit p (A_p ε)`.

* `n` is Alaoglu–Erdős colossally abundant iff `1 < n` and, for some `ε > 0`, every exponent of `n` is the LOWER
  per-prime argmax `A_p(ε)` (`IsLeastMax`): a tied prime at the upper exponent would give the maximizer `n / p < n`,
  against the strict clause.
* For consecutive `m < n` with witnesses `ε_m, ε_n`: `A_p` is antitone in `ε`, so `ε_n < ε_m` and `m ∣ n`. Let
  `ε₀` be the least `crit p a` over the finite set of `(p, a)` with `a < v_p(n)` and `crit p a ≤ ε_m`. Then at `ε₀`
  every exponent drops by at most one, only at tied primes, and at least one drops. The least maximizer `k` at `ε₀`
  satisfies `m ∣ k ∣ n`, `k ≠ n`, so consecutiveness gives `k = m`. Hence `n / m` is squarefree with prime factors
  among the at most two tied primes (`ties_subset_pair`, six exponentials): `n / m ∈ {p, pq}`.

The statement of `alaoglu_erdos_prime_or_semiprime_ratio` is formal-conjectures' (commit `ea8e3e19`) verbatim;
`controls/ca_ratios_fc_fidelity.py` checks it. Unconditional, standard axioms.
-/

open scoped ArithmeticFunction.sigma

namespace CARatiosFC

/-- The `ε` at which `δ(ε, p) σ(p^a) = 1`. -/
noncomputable def crit (p a : ℕ) : ℝ := Real.logb p (p + 1 / sig p a) - 1

lemma lt_crit_iff {ε : ℝ} {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ε < crit p a ↔ delta ε p * sig p a < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := sig_pos hp a
  have hy : 0 < (p : ℝ) + 1 / sig p a := add_pos (by linarith) (one_div_pos.mpr hs)
  unfold crit delta
  rw [show ε < Real.logb p (p + 1 / sig p a) - 1 ↔ 1 + ε < Real.logb p (p + 1 / sig p a) by
    constructor <;> intro h <;> linarith, Real.lt_logb_iff_rpow_lt hp1 hy, ← lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

lemma crit_strictAnti {p : ℕ} (hp : p.Prime) : StrictAnti (crit p) := by
  intro a b hab
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ha := sig_pos hp a
  have hlt := sig_strictMono hp hab
  have h1 : 1 / sig p b < 1 / sig p a := one_div_lt_one_div_of_lt ha hlt
  have h2 := Real.logb_lt_logb hp1 (add_pos (by linarith) (one_div_pos.mpr (sig_pos hp b)) : (0 : ℝ) < p + 1 / sig p b)
    (by linarith : (p : ℝ) + 1 / sig p b < p + 1 / sig p a)
  unfold crit
  linarith

lemma delta_crit_mul {p : ℕ} (hp : p.Prime) (a : ℕ) : delta (crit p a) p * sig p a = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := sig_pos hp a
  unfold delta crit
  rw [show 1 + (Real.logb p (p + 1 / sig p a) - 1) = Real.logb p (p + 1 / sig p a) by ring,
    Real.rpow_logb (by linarith) hp1.ne' (add_pos (by linarith) (one_div_pos.mpr hs)), add_sub_cancel_left]
  exact one_div_mul_cancel hs.ne'

/-- `a < A_p(ε) ↔ ε < crit p a`. -/
lemma lt_topExp_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    a < topExp ε p ↔ ε < crit p a := by
  rw [lt_crit_iff hp]
  refine ⟨lt_one_of_lt_topExp, fun h => ?_⟩
  by_contra hle
  have hle' := not_lt.mp hle
  have h1 := one_le_topExp hε hp
  have h2 := (sig_strictMono hp).monotone hle'
  have := delta_pos hε hp
  nlinarith

lemma not_lt_crit_topExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) : crit p (topExp ε p) ≤ ε :=
  not_lt.mp fun h => lt_irrefl _ ((lt_topExp_iff hε hp _).mpr h)

/-- `A_p` is antitone in `ε`. -/
lemma topExp_anti {ε ε' : ℝ} (hε : 0 < ε) (h : ε ≤ ε') {p : ℕ} (hp : p.Prime) :
    topExp ε' p ≤ topExp ε p := by
  by_contra hlt
  have h1 := (lt_topExp_iff (hε.trans_le h) hp _).mp (not_le.mp hlt)
  exact absurd (not_lt_crit_topExp hε hp) (not_le.mpr (lt_of_le_of_lt h h1))

lemma tie_of_eq_crit {ε : ℝ} {p : ℕ} (hp : p.Prime) (h : ε = crit p (topExp ε p)) : Tie ε p := by
  have := delta_crit_mul hp (topExp ε p)
  rw [← h] at this
  exact this

/-! ## Least maximizers -/

/-- `n` is the least maximizer of `g ε`: every exponent is the lower per-prime argmax. -/
def IsLeastMax (ε : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p, p.Prime → n.factorization p = topExp ε p

lemma factorization_le_of {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → m.factorization p ≤ n.factorization p) : m ∣ n := by
  rw [← Nat.factorization_le_iff_dvd hm hn]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma IsLeastMax.isMaxG {ε : ℝ} (hε : 0 < ε) {n : ℕ} (h : IsLeastMax ε n) : IsMaxG ε n :=
  (isMaxG_iff ε h.1).mpr fun p hp => (isMaxExp_iff hε hp _).mpr (Or.inl (h.2 p hp))

lemma IsLeastMax.dvd_of_isMaxG {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (h : IsLeastMax ε n) (hm : IsMaxG ε m) :
    n ∣ m := by
  refine factorization_le_of (by have := h.1; omega) (by have := hm.1; omega) fun p hp => ?_
  rw [h.2 p hp]
  rcases (isMaxExp_iff hε hp _).mp (((isMaxG_iff ε hm.1).mp hm) p hp) with h1 | ⟨-, h1⟩ <;> omega

/-- An Alaoglu–Erdős colossally abundant number is the least maximizer for its `ε`. -/
theorem isLeastMax_of_AE {n : ℕ} (h : IsAlaogluErdosColossallyAbundant n) :
    1 < n ∧ ∃ ε : ℝ, 0 < ε ∧ IsLeastMax ε n := by
  obtain ⟨hn1, ε, hε, hlt, hle⟩ := h
  have hmax : IsMaxG ε n := ⟨hn1.le, fun m hm => by
    rcases lt_trichotomy m n with h | rfl | h
    · exact (hlt m hm h).le
    · exact le_rfl
    · exact hle m h⟩
  refine ⟨hn1, ε, hε, hn1.le, fun p hp => ?_⟩
  rcases (isMaxExp_iff hε hp _).mp (((isMaxG_iff ε hn1.le).mp hmax) p hp) with h1 | ⟨-, h1⟩
  · exact h1
  · exfalso
    have hn0 : n ≠ 0 := by omega
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨k, rfl⟩ := hpn
    have hk0 : k ≠ 0 := by rintro rfl; simp at hn0
    have hkf : ∀ q, k.factorization q = (p * k).factorization q - if q = p then 1 else 0 := by
      intro q
      rw [Nat.factorization_mul hp.ne_zero hk0, hp.factorization]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2 <;> omega
    have hkmax : IsMaxG ε k := by
      refine (isMaxG_iff ε (by omega)).mpr fun q hq => ?_
      have hq' := ((isMaxG_iff ε hn1.le).mp hmax) q hq
      rw [hkf q]
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), h1, Nat.add_sub_cancel]
        exact (isMaxExp_iff hε hq _).mpr (Or.inl rfl)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hqp), Nat.sub_zero]
        exact hq'
    have hkn : k < p * k := lt_mul_left (Nat.pos_of_ne_zero hk0) hp.one_lt
    have h2 := hlt k (Nat.one_le_iff_ne_zero.mpr hk0) hkn
    have h3 := hkmax.2 (p * k) hn1.le
    exact absurd h3 (not_le.mpr h2)

/-- A least maximizer `n > 1` is Alaoglu–Erdős colossally abundant. -/
theorem AE_of_isLeastMax {n : ℕ} {ε : ℝ} (hn : 1 < n) (hε : 0 < ε) (h : IsLeastMax ε n) :
    IsAlaogluErdosColossallyAbundant n := by
  have hmax := h.isMaxG hε
  refine ⟨hn, ε, hε, fun m hm hmn => ?_, fun m hm => hmax.2 m (by omega)⟩
  rcases (hmax.2 m hm).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have hmm : IsMaxG ε m := ⟨hm, fun k hk => (hmax.2 k hk).trans_eq h1.symm⟩
    have := Nat.le_of_dvd (by omega) (h.dvd_of_isMaxG hε hmm)
    omega

/-- A least maximizer exists whenever the `A_p(ε)` are bounded by the exponents of some `n ≠ 0`. -/
lemma exists_isLeastMax {ε : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → topExp ε p ≤ n.factorization p) : ∃ k, IsLeastMax ε k := by
  classical
  let f : ℕ →₀ ℕ := Finsupp.onFinset n.primeFactors (fun p => if p.Prime then topExp ε p else 0) (by
    intro p hp
    by_cases hpp : p.Prime
    · simp only [hpp, ite_true] at hp
      have := h p hpp
      exact Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos (by omega), hn⟩
    · simp [hpp] at hp)
  have hfp : ∀ p ∈ f.support, p.Prime := by
    intro p hp
    by_contra hpp
    simp [f, hpp] at hp
  refine ⟨f.prod (· ^ ·), ?_, fun p hp => ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hfp p hp).ne_zero)
  · rw [Nat.factorization_prod_pow_eq_self hfp]
    simp [f, hp]

/-! ## The ratio theorem -/

/-- If `m < n` are consecutive Alaoglu–Erdős colossally abundant numbers, then `n / m` is either a prime or
a product of two distinct primes [AE44]. -/
theorem alaoglu_erdos_prime_or_semiprime_ratio (m n : ℕ)
    (h : AreConsecutiveAlaogluErdosColossallyAbundant m n) :
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q * m := by
  classical
  obtain ⟨hmn, hm, hn, hcons⟩ := h
  obtain ⟨hm1, εm, hεm, hLm⟩ := isLeastMax_of_AE hm
  obtain ⟨-, εn, hεn, hLn⟩ := isLeastMax_of_AE hn
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  -- the larger number has the smaller `ε`
  have hεlt : εn < εm := by
    by_contra hle
    have hdvd : n ∣ m := factorization_le_of hn0 hm0 fun p hp => by
      rw [hLn.2 p hp, hLm.2 p hp]; exact topExp_anti hεm (not_lt.mp hle) hp
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmdvd : m ∣ n := factorization_le_of hm0 hn0 fun p hp => by
    rw [hLm.2 p hp, hLn.2 p hp]; exact topExp_anti hεn hεlt.le hp
  -- some prime drops between `n` and `m`
  obtain ⟨p₁, hp₁, hlt₁⟩ : ∃ p, p.Prime ∧ m.factorization p < n.factorization p := by
    by_contra hno
    push Not at hno
    have := Nat.le_of_dvd (by omega) (factorization_le_of hn0 hm0 hno)
    omega
  -- the finite set of exponent drops below `ε_m`, and the least critical `ε₀` among them
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = (n.primeFactors ×ˢ Finset.range n).filter
      (fun x => x.2 < n.factorization x.1 ∧ crit x.1 x.2 ≤ εm) := ⟨_, rfl⟩
  have memT : ∀ p a, p.Prime → a < n.factorization p → crit p a ≤ εm → (p, a) ∈ T := by
    intro p a hp ha hc
    rw [hT]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ha, hc⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos (Nat.zero_le _ |>.trans_lt ha).ne', hn0⟩
    · exact Finset.mem_range.mpr (lt_of_lt_of_le ha (Nat.factorization_lt p hn0).le)
  have hTne : T.Nonempty := by
    refine ⟨_, memT p₁ (m.factorization p₁) hp₁ hlt₁ ?_⟩
    rw [hLm.2 p₁ hp₁]
    exact not_lt_crit_topExp hεm hp₁
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = T.inf' hTne (fun x => crit x.1 x.2) := ⟨_, rfl⟩
  have hε₀le : ∀ x ∈ T, ε₀ ≤ crit x.1 x.2 := fun x hx => by
    rw [hε₀]; exact Finset.inf'_le _ hx
  obtain ⟨x₀, hx₀T, hx₀⟩ := Finset.exists_mem_eq_inf' hTne (fun x => crit x.1 x.2)
  rw [← hε₀] at hx₀
  replace hx₀ := hx₀.symm
  rw [hT] at hx₀T
  have hx₀' := (Finset.mem_filter.mp hx₀T).2
  have hx₀p : x₀.1.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_product.mp (Finset.mem_filter.mp hx₀T).1).1
  have hε₀m : ε₀ ≤ εm := hx₀ ▸ hx₀'.2
  have hε₀n : εn < ε₀ := by
    rw [← hx₀]
    have := hx₀'.1
    rw [hLn.2 _ hx₀p] at this
    exact (lt_topExp_iff hεn hx₀p _).mp this
  have hε₀pos : 0 < ε₀ := hεn.trans hε₀n
  -- at `ε₀` every exponent of `n` drops by at most one, and only at tied primes
  have hdrop : ∀ p, p.Prime → topExp ε₀ p ≤ n.factorization p ∧
      (topExp ε₀ p < n.factorization p → n.factorization p = topExp ε₀ p + 1 ∧ Tie ε₀ p) := by
    intro p hp
    refine ⟨by rw [hLn.2 p hp]; exact topExp_anti hεn hε₀n.le hp, fun ha => ?_⟩
    have hc := not_lt_crit_topExp hε₀pos hp
    have hmem := memT p _ hp ha (hc.trans hε₀m)
    have heq : ε₀ = crit p (topExp ε₀ p) := le_antisymm (hε₀le _ hmem) hc
    refine ⟨?_, tie_of_eq_crit hp heq⟩
    by_contra hne
    have ha1 : topExp ε₀ p + 1 < n.factorization p := by omega
    have hlt := crit_strictAnti hp (Nat.lt_succ_self (topExp ε₀ p))
    have hmem1 := memT p _ hp ha1 (hlt.le.trans (hc.trans hε₀m))
    have := hε₀le _ hmem1
    simp only at this
    linarith
  -- the least maximizer at `ε₀` is AE-CA, between `m` and `n`, so it is `m`
  obtain ⟨k, hk⟩ := exists_isLeastMax hn0 fun p hp => (hdrop p hp).1
  have hk0 : k ≠ 0 := by have := hk.1; omega
  have hmk : m ∣ k := factorization_le_of hm0 hk0 fun p hp => by
    rw [hLm.2 p hp, hk.2 p hp]; exact topExp_anti hε₀pos hε₀m hp
  have hkn : k ∣ n := factorization_le_of hk0 hn0 fun p hp => by
    rw [hk.2 p hp]; exact (hdrop p hp).1
  have hkne : k ≠ n := by
    intro hkn'
    have h1 := hk.2 x₀.1 hx₀p
    rw [hkn'] at h1
    have h2 : topExp ε₀ x₀.1 ≤ x₀.2 := by
      by_contra h3
      exact absurd hx₀ (ne_of_gt ((lt_topExp_iff hε₀pos hx₀p _).mp (not_le.mp h3)))
    have := hx₀'.1
    omega
  have hmlek := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hmk
  have hkltn := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hkn) hkne
  have hkm : k = m := by
    by_contra hne
    exact hcons k (lt_of_le_of_ne hmlek (Ne.symm hne)) hkltn
      (AE_of_isLeastMax (by omega) hε₀pos hk)
  subst hkm
  -- `d = n / m` is squarefree with prime factors among the (at most two) tied primes
  obtain ⟨d, rfl⟩ := hkn
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn0
  have hdf : ∀ p, p.Prime → d.factorization p = (k * d).factorization p - k.factorization p := by
    intro p hp
    rw [Nat.factorization_mul hk0 hd0, Finsupp.add_apply]
    omega
  have hd1 : ∀ p, p.Prime → d.factorization p ≠ 0 → d.factorization p = 1 ∧ Tie ε₀ p := by
    intro p hp hne
    rw [hdf p hp] at hne ⊢
    rw [hk.2 p hp] at hne ⊢
    have := (hdrop p hp).2 (by omega)
    exact ⟨by omega, this.2⟩
  have hsq : Squarefree d := by
    rw [Nat.squarefree_iff_factorization_le_one hd0]
    intro p
    by_cases hp : p.Prime
    · by_cases h0 : d.factorization p = 0
      · omega
      · exact (hd1 p hp h0).1.le
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨q, r, hqr⟩ := ties_subset_pair hε₀pos
  have hsub : d.primeFactors ⊆ {q, r} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := Nat.Prime.factorization_pos_of_dvd hpp hd0 (Nat.dvd_of_mem_primeFactors hp)
    rcases hqr p hpp (hd1 p hpp hpos.ne').2 with rfl | rfl <;> simp
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hcard : d.primeFactors.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have hd1' : d ≠ 1 := by rintro rfl; simp at hmn
  have hcard1 : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  rcases Nat.lt_or_ge d.primeFactors.card 2 with hc | hc
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show d.primeFactors.card = 1 by have := hcard1.card_pos; omega)
    left
    refine ⟨p, Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p), ?_⟩
    rw [← hprod, hp, Finset.prod_singleton, mul_comm]
  · obtain ⟨p, p', hpp', hp⟩ := Finset.card_eq_two.mp (show d.primeFactors.card = 2 by omega)
    right
    have hm1 : p ∈ d.primeFactors := hp ▸ Finset.mem_insert_self p {p'}
    have hm2 : p' ∈ d.primeFactors := hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p')
    refine ⟨p, p', Nat.prime_of_mem_primeFactors hm1, Nat.prime_of_mem_primeFactors hm2, hpp', ?_⟩
    rw [← hprod, hp, Finset.prod_pair hpp', mul_comm]

end CARatiosFC
