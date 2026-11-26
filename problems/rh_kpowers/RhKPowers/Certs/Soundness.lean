module

public import RhKPowers.Certs.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Certificates for a prime between `N ^ 2.9` and `(N + 1) ^ 2.9`: soundness of the checker

* `pm256_eq`, `prime_of_pocklington`: copied from `GRHCorollaries/Cubes/Soundness.lean` of
  ryankalfus/rh-mills-cubes-lean 68bb40d9 (Apache-2.0), namespace changed;
* `prime_of_primeOK`: an accepted `primeOK N p a i j` gives a prime `p` with
  `N ^ 29 < p ^ 10 < (N + 1) ^ 29`;
* `exists_prime_of_fullBlockOK`, `exists_prime_of_compactBlockOK`: accepted blocks cover their
  ranges of `N`.
-/

@[expose] public section

namespace RhKPowers.Certs

/-- There is a prime `p` with `N ^ 29 < p ^ 10 < (N + 1) ^ 29`. -/
abbrev PrimeBetween (N : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ N ^ 29 < p ^ 10 ∧ p ^ 10 < (N + 1) ^ 29
/-- `pm256` computes modular powers. -/
theorem pm256_eq (m a : ℕ) : ∀ (n e : ℕ), e < 256 ^ n → pm256 m a n e = a ^ e % m
  | 0, e, he => by
      obtain rfl : e = 0 := by simpa using he
      simp [pm256]
  | n + 1, e, he => by
      have hlt : e / 256 < 256 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rwa [pow_succ] at he
      have key : a ^ e = (a ^ (e / 256)) ^ 256 * a ^ (e % 256) := by
        rw [← pow_mul', ← pow_add, Nat.div_add_mod]
      rw [pm256, pm256_eq m a n _ hlt, key, Nat.mul_mod ((a ^ (e / 256)) ^ 256),
        Nat.pow_mod (a ^ (e / 256))]

/-- If `x ^ M = 1` in `ZMod r` (`r` prime) but `x ^ (M / q) ≠ 1` for a prime `q`, then the full
power of `q` dividing `M` divides `r - 1`: the element `x ^ (M / q ^ k)` has order `q ^ k`. -/
private theorem pow_dvd_sub_one_of_pow_eq_one {r : ℕ} [Fact r.Prime] {x : ZMod r} {q k M : ℕ}
    (hq : q.Prime) (hk : 0 < k) (hdvd : q ^ k ∣ M) (h1 : x ^ M = 1) (h2 : x ^ (M / q) ≠ 1) :
    q ^ k ∣ r - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  obtain ⟨t, rfl⟩ := hdvd
  have := Fact.mk hq
  have hdiv : q ^ (k + 1) * t / q = q ^ k * t := by
    rw [pow_succ, mul_right_comm, Nat.mul_div_cancel _ hq.pos]
  have hfin : (x ^ t) ^ q ^ (k + 1) = 1 := by rw [← pow_mul, mul_comm]; exact h1
  have hnot : ¬(x ^ t) ^ q ^ k = 1 := by rw [← pow_mul, mul_comm, ← hdiv]; exact h2
  have hne : x ^ t ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hq.ne_zero)] at hfin
    exact zero_ne_one hfin
  rw [← orderOf_eq_prime_pow hnot hfin]
  exact ZMod.orderOf_dvd_card_sub_one hne

/-- The gcd condition of the certificate, read modulo a prime factor `r` of `p`. -/
private theorem natCast_pow_ne_one {p r a k : ℕ} (hp : 1 < p) (hr : r.Prime) (hrp : r ∣ p)
    (h : Nat.gcd (a ^ k % p + (p - 1)) p = 1) : (a : ZMod r) ^ k ≠ 1 := by
  intro hx
  have hx' : a ^ k ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hx)
  have hmod : a ^ k % p + (p - 1) ≡ 1 + (p - 1) [MOD r] :=
    (((Nat.mod_modEq _ _).of_dvd hrp).trans hx').add_right _
  rw [show 1 + (p - 1) = p by omega] at hmod
  have hd : r ∣ a ^ k % p + (p - 1) :=
    Nat.modEq_zero_iff_dvd.1 (hmod.trans (Nat.modEq_zero_iff_dvd.2 hrp))
  have hr1 : r ∣ 1 := h ▸ Nat.dvd_gcd hd hrp
  exact hr.one_lt.ne' (Nat.dvd_one.1 hr1)

/-- Pocklington's criterion for a 3-smooth factor `2^i * 3^j` of `p - 1` exceeding `√p - 1`. -/
theorem prime_of_pocklington {p a i j : ℕ} (hp : 1 < p) (hi : 0 < i) (hj : 0 < j)
    (hF : 2 ^ i * 3 ^ j ∣ p - 1) (hsize : p < (2 ^ i * 3 ^ j + 1) ^ 2)
    (h1 : a ^ (p - 1) % p = 1)
    (h2 : Nat.gcd (a ^ ((p - 1) / 2) % p + (p - 1)) p = 1)
    (h3 : Nat.gcd (a ^ ((p - 1) / 3) % p + (p - 1)) p = 1) : p.Prime := by
  by_contra hnp
  obtain ⟨r, hr, hrp, hsq⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ p ∧ r ^ 2 ≤ p :=
    ⟨p.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd p,
      Nat.minFac_sq_le_self (by omega) hnp⟩
  have := Fact.mk hr
  have hone : (a : ZMod r) ^ (p - 1) = 1 := by
    have hmod : a ^ (p - 1) ≡ 1 [MOD r] :=
      Nat.ModEq.of_dvd hrp (by unfold Nat.ModEq; rw [h1, Nat.mod_eq_of_lt hp])
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ r).2 hmod
    push_cast at hcast
    exact hcast
  have h2r : 2 ^ i ∣ r - 1 :=
    pow_dvd_sub_one_of_pow_eq_one Nat.prime_two hi (dvd_of_mul_right_dvd hF) hone
      (natCast_pow_ne_one hp hr hrp h2)
  have h3r : 3 ^ j ∣ r - 1 :=
    pow_dvd_sub_one_of_pow_eq_one Nat.prime_three hj (dvd_of_mul_left_dvd hF) hone
      (natCast_pow_ne_one hp hr hrp h3)
  have hcop : Nat.Coprime (2 ^ i) (3 ^ j) := Nat.Coprime.pow i j (by decide)
  have hFr : 2 ^ i * 3 ^ j ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd h2r h3r
  have hr1 : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hle : 2 ^ i * 3 ^ j + 1 ≤ r := by
    have := Nat.le_of_dvd hr1 hFr
    omega
  exact absurd (hsize.trans_le ((Nat.pow_le_pow_left hle 2).trans hsq)) (lt_irrefl _)

/-- An accepted `primeOK` gives a prime in the interval. -/
theorem prime_of_primeOK {N p a i j : ℕ} (h : primeOK N p a i j = true) :
    p.Prime ∧ N ^ 29 < p ^ 10 ∧ p ^ 10 < (N + 1) ^ 29 := by
  simp only [primeOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hp72⟩, hF⟩, hsize⟩, hi⟩, hj⟩, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, hlo, hhi⟩
  have hp : 1 < p := by
    by_contra hp1
    have : p ≤ 1 := by omega
    interval_cases p
    · simp at hlo
    · rw [Nat.mod_one] at h1; exact absurd h1 (by decide)
  set y := pm256 p a 9 ((p - 1) / 6) with hy
  have hFd : 2 ^ i * 3 ^ j ∣ p - 1 := Nat.dvd_of_mod_eq_zero hF
  obtain ⟨E, hE⟩ : 2 * 3 ∣ p - 1 :=
    (mul_dvd_mul (dvd_pow_self 2 hi.ne') (dvd_pow_self 3 hj.ne')).trans hFd
  have hE9 : E < 256 ^ 9 := by
    rw [show (256 : ℕ) ^ 9 = 4722366482869645213696 by norm_num]
    omega
  have hy' : y = a ^ E % p := by
    rw [hy, show (p - 1) / 6 = E by omega, pm256_eq p a 9 E hE9]
  have hy2 : y * y % p = a ^ (2 * E) % p := by
    rw [hy', ← Nat.mul_mod, ← pow_add, ← two_mul]
  have hy3 : y * y % p * y % p = a ^ (3 * E) % p := by
    rw [hy2, hy', ← Nat.mul_mod, ← pow_add, show 2 * E + E = 3 * E by omega]
  rw [hy3, ← Nat.mul_mod, ← pow_add, show 3 * E + 3 * E = p - 1 by omega] at h1
  rw [hy3, show 3 * E = (p - 1) / 2 by omega] at h2
  rw [hy2, show 2 * E = (p - 1) / 3 by omega] at h3
  exact prime_of_pocklington hp hi hj hFd hsize h1 h2 h3

theorem exists_prime_of_fullBlockOK {data : ℕ} : ∀ {cnt N₀ : ℕ}, fullBlockOK data cnt N₀ = true →
    ∀ N, N₀ ≤ N → N < N₀ + cnt → PrimeBetween N := by
  intro cnt
  induction cnt generalizing data with
  | zero => intro N₀ _ N hle hlt; omega
  | succ cnt ih =>
    intro N₀ h N hle hlt
    rw [fullBlockOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
    · exact ⟨_, prime_of_primeOK h.1⟩
    · exact ih h.2 N (Nat.succ_le_of_lt hlt') (by omega)

theorem exists_prime_of_compactBlockOK {i j data : ℕ} : ∀ {cnt N₀ : ℕ},
    compactBlockOK i j data cnt N₀ = true → ∀ N, N₀ ≤ N → N < N₀ + cnt → PrimeBetween N := by
  intro cnt
  induction cnt generalizing data with
  | zero => intro N₀ _ N hle hlt; omega
  | succ cnt ih =>
    intro N₀ h N hle hlt
    rw [compactBlockOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
    · exact ⟨_, prime_of_primeOK h.1⟩
    · exact ih h.2 N (Nat.succ_le_of_lt hlt') (by omega)

end RhKPowers.Certs
