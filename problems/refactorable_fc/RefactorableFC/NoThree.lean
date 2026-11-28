import RefactorableFC.Defs

/-!
# No three consecutive refactorable numbers, from Ljunggren's theorem

Zelinsky (J. Integer Seq. 5 (2002), pp. 15–16, the theorem labelled `thm25` in the TeX and the remarks before it): if `n, n+1, n+2` were all refactorable,
then `n+1 = x²` with `x` odd and `x² + 1 = 2 w⁴`. Ljunggren's theorem (1942; Steiner–Tzanakis 1991) says the only
solutions in positive integers are `x = 1` and `x = 239`; both fail. Ljunggren's theorem is taken here as the named
hypothesis `Ljunggren`; everything else is proved. Pricing of Ljunggren itself: `LJUNGGREN_PRICE.md`.
-/

namespace RefactorableFC

open Nat

/-- **Ljunggren's theorem** (W. Ljunggren 1942): the only natural-number solutions of `x² + 1 = 2 y⁴` have
`x = 1` or `x = 239`. Stated as a hypothesis, not proved here. -/
def Ljunggren : Prop := ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239

/-- Each factor `e + 1` of the divisor-count product divides `d(n)`. -/
lemma factorization_succ_dvd_card {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    n.factorization p + 1 ∣ n.divisors.card := by
  rw [Nat.card_divisors hn]
  exact Finset.dvd_prod_of_mem _ hp

/-- An odd refactorable number has every prime exponent even, i.e. it is a square (Colton). -/
lemma isSquare_of_odd {n : ℕ} (h : n.IsRefactorable) (hodd : Odd n) : IsSquare n := by
  have hn : n ≠ 0 := by have := h.1; omega
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hpn : p ∈ n.primeFactors
  · have hd : n.factorization p + 1 ∣ n := (factorization_succ_dvd_card hn hpn).trans h.2
    have : Odd (n.factorization p + 1) := Odd.of_dvd_nat hodd hd
    rcases this with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · have : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    rw [this]; exact ⟨0, rfl⟩

/-- For odd `m`, `2m` refactorable implies `m` refactorable (Colton). -/
lemma of_two_mul {m : ℕ} (h : (2 * m).IsRefactorable) (hodd : Odd m) : m.IsRefactorable := by
  have hcop : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hodd
  have hcard : (2 * m).divisors.card = 2 * m.divisors.card := by
    rw [hcop.card_divisors_mul, Nat.Prime.divisors Nat.prime_two]; rfl
  refine ⟨by obtain ⟨k, hk⟩ := hodd; omega, ?_⟩
  have := h.2
  rw [hcard] at this
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this

/-- Every odd divisor of `x² + 1` is `≡ 1 (mod 4)`. -/
lemma mod_four_of_dvd_sq_add_one (x : ℕ) : ∀ d : ℕ, d ∣ x ^ 2 + 1 → Odd d → d % 4 = 1 := by
  intro d
  induction d using Nat.recOnMul with
  | zero => intro _ h; simp at h
  | one => intro _ _; rfl
  | prime p hp =>
    intro hd hodd
    have h3 : p % 4 ≠ 3 := by
      have := Fact.mk hp
      refine ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (x : ZMod p)) ?_
      have : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
      push_cast at this
      linear_combination this
    rcases hodd with ⟨k, hk⟩
    omega
  | mul a b ha hb =>
    intro hd hodd
    have hoa : Odd a := (Nat.odd_mul.1 hodd).1
    have hob : Odd b := (Nat.odd_mul.1 hodd).2
    have h1 := ha ((Dvd.intro b rfl).trans hd) hoa
    have h2 := hb ((Dvd.intro_left a rfl).trans hd) hob
    rw [Nat.mul_mod, h1, h2]

/-- If every prime exponent of `m` is divisible by `4`, then `m` is a fourth power. -/
lemma exists_pow_four {m : ℕ} (hm : m ≠ 0) (h : ∀ p, 4 ∣ m.factorization p) : ∃ w, m = w ^ 4 := by
  refine ⟨m.factorization.prod fun a b ↦ a ^ (b / 4), ?_⟩
  rw [← powMonoidHom_apply, map_finsuppProd]
  nth_rw 1 [← Nat.prod_factorization_pow_eq_self hm]
  refine Finsupp.prod_congr fun p _ ↦ ?_
  rw [powMonoidHom_apply, ← pow_mul, Nat.div_mul_cancel (h p)]

/-- Zelinsky's Theorem 25 reduction: if `m` is odd, refactorable, and `2m = x² + 1`, then `m` is a fourth power. -/
lemma pow_four_of_sq_add_one {x m : ℕ} (hm : m.IsRefactorable) (hodd : Odd m) (hx : x ^ 2 + 1 = 2 * m) :
    ∃ w, m = w ^ 4 := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  refine exists_pow_four hm0 fun p ↦ ?_
  by_cases hp : p ∈ m.primeFactors
  · have hd : m.factorization p + 1 ∣ m := (factorization_succ_dvd_card hm0 hp).trans hm.2
    have hd' : m.factorization p + 1 ∣ x ^ 2 + 1 := hd.trans (by rw [hx]; exact Dvd.intro_left 2 rfl)
    have := mod_four_of_dvd_sq_add_one x _ hd' (Odd.of_dvd_nat hodd hd)
    omega
  · have : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    rw [this]; exact dvd_zero 4

lemma not_isRefactorable_239_sq : ¬ (239 ^ 2 : ℕ).IsRefactorable := by
  rintro ⟨-, h⟩
  have hp : Nat.Prime 239 := by norm_num
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at h
  norm_num at h

/-- **Zelinsky's Theorem (2002), from Ljunggren's theorem**: three consecutive integers cannot all be refactorable.
The conclusion is formal-conjectures' `no_three_consecutive_refactorable` (`ea8e3e19`), token for token after
`(n : ℕ) :`; the extra first argument `hL` is Ljunggren's theorem, which is not proved here. -/
theorem no_three_consecutive_refactorable_of_ljunggren (hL : Ljunggren) (n : ℕ) :
    ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 2).IsRefactorable) := by
  rintro ⟨h0, h1, h2⟩
  rcases Nat.even_or_odd n with ⟨j0, hj0⟩ | hodd
  · -- `n + 1 = x²` with `x` odd, and `n + 2 = x² + 1 = 2m` with `m` odd.
    obtain ⟨x, hx⟩ := isSquare_of_odd h1 ⟨j0, by omega⟩
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; subst hk
      have : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
      omega
    subst hk
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
    have hsq : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
    have hn2 : n + 2 = 2 * (4 * j + 1) := by omega
    have hmodd : Odd (4 * j + 1) := ⟨2 * j, by ring⟩
    have hmR : (4 * j + 1).IsRefactorable := of_two_mul (hn2 ▸ h2) hmodd
    have hxm : (2 * k + 1) ^ 2 + 1 = 2 * (4 * j + 1) := by rw [sq]; omega
    obtain ⟨w, hw⟩ := pow_four_of_sq_add_one hmR hmodd hxm
    rcases hL (2 * k + 1) w (by rw [← hw]; exact hxm) with h | h
    · have : n = 0 := by rw [h] at hx; omega
      subst this; exact absurd h0.1 (by norm_num)
    · rw [h] at hx; rw [hx, ← sq] at h1; exact not_isRefactorable_239_sq h1
  · -- `n` and `n + 2` are odd squares two apart.
    obtain ⟨a, ha⟩ := isSquare_of_odd h0 hodd
    obtain ⟨b, hb⟩ := isSquare_of_odd h2 (by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩)
    have hab : a + 1 ≤ b := by nlinarith
    have h' : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hab hab
    have ha0 : a = 0 := by nlinarith
    subst ha0; rcases hodd with ⟨k, hk⟩; omega
