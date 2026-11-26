import GraphClassics.Sidon
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A Sidon set of `p` numbers below `2p²`

For an odd prime `p`, the `p` numbers `2pk + (k² mod p)`, `0 ≤ k < p`, form a Sidon set inside
`{0, …, 2p² - 1}`: `GraphClassics.SidonConstruction.isSidon_card`. With `n = 2p²` this gives Sidon
sets of size about `√(n / 2)` in `{0, …, n - 1}`, against the upper bound `√n + n^{1/4}` of
`GraphClassics.Sidon.card_le_of_le_pow_four`. This is a classical construction; its attribution was
not checked.

* `GraphClassics.SidonConstruction.five_example`: `p = 5` (values computed by `decide`).
* `GraphClassics.SidonConstruction.four_control`: for `p = 4`, not prime, the same recipe does not
  give a Sidon set, so primality is used.

## Proof

Each sum `(2pi + (i² mod p)) + (2pj + (j² mod p))` is `2p(i + j)` plus a remainder below `2p`, so
an equal sum of two elements gives `i + j = k + l` and `i² + j² ≡ k² + l² (mod p)`. Substituting
`j = k + l - i` turns the difference into `2 (i - k)(i - l)`, so the odd prime `p` divides `i - k` or
`i - l`, and both are below `p` in absolute value.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.SidonConstruction

open Finset GraphClassics.Sidon

/-- The `k`-th element, `2 p k + (k² mod p)`. -/
def a (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

/-- The set `{2 p k + (k² mod p) : 0 ≤ k < p}`. -/
def A (p : ℕ) : Finset ℕ := (range p).image (a p)

/-- Reading `i + j` and `(i² mod p) + (j² mod p)` back off `a i + a j`. -/
lemma decode {p i j k l : ℕ} (hp : 0 < p) (h : a p i + a p j = a p k + a p l) :
    i + j = k + l ∧ i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
  have hi := Nat.mod_lt (i ^ 2) hp
  have hj := Nat.mod_lt (j ^ 2) hp
  have hk := Nat.mod_lt (k ^ 2) hp
  have hl := Nat.mod_lt (l ^ 2) hp
  have e1 : a p i + a p j = 2 * p * (i + j) + (i ^ 2 % p + j ^ 2 % p) := by unfold a; ring
  have e2 : a p k + a p l = 2 * p * (k + l) + (k ^ 2 % p + l ^ 2 % p) := by unfold a; ring
  have h2p : 0 < 2 * p := by omega
  set R1 := i ^ 2 % p + j ^ 2 % p
  set R2 := k ^ 2 % p + l ^ 2 % p
  have hR1 : R1 < 2 * p := by omega
  have hR2 : R2 < 2 * p := by omega
  have heq : 2 * p * (i + j) + R1 = 2 * p * (k + l) + R2 := e1.symm.trans (h.trans e2)
  have d1 := congrArg (· / (2 * p)) heq
  have m1 := congrArg (· % (2 * p)) heq
  simp only [Nat.mul_add_div h2p, Nat.div_eq_of_lt hR1, Nat.div_eq_of_lt hR2, add_zero] at d1
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hR1, Nat.mod_eq_of_lt hR2] at m1
  exact ⟨d1, m1⟩

/-- For an odd prime `p` and `i, j, k, l < p`: `i + j = k + l` and `i² + j² ≡ k² + l² (mod p)`
force `{i, j} = {k, l}`. -/
lemma eq_of_sum_sq {p i j k l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : i < p) (hk : k < p)
    (hl : l < p) (hs : i + j = k + l)
    (hq : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p) : i = k ∨ i = l := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- `p ∣ 2 (i - k) (i - l)`
  have hdvd : (p : ℤ) ∣ 2 * (((i : ℤ) - k) * ((i : ℤ) - l)) := by
    have hj : (j : ℤ) = k + l - i := by omega
    have key : 2 * (((i : ℤ) - k) * ((i : ℤ) - l)) =
        ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) - ((k : ℤ) ^ 2 + (l : ℤ) ^ 2) := by
      rw [hj]; ring
    rw [key]
    have ei := Nat.div_add_mod (i ^ 2) p
    have ej := Nat.div_add_mod (j ^ 2) p
    have ek := Nat.div_add_mod (k ^ 2) p
    have el := Nat.div_add_mod (l ^ 2) p
    refine ⟨(i ^ 2 / p : ℕ) + (j ^ 2 / p : ℕ) - (k ^ 2 / p : ℕ) - (l ^ 2 / p : ℕ), ?_⟩
    have hq' : ((i ^ 2 % p : ℕ) : ℤ) + ((j ^ 2 % p : ℕ) : ℤ) =
        ((k ^ 2 % p : ℕ) : ℤ) + ((l ^ 2 % p : ℕ) : ℤ) := by exact_mod_cast hq
    have ei' : ((p : ℤ) * (i ^ 2 / p : ℕ) + (i ^ 2 % p : ℕ)) = (i : ℤ) ^ 2 := by exact_mod_cast ei
    have ej' : ((p : ℤ) * (j ^ 2 / p : ℕ) + (j ^ 2 % p : ℕ)) = (j : ℤ) ^ 2 := by exact_mod_cast ej
    have ek' : ((p : ℤ) * (k ^ 2 / p : ℕ) + (k ^ 2 % p : ℕ)) = (k : ℤ) ^ 2 := by exact_mod_cast ek
    have el' : ((p : ℤ) * (l ^ 2 / p : ℕ) + (l ^ 2 % p : ℕ)) = (l : ℤ) ^ 2 := by exact_mod_cast el
    rw [← ei', ← ej', ← ek', ← el']
    linear_combination hq'
  have hi' := hi
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have := hp.two_le
    omega
  rcases hpZ.dvd_or_dvd hdvd with h | h
  · exact absurd h h2
  rcases hpZ.dvd_or_dvd h with h | h
  · left
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  · right
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega

lemma a_div {p k : ℕ} (hp : 0 < p) : a p k / (2 * p) = k := by
  unfold a
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by have := Nat.mod_lt (k ^ 2) hp; omega),
    add_zero]

/-- For an odd prime `p`, `{2 p k + (k² mod p) : 0 ≤ k < p}` is a Sidon set of `p` numbers below
`2 p²`. -/
theorem isSidon_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSidon (A p) ∧ #(A p) = p ∧ ∀ x ∈ A p, x < 2 * p ^ 2 := by
  have hp0 : 0 < p := hp.pos
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy z hz w hw hxy
    simp only [A, mem_image, mem_range] at hx hy hz hw
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨k, hk, rfl⟩ := hz
    obtain ⟨l, hl, rfl⟩ := hw
    obtain ⟨hs, hq⟩ := decode hp0 hxy
    rcases eq_of_sum_sq hp hp2 hi hk hl hs hq with rfl | rfl
    · left; exact ⟨rfl, by rw [show j = l by omega]⟩
    · right; exact ⟨rfl, by rw [show j = k by omega]⟩
  · rw [A, card_image_of_injOn, card_range]
    intro x _ y _ h
    have := congrArg (· / (2 * p)) h
    simpa only [a_div hp0] using this
  · intro x hx
    simp only [A, mem_image, mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have := Nat.mod_lt (k ^ 2) hp0
    have h1 : 2 * p * k + 2 * p ≤ 2 * p ^ 2 := by
      have : 2 * p * (k + 1) ≤ 2 * p * p := Nat.mul_le_mul_left _ hk
      nlinarith
    unfold a
    omega

/-- Example: `p = 5` gives `{0, 11, 24, 34, 41}`. -/
theorem five_example : A 5 = {0, 11, 24, 34, 41} ∧ IsSidon (A 5) := by decide

/-- Control: for `p = 4`, not prime, the same recipe gives `{0, 9, 16, 25}`, which is not Sidon
(`0 + 25 = 9 + 16`). -/
theorem four_control : A 4 = {0, 9, 16, 25} ∧ ¬ IsSidon (A 4) := by decide

end GraphClassics.SidonConstruction
