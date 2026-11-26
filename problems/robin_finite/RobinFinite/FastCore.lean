import Robin1984.Analytic.PrimeProductBlocks
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Fast prime-product blocks: the gcd-with-K! primality test

Robin1984's prime-product blocks test primality by trial division and are capped at
`100000`.  Here a block `[s, s + c)` is checked by a single gcd per integer against
`G = K!`: when `K < s` and `s + c ≤ (K + 1)^2`, an integer `n` of the block is prime
exactly when `gcd n K! = 1` (`prime_iff_gcd_factorial`).  `fastProd_eq` turns the
kernel-computed product into Robin1984's `robinPrimeBlockProduct`, and
`productChecks_of_fast` feeds a row's first layer to Robin1984's
`RobinFiniteProductChecks.of_first_layer_products`, using Robin1984's own 105 blocks
for the primes below `70850`.
-/

namespace RobinFinite

open Robin1984

theorem prime_iff_gcd_factorial {K n : Nat} (hK : K < n) (hn : n < (K + 1) * (K + 1)) :
    Nat.Prime n ↔ Nat.gcd n K.factorial = 1 := by
  constructor
  · intro hp
    have hnd : ¬ n ∣ K.factorial := by
      rw [Nat.Prime.dvd_factorial hp]; omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  · intro h
    have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · interval_cases n <;> simp_all
      · exact h2
    by_contra hnp
    have hpos : 0 < n := by omega
    have hsq := Nat.minFac_sq_le_self hpos hnp
    have hle : n.minFac ≤ K := by
      by_contra hgt
      have : (K + 1) * (K + 1) ≤ n.minFac ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hd1 : n.minFac ∣ K.factorial := Nat.dvd_factorial (Nat.minFac_pos n) hle
    have hd2 : n.minFac ∣ Nat.gcd n K.factorial := Nat.dvd_gcd (Nat.minFac_dvd n) hd1
    rw [h] at hd2
    have h1 : n.minFac = 1 := Nat.eq_one_of_dvd_one hd2
    rw [Nat.minFac_eq_one_iff] at h1
    omega

/-- Product over `n ∈ [s, s + c)` with `gcd n G = 1` of `f n`. -/
def fastProd (G s : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => fastProd G s f i * (if Nat.gcd (s + i) G = 1 then f (s + i) else 1)

theorem fastProd_eq {K s : Nat} (f : Nat → Nat) (hK : K < s) :
    ∀ c, s + c ≤ (K + 1) * (K + 1) →
      fastProd K.factorial s f c = robinPrimeBlockProduct s c f := by
  intro c
  induction c with
  | zero => intro _; simp [fastProd, robinPrimeBlockProduct]
  | succ c ih =>
    intro hc
    rw [fastProd, ih (by omega)]
    unfold robinPrimeBlockProduct
    rw [Finset.prod_range_succ]
    congr 1
    have hiff := prime_iff_gcd_factorial (K := K) (n := s + c) (by omega) (by omega)
    by_cases hp : Nat.Prime (s + c)
    · rw [if_pos hp, if_pos (hiff.1 hp)]
    · rw [if_neg hp, if_neg (fun h => hp (hiff.2 h))]

/-- The checks of one fast block, given `G = K!`. -/
def FastBlockChecks (K G : Nat) (b : RobinPrimeProductBlock) : Prop :=
  K < b.start ∧ b.start + b.count ≤ (K + 1) * (K + 1) ∧
    fastProd G b.start (fun p => p ^ 2 - 1) b.count = b.numerator ∧
    fastProd G b.start (fun p => p * (p - 1)) b.count = b.denominator ∧
    fastProd G b.start (fun p => p) b.count = b.baseProduct

instance (K G : Nat) (b : RobinPrimeProductBlock) : Decidable (FastBlockChecks K G b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem FastBlockChecks.values {K G : Nat} {b : RobinPrimeProductBlock}
    (hG : G = K.factorial) (h : FastBlockChecks K G b) :
    robinPrimeBlockProduct b.start b.count (fun p => p ^ 2 - 1) = b.numerator ∧
    robinPrimeBlockProduct b.start b.count (fun p => p * (p - 1)) = b.denominator ∧
    robinPrimeBlockProduct b.start b.count (fun p => p) = b.baseProduct := by
  subst hG
  obtain ⟨hK, hc, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← fastProd_eq _ hK _ hc]; exact h1
  · rw [← fastProd_eq _ hK _ hc]; exact h2
  · rw [← fastProd_eq _ hK _ hc]; exact h3

/-! ### Small primes by a running factorial (Wilson-style gcd test)

For the higher layers of a row (primes up to about `1400`), `Nat.Prime`'s kernel instance
(trial division by every `m < p`) is what exhausted memory.  `wilsonAux g n` returns
`(∏_{p < n prime} g p, (n - 1)!)`, testing each `i` by `gcd i (i - 1)! = 1`. -/

theorem prime_iff_gcd_factorial_pred {n : Nat} :
    Nat.Prime n ↔ 2 ≤ n ∧ Nat.gcd n (n - 1).factorial = 1 := by
  by_cases h2 : 2 ≤ n
  · have h := prime_iff_gcd_factorial (K := n - 1) (n := n) (by omega)
      (by
        have : n - 1 + 1 = n := by omega
        rw [this]; nlinarith)
    rw [h]; simp [h2]
  · constructor
    · intro hp; exact absurd hp.two_le h2
    · intro h; exact absurd h.1 h2

def wilsonAux (g : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | i + 1 =>
    let x := wilsonAux g i
    (x.1 * (if 2 ≤ i ∧ Nat.gcd i x.2 = 1 then g i else 1), x.2 * max i 1)

theorem wilsonAux_spec (g : Nat → Nat) (n : Nat) :
    wilsonAux g n = (robinPrimeBlockProduct 0 n g, (n - 1).factorial) := by
  induction n with
  | zero => simp [wilsonAux, robinPrimeBlockProduct]
  | succ i ih =>
    simp only [wilsonAux, ih]
    refine Prod.ext ?_ ?_
    · simp only
      unfold robinPrimeBlockProduct
      rw [Finset.prod_range_succ, Nat.zero_add]
      congr 1
      have hiff := prime_iff_gcd_factorial_pred (n := i)
      by_cases hp : Nat.Prime i
      · rw [if_pos hp, if_pos (hiff.1 hp)]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.2 h))]
    · simp only
      rcases i with _ | i
      · simp
      · simp [Nat.factorial_succ, Nat.mul_comm]

theorem primesLE_prod_eq_wilson (g : Nat → Nat) (c : Nat) :
    (Nat.primesLE c).prod g = (wilsonAux g (c + 1)).1 := by
  rw [wilsonAux_spec, ← robinPrimeBlockProduct_eq_primesLE]

/-- `robinBoxProduct`, with every layer's prime product computed by `wilsonAux`. -/
def wilsonBoxAux (cuts : List Nat) (f : Prod Nat Nat → Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => wilsonBoxAux cuts f i * (wilsonAux (fun p => f (p, i + 1)) (cuts[i]! + 1)).1

def wilsonBox (cuts : List Nat) (f : Prod Nat Nat → Nat) : Nat :=
  wilsonBoxAux cuts f cuts.length

theorem wilsonBox_eq (cuts : List Nat) (f : Prod Nat Nat → Nat) :
    wilsonBox cuts f = robinBoxProduct cuts f := by
  unfold wilsonBox robinBoxProduct
  generalize cuts.length = m
  induction m with
  | zero => simp [wilsonBoxAux]
  | succ i ih =>
    rw [wilsonBoxAux, ih, Finset.prod_range_succ, primesLE_prod_eq_wilson]

end RobinFinite
