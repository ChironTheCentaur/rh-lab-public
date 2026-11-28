import PowerfulFC.BatemanGrosswald
import LeanClassics.SquarefreeRH

/-!
# Error-term improvement, rung R2: Möbius tails under a Mertens bound

For `k ≥ 2` and `T_k(D) = ∑_{n > D} μ(n) n^{-k} = 1/ζ(k) − ∑_{n ≤ D} μ(n) n^{-k}`:
if `|M(n)| ≤ C n^a` for all `n` with `a ≤ k − 1`, then for `D ≥ 1`

`|T_k(D)| ≤ C (k/(k − a) + 2) D^{a−k}` (`abs_tail_le`, `abs_inv_zeta_sub_le`).

Proof (Abel summation, no limits of identities needed). With `g n = n^{-k}` and `n = D + 1 + i`,
`∑_{i<m} μ(n) g(n) = ∑_{i<m} M(n)(g(n) − g(n+1)) + M(D+m) g(D+m+1) − M(D) g(D+1)` (`abel`), by
induction on `m`. Then `g(n) − g(n+1) ≤ k n^{-k-1}` (`inv_pow_sub_le`), so each term is at most
`C k n^{-(b+1)}`, `b = k − a ≥ 1`, and `n^{-(b+1)} ≤ ((n−1)^{-b} − n^{-b})/b` (`rpow_neg_step`,
Bernoulli) telescopes to `D^{-b}/b`. The two boundary terms are each `≤ C D^{a−k}`. The bound holds
for every partial sum, hence for the tsum.

**Unconditional**: the Mertens bound is a hypothesis `hM`. Under RH it holds with `a = 1/2 + ε`
(`LeanClassics.SquarefreeRH.exists_mert_le`). The unconditional tails `BG4.tail_two`/`tail_three`
(`D^{1−k}`) are not enough for R3.
-/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace PowerfulFC.ETI

open LeanClassics.SquarefreeRH (mert)
open PowerfulFC.BG4 (f summable_f inv_zeta_eq)

lemma mert_succ (n : ℕ) : mert (n + 1) = mert n + (μ (n + 1) : ℝ) := by
  simp only [mert]
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

/-- **Abel summation** from `D + 1` to `D + m`. -/
lemma abel (g : ℕ → ℝ) (D m : ℕ) :
    ∑ i ∈ range m, (μ (D + 1 + i) : ℝ) * g (D + 1 + i) =
      ∑ i ∈ range m, mert (D + 1 + i) * (g (D + 1 + i) - g (D + 1 + i + 1)) +
        mert (D + m) * g (D + m + 1) - mert D * g (D + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have e1 : D + 1 + m = D + m + 1 := by ring
    have e2 : D + (m + 1) = D + m + 1 := by ring
    rw [e1, e2, mert_succ (D + m)]
    ring

/-- `y^{k+1} − x^{k+1} ≤ (k+1)(y − x) y^k` for `0 ≤ x ≤ y`. -/
lemma pow_succ_sub_pow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    y ^ (k + 1) - x ^ (k + 1) ≤ (k + 1) * (y - x) * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy : 0 ≤ y := hx.trans hxy
    have hxk : x ^ (k + 1) ≤ y ^ (k + 1) := pow_le_pow_left₀ hx hxy _
    have e : y ^ (k + 1 + 1) - x ^ (k + 1 + 1) =
        y * (y ^ (k + 1) - x ^ (k + 1)) + x ^ (k + 1) * (y - x) := by ring
    rw [e]
    have h1 : y * (y ^ (k + 1) - x ^ (k + 1)) ≤ y * ((k + 1) * (y - x) * y ^ k) :=
      mul_le_mul_of_nonneg_left ih hy
    have h2 : x ^ (k + 1) * (y - x) ≤ y ^ (k + 1) * (y - x) :=
      mul_le_mul_of_nonneg_right hxk (by linarith)
    push_cast
    have : y * ((k + 1) * (y - x) * y ^ k) = (k + 1) * (y - x) * y ^ (k + 1) := by ring
    nlinarith

/-- `1/n^k − 1/(n+1)^k ≤ k / n^{k+1}` for `n ≥ 1`. -/
lemma inv_pow_sub_le {n : ℝ} (hn : 1 ≤ n) (k : ℕ) :
    1 / n ^ k - 1 / (n + 1) ^ k ≤ k / n ^ (k + 1) := by
  have hn0 : 0 < n := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := pow_succ_sub_pow_le hn0.le (by linarith : n ≤ n + 1) j
  rw [show n + 1 - n = 1 by ring, mul_one] at h
  have hA : 0 < n ^ (j + 1) := by positivity
  have hB : 0 < (n + 1) ^ (j + 1) := by positivity
  rw [div_sub_div _ _ hA.ne' hB.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `((n+1)^{j+1} − n^{j+1}) n^{j+2} ≤ (j+1) n^{j+1} (n+1)^{j+1}`
  have e : (1 * (n + 1) ^ (j + 1) - n ^ (j + 1) * 1) * n ^ (j + 1 + 1) =
      ((n + 1) ^ (j + 1) - n ^ (j + 1)) * n * n ^ (j + 1) := by ring
  rw [e]
  push_cast
  have hpow : (n + 1) ^ j * n ≤ (n + 1) ^ (j + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : ((n + 1) ^ (j + 1) - n ^ (j + 1)) * n ≤ (j + 1) * (n + 1) ^ (j + 1) := by
    calc ((n + 1) ^ (j + 1) - n ^ (j + 1)) * n ≤ ((j + 1) * (n + 1) ^ j) * n :=
          mul_le_mul_of_nonneg_right h hn0.le
      _ = (j + 1) * ((n + 1) ^ j * n) := by ring
      _ ≤ (j + 1) * (n + 1) ^ (j + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
  calc ((n + 1) ^ (j + 1) - n ^ (j + 1)) * n * n ^ (j + 1)
      ≤ (j + 1) * (n + 1) ^ (j + 1) * n ^ (j + 1) := mul_le_mul_of_nonneg_right h3 hA.le
    _ = ((j : ℝ) + 1) * (n ^ (j + 1) * (n + 1) ^ (j + 1)) := by ring

/-- `b n^{-(b+1)} ≤ (n−1)^{-b} − n^{-b}` for `n ≥ 2`, `b ≥ 1` (Bernoulli). -/
lemma rpow_neg_step {n b : ℝ} (hn : 2 ≤ n) (hb : 1 ≤ b) :
    b * n ^ (-(b + 1)) ≤ (n - 1) ^ (-b) - n ^ (-b) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  set s := 1 / (n - 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have hB := one_add_mul_self_le_rpow_one_add (s := s) (by linarith) hb
  -- `(n−1)^{-b} = n^{-b} (1 + s)^b`
  have e1 : 1 + s = n / (n - 1) := by rw [hs]; field_simp; ring
  have e2 : (n - 1) ^ (-b) = n ^ (-b) * (1 + s) ^ b := by
    rw [e1, Real.div_rpow hn0.le hn1.le, Real.rpow_neg hn1.le, Real.rpow_neg hn0.le]
    have : 0 < n ^ b := by positivity
    have : 0 < (n - 1) ^ b := by positivity
    field_simp
  have e3 : n ^ (-(b + 1)) = n ^ (-b) * (1 / n) := by
    rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one, one_div]
  rw [e2, e3]
  have hp : 0 < n ^ (-b) := by positivity
  have hsn : 1 / n ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le hn1 (by linarith)
  have : b * (1 / n) ≤ (1 + s) ^ b - 1 := by
    have : b * (1 / n) ≤ b * s := mul_le_mul_of_nonneg_left hsn (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left this hp.le
  nlinarith

/-- `∑_{i<m} (D+1+i)^{-(b+1)} ≤ D^{-b}/b` for `D ≥ 1`, `b ≥ 1`. -/
lemma sum_rpow_tail_le {b : ℝ} (hb : 1 ≤ b) {D : ℕ} (hD : 1 ≤ D) (m : ℕ) :
    ∑ i ∈ range m, ((D + 1 + i : ℕ) : ℝ) ^ (-(b + 1)) ≤ (D : ℝ) ^ (-b) / b := by
  have hb0 : 0 < b := by linarith
  have key : ∀ m : ℕ, b * ∑ i ∈ range m, ((D + 1 + i : ℕ) : ℝ) ^ (-(b + 1)) ≤
      (D : ℝ) ^ (-b) - ((D + m : ℕ) : ℝ) ^ (-b) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have h := rpow_neg_step (n := ((D + 1 + m : ℕ) : ℝ)) (b := b)
        (by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
            push_cast; have := m.cast_nonneg (α := ℝ); linarith) hb
      have e : ((D + 1 + m : ℕ) : ℝ) - 1 = ((D + m : ℕ) : ℝ) := by push_cast; ring
      have e' : D + 1 + m = D + (m + 1) := by ring
      rw [e] at h
      rw [e'] at h ⊢
      linarith
  have h := key m
  have hpos : 0 ≤ ((D + m : ℕ) : ℝ) ^ (-b) := by positivity
  rw [le_div_iff₀ hb0]
  linarith

/-- **R2.** If `|M(n)| ≤ C n^a` for all `n` (`a ≤ k − 1`, `k ≥ 2`), then for `D ≥ 1`,
`|∑' μ(n)/n^k − ∑_{n ≤ D} μ(n)/n^k| ≤ C (k/(k−a) + 2) D^{a−k}`. -/
theorem abs_tail_le {C a : ℝ} {k : ℕ} (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hak : a ≤ k - 1) (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |∑' n, f k n - ∑ n ∈ range (D + 1), f k n| ≤
      C * (k / (k - a) + 2) * (D : ℝ) ^ (a - k) := by
  set b : ℝ := k - a with hbdef
  have hb : 1 ≤ b := by rw [hbdef]; linarith
  have hb0 : 0 < b := by linarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hsum := summable_f (k := k) (by omega)
  set g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ k with hg
  have hfg : ∀ n, f k n = (μ n : ℝ) * g n := fun n => by simp [f, g, div_eq_mul_inv]
  rw [← hsum.sum_add_tsum_nat_add (D + 1), add_sub_cancel_left]
  have hs : Summable fun i => f k (i + (D + 1)) := (summable_nat_add_iff (D + 1)).2 hsum
  set B := C * (k / (k - a) + 2) * (D : ℝ) ^ (a - k)
  -- every partial sum is bounded by `B`
  have hpart : ∀ m : ℕ, |∑ i ∈ range m, f k (i + (D + 1))| ≤ B := by
    intro m
    have e : ∑ i ∈ range m, f k (i + (D + 1)) = ∑ i ∈ range m, (μ (D + 1 + i) : ℝ) * g (D + 1 + i) :=
      sum_congr rfl fun i _ => by rw [hfg, show i + (D + 1) = D + 1 + i by ring]
    rw [e, abel]
    -- `n^a g n ≤ n^{a-k}`-type facts
    have hrp : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ a * (1 / (n : ℝ) ^ (k + 1)) = (n : ℝ) ^ (-(b + 1)) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
      congr 1; rw [hbdef]; push_cast; ring
    -- boundary term bound: for `n ≥ D`, `|M(n)| g(n+1) ≤ C D^{a−k}`
    have hbdry : ∀ n : ℕ, D ≤ n → |mert n * g (n + 1)| ≤ C * (D : ℝ) ^ (a - k) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := hD1.trans (by exact_mod_cast hn)
      have hn0 : (0 : ℝ) < n := by linarith
      have hg0 : 0 ≤ g (n + 1) := by simp only [g]; positivity
      rw [abs_mul, abs_of_nonneg hg0]
      have hgle : g (n + 1) ≤ (n : ℝ) ^ (-(k : ℝ)) := by
        simp only [g]
        rw [Real.rpow_neg hn0.le, Real.rpow_natCast, ← one_div]
        push_cast
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn0.le (by linarith) k)
      calc |mert n| * g (n + 1) ≤ C * (n : ℝ) ^ a * (n : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul (hM n) hgle hg0 (by positivity)
        _ = C * (n : ℝ) ^ (a - k) := by
            rw [mul_assoc, ← Real.rpow_add hn0]; ring_nf
        _ ≤ C * (D : ℝ) ^ (a - k) := by
            refine mul_le_mul_of_nonneg_left ?_ hC
            exact Real.rpow_le_rpow_of_nonpos hD0 (by exact_mod_cast hn) (by linarith)
    -- interior terms
    have hint : ∀ i ∈ range m, |mert (D + 1 + i) * (g (D + 1 + i) - g (D + 1 + i + 1))| ≤
        C * k * ((D + 1 + i : ℕ) : ℝ) ^ (-(b + 1)) := by
      intro i _
      set n := D + 1 + i
      have hn : 1 ≤ n := by omega
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiff0 : 0 ≤ g n - g (n + 1) := by
        simp only [g]; push_cast
        exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith) k))
      have hdiff : g n - g (n + 1) ≤ k * (1 / (n : ℝ) ^ (k + 1)) := by
        simp only [g]; push_cast
        have := inv_pow_sub_le hn1 k
        rw [mul_one_div]; exact this
      rw [abs_mul, abs_of_nonneg hdiff0]
      calc |mert n| * (g n - g (n + 1)) ≤ C * (n : ℝ) ^ a * (k * (1 / (n : ℝ) ^ (k + 1))) :=
            mul_le_mul (hM n) hdiff hdiff0 (by positivity)
        _ = C * k * ((n : ℝ) ^ a * (1 / (n : ℝ) ^ (k + 1))) := by ring
        _ = C * k * (n : ℝ) ^ (-(b + 1)) := by rw [hrp n hn]
    have hT := sum_rpow_tail_le hb hD m
    have hDb : (D : ℝ) ^ (-b) = (D : ℝ) ^ (a - k) := by rw [hbdef]; congr 1; ring
    have hI : |∑ i ∈ range m, mert (D + 1 + i) * (g (D + 1 + i) - g (D + 1 + i + 1))| ≤
        C * (k / (k - a)) * (D : ℝ) ^ (a - k) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hint).trans ?_)
      rw [← mul_sum]
      calc C * k * ∑ i ∈ range m, ((D + 1 + i : ℕ) : ℝ) ^ (-(b + 1)) ≤ C * k * ((D : ℝ) ^ (-b) / b) :=
            mul_le_mul_of_nonneg_left hT (by positivity)
        _ = C * (k / (k - a)) * (D : ℝ) ^ (a - k) := by rw [hDb, ← hbdef]; ring
    have h1 := hbdry (D + m) (by omega)
    have h2 := hbdry D le_rfl
    calc |∑ i ∈ range m, mert (D + 1 + i) * (g (D + 1 + i) - g (D + 1 + i + 1)) +
          mert (D + m) * g (D + m + 1) - mert D * g (D + 1)|
        ≤ |∑ i ∈ range m, mert (D + 1 + i) * (g (D + 1 + i) - g (D + 1 + i + 1))| +
          |mert (D + m) * g (D + m + 1)| + |mert D * g (D + 1)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ B := by simp only [B]; nlinarith
  have ht := hs.hasSum.tendsto_sum_nat
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp ht) hpart

/-- **R2, as `1/ζ(k)`.** Under the same hypotheses,
`|1/ζ(k) − ∑_{n ≤ D} μ(n)/n^k| ≤ C (k/(k−a) + 2) D^{a−k}`. -/
theorem abs_inv_zeta_sub_le {C a : ℝ} {k : ℕ} (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hak : a ≤ k - 1) (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |((riemannZeta k).re)⁻¹ - ∑ n ∈ range (D + 1), f k n| ≤
      C * (k / (k - a) + 2) * (D : ℝ) ^ (a - k) := by
  rw [inv_zeta_eq (by omega)]
  exact abs_tail_le hk hC hak hM hD

/-- `k = 2`: `|1/ζ(2) − ∑_{n ≤ D} μ(n)/n²| ≤ C (2/(2−a) + 2) D^{a−2}` for `a ≤ 1`. -/
theorem abs_tail_two_le {C a : ℝ} (hC : 0 ≤ C) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |((riemannZeta 2).re)⁻¹ - ∑ n ∈ range (D + 1), f 2 n| ≤
      C * (2 / (2 - a) + 2) * (D : ℝ) ^ (a - 2) := by
  have := abs_inv_zeta_sub_le (k := 2) le_rfl hC (by norm_num; linarith) hM hD
  simpa using this

/-- `k = 3`: `|1/ζ(3) − ∑_{n ≤ D} μ(n)/n³| ≤ C (3/(3−a) + 2) D^{a−3}` for `a ≤ 2`. -/
theorem abs_tail_three_le {C a : ℝ} (hC : 0 ≤ C) (ha2 : a ≤ 2)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |((riemannZeta 3).re)⁻¹ - ∑ n ∈ range (D + 1), f 3 n| ≤
      C * (3 / (3 - a) + 2) * (D : ℝ) ^ (a - 3) := by
  have := abs_inv_zeta_sub_le (k := 3) (by norm_num) hC (by norm_num; linarith) hM hD
  simpa using this

end PowerfulFC.ETI
