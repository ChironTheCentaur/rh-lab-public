import ConnesCvS.EntryConstI
import ConnesCvS.EntryTail

/-!
# Chain step L3d, part 1: an interval toolkit for the x = 2 entries

Rational intervals are LeanCert's `IntervalRat` with its proved membership lemmas (never its tactics). Added here:

* `roundI p`: outward rounding to multiples of `2^-p` (keeps the kernel's rationals small).
* `invI`: inversion of an interval that excludes `0` (LeanCert's `invNonzero`), the exclusion as a hypothesis.
* `sqrt2I`: `√2` between `⌊√2·2^64⌋/2^64` and the next dyadic (`Nat.sqrt`, evaluated by the kernel).
* `atanI`: `arctan` of an interval in `[0, 1)` from Mathlib's `Real.hasSum_arctan` with a geometric tail.
* `logI`: `log` of an interval in `[1, ∞)` from `EntryConst.log_rat_bounds` and monotonicity.
* `ccI n`: `c_n = 2πn / log 2` from `piI` and `l2I`.
* The exponentials of the x = 2 entries in closed form: `e^{−b_j log 2} = (1/4)^(j+1) / √2`, `e^{−(log 2)/2} = 1/√2`,
  `sinh((log 2)/4)² = (√2 + 1/√2 − 2)/4`.
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryInterval

open EntryConst EntrySeries SineForm

/-! ### Rounding and inversion -/

lemma floor_div_le (a : ℚ) (p : ℕ) : ((⌊a * 2 ^ p⌋ : ℚ) / 2 ^ p) ≤ a := by
  rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma le_ceil_div (a : ℚ) (p : ℕ) : a ≤ ((⌈a * 2 ^ p⌉ : ℚ) / 2 ^ p) := by
  rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

/-- Outward rounding of both endpoints to multiples of `2^-p`. -/
def roundI (p : ℕ) (I : IntervalRat) : IntervalRat :=
  ⟨(⌊I.lo * 2 ^ p⌋ : ℚ) / 2 ^ p, (⌈I.hi * 2 ^ p⌉ : ℚ) / 2 ^ p,
    (floor_div_le _ _).trans (I.le.trans (le_ceil_div _ _))⟩

lemma mem_roundI {x : ℝ} {I : IntervalRat} (p : ℕ) (hx : x ∈ I) : x ∈ roundI p I := by
  rw [mem_def] at hx ⊢
  have h0 : (roundI p I).lo ≤ I.lo := floor_div_le I.lo p
  have h1 : I.hi ≤ (roundI p I).hi := le_ceil_div I.hi p
  have h0' : ((roundI p I).lo : ℝ) ≤ I.lo := by exact_mod_cast h0
  have h1' : (I.hi : ℝ) ≤ (roundI p I).hi := by exact_mod_cast h1
  exact ⟨h0'.trans hx.1, hx.2.trans h1'⟩

/-- Inversion of an interval excluding `0`; the interval itself otherwise (never used then). -/
def invI (I : IntervalRat) : IntervalRat :=
  if h : ¬ containsZero I then invNonzero ⟨I, h⟩ else I

lemma mem_invI {x : ℝ} {I : IntervalRat} (hx : x ∈ I) (h : ¬ containsZero I) : x⁻¹ ∈ invI I := by
  unfold invI; rw [dif_pos h]
  refine mem_invNonzero hx fun h0 => h ?_
  rw [mem_def, h0] at hx
  exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩

/-- Division `I / J` for `J` excluding `0`. -/
def divI (I J : IntervalRat) : IntervalRat := mul I (invI J)

lemma mem_divI {x y : ℝ} {I J : IntervalRat} (hx : x ∈ I) (hy : y ∈ J) (h : ¬ containsZero J) :
    x / y ∈ divI I J := by
  rw [div_eq_mul_inv]; exact mem_mul hx (mem_invI hy h)

/-! ### `√2` -/

/-- `⌊√2 · 2^64⌋`. -/
def s2n : ℕ := Nat.sqrt (2 * 4 ^ 64)

lemma s2_sq_le : (s2n : ℝ) ^ 2 ≤ 2 * 4 ^ 64 := by
  have := Nat.sqrt_le' (2 * 4 ^ 64); rw [← s2n] at this
  exact_mod_cast this

lemma s2_sq_gt : (2 * 4 ^ 64 : ℝ) < ((s2n : ℝ) + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' (2 * 4 ^ 64); rw [← s2n] at this
  exact_mod_cast this

/-- `√2 ∈ [s2n/2^64, (s2n + 1)/2^64]`. -/
def sqrt2I : IntervalRat := ⟨(s2n : ℚ) / 2 ^ 64, ((s2n : ℚ) + 1) / 2 ^ 64, by gcongr; linarith⟩

theorem sqrt2_mem : Real.sqrt 2 ∈ sqrt2I := by
  rw [mem_def]; simp only [sqrt2I]; push_cast
  have h4 : (0 : ℝ) < 2 ^ 64 := by positivity
  constructor
  · rw [Real.le_sqrt (by positivity) (by norm_num), div_pow, div_le_iff₀ (by positivity)]
    have := s2_sq_le; nlinarith
  · rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    have := s2_sq_gt; nlinarith

/-! ### `arctan` on `[0, 1)` -/

/-- Partial sum of `arctan x = Σ (−1)^k x^(2k+1)/(2k+1)`. -/
noncomputable def At (x : ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

/-- The same over `ℚ`. -/
def Atq (x : ℚ) (K : ℕ) : ℚ := ∑ k ∈ Finset.range K, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ)

lemma Atq_cast (x : ℚ) (K : ℕ) : ((Atq x K : ℚ) : ℝ) = At (x : ℝ) K := by
  unfold Atq At; push_cast; rfl

theorem arctan_series_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (K : ℕ) :
    |Real.arctan x - At x K| ≤ x ^ (2 * K + 1) / (1 - x ^ 2) := by
  have h := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left (x ^ (2 * K + 1))
  have hs := (summable_nat_add_iff K).mpr h.summable
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add K]
  unfold At
  rw [add_sub_cancel_left, div_eq_mul_inv]
  have hb : ∀ k : ℕ, |(-1) ^ (k + K) * x ^ (2 * (k + K) + 1) / ((2 * (k + K) + 1 : ℕ) : ℝ)| ≤
      x ^ (2 * K + 1) * (x ^ 2) ^ k := fun k => by
    have hc : (1 : ℝ) ≤ ((2 * (k + K) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
      abs_of_pos (by linarith)]
    calc x ^ (2 * (k + K) + 1) / ((2 * (k + K) + 1 : ℕ) : ℝ) ≤ x ^ (2 * (k + K) + 1) :=
          div_le_self (by positivity) hc
      _ = x ^ (2 * K + 1) * (x ^ 2) ^ k := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [abs_le]
  constructor
  · have := hasSum_le (fun k => neg_le_of_abs_le (hb k)) hg.neg hs.hasSum
    linarith
  · exact hasSum_le (fun k => le_of_abs_le (hb k)) hs.hasSum hg

/-- `arctan` of an interval in `[0, 1)` (endpoints by the series at the endpoints, by monotonicity). -/
def atanI (K : ℕ) (I : IntervalRat) : IntervalRat :=
  let a := Atq I.lo K - I.lo ^ (2 * K + 1) / (1 - I.lo ^ 2)
  let b := Atq I.hi K + I.hi ^ (2 * K + 1) / (1 - I.hi ^ 2)
  ⟨min a b, max a b, min_le_max⟩

theorem arctan_mem {x : ℝ} {I : IntervalRat} (K : ℕ) (hx : x ∈ I) (h0 : 0 ≤ I.lo) (h1 : I.hi < 1) :
    Real.arctan x ∈ atanI K I := by
  rw [mem_def] at hx ⊢
  have h0' : (0 : ℝ) ≤ I.lo := by exact_mod_cast h0
  have h1' : (I.hi : ℝ) < 1 := by exact_mod_cast h1
  have hlo1 : (I.lo : ℝ) < 1 := lt_of_le_of_lt (hx.1.trans hx.2) h1'
  have bl := abs_le.mp (arctan_series_bound h0' hlo1 K)
  have bh := abs_le.mp (arctan_series_bound (h0'.trans (hx.1.trans hx.2)) h1' K)
  have m1 : Real.arctan I.lo ≤ Real.arctan x := Real.arctan_le_arctan_iff.mpr hx.1
  have m2 : Real.arctan x ≤ Real.arctan I.hi := Real.arctan_le_arctan_iff.mpr hx.2
  simp only [atanI]; push_cast [Atq_cast]
  constructor
  · exact (min_le_left _ _).trans (by linarith)
  · exact (by linarith : Real.arctan x ≤ _).trans (le_max_right _ _)

/-! ### `log` on `[1, ∞)` -/

/-- Lower rational bound of `log q` (`q ≥ 1`). -/
def logLo (K : ℕ) (q : ℚ) : ℚ := Sq ((q - 1) / (q + 1)) K

/-- Upper rational bound of `log q` (`q ≥ 1`). -/
def logHi (K : ℕ) (q : ℚ) : ℚ :=
  Sq ((q - 1) / (q + 1)) K + 2 * ((q - 1) / (q + 1)) ^ (2 * K + 1) / (1 - ((q - 1) / (q + 1)) ^ 2)

/-- `log` of an interval in `[1, ∞)`. -/
def logI (K : ℕ) (I : IntervalRat) : IntervalRat :=
  ⟨min (logLo K I.lo) (logHi K I.hi), max (logLo K I.lo) (logHi K I.hi), min_le_max⟩

theorem log_mem {x : ℝ} {I : IntervalRat} (K : ℕ) (hx : x ∈ I) (h1 : 1 ≤ I.lo) : Real.log x ∈ logI K I := by
  rw [mem_def] at hx ⊢
  have hhi : 1 ≤ I.hi := h1.trans I.le
  have bl : ((logLo K I.lo : ℚ) : ℝ) ≤ Real.log I.lo := (log_rat_bounds h1 K).1
  have bh : Real.log I.hi ≤ ((logHi K I.hi : ℚ) : ℝ) := (log_rat_bounds hhi K).2
  have h1' : (1 : ℝ) ≤ I.lo := by exact_mod_cast h1
  have m1 : Real.log I.lo ≤ Real.log x := Real.log_le_log (by linarith) hx.1
  have m2 : Real.log x ≤ Real.log I.hi := Real.log_le_log (by linarith) hx.2
  have c1 : ((min (logLo K I.lo) (logHi K I.hi) : ℚ) : ℝ) ≤ ((logLo K I.lo : ℚ) : ℝ) := by
    exact_mod_cast min_le_left _ _
  have c2 : ((logHi K I.hi : ℚ) : ℝ) ≤ ((max (logLo K I.lo) (logHi K I.hi) : ℚ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  exact ⟨by simp only [logI]; linarith, by simp only [logI]; linarith⟩

/-- `log` with range reduction: `log x = k log 2 + log(x / 2^k)`, for `x / 2^k ≥ 1`. -/
def logRI (K k : ℕ) (I : IntervalRat) : IntervalRat := add (scale k l2I) (logI K (scale (1 / 2 ^ k) I))

theorem logR_mem {x : ℝ} {I : IntervalRat} (K k : ℕ) (hx : x ∈ I) (h1 : 1 ≤ (scale (1 / 2 ^ k) I).lo) :
    Real.log x ∈ logRI K k I := by
  have hs := mem_scale (1 / 2 ^ k : ℚ) hx
  have hpos : 0 < x := by
    have := (mem_def _ _).mp hs
    have h1' : (1 : ℝ) ≤ ((scale (1 / 2 ^ k) I).lo : ℝ) := by exact_mod_cast h1
    have : 0 < ((1 / 2 ^ k : ℚ) : ℝ) * x := by linarith [this.1]
    push_cast at this
    exact pos_of_mul_pos_right this (by positivity)
  have e : Real.log x = (k : ℚ) * Real.log 2 + Real.log (((1 / 2 ^ k : ℚ) : ℝ) * x) := by
    push_cast
    rw [Real.log_mul (by positivity) hpos.ne', one_div, Real.log_inv, Real.log_pow]; ring
  rw [e]
  exact mem_add (mem_scale (k : ℚ) l2I_mem) (log_mem K hs h1)

/-! ### The frequencies `c_n = 2πn / log 2` -/

/-- `c_n` as an interval. -/
def ccI (n : ℕ) : IntervalRat := scale (2 * n) (divI piI l2I)

theorem cc_mem (n : ℕ) : cc (Real.log 2) n ∈ ccI n := by
  have hl : ¬ containsZero l2I := by decide +kernel
  have h := mem_scale (2 * n : ℚ) (mem_divI pi_mem_I l2I_mem hl)
  have e : cc (Real.log 2) n = ((2 * n : ℚ) : ℝ) * (π / Real.log 2) := by unfold cc; push_cast; ring
  rw [e]; exact h

/-! ### The exponentials and `sinh` at `L = log 2` -/

lemma exp_neg_mul_log2 (b : ℝ) : Real.exp (-(b * Real.log 2)) = 2 ^ (-b) := by
  rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf

lemma two_rpow_neg_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]

/-- `e^{−(log 2)/2} = 1/√2`. -/
theorem exp_half_log2 : Real.exp (-(1 / 2 * Real.log 2)) = 1 / Real.sqrt 2 := by
  rw [exp_neg_mul_log2, two_rpow_neg_half]

/-- `e^{−b_j log 2} = (1/4)^(j+1) / √2`. -/
theorem exp_bj_log2 (j : ℕ) : Real.exp (-(bj j * Real.log 2)) = (1 / 4) ^ (j + 1) / Real.sqrt 2 := by
  rw [exp_neg_mul_log2]
  have e : -(bj j) = -(1 / 2 : ℝ) + (-(2 : ℝ) * ((j : ℝ) + 1)) := by unfold bj; ring
  rw [e, Real.rpow_add (by norm_num), two_rpow_neg_half, Real.rpow_mul (by norm_num)]
  rw [show ((2 : ℝ) ^ (-(2 : ℝ))) = 1 / 4 by rw [Real.rpow_neg (by norm_num)]; norm_num]
  rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

/-- `sinh((log 2)/4)² = (√2 + 1/√2 − 2)/4`. -/
theorem sinh_sq_log2 : Real.sinh (Real.log 2 / 4) ^ 2 = (Real.sqrt 2 + 1 / Real.sqrt 2 - 2) / 4 := by
  have hs : Real.sqrt 2 = Real.exp (Real.log 2 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [Real.sinh_eq, hs, div_pow, sub_sq]
  have e1 : Real.exp (Real.log 2 / 4) ^ 2 = Real.exp (Real.log 2 / 2) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e2 : Real.exp (-(Real.log 2 / 4)) ^ 2 = 1 / Real.exp (Real.log 2 / 2) := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; ring_nf
  have e3 : Real.exp (Real.log 2 / 4) * Real.exp (-(Real.log 2 / 4)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1, e2, mul_assoc, e3]
  ring

end ConnesCvS.EntryInterval
