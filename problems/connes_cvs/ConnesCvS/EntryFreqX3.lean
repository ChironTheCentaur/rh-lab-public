import ConnesCvS.EntryFreq
import ConnesCvS.EntryClosedX3
import LeanCert.Core.IntervalRat.Taylor

/-!
# Connes x = 3, rung X3-2, part 1: the interval toolkit at `L = log 3`

Everything here is a computable rational interval with a proved membership lemma; no literal number is typed (each
interval is computed from `logI`, `Nat.sqrt`, `piI`, `l2I` by the kernel when a later `decide` runs).

* `l3I ∋ log 3` (`logI` at the point `3`, rounded outward to `2^-100`); `sqrt3I ∋ √3` (`Nat.sqrt`, as `sqrt2I`).
* `C3 n ∋ c_n = 2πn/log 3`, rounded outward to `3^-40`.
* `ok1S`, `ok2S`, `ok3S`: the x = 2 checks of `EntryFreq` (`R1I`, `R2I`, `R3I`, first `J` terms + certified tail), for an
  arbitrary interval `C ∋ c` and a partial-sum enclosure `S` built in blocks (`sumFrom`, `sum_of_blocks`: one kernel
  `decide` per block of terms, so no single declaration holds all `J` terms); `R1_of_okS` etc. give `R_s(c) ∈ E`.
* The prime term's angles `θ_k = c_k log 2 = 2πk log 2/log 3`: NOT rational multiples of `π`. `thI k` encloses
  `θ_k − 2π r_k` (`r_k` the nearest integer to `θ_k/2π`, chosen by the kernel from the intervals; any integer is valid),
  and `sin_th_mem`, `cos_th_mem` put `sin θ_k`, `cos θ_k` in LeanCert's Taylor enclosures `sinComputable`,
  `cosComputable` (its proved membership lemmas `mem_sinComputable`, `mem_cosComputable`; no LeanCert tactic).
* The exponentials at `log 3`: `e^{−(log 3)/2} = 1/√3`, `e^{−b_j log 3} = (1/9)^(j+1)/√3`,
  `sinh((log 3)/4)² = (√3 + 1/√3 − 2)/4`.
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryFreqX3

open EntrySeries EntryInterval EntryConst EntryFreq SineForm

/-! ### `log 3`, `√3` -/

/-- `log 3`, from the odd log series at `y = 1/2` (60 terms, tail `< 10^-36`), rounded outward to `2^-100`. -/
def l3I : IntervalRat := roundI 100 (logI 60 (singleton 3))

theorem l3I_mem : Real.log 3 ∈ l3I := by
  have h := log_mem (x := ((3 : ℚ) : ℝ)) 60 (mem_singleton 3) (by simp [IntervalRat.singleton])
  have e : ((3 : ℚ) : ℝ) = 3 := by norm_num
  rw [e] at h
  exact mem_roundI 100 h

/-- `⌊√3 · 2^64⌋`. -/
def s3n : ℕ := Nat.sqrt (3 * 4 ^ 64)

lemma s3_sq_le : (s3n : ℝ) ^ 2 ≤ 3 * 4 ^ 64 := by
  have := Nat.sqrt_le' (3 * 4 ^ 64); rw [← s3n] at this
  exact_mod_cast this

lemma s3_sq_gt : (3 * 4 ^ 64 : ℝ) < ((s3n : ℝ) + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' (3 * 4 ^ 64); rw [← s3n] at this
  exact_mod_cast this

/-- `√3 ∈ [s3n/2^64, (s3n + 1)/2^64]`. -/
def sqrt3I : IntervalRat := ⟨(s3n : ℚ) / 2 ^ 64, ((s3n : ℚ) + 1) / 2 ^ 64, by gcongr; linarith⟩

theorem sqrt3_mem : Real.sqrt 3 ∈ sqrt3I := by
  rw [mem_def]; simp only [sqrt3I]; push_cast
  constructor
  · rw [Real.le_sqrt (by positivity) (by norm_num), div_pow, div_le_iff₀ (by positivity)]
    have := s3_sq_le; nlinarith
  · rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    have := s3_sq_gt; nlinarith

/-! ### The frequencies `c_n = 2πn / log 3` -/

/-- `c_n` at `L = log 3`, rounded outward to `3^-40`. -/
def C3 (n : ℕ) : IntervalRat := roundT 40 (scale (2 * n) (divI piI l3I))

theorem cc3_mem (n : ℕ) : cc (Real.log 3) n ∈ C3 n := by
  have hl : ¬ containsZero l3I := by decide +kernel
  have h := mem_scale (2 * n : ℚ) (mem_divI pi_mem_I l3I_mem hl)
  have e : cc (Real.log 3) n = ((2 * n : ℚ) : ℝ) * (π / Real.log 3) := by unfold cc; push_cast; ring
  rw [e]; exact mem_roundT 40 h

/-! ### The per-frequency checks for an arbitrary `C ∋ c`, with the partial sum in blocks

At `J = 6000` terms one kernel `decide` over the whole partial sum (`EntryFreq.sumI`) needs more than 7 GB (every
intermediate interval stays in the kernel's caches for the declaration). So the partial sum is cut into blocks of `B`
terms: `sumFrom k f A base B` continues an enclosure `A` of the first `base` terms by `B` more (rounded to `3^-k` after
each term, as `sumI`); each block is its own declaration (`subI (sumFrom k f (A i) (i B) B) (A (i+1))`, one kernel
`decide`), and `sum_of_blocks` chains them. The checks `ok1S`, `ok2S`, `ok3S` then take the chained enclosure `S`. -/

/-- `acc` continued by `f base, …, f (base + n − 1)`, rounded to `3^-k` after each term. -/
def sumFrom (k : ℕ) (f : ℕ → IntervalRat) (acc : IntervalRat) (base : ℕ) : ℕ → IntervalRat
  | 0 => acc
  | n + 1 => roundT k (add (sumFrom k f acc base n) (f (base + n)))

lemma mem_sumFrom {g : ℕ → ℝ} {f : ℕ → IntervalRat} (k : ℕ) (hf : ∀ j, g j ∈ f j) {acc : IntervalRat} {base : ℕ}
    (h : ∑ j ∈ Finset.range base, g j ∈ acc) : ∀ n, ∑ j ∈ Finset.range (base + n), g j ∈ sumFrom k f acc base n
  | 0 => by simpa [sumFrom] using h
  | n + 1 => by
    rw [← add_assoc, Finset.sum_range_succ]
    exact mem_roundT k (mem_add (mem_sumFrom k hf h n) (hf (base + n)))

/-- **Chaining the blocks**: block checks `0..M−1` give the first `M B` terms in `A M`. -/
theorem sum_of_blocks {g : ℕ → ℝ} {f : ℕ → IntervalRat} (k B : ℕ) (hf : ∀ j, g j ∈ f j) (A : ℕ → IntervalRat)
    (h0 : A 0 = singleton 0) {M : ℕ} (hb : ∀ i < M, subI (sumFrom k f (A i) (i * B) B) (A (i + 1)) = true) :
    ∑ j ∈ Finset.range (M * B), g j ∈ A M := by
  induction M with
  | zero => rw [h0]; simpa using IntervalRat.mem_singleton 0
  | succ M ih =>
    have h := mem_sumFrom k hf (ih fun i hi => hb i (by omega)) B
    rw [show M * B + B = (M + 1) * B by ring] at h
    exact mem_of_subI (hb M (by omega)) h

def ok3S (J : ℕ) (C S E : IntervalRat) : Bool :=
  decide (0 ≤ C.lo) && subI (R3I J C S) E

theorem R3_of_okS {J : ℕ} {c : ℝ} {C S E : IntervalRat} (hc : c ∈ C) (hS : ∑ j ∈ Finset.range J, r3 c j ∈ S)
    (h : ok3S J C S E = true) : R3 c ∈ E := by
  simp only [ok3S, Bool.and_eq_true, decide_eq_true_eq] at h
  exact mem_of_subI h.2 (R3_mem J hc h.1 hS)

def ok2S (J K : ℕ) (C S E : IntervalRat) : Bool :=
  decide (0 ≤ C.lo) && decide ((scale (1 / bq J) C).hi < 1) && subI (R2I J K C S) E

theorem R2_of_okS {J K : ℕ} {c : ℝ} {C S E : IntervalRat} (hc : c ∈ C) (hS : ∑ j ∈ Finset.range J, r2 c j ∈ S)
    (h : ok2S J K C S E = true) : R2 c ∈ E := by
  simp only [ok2S, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, hE⟩ := h
  exact mem_of_subI hE (R2_mem J K hc h0 hS h1)

def ok1S (J K k1 k2 : ℕ) (C S E : IntervalRat) : Bool :=
  decide (0 ≤ C.lo) && decide (1 ≤ (scale (1 / 2 ^ k1) (DI C J)).lo) &&
    decide (1 ≤ (scale (1 / 2 ^ k2) (singleton (bq J - 1 / 2))).lo) &&
    subI (R1I J K k1 k2 C S) E

theorem R1_of_okS {J K k1 k2 : ℕ} {c : ℝ} {C S E : IntervalRat} (hc : c ∈ C)
    (hS : ∑ j ∈ Finset.range J, r1 c j ∈ S) (h : ok1S J K k1 k2 C S E = true) : R1 c ∈ E := by
  simp only [ok1S, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, hE⟩ := h
  exact mem_of_subI hE (R1_mem J K k1 k2 hc h0 hS h1 h2)

/-! ### `sin`, `cos` at the prime angles `θ_k = c_k log 2` -/

/-- The nearest integer to `θ_k / 2π`, from the lower endpoints (only a choice; correctness does not depend on it). -/
def rk (k : ℕ) : ℤ := round ((C3 k).lo * l2I.lo / (2 * piI.lo))

/-- `θ_k − 2π r_k`, rounded outward to `2^-100`. -/
def thI (k : ℕ) : IntervalRat := roundI 100 (sub (mul (C3 k) l2I) (scale (2 * rk k) piI))

theorem th_mem (k : ℕ) : cc (Real.log 3) k * Real.log 2 - (rk k : ℝ) * (2 * π) ∈ thI k := by
  have h := mem_sub (mem_mul (cc3_mem k) l2I_mem) (mem_scale (2 * rk k : ℚ) pi_mem_I)
  have e : ((2 * rk k : ℚ) : ℝ) * π = (rk k : ℝ) * (2 * π) := by push_cast; ring
  rw [e] at h; exact mem_roundI 100 h

/-- Taylor degree for the prime angles (`|θ_k − 2π r_k| ≤ π + ε`, remainder `≤ 4^41/41! < 10^-24`). -/
def NT : ℕ := 40

def SnI (k : ℕ) : IntervalRat := sinComputable (thI k) NT
def CsI (k : ℕ) : IntervalRat := cosComputable (thI k) NT

theorem sin_th_mem (k : ℕ) : Real.sin (cc (Real.log 3) k * Real.log 2) ∈ SnI k := by
  rw [← Real.sin_sub_int_mul_two_pi _ (rk k)]; exact mem_sinComputable (th_mem k) NT

theorem cos_th_mem (k : ℕ) : Real.cos (cc (Real.log 3) k * Real.log 2) ∈ CsI k := by
  rw [← Real.cos_sub_int_mul_two_pi _ (rk k)]; exact mem_cosComputable (th_mem k) NT

/-! ### The exponentials and `sinh` at `L = log 3` -/

lemma exp_neg_mul_log3 (b : ℝ) : Real.exp (-(b * Real.log 3)) = 3 ^ (-b) := by
  rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf

lemma three_rpow_neg_half : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 3 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]

/-- `e^{−(log 3)/2} = 1/√3`. -/
theorem exp_half_log3 : Real.exp (-(1 / 2 * Real.log 3)) = 1 / Real.sqrt 3 := by
  rw [exp_neg_mul_log3, three_rpow_neg_half]

/-- `e^{−b_j log 3} = (1/9)^(j+1) / √3`. -/
theorem exp_bj_log3 (j : ℕ) : Real.exp (-(bj j * Real.log 3)) = (1 / 9) ^ (j + 1) / Real.sqrt 3 := by
  rw [exp_neg_mul_log3]
  have e : -(bj j) = -(1 / 2 : ℝ) + (-(2 : ℝ) * ((j : ℝ) + 1)) := by unfold bj; ring
  rw [e, Real.rpow_add (by norm_num), three_rpow_neg_half, Real.rpow_mul (by norm_num)]
  rw [show ((3 : ℝ) ^ (-(2 : ℝ))) = 1 / 9 by rw [Real.rpow_neg (by norm_num)]; norm_num]
  rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

/-- `sinh((log 3)/4)² = (√3 + 1/√3 − 2)/4`. -/
theorem sinh_sq_log3 : Real.sinh (Real.log 3 / 4) ^ 2 = (Real.sqrt 3 + 1 / Real.sqrt 3 - 2) / 4 := by
  have hs : Real.sqrt 3 = Real.exp (Real.log 3 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [Real.sinh_eq, hs, div_pow, sub_sq]
  have e1 : Real.exp (Real.log 3 / 4) ^ 2 = Real.exp (Real.log 3 / 2) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have e2 : Real.exp (-(Real.log 3 / 4)) ^ 2 = 1 / Real.exp (Real.log 3 / 2) := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; ring_nf
  have e3 : Real.exp (Real.log 3 / 4) * Real.exp (-(Real.log 3 / 4)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1, e2, mul_assoc, e3]
  ring

end ConnesCvS.EntryFreqX3
