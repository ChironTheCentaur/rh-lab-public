import ConnesCvS.EntryInterval

/-!
# Chain step L3d, part 2: interval enclosures of the per-frequency series `R1`, `R2`, `R3`

For an interval `C ∋ c` with `0 ≤ C.lo`, `R1I`, `R2I`, `R3I` evaluate the first `J` terms of each series in interval
arithmetic (rounded to `2^-p` after each term), add the main tail term of `R1_approx` / `R2_approx` / `R3_approx`
(`log` by `logRI`, `arctan` by `atanI`) and widen by the explicit tail error. `R1_mem`, `R2_mem`, `R3_mem`: the true
value lies in the interval, under side conditions that are decidable facts about rationals (`check1`, `check2`).
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryFreq

open EntrySeries EntryTail EntryInterval EntryConst SineForm

/-! ### Positive intervals -/

/-- Inversion of an interval with positive lower end (the interval itself otherwise, never used then). -/
def invPos (I : IntervalRat) : IntervalRat :=
  if h : 0 < I.lo then ⟨I.hi⁻¹, I.lo⁻¹, inv_anti₀ h I.le⟩ else I

lemma mem_invPos {x : ℝ} {I : IntervalRat} (hx : x ∈ I) (h : 0 < I.lo) : x⁻¹ ∈ invPos I := by
  unfold invPos; rw [dif_pos h]
  rw [mem_def] at hx ⊢
  have h' : (0 : ℝ) < I.lo := by exact_mod_cast h
  have hx0 : 0 < x := lt_of_lt_of_le h' hx.1
  simp only [Rat.cast_inv]
  exact ⟨inv_anti₀ hx0 hx.2, inv_anti₀ h' hx.1⟩

lemma mul_lo_nonneg {I J : IntervalRat} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : 0 ≤ (mul I J).lo := by
  have hIh : 0 ≤ I.hi := hI.trans I.le
  have hJh : 0 ≤ J.hi := hJ.trans J.le
  simp only [mul, min4]
  exact le_min (le_min (mul_nonneg hI hJ) (mul_nonneg hI hJh)) (le_min (mul_nonneg hIh hJ) (mul_nonneg hIh hJh))

lemma mul_lo_pos {I J : IntervalRat} (hI : 0 < I.lo) (hJ : 0 < J.lo) : 0 < (mul I J).lo := by
  have hIh : 0 < I.hi := lt_of_lt_of_le hI I.le
  have hJh : 0 < J.hi := lt_of_lt_of_le hJ J.le
  simp only [mul, min4]
  exact lt_min (lt_min (mul_pos hI hJ) (mul_pos hI hJh)) (lt_min (mul_pos hIh hJ) (mul_pos hIh hJh))

/-! ### The terms -/

/-- `b_j` over `ℚ`. -/
def bq (j : ℕ) : ℚ := 2 * j + 5 / 2

lemma bq_cast (j : ℕ) : ((bq j : ℚ) : ℝ) = bj j := by unfold bq bj; push_cast; ring

lemma bq_pos (j : ℕ) : 0 < bq j := by unfold bq; positivity

/-- `b_j² + c²`. -/
def DI (C : IntervalRat) (j : ℕ) : IntervalRat := add (singleton (bq j ^ 2)) (mul C C)

lemma DI_lo_pos {C : IntervalRat} (hC : 0 ≤ C.lo) (j : ℕ) : 0 < (DI C j).lo := by
  have h1 := mul_lo_nonneg hC hC; have h2 := bq_pos j
  simp only [DI, IntervalRat.add, IntervalRat.singleton]
  exact add_pos_of_pos_of_nonneg (pow_pos h2 2) h1

lemma mem_DI {c : ℝ} {C : IntervalRat} (hc : c ∈ C) (j : ℕ) : bj j ^ 2 + c ^ 2 ∈ DI C j := by
  have h := mem_add (mem_singleton (bq j ^ 2)) (mem_mul hc hc)
  push_cast [bq_cast] at h; rwa [sq c]

/-- `r1(c, j) = 1/(2(j+1)) − b_j/(b_j² + c²)`. -/
def r1I (C : IntervalRat) (j : ℕ) : IntervalRat :=
  sub (singleton (1 / (2 * ((j : ℚ) + 1)))) (scale (bq j) (invPos (DI C j)))

/-- `r2(c, j) = c/(b_j² + c²)`. -/
def r2I (C : IntervalRat) (j : ℕ) : IntervalRat := mul C (invPos (DI C j))

/-- `r3(c, j) = (b_j² − c²)/(b_j² + c²)²`. -/
def r3I (C : IntervalRat) (j : ℕ) : IntervalRat :=
  mul (sub (singleton (bq j ^ 2)) (mul C C)) (invPos (mul (DI C j) (DI C j)))

lemma mem_r1I {c : ℝ} {C : IntervalRat} (hc : c ∈ C) (hC : 0 ≤ C.lo) (j : ℕ) : r1 c j ∈ r1I C j := by
  have h := mem_sub (mem_singleton (1 / (2 * ((j : ℚ) + 1))))
    (mem_scale (bq j) (mem_invPos (mem_DI hc j) (DI_lo_pos hC j)))
  unfold r1; push_cast [bq_cast] at h; rwa [div_eq_mul_inv (bj j)]

lemma mem_r2I {c : ℝ} {C : IntervalRat} (hc : c ∈ C) (hC : 0 ≤ C.lo) (j : ℕ) : r2 c j ∈ r2I C j := by
  have h := mem_mul hc (mem_invPos (mem_DI hc j) (DI_lo_pos hC j))
  unfold r2; rwa [div_eq_mul_inv]

lemma mem_r3I {c : ℝ} {C : IntervalRat} (hc : c ∈ C) (hC : 0 ≤ C.lo) (j : ℕ) : r3 c j ∈ r3I C j := by
  have hD := mem_DI hc j
  have h := mem_mul (mem_sub (mem_singleton (bq j ^ 2)) (mem_mul hc hc))
    (mem_invPos (mem_mul hD hD) (mul_lo_pos (DI_lo_pos hC j) (DI_lo_pos hC j)))
  push_cast [bq_cast] at h
  have e : r3 c j = (bj j ^ 2 - c * c) * ((bj j ^ 2 + c ^ 2) * (bj j ^ 2 + c ^ 2))⁻¹ := by unfold r3; ring
  rw [e]; exact h

/-! ### Finite sums

Partial sums are rounded outward to multiples of `3^-k`, not `2^-p`. Measured on the 1000-term sum of `r3` at
`c_20`: with `2^-64` the kernel check took minutes and grew about quadratically in the number of terms (also when
the sum was cut into chunks restarted from literals); with `3^-40` it grows linearly, about 12 s for 1000 terms.
The cause was not pinned down; numbers that are multiples of `2^64` colliding in a hash is one guess. -/

lemma floor_div_le3 (a : ℚ) (k : ℕ) : ((⌊a * ((3 ^ k : ℕ) : ℚ)⌋ : ℚ) / ((3 ^ k : ℕ) : ℚ)) ≤ a := by
  rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma le_ceil_div3 (a : ℚ) (k : ℕ) : a ≤ ((⌈a * ((3 ^ k : ℕ) : ℚ)⌉ : ℚ) / ((3 ^ k : ℕ) : ℚ)) := by
  rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

/-- Outward rounding of both endpoints to multiples of `3^-k`. -/
def roundT (k : ℕ) (I : IntervalRat) : IntervalRat :=
  ⟨(⌊I.lo * ((3 ^ k : ℕ) : ℚ)⌋ : ℚ) / ((3 ^ k : ℕ) : ℚ), (⌈I.hi * ((3 ^ k : ℕ) : ℚ)⌉ : ℚ) / ((3 ^ k : ℕ) : ℚ),
    (floor_div_le3 _ _).trans (I.le.trans (le_ceil_div3 _ _))⟩

lemma mem_roundT {x : ℝ} {I : IntervalRat} (k : ℕ) (hx : x ∈ I) : x ∈ roundT k I := by
  rw [mem_def] at hx ⊢
  have h0 : (roundT k I).lo ≤ I.lo := floor_div_le3 I.lo k
  have h1 : I.hi ≤ (roundT k I).hi := le_ceil_div3 I.hi k
  have h0' : ((roundT k I).lo : ℝ) ≤ I.lo := by exact_mod_cast h0
  have h1' : (I.hi : ℝ) ≤ (roundT k I).hi := by exact_mod_cast h1
  exact ⟨h0'.trans hx.1, hx.2.trans h1'⟩

/-- `Σ_{j<J} f j`, rounded to `3^-k` after each term. -/
def sumI (k : ℕ) (f : ℕ → IntervalRat) : ℕ → IntervalRat
  | 0 => singleton 0
  | J + 1 => roundT k (add (sumI k f J) (f J))

lemma mem_sumI {g : ℕ → ℝ} {f : ℕ → IntervalRat} (k : ℕ) (hf : ∀ j, g j ∈ f j) :
    ∀ J, ∑ j ∈ Finset.range J, g j ∈ sumI k f J
  | 0 => by simpa [sumI] using IntervalRat.mem_singleton 0
  | J + 1 => by
    rw [Finset.sum_range_succ]; exact mem_roundT k (mem_add (mem_sumI k hf J) (hf J))

/-- `I ⊆ K`, decidably. -/
def subI (I K : IntervalRat) : Bool := decide (K.lo ≤ I.lo) && decide (I.hi ≤ K.hi)

lemma mem_of_subI {x : ℝ} {I K : IntervalRat} (h : subI I K = true) (hx : x ∈ I) : x ∈ K := by
  simp only [subI, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [mem_def] at hx ⊢
  exact ⟨le_trans (by exact_mod_cast h.1) hx.1, le_trans hx.2 (by exact_mod_cast h.2)⟩

/-- An interval from two literal endpoints (`[lo, lo]` if they are out of order, never used then). -/
def mkI (lo hi : ℚ) : IntervalRat := if h : lo ≤ hi then ⟨lo, hi, h⟩ else singleton lo

/-- `[−e, e]` for `e ≥ 0`. -/
def symI (e : ℚ) : IntervalRat := ⟨min (-e) e, max (-e) e, min_le_max⟩

lemma mem_symI {x E : ℝ} {e : ℚ} (hx : |x| ≤ E) (hE : E ≤ e) : x ∈ symI e := by
  rw [mem_def]; simp only [symI]; push_cast
  have := abs_le.mp (hx.trans hE)
  exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_right _ _)⟩

lemma mem_of_abs_sub {x y : ℝ} {E : ℝ} {I : IntervalRat} {e : ℚ} (hy : y ∈ I) (hxy : |x - y| ≤ E) (hE : E ≤ e) :
    x ∈ add I (symI e) := by
  have := mem_add hy (mem_symI hxy hE); simpa using this

/-! ### `R3`

Each of `R1I`, `R2I`, `R3I` takes an interval `S` holding the first `J` terms of its series. -/

/-- `S ∋ Σ_{j<J} r3` plus the tail term `b_J/(2(b_J² + c²)) + r3(c, J)/2`, error `1/(b_J − 1)³`. -/
def R3I (J : ℕ) (C S : IntervalRat) : IntervalRat :=
  add (add S (scale (1 / 2) (add (scale (bq J) (invPos (DI C J))) (r3I C J))))
    (symI (1 / (bq J - 1) ^ 3))

theorem R3_mem {c : ℝ} {C S : IntervalRat} (J : ℕ) (hc : c ∈ C) (hC : 0 ≤ C.lo)
    (hS : ∑ j ∈ Finset.range J, r3 c j ∈ S) : R3 c ∈ R3I J C S := by
  have hT := mem_scale (1 / 2 : ℚ) (mem_add (mem_scale (bq J) (mem_invPos (mem_DI hc J) (DI_lo_pos hC J)))
    (mem_r3I hc hC J))
  refine mem_of_abs_sub (E := 1 / (bj J - 1) ^ 3) (mem_add hS hT) ?_ (le_of_eq ?_)
  · have := R3_approx c J
    convert this using 3; push_cast [bq_cast]; ring
  · push_cast [bq_cast]; rfl

/-! ### `R2` -/

/-- Upper bound of `C` on `[0, ∞)`. -/
lemma le_hi {c : ℝ} {C : IntervalRat} (hc : c ∈ C) : c ≤ C.hi := ((mem_def _ _).mp hc).2

/-- `S ∋ Σ_{j<J} r2` plus `½ arctan(c/b_J) + r2(c, J)/2`, error `|c|/(3(b_J − 1)³)`. -/
def R2I (J K : ℕ) (C S : IntervalRat) : IntervalRat :=
  add (add S (scale (1 / 2) (add (atanI K (scale (1 / bq J) C)) (r2I C J))))
    (symI (C.hi / (3 * (bq J - 1) ^ 3)))

theorem R2_mem {c : ℝ} {C S : IntervalRat} (J K : ℕ) (hc : c ∈ C) (hC : 0 ≤ C.lo)
    (hS : ∑ j ∈ Finset.range J, r2 c j ∈ S) (h1 : (scale (1 / bq J) C).hi < 1) : R2 c ∈ R2I J K C S := by
  have hb := bq_pos J
  have hsc := mem_scale (1 / bq J) hc
  have h0 : 0 ≤ (scale (1 / bq J) C).lo := by
    simp only [scale, dif_pos (show (0 : ℚ) ≤ 1 / bq J by positivity)]; exact mul_nonneg (by positivity) hC
  have hA := arctan_mem K hsc h0 h1
  have hT := mem_scale (1 / 2 : ℚ) (mem_add hA (mem_r2I hc hC J))
  have hc0 : 0 ≤ c := le_trans (by exact_mod_cast hC) ((mem_def _ _).mp hc).1
  have hJ1 : (0 : ℝ) < bj J - 1 := by have := bj_ge' J; linarith
  refine mem_of_abs_sub (E := |c| / (3 * (bj J - 1) ^ 3)) (mem_add hS hT) ?_ ?_
  · have := R2_approx c J
    convert this using 3; push_cast [bq_cast]; ring_nf
  · rw [abs_of_nonneg hc0]; push_cast [bq_cast]
    gcongr; exact le_hi hc

/-! ### `R1` -/

/-- `S ∋ Σ_{j<J} r1` plus `¼ log(b_J² + c²) − ½ log(b_J − ½) + r1(c, J)/2`, error
`1/(6(b_J − 3/2)³) + c²/(2(b_J − 1)⁴)`; logs with range reduction by `2^k1`, `2^k2`. -/
def R1I (J K k1 k2 : ℕ) (C S : IntervalRat) : IntervalRat :=
  add (add S
      (add (sub (scale (1 / 4) (logRI K k1 (DI C J))) (scale (1 / 2) (logRI K k2 (singleton (bq J - 1 / 2)))))
        (scale (1 / 2) (r1I C J))))
    (symI (1 / (6 * (bq J - 3 / 2) ^ 3) + C.hi ^ 2 / (2 * (bq J - 1) ^ 4)))

theorem R1_mem {c : ℝ} {C S : IntervalRat} (J K k1 k2 : ℕ) (hc : c ∈ C) (hC : 0 ≤ C.lo)
    (hS : ∑ j ∈ Finset.range J, r1 c j ∈ S)
    (h1 : 1 ≤ (scale (1 / 2 ^ k1) (DI C J)).lo) (h2 : 1 ≤ (scale (1 / 2 ^ k2) (singleton (bq J - 1 / 2))).lo) :
    R1 c ∈ R1I J K k1 k2 C S := by
  have hL1 := logR_mem K k1 (mem_DI hc J) h1
  have hL2 := logR_mem K k2 (mem_singleton (bq J - 1 / 2)) h2
  have hT := mem_add (mem_sub (mem_scale (1 / 4 : ℚ) hL1) (mem_scale (1 / 2 : ℚ) hL2))
    (mem_scale (1 / 2 : ℚ) (mem_r1I hc hC J))
  have hc0 : 0 ≤ c := le_trans (by exact_mod_cast hC) ((mem_def _ _).mp hc).1
  have hJ1 : (0 : ℝ) < bj J - 1 := by have := bj_ge' J; linarith
  refine mem_of_abs_sub (E := 1 / (6 * (bj J - 3 / 2) ^ 3) + c ^ 2 / (2 * (bj J - 1) ^ 4)) (mem_add hS hT) ?_ ?_
  · have := R1_approx c J
    convert this using 3; push_cast [bq_cast]; ring_nf
  · push_cast [bq_cast]
    gcongr; exact le_hi hc

/-! ### Checked enclosures at `x = 2`

`ok1`, `ok2`, `ok3` bundle every side condition into one `Bool`, so that each enclosure is one kernel `decide`: the
frequency interval `Cn k n = roundT k (ccI n) ∋ c_n = 2πn/log 2` lies in `[0, ∞)`, the first `J` terms are summed by
`sumI`, and the result lies in the literal `E`. -/

/-- The enclosure of `c_n = 2πn/log 2`, rounded to `3^-k`. -/
def Cn (k n : ℕ) : IntervalRat := roundT k (ccI n)

lemma cc_mem_Cn (k n : ℕ) : cc (Real.log 2) n ∈ Cn k n := mem_roundT k (cc_mem n)

def ok3 (k J n : ℕ) (E : IntervalRat) : Bool :=
  decide (0 ≤ (Cn k n).lo) && subI (R3I J (Cn k n) (sumI k (r3I (Cn k n)) J)) E

theorem R3_of_ok {k J n : ℕ} {E : IntervalRat} (h : ok3 k J n E = true) : R3 (cc (Real.log 2) n) ∈ E := by
  simp only [ok3, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := cc_mem_Cn k n
  exact mem_of_subI h.2 (R3_mem J hc h.1 (mem_sumI k (fun j => mem_r3I hc h.1 j) J))

def ok2 (k J K n : ℕ) (E : IntervalRat) : Bool :=
  decide (0 ≤ (Cn k n).lo) && decide ((scale (1 / bq J) (Cn k n)).hi < 1) &&
    subI (R2I J K (Cn k n) (sumI k (r2I (Cn k n)) J)) E

theorem R2_of_ok {k J K n : ℕ} {E : IntervalRat} (h : ok2 k J K n E = true) : R2 (cc (Real.log 2) n) ∈ E := by
  simp only [ok2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, hE⟩ := h
  have hc := cc_mem_Cn k n
  exact mem_of_subI hE (R2_mem J K hc h0 (mem_sumI k (fun j => mem_r2I hc h0 j) J) h1)

def ok1 (k J K k1 k2 n : ℕ) (E : IntervalRat) : Bool :=
  decide (0 ≤ (Cn k n).lo) && decide (1 ≤ (scale (1 / 2 ^ k1) (DI (Cn k n) J)).lo) &&
    decide (1 ≤ (scale (1 / 2 ^ k2) (singleton (bq J - 1 / 2))).lo) &&
    subI (R1I J K k1 k2 (Cn k n) (sumI k (r1I (Cn k n)) J)) E

theorem R1_of_ok {k J K k1 k2 n : ℕ} {E : IntervalRat} (h : ok1 k J K k1 k2 n E = true) :
    R1 (cc (Real.log 2) n) ∈ E := by
  simp only [ok1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, hE⟩ := h
  have hc := cc_mem_Cn k n
  exact mem_of_subI hE (R1_mem J K k1 k2 hc h0 (mem_sumI k (fun j => mem_r1I hc h0 j) J) h1 h2)

end ConnesCvS.EntryFreq
