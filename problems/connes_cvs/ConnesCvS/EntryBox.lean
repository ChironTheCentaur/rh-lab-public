import ConnesCvS.EntryFreqVals1
import ConnesCvS.EntryFreqVals2
import ConnesCvS.EntryFreqVals3
import ConnesCvS.ClosingX2

/-!
# Chain step L3d, part 3: every entry of the x = 2, N = 20 Weil matrix in its box

`Bclosed_split` writes `Bent (log 2) n m` as `poleR + (−γ − log π) k0 − Ik(1/2) + Rsum + Gsum`. Each piece is
enclosed in a rational interval (`combI` handles the shared `comb` shape of `Ik`, `Rsum` and the `Gsum` terms),
`Gsum` is truncated after 20 terms with the error of `G_trunc`, and one kernel `decide` per row checks that
`4/log 2 · Bclosed n m` lies within `2^-20` of `ent M0 n m / 2^40`. That is `hbox` of
`ClosingX2.zero_sum_neg_of_box`, so the x = 2, N = 20 statement holds with no hypothesis.
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryBox

open EntrySeries EntryTail EntryInterval EntryConst EntryClosed SineForm EntryFreq EntryFreqVals
open PsdCert WeilX2N20 ClosingX2 WeilBilinear

/-! ### The shared shape `comb` -/

/-- Interval form of `comb L n m S Lc`, given intervals `C k ∋ c_k`, `SI k ∋ S(c_k)`, `LcI k ∋ Lc(c_k)`. -/
def combI (n m : ℕ) (C SI LcI : ℕ → IntervalRat) : IntervalRat :=
  add (if n = 0 ∧ m = 0 then LcI 0
      else neg (mul (singleton ((-1) ^ (n + m))) (divI (add (SI m) (SI n)) (add (C n) (C m)))))
    (if n = m then LcI m else mul (singleton ((-1) ^ (n + m))) (divI (sub (SI m) (SI n)) (sub (C n) (C m))))

/-- The denominators `c_n + c_m` (unless `n = m = 0`) and `c_n − c_m` (unless `n = m`) avoid `0`. -/
def combOK (n m : ℕ) (C : ℕ → IntervalRat) : Bool :=
  (decide (n = 0 ∧ m = 0) || decide (¬ containsZero (add (C n) (C m)))) &&
    (decide (n = m) || decide (¬ containsZero (sub (C n) (C m))))

lemma cc_zero (L : ℝ) : cc L 0 = 0 := by simp [cc]

theorem mem_combI {L : ℝ} {n m : ℕ} {S Lc : ℝ → ℝ} {C SI LcI : ℕ → IntervalRat}
    (hCn : cc L n ∈ C n) (hCm : cc L m ∈ C m) (hSn : S (cc L n) ∈ SI n) (hSm : S (cc L m) ∈ SI m)
    (hL0 : Lc 0 ∈ LcI 0) (hLm : Lc (cc L m) ∈ LcI m) (hok : combOK n m C = true) :
    comb L n m S Lc ∈ combI n m C SI LcI := by
  simp only [combOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  have hs : (((-1) ^ (n + m) : ℚ) : ℝ) = (-1) ^ (n + m) := by push_cast; ring
  unfold comb combI
  refine mem_add ?_ ?_
  · split_ifs with h
    · exact hL0
    · have hz : ¬ containsZero (add (C n) (C m)) := hok.1.resolve_left h
      have := mem_neg (mem_mul (mem_singleton ((-1) ^ (n + m) : ℚ)) (mem_divI (mem_add hSm hSn) (mem_add hCn hCm) hz))
      rw [hs] at this; rwa [mul_div_assoc]
  · split_ifs with h
    · exact hLm
    · have hz : ¬ containsZero (sub (C n) (C m)) := hok.2.resolve_left h
      have := mem_mul (mem_singleton ((-1) ^ (n + m) : ℚ)) (mem_divI (mem_sub hSm hSn) (mem_sub hCn hCm) hz)
      rw [hs] at this; rwa [mul_div_assoc]

/-! ### The moments as intervals (`b > 0` rational, `C ⊆ [0, ∞)`) -/

/-- `b² + c²`. -/
def DbI (b : ℚ) (C : IntervalRat) : IntervalRat := add (singleton (b ^ 2)) (mul C C)

lemma DbI_lo_pos {b : ℚ} {C : IntervalRat} (hb : 0 < b) (hC : 0 ≤ C.lo) : 0 < (DbI b C).lo := by
  have h1 := mul_lo_nonneg hC hC
  simp only [DbI, IntervalRat.add, IntervalRat.singleton]
  exact add_pos_of_pos_of_nonneg (pow_pos hb 2) h1

lemma mem_DbI {b : ℚ} {c : ℝ} {C : IntervalRat} (hc : c ∈ C) : (b : ℝ) ^ 2 + c ^ 2 ∈ DbI b C := by
  have h := mem_add (mem_singleton (b ^ 2)) (mem_mul hc hc)
  push_cast at h; rwa [sq c]

/-- `Sf b c E = c(1 − E)/(b² + c²)`. -/
def SfI (b : ℚ) (C EI : IntervalRat) : IntervalRat :=
  mul (mul C (sub (singleton 1) EI)) (invPos (DbI b C))

lemma mem_SfI {b : ℚ} {c E : ℝ} {C EI : IntervalRat} (hb : 0 < b) (hC : 0 ≤ C.lo) (hc : c ∈ C) (hE : E ∈ EI) :
    Sf b c E ∈ SfI b C EI := by
  have h := mem_mul (mem_mul hc (mem_sub (mem_singleton 1) hE)) (mem_invPos (mem_DbI hc) (DbI_lo_pos hb hC))
  unfold Sf; push_cast at h; rwa [div_eq_mul_inv]

/-- `LCf b c L E = ((E − 1)(b² − c²) + L b (b² + c²))/(b² + c²)²`. -/
def LCfI (b : ℚ) (C LI EI : IntervalRat) : IntervalRat :=
  mul (add (mul (sub EI (singleton 1)) (sub (singleton (b ^ 2)) (mul C C))) (mul (scale b LI) (DbI b C)))
    (invPos (mul (DbI b C) (DbI b C)))

lemma mem_LCfI {b : ℚ} {c L E : ℝ} {C LI EI : IntervalRat} (hb : 0 < b) (hC : 0 ≤ C.lo) (hc : c ∈ C)
    (hL : L ∈ LI) (hE : E ∈ EI) : LCf b c L E ∈ LCfI b C LI EI := by
  have hD := mem_DbI (b := b) hc
  have h := mem_mul (mem_add (mem_mul (mem_sub hE (mem_singleton 1)) (mem_sub (mem_singleton (b ^ 2)) (mem_mul hc hc)))
    (mem_mul (mem_scale b hL) hD)) (mem_invPos (mem_mul hD hD) (mul_lo_pos (DbI_lo_pos hb hC) (DbI_lo_pos hb hC)))
  push_cast at h
  have e : LCf b c L E = ((E - 1) * (b ^ 2 - c * c) + b * L * (b ^ 2 + c ^ 2)) *
      ((b ^ 2 + c ^ 2) * (b ^ 2 + c ^ 2))⁻¹ := by unfold LCf; rw [div_eq_mul_inv]; ring
  rw [e]; exact h

/-- `SA b c = c/(b² + c²)`. -/
def SAI (b : ℚ) (C : IntervalRat) : IntervalRat := mul C (invPos (DbI b C))

lemma mem_SAI {b : ℚ} {c : ℝ} {C : IntervalRat} (hb : 0 < b) (hC : 0 ≤ C.lo) (hc : c ∈ C) :
    SA b c ∈ SAI b C := by
  have h := mem_mul hc (mem_invPos (mem_DbI (b := b) hc) (DbI_lo_pos hb hC))
  unfold SA; rwa [div_eq_mul_inv]

/-- `LB b c = −(b² − c²)/(b² + c²)²`. -/
def LBI (b : ℚ) (C : IntervalRat) : IntervalRat :=
  neg (mul (sub (singleton (b ^ 2)) (mul C C)) (invPos (mul (DbI b C) (DbI b C))))

lemma mem_LBI {b : ℚ} {c : ℝ} {C : IntervalRat} (hb : 0 < b) (hC : 0 ≤ C.lo) (hc : c ∈ C) :
    LB b c ∈ LBI b C := by
  have hD := mem_DbI (b := b) hc
  have h := mem_neg (mem_mul (mem_sub (mem_singleton (b ^ 2)) (mem_mul hc hc))
    (mem_invPos (mem_mul hD hD) (mul_lo_pos (DbI_lo_pos hb hC) (DbI_lo_pos hb hC))))
  push_cast at h
  have e : LB b c = -((b ^ 2 - c * c) * ((b ^ 2 + c ^ 2) * (b ^ 2 + c ^ 2))⁻¹) := by unfold LB; rw [div_eq_mul_inv]; ring
  rw [e]; exact h

/-! ### The pieces as `comb` -/

lemma Ik_comb (L : ℝ) (n m : ℕ) (b : ℝ) :
    Ik L n m b = comb L n m (fun c => Sf b c (Real.exp (-(b * L)))) (fun c => LCf b c L (Real.exp (-(b * L)))) := by
  unfold Ik comb; rfl

lemma Rsum_comb (L : ℝ) (n m : ℕ) :
    Rsum L n m = comb L n m (fun c => -R2 c) (fun c => L * R1 c + R3 c) := by
  unfold Rsum comb; split_ifs <;> ring

/-- `1/√2 = √2/2`, so every power of `√2` is a rational multiple of `√2`. -/
lemma inv_sqrt2 : 1 / Real.sqrt 2 = ((1 / 2 : ℚ) : ℝ) * Real.sqrt 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; push_cast; nlinarith [h]

lemma half_sqrt2_mem : 1 / Real.sqrt 2 ∈ scale (1 / 2) sqrt2I := by
  rw [inv_sqrt2]; exact mem_scale _ sqrt2_mem

lemma exp_bj_mem (j : ℕ) : Real.exp (-(bj j * Real.log 2)) ∈ scale ((1 / 4) ^ (j + 1) / 2) sqrt2I := by
  have e : (1 / 4 : ℝ) ^ (j + 1) / Real.sqrt 2 = (((1 / 4) ^ (j + 1) / 2 : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [div_eq_mul_one_div ((1 / 4 : ℝ) ^ (j + 1)), inv_sqrt2]; push_cast; ring
  rw [exp_bj_log2, e]; exact mem_scale _ sqrt2_mem

/-! ### The per-frequency enclosures of chain step L3d part 2, by index -/

def ER1 (k : ℕ) : IntervalRat := [E1_0, E1_1, E1_2, E1_3, E1_4, E1_5, E1_6, E1_7, E1_8, E1_9, E1_10, E1_11, E1_12, E1_13, E1_14, E1_15, E1_16, E1_17, E1_18, E1_19, E1_20].getD k (singleton 0)
def ER2 (k : ℕ) : IntervalRat := [E2_0, E2_1, E2_2, E2_3, E2_4, E2_5, E2_6, E2_7, E2_8, E2_9, E2_10, E2_11, E2_12, E2_13, E2_14, E2_15, E2_16, E2_17, E2_18, E2_19, E2_20].getD k (singleton 0)
def ER3 (k : ℕ) : IntervalRat := [E3_0, E3_1, E3_2, E3_3, E3_4, E3_5, E3_6, E3_7, E3_8, E3_9, E3_10, E3_11, E3_12, E3_13, E3_14, E3_15, E3_16, E3_17, E3_18, E3_19, E3_20].getD k (singleton 0)

lemma ER1_mem {k : ℕ} (hk : k ≤ 20) : R1 (cc (Real.log 2) k) ∈ ER1 k := by
  interval_cases k
  · exact R1_0
  · exact R1_1
  · exact R1_2
  · exact R1_3
  · exact R1_4
  · exact R1_5
  · exact R1_6
  · exact R1_7
  · exact R1_8
  · exact R1_9
  · exact R1_10
  · exact R1_11
  · exact R1_12
  · exact R1_13
  · exact R1_14
  · exact R1_15
  · exact R1_16
  · exact R1_17
  · exact R1_18
  · exact R1_19
  · exact R1_20

lemma ER2_mem {k : ℕ} (hk : k ≤ 20) : R2 (cc (Real.log 2) k) ∈ ER2 k := by
  interval_cases k
  · exact R2_0
  · exact R2_1
  · exact R2_2
  · exact R2_3
  · exact R2_4
  · exact R2_5
  · exact R2_6
  · exact R2_7
  · exact R2_8
  · exact R2_9
  · exact R2_10
  · exact R2_11
  · exact R2_12
  · exact R2_13
  · exact R2_14
  · exact R2_15
  · exact R2_16
  · exact R2_17
  · exact R2_18
  · exact R2_19
  · exact R2_20

lemma ER3_mem {k : ℕ} (hk : k ≤ 20) : R3 (cc (Real.log 2) k) ∈ ER3 k := by
  interval_cases k
  · exact R3_0
  · exact R3_1
  · exact R3_2
  · exact R3_3
  · exact R3_4
  · exact R3_5
  · exact R3_6
  · exact R3_7
  · exact R3_8
  · exact R3_9
  · exact R3_10
  · exact R3_11
  · exact R3_12
  · exact R3_13
  · exact R3_14
  · exact R3_15
  · exact R3_16
  · exact R3_17
  · exact R3_18
  · exact R3_19
  · exact R3_20

/-! ### One entry -/

/-- `c_k`, rounded to `3^-40`. -/
def CI (k : ℕ) : IntervalRat := Cn 40 k

/-- `e^{−(log 2)/2} = 1/√2`. -/
def EhI : IntervalRat := scale (1 / 2) sqrt2I

/-- `sinh((log 2)/4)² = (√2 + 1/√2 − 2)/4`. -/
def SHI : IntervalRat := scale (1 / 4) (sub (add sqrt2I EhI) (singleton 2))

/-- `c_k² + 1/4`. -/
def PI (k : ℕ) : IntervalRat := add (mul (CI k) (CI k)) (singleton (1 / 4))

def poleI (n m : ℕ) : IntervalRat :=
  mul (scale 2 (mul (singleton ((-1) ^ (n + m))) SHI)) (invPos (mul (PI n) (PI m)))

def k0I (n m : ℕ) : IntervalRat :=
  scale (1 / 2) (add (if n = 0 ∧ m = 0 then l2I else singleton 0) (if n = m then l2I else singleton 0))

def IkI (n m : ℕ) : IntervalRat :=
  combI n m CI (fun k => SfI (1 / 2) (CI k) EhI) (fun k => LCfI (1 / 2) (CI k) l2I EhI)

def RsI (n m : ℕ) : IntervalRat :=
  combI n m CI (fun k => neg (ER2 k)) (fun k => add (mul l2I (ER1 k)) (ER3 k))

/-- The `j`-th term of `Gsum`: `e^{−b_j log 2} comb(SA b_j, LB b_j)`, `e^{−b_j log 2} = (1/4)^(j+1)/√2`. -/
def GtI (n m j : ℕ) : IntervalRat :=
  mul (scale ((1 / 4) ^ (j + 1) / 2) sqrt2I) (combI n m CI (fun k => SAI (bq j) (CI k)) (fun k => LBI (bq j) (CI k)))

/-- `Gsum`: the first 20 terms, rounded, `± (2/3)(1/4)^20` (the `G_trunc` tail). -/
def GI (n m : ℕ) : IntervalRat := add (sumI 40 (GtI n m) 20) (symI (2 / 3 * (1 / 4) ^ 20))

/-- `Bclosed n m = poleR + (−γ − log π) k0 − Ik(1/2) + Rsum + Gsum` (`Bclosed_split`). -/
def BclI (n m : ℕ) : IntervalRat :=
  add (add (add (add (poleI n m) (mul (neg (add gammaI logpiI)) (k0I n m))) (neg (IkI n m))) (RsI n m)) (GI n m)

/-- `4/log 2 · Bclosed n m`. -/
def BreI (n m : ℕ) : IntervalRat := mul (divI (singleton 4) l2I) (BclI n m)

/-- The box `ent M0 n m / 2^40 ± 2^20/2^40` of `ClosingX2.zero_sum_neg_of_box`. -/
def boxI (n m : ℕ) : IntervalRat :=
  mkI ((ent M0 n m : ℚ) / (1099511627776 : ℕ) - (1048576 : ℕ) / (1099511627776 : ℕ))
    ((ent M0 n m : ℚ) / (1099511627776 : ℕ) + (1048576 : ℕ) / (1099511627776 : ℕ))

/-- Every side condition of `entry_box`, and the box itself. -/
def entOK (n m : ℕ) : Bool :=
  decide (0 ≤ (CI n).lo) && decide (0 ≤ (CI m).lo) && decide (0 ≤ (CI 0).lo) && combOK n m CI &&
    (decide (n = 0 ∧ m = 0) || decide (2 ≤ (add (CI n) (CI m)).lo)) &&
    (decide (n = m) || decide (2 ≤ (sub (CI n) (CI m)).lo) || decide ((sub (CI n) (CI m)).hi ≤ -2)) &&
    decide (¬ containsZero l2I) && subI (BreI n m) (boxI n m)

/-! ### The entry theorem -/

lemma CI_mem (k : ℕ) : cc (Real.log 2) k ∈ CI k := cc_mem_Cn 40 k

lemma zero_mem_CI : (0 : ℝ) ∈ CI 0 := by have := CI_mem 0; rwa [cc_zero] at this

lemma exp_two_log2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
  rw [show -(2 * Real.log 2) = Real.log (1 / 4) by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by norm_num)

lemma exp_five_half_log2_le : Real.exp (-(5 / 2 * Real.log 2)) ≤ 1 / 4 := by
  have h := exp_bj_log2 0
  rw [show bj 0 = 5 / 2 by unfold bj; norm_num] at h
  rw [h]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  rw [div_le_iff₀ (by positivity)]; norm_num

lemma Kc_le_two {L : ℝ} {n m : ℕ} (h1 : (n = 0 ∧ m = 0) ∨ 2 ≤ cc L n + cc L m)
    (h2 : n = m ∨ 2 ≤ |cc L n - cc L m|) : Kc L n m ≤ 2 := by
  unfold Kc
  have a : (if n = 0 ∧ m = 0 then (1 : ℝ) else 2 / |cc L n + cc L m|) ≤ 1 := by
    split_ifs with h
    · exact le_rfl
    · have := h1.resolve_left h
      rw [div_le_one (by rw [abs_pos]; linarith), abs_of_pos (by linarith)]; exact this
  have b : (if n = m then (1 : ℝ) else 2 / |cc L n - cc L m|) ≤ 1 := by
    split_ifs with h
    · exact le_rfl
    · have := h2.resolve_left h
      rw [div_le_one (by linarith)]; exact this
  linarith

lemma Kc_nonneg' (L : ℝ) (n m : ℕ) : 0 ≤ Kc L n m := by
  unfold Kc; split_ifs <;> positivity

lemma lo_le {x : ℝ} {I : IntervalRat} (hx : x ∈ I) : (I.lo : ℝ) ≤ x := ((mem_def _ _).mp hx).1
lemma le_hi' {x : ℝ} {I : IntervalRat} (hx : x ∈ I) : x ≤ (I.hi : ℝ) := ((mem_def _ _).mp hx).2

/-- **One entry in its box**, from the decidable `entOK n m`. -/
theorem entry_box {n m : ℕ} (hn : n ≤ 20) (hm : m ≤ 20) (h : entOK n m = true) :
    |4 / Real.log 2 * Bclosed n m - ent M0 n m / (1099511627776 : ℕ)| ≤ (1048576 : ℕ) / (1099511627776 : ℕ) := by
  simp only [entOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hCn, hCm⟩, hC0⟩, hok⟩, hG1⟩, hG2⟩, hl2⟩, hbox⟩ := h
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have cn := CI_mem n
  have cm := CI_mem m
  have c0 := zero_mem_CI
  have hb : (0 : ℚ) < 1 / 2 := by norm_num
  -- the pole term
  have hP : ∀ k, 0 ≤ (CI k).lo → 0 < (PI k).lo := fun k hk => by
    have := mul_lo_nonneg hk hk
    simp only [PI, IntervalRat.add, IntervalRat.singleton]; linarith
  have mP : ∀ k, cc L k ^ 2 + 1 / 4 ∈ PI k := fun k => by
    have := mem_add (mem_mul (CI_mem k) (CI_mem k)) (mem_singleton (1 / 4 : ℚ)); push_cast at this; rwa [sq]
  have hSH : Real.sinh (L / 4) ^ 2 ∈ SHI := by
    rw [sinh_sq_log2]
    have := mem_scale (1 / 4 : ℚ) (mem_sub (mem_add sqrt2_mem half_sqrt2_mem) (mem_singleton 2))
    push_cast at this
    rw [show (Real.sqrt 2 + 1 / Real.sqrt 2 - 2) / 4 = 1 / 4 * (Real.sqrt 2 + 1 / Real.sqrt 2 - 2) by ring]; exact this
  have hpole : poleR L n m ∈ poleI n m := by
    have := mem_mul (mem_scale (2 : ℚ) (mem_mul (mem_singleton ((-1) ^ (n + m) : ℚ)) hSH))
      (mem_invPos (mem_mul (mP n) (mP m)) (mul_lo_pos (hP n hCn) (hP m hCm)))
    push_cast at this
    have e : poleR L n m = 2 * ((-1) ^ (n + m) * Real.sinh (L / 4) ^ 2) *
        ((cc L n ^ 2 + 1 / 4) * (cc L m ^ 2 + 1 / 4))⁻¹ := by unfold poleR; rw [div_eq_mul_inv]; ring
    rw [e]; exact this
  -- the constants
  have hk0 : k0 L n m ∈ k0I n m := by
    have h1 : (if n = 0 ∧ m = 0 then L else 0) ∈ (if n = 0 ∧ m = 0 then l2I else singleton 0) := by
      split_ifs
      · exact l2I_mem
      · simpa using IntervalRat.mem_singleton (0 : ℚ)
    have h2 : (if n = m then L else 0) ∈ (if n = m then l2I else singleton 0) := by
      split_ifs
      · exact l2I_mem
      · simpa using IntervalRat.mem_singleton (0 : ℚ)
    have := mem_scale (1 / 2 : ℚ) (mem_add h1 h2)
    push_cast at this
    have e : k0 L n m = 1 / 2 * ((if n = 0 ∧ m = 0 then L else 0) + (if n = m then L else 0)) := by unfold k0; ring
    rw [e]; exact this
  have hcst := mem_mul (mem_neg (mem_add gammaI_mem logpiI_mem)) hk0
  -- `Ik(1/2)`
  have hE : Real.exp (-((1 / 2 : ℚ) * L)) ∈ EhI := by
    have := half_sqrt2_mem; rw [← exp_half_log2] at this; push_cast; exact this
  have hIk : Ik L n m ((1 / 2 : ℚ) : ℝ) ∈ IkI n m := by
    rw [Ik_comb]
    exact mem_combI cn cm (mem_SfI hb hCn cn hE) (mem_SfI hb hCm cm hE) (mem_LCfI hb hC0 c0 l2I_mem hE)
      (mem_LCfI hb hCm cm l2I_mem hE) hok
  -- `Rsum`
  have hR : Rsum L n m ∈ RsI n m := by
    rw [Rsum_comb]
    have r0 : L * R1 0 + R3 0 ∈ add (mul l2I (ER1 0)) (ER3 0) := by
      have a := ER1_mem (k := 0) (by norm_num); have b := ER3_mem (k := 0) (by norm_num)
      rw [cc_zero] at a b; exact mem_add (mem_mul l2I_mem a) b
    exact mem_combI cn cm (mem_neg (ER2_mem hn)) (mem_neg (ER2_mem hm)) r0
      (mem_add (mem_mul l2I_mem (ER1_mem hm)) (ER3_mem hm)) hok
  -- `Gsum`
  have hterm : ∀ j, Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j)) ∈ GtI n m j := by
    intro j
    have hbj := bq_pos j
    have e := bq_cast j
    have hc := mem_combI (L := L) (n := n) (m := m) (S := SA (bj j)) (Lc := LB (bj j)) (C := CI)
      (SI := fun k => SAI (bq j) (CI k)) (LcI := fun k => LBI (bq j) (CI k)) cn cm
      (by rw [← e]; exact mem_SAI hbj hCn cn) (by rw [← e]; exact mem_SAI hbj hCm cm)
      (by rw [← e]; exact mem_LBI hbj hC0 c0) (by rw [← e]; exact mem_LBI hbj hCm cm) hok
    exact mem_mul (exp_bj_mem j) hc
  have hS := mem_sumI 40 hterm 20
  have hGt := G_trunc hL n m 20
  have hK : Kc L n m ≤ 2 := by
    refine Kc_le_two ?_ ?_
    · rcases hG1 with h | h
      · exact Or.inl h
      · right; have := lo_le (mem_add cn cm); exact_mod_cast le_trans (by exact_mod_cast h) this
    · rcases hG2 with (h | h) | h
      · exact Or.inl h
      · right; have := lo_le (mem_sub cn cm)
        have h' : (2 : ℝ) ≤ cc L n - cc L m := le_trans (by exact_mod_cast h) this
        exact le_trans h' (le_abs_self _)
      · right; have := le_hi' (mem_sub cn cm)
        have h' : cc L n - cc L m ≤ -2 := le_trans this (by exact_mod_cast h)
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  have hG : Gsum L n m ∈ GI n m := by
    refine mem_of_abs_sub (mem_sumI 40 hterm 20) (E := Kc L n m * Real.exp (-(5 / 2 * L)) *
      Real.exp (-(2 * L)) ^ 20 / (1 - Real.exp (-(2 * L)))) hGt ?_
    rw [exp_two_log2]; push_cast
    have h5 := exp_five_half_log2_le
    have h50 : 0 ≤ Real.exp (-(5 / 2 * L)) := (Real.exp_pos _).le
    have hq : (0 : ℝ) ≤ (1 / 4) ^ 20 := by positivity
    have : Kc L n m * Real.exp (-(5 / 2 * L)) ≤ 2 * (1 / 4) :=
      mul_le_mul hK h5 h50 (by norm_num)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    have := mul_le_mul_of_nonneg_right this hq
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  -- assemble
  have hB : Bclosed n m ∈ BclI n m := by
    rw [Bclosed_split]
    have := mem_add (mem_add (mem_add (mem_add hpole hcst) (mem_neg hIk)) hR) hG
    push_cast at this
    have e : poleR L n m + (-eulerMascheroniConstant - Real.log π) * k0 L n m - Ik L n m (1 / 2) + Rsum L n m +
        Gsum L n m = poleR L n m + -(eulerMascheroniConstant + Real.log π) * k0 L n m + -Ik L n m (1 / 2) +
        Rsum L n m + Gsum L n m := by ring
    rw [e]; exact this
  have h4 : 4 / L ∈ divI (singleton 4) l2I := by
    have := mem_divI (mem_singleton (4 : ℚ)) l2I_mem hl2; push_cast at this; exact this
  have hx := mem_of_subI hbox (mem_mul h4 hB)
  rw [mem_def] at hx
  simp only [boxI, mkI] at hx
  split_ifs at hx with hle
  · push_cast at hx
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · exfalso; exact hle (by
      have : (0 : ℚ) ≤ (1048576 : ℕ) / (1099511627776 : ℕ) := by positivity
      linarith)

/-- A row of checks gives every entry of the row. -/
lemma entOK_of_row {n : ℕ} (h : (List.range 21).all (entOK n) = true) {m : ℕ} (hm : m ≤ 20) :
    entOK n m = true := by
  rw [List.all_eq_true] at h; exact h m (List.mem_range.mpr (by omega))

end ConnesCvS.EntryBox
