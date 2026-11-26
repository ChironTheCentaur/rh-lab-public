import ConnesCvS.EntryFreqX3Tab
import ConnesCvS.EntryBox

/-!
# Connes x = 3, rung X3-2, part 2: every entry of the x = 3 matrix in a rational interval

`Bclosed3_split` writes `Bclosed3 n m` (`EntryClosedX3`, `= Bent (log 3) n m`) as

    poleR − (√2 log 2 / 2) · comb(sin(· log 2), (log 3 − log 2) cos(· log 2)) + (−γ − log π) k0 − Ik(1/2) + Rsum + Gsum,

all at `L = log 3`: the x = 2 split of `EntrySeries` (which is generic in `L`) plus the prime term, whose `F1 + F2` is
the same `comb` shape (`F12_comb`). Each piece is enclosed with the x = 2 interval code (`combI`, `SfI`, `LCfI`, `SAI`,
`LBI`), with `log 3`, `√3`, `c_n = 2πn/log 3` of `EntryFreqX3`, the per-frequency enclosures `R_s(c_n)` and the prime
angles' `sin`/`cos` and the sharper `γ` (`EntryGammaX3`) of the generated `EntryFreqX3V*` / `EntryFreqX3Tab`, and `Gsum` truncated after 20 terms
(`G_trunc`, tail `≤ (1/4)(1/9)^20`).

* `bre3_mem`: `4/log 3 · Bclosed3 n m ∈ BreI3 n m` for `n, m ≤ 20`, given the decidable side conditions `sideOK3 n m`.
* `entry_box3`: the same as a box `|4/log 3 · Bclosed3 n m − ent M3 n m / 2^S3| ≤ 2^D3 / 2^S3` around the generated
  centre `M3` (`EntryBoxX3Data`), from the decidable `entOK3 n m`; `ClosedX3Box.hbox_x3` runs it on all 441 entries.
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryBoxX3

open EntrySeries EntryInterval EntryConst EntryClosed EntryClosedX3 SineForm EntryFreq EntryFreqX3 EntryFreqX3Vals
open EntryBox WeilBilinear

/-! ### The split -/

/-- `F1 + F2` (the prime term's test-function value at `x`) has the shape `comb`. -/
lemma F12_comb (L : ℝ) (n m : ℕ) (x : ℝ) :
    F1 L n m x + F2 L n m x = comb L n m (fun c => Real.sin (c * x)) (fun c => (L - x) * Real.cos (c * x)) := by
  unfold F1 F2 comb; split_ifs <;> simp

/-- **`Bclosed3` split** into the x = 2 pieces at `L = log 3` and the prime term. -/
theorem Bclosed3_split (n m : ℕ) :
    Bclosed3 n m = poleR (Real.log 3) n m
      - Real.sqrt 2 * Real.log 2 * (comb (Real.log 3) n m (fun c => Real.sin (c * Real.log 2))
          (fun c => (Real.log 3 - Real.log 2) * Real.cos (c * Real.log 2)) / 2)
      + (-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 3) n m
      - Ik (Real.log 3) n m (1 / 2) + Rsum (Real.log 3) n m + Gsum (Real.log 3) n m := by
  unfold Bclosed3
  rw [series_split log3_pos, F12_comb]
  ring

/-! ### The pieces as intervals -/

/-- `e^{−(log 3)/2} = 1/√3 = √3/3`. -/
def EhI3 : IntervalRat := scale (1 / 3) sqrt3I

/-- `sinh((log 3)/4)² = (√3 + 1/√3 − 2)/4`. -/
def SHI3 : IntervalRat := scale (1 / 4) (sub (add sqrt3I EhI3) (singleton 2))

/-- `c_k² + 1/4`. -/
def PI3 (k : ℕ) : IntervalRat := add (mul (C3 k) (C3 k)) (singleton (1 / 4))

def poleI3 (n m : ℕ) : IntervalRat :=
  mul (scale 2 (mul (singleton ((-1) ^ (n + m))) SHI3)) (invPos (mul (PI3 n) (PI3 m)))

def k0I3 (n m : ℕ) : IntervalRat :=
  scale (1 / 2) (add (if n = 0 ∧ m = 0 then l3I else singleton 0) (if n = m then l3I else singleton 0))

def IkI3 (n m : ℕ) : IntervalRat :=
  combI n m C3 (fun k => SfI (1 / 2) (C3 k) EhI3) (fun k => LCfI (1 / 2) (C3 k) l3I EhI3)

def RsI3 (n m : ℕ) : IntervalRat :=
  combI n m C3 (fun k => neg (ER2x k)) (fun k => add (mul l3I (ER1x k)) (ER3x k))

/-- The `j`-th term of `Gsum`: `e^{−b_j log 3} comb(SA b_j, LB b_j)`, `e^{−b_j log 3} = (1/9)^(j+1) √3/3`. -/
def GtI3 (n m j : ℕ) : IntervalRat :=
  mul (scale ((1 / 9) ^ (j + 1) / 3) sqrt3I) (combI n m C3 (fun k => SAI (bq j) (C3 k)) (fun k => LBI (bq j) (C3 k)))

/-- `Gsum`: the first 20 terms, rounded, `± (1/4)(1/9)^20` (the `G_trunc` tail). -/
def GI3 (n m : ℕ) : IntervalRat := add (sumI 40 (GtI3 n m) 20) (symI (1 / 4 * (1 / 9) ^ 20))

/-- The prime term `(√2 log 2 / 2) · comb(sin(· log 2), (log 3 − log 2) cos(· log 2))`. -/
def PrI3 (n m : ℕ) : IntervalRat :=
  mul (scale (1 / 2) (mul sqrt2I l2I)) (combI n m C3 ESx (fun k => mul (sub l3I l2I) (ECx k)))

/-- `Bclosed3 n m`. -/
def BclI3 (n m : ℕ) : IntervalRat :=
  add (add (add (add (add (poleI3 n m) (neg (PrI3 n m))) (mul (neg (add EG logpiI)) (k0I3 n m))) (neg (IkI3 n m)))
    (RsI3 n m)) (GI3 n m)

/-- `4/log 3 · Bclosed3 n m`. -/
def BreI3 (n m : ℕ) : IntervalRat := mul (divI (singleton 4) l3I) (BclI3 n m)

/-- The side conditions of `bre3_mem` (positivity of the frequency intervals, nonzero denominators, `Kc ≤ 2`). -/
def sideOK3 (n m : ℕ) : Bool :=
  decide (0 ≤ (C3 n).lo) && decide (0 ≤ (C3 m).lo) && decide (0 ≤ (C3 0).lo) && combOK n m C3 &&
    (decide (n = 0 ∧ m = 0) || decide (2 ≤ (add (C3 n) (C3 m)).lo)) &&
    (decide (n = m) || decide (2 ≤ (sub (C3 n) (C3 m)).lo) || decide ((sub (C3 n) (C3 m)).hi ≤ -2)) &&
    decide (¬ containsZero l3I)

/-! ### Membership -/

lemma zero_mem_C3 : (0 : ℝ) ∈ C3 0 := by have := cc3_mem 0; rwa [cc_zero] at this

lemma exp_two_log3 : Real.exp (-(2 * Real.log 3)) = 1 / 9 := by
  rw [show -(2 * Real.log 3) = Real.log (1 / 9) by
    rw [one_div, Real.log_inv, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by norm_num)

lemma exp_five_half_log3_le : Real.exp (-(5 / 2 * Real.log 3)) ≤ 1 / 9 := by
  have h := exp_bj_log3 0
  rw [show bj 0 = 5 / 2 by unfold bj; norm_num] at h
  rw [h]
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
  rw [div_le_iff₀ (by positivity)]; norm_num

lemma inv_sqrt3 : 1 / Real.sqrt 3 = ((1 / 3 : ℚ) : ℝ) * Real.sqrt 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; push_cast; nlinarith [h]

lemma EhI3_mem : 1 / Real.sqrt 3 ∈ EhI3 := by rw [inv_sqrt3]; exact mem_scale _ sqrt3_mem

lemma exp_bj3_mem (j : ℕ) : Real.exp (-(bj j * Real.log 3)) ∈ scale ((1 / 9) ^ (j + 1) / 3) sqrt3I := by
  have e : (1 / 9 : ℝ) ^ (j + 1) / Real.sqrt 3 = (((1 / 9) ^ (j + 1) / 3 : ℚ) : ℝ) * Real.sqrt 3 := by
    rw [div_eq_mul_one_div ((1 / 9 : ℝ) ^ (j + 1)), inv_sqrt3]; push_cast; ring
  rw [exp_bj_log3, e]; exact mem_scale _ sqrt3_mem

/-- **Every x = 3 entry in its interval**, from the decidable `sideOK3 n m`. -/
theorem bre3_mem {n m : ℕ} (hn : n ≤ 20) (hm : m ≤ 20) (h : sideOK3 n m = true) :
    4 / Real.log 3 * Bclosed3 n m ∈ BreI3 n m := by
  simp only [sideOK3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hCn, hCm⟩, hC0⟩, hok⟩, hG1⟩, hG2⟩, hl3⟩ := h
  set L := Real.log 3 with hLdef
  have hL : 0 < L := log3_pos
  have cn := cc3_mem n
  have cm := cc3_mem m
  have c0 := zero_mem_C3
  have hb : (0 : ℚ) < 1 / 2 := by norm_num
  -- the pole term
  have hP : ∀ k, 0 ≤ (C3 k).lo → 0 < (PI3 k).lo := fun k hk => by
    have := mul_lo_nonneg hk hk
    simp only [PI3, IntervalRat.add, IntervalRat.singleton]; linarith
  have mP : ∀ k, cc L k ^ 2 + 1 / 4 ∈ PI3 k := fun k => by
    have := mem_add (mem_mul (cc3_mem k) (cc3_mem k)) (mem_singleton (1 / 4 : ℚ)); push_cast at this; rwa [sq]
  have hSH : Real.sinh (L / 4) ^ 2 ∈ SHI3 := by
    rw [sinh_sq_log3]
    have := mem_scale (1 / 4 : ℚ) (mem_sub (mem_add sqrt3_mem EhI3_mem) (mem_singleton 2))
    push_cast at this
    rw [show (Real.sqrt 3 + 1 / Real.sqrt 3 - 2) / 4 = 1 / 4 * (Real.sqrt 3 + 1 / Real.sqrt 3 - 2) by ring]; exact this
  have hpole : poleR L n m ∈ poleI3 n m := by
    have := mem_mul (mem_scale (2 : ℚ) (mem_mul (mem_singleton ((-1) ^ (n + m) : ℚ)) hSH))
      (mem_invPos (mem_mul (mP n) (mP m)) (mul_lo_pos (hP n hCn) (hP m hCm)))
    push_cast at this
    have e : poleR L n m = 2 * ((-1) ^ (n + m) * Real.sinh (L / 4) ^ 2) *
        ((cc L n ^ 2 + 1 / 4) * (cc L m ^ 2 + 1 / 4))⁻¹ := by unfold poleR; rw [div_eq_mul_inv]; ring
    rw [e]; exact this
  -- the prime term
  have hpr : Real.sqrt 2 * Real.log 2 * (comb L n m (fun c => Real.sin (c * Real.log 2))
      (fun c => (L - Real.log 2) * Real.cos (c * Real.log 2)) / 2) ∈ PrI3 n m := by
    have h0 : (L - Real.log 2) * Real.cos (0 * Real.log 2) ∈ mul (sub l3I l2I) (ECx 0) := by
      have := mem_mul (mem_sub l3I_mem l2I_mem) (ECx_mem (k := 0) (by norm_num)); rwa [cc_zero] at this
    have hc := mem_combI (L := L) (n := n) (m := m) (S := fun c => Real.sin (c * Real.log 2))
      (Lc := fun c => (L - Real.log 2) * Real.cos (c * Real.log 2)) (C := C3) (SI := ESx)
      (LcI := fun k => mul (sub l3I l2I) (ECx k)) cn cm (ESx_mem hn) (ESx_mem hm) h0
      (mem_mul (mem_sub l3I_mem l2I_mem) (ECx_mem hm)) hok
    have := mem_mul (mem_scale (1 / 2 : ℚ) (mem_mul sqrt2_mem l2I_mem)) hc
    push_cast at this
    have e : Real.sqrt 2 * Real.log 2 * (comb L n m (fun c => Real.sin (c * Real.log 2))
        (fun c => (L - Real.log 2) * Real.cos (c * Real.log 2)) / 2) =
        1 / 2 * (Real.sqrt 2 * Real.log 2) * comb L n m (fun c => Real.sin (c * Real.log 2))
        (fun c => (L - Real.log 2) * Real.cos (c * Real.log 2)) := by ring
    rw [e]; exact this
  -- the constants
  have hk0 : k0 L n m ∈ k0I3 n m := by
    have h1 : (if n = 0 ∧ m = 0 then L else 0) ∈ (if n = 0 ∧ m = 0 then l3I else singleton 0) := by
      split_ifs
      · exact l3I_mem
      · simpa using IntervalRat.mem_singleton (0 : ℚ)
    have h2 : (if n = m then L else 0) ∈ (if n = m then l3I else singleton 0) := by
      split_ifs
      · exact l3I_mem
      · simpa using IntervalRat.mem_singleton (0 : ℚ)
    have := mem_scale (1 / 2 : ℚ) (mem_add h1 h2)
    push_cast at this
    have e : k0 L n m = 1 / 2 * ((if n = 0 ∧ m = 0 then L else 0) + (if n = m then L else 0)) := by unfold k0; ring
    rw [e]; exact this
  have hcst := mem_mul (mem_neg (mem_add gamma3_mem logpiI_mem)) hk0
  -- `Ik(1/2)`
  have hE : Real.exp (-((1 / 2 : ℚ) * L)) ∈ EhI3 := by
    have := EhI3_mem; rw [← exp_half_log3] at this; push_cast; exact this
  have hIk : Ik L n m ((1 / 2 : ℚ) : ℝ) ∈ IkI3 n m := by
    rw [Ik_comb]
    exact mem_combI cn cm (mem_SfI hb hCn cn hE) (mem_SfI hb hCm cm hE) (mem_LCfI hb hC0 c0 l3I_mem hE)
      (mem_LCfI hb hCm cm l3I_mem hE) hok
  -- `Rsum`
  have hR : Rsum L n m ∈ RsI3 n m := by
    rw [Rsum_comb]
    have r0 : L * R1 0 + R3 0 ∈ add (mul l3I (ER1x 0)) (ER3x 0) := by
      have a := ER1x_mem (k := 0) (by norm_num); have b := ER3x_mem (k := 0) (by norm_num)
      rw [cc_zero] at a b; exact mem_add (mem_mul l3I_mem a) b
    exact mem_combI cn cm (mem_neg (ER2x_mem hn)) (mem_neg (ER2x_mem hm)) r0
      (mem_add (mem_mul l3I_mem (ER1x_mem hm)) (ER3x_mem hm)) hok
  -- `Gsum`
  have hterm : ∀ j, Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j)) ∈ GtI3 n m j := by
    intro j
    have hbj := bq_pos j
    have e := bq_cast j
    have hc := mem_combI (L := L) (n := n) (m := m) (S := SA (bj j)) (Lc := LB (bj j)) (C := C3)
      (SI := fun k => SAI (bq j) (C3 k)) (LcI := fun k => LBI (bq j) (C3 k)) cn cm
      (by rw [← e]; exact mem_SAI hbj hCn cn) (by rw [← e]; exact mem_SAI hbj hCm cm)
      (by rw [← e]; exact mem_LBI hbj hC0 c0) (by rw [← e]; exact mem_LBI hbj hCm cm) hok
    exact mem_mul (exp_bj3_mem j) hc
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
  have hG : Gsum L n m ∈ GI3 n m := by
    refine mem_of_abs_sub (mem_sumI 40 hterm 20) (E := Kc L n m * Real.exp (-(5 / 2 * L)) *
      Real.exp (-(2 * L)) ^ 20 / (1 - Real.exp (-(2 * L)))) hGt ?_
    rw [exp_two_log3]; push_cast
    have h5 := exp_five_half_log3_le
    have h50 : 0 ≤ Real.exp (-(5 / 2 * L)) := (Real.exp_pos _).le
    have hq : (0 : ℝ) ≤ (1 / 9) ^ 20 := by positivity
    have : Kc L n m * Real.exp (-(5 / 2 * L)) ≤ 2 * (1 / 9) :=
      mul_le_mul hK h5 h50 (by norm_num)
    rw [show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num]
    have := mul_le_mul_of_nonneg_right this hq
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  -- assemble
  have hB : Bclosed3 n m ∈ BclI3 n m := by
    rw [Bclosed3_split]
    have := mem_add (mem_add (mem_add (mem_add (mem_add hpole (mem_neg hpr)) hcst) (mem_neg hIk)) hR) hG
    push_cast at this
    convert this using 1 <;> first | rfl | ring
  have h4 : 4 / L ∈ divI (singleton 4) l3I := by
    have := mem_divI (mem_singleton (4 : ℚ)) l3I_mem hl3; push_cast at this; exact this
  exact mem_mul h4 hB

end ConnesCvS.EntryBoxX3
