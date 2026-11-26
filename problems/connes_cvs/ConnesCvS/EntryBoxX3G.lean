import ConnesCvS.EntryBoxX3

/-!
# Lean rung XL-3, part 1: the x = 3 entry enclosure with the frequency tables as parameters

`EntryBoxX3.bre3_mem` encloses `4/log 3 · Bclosed3 n m` for `n, m ≤ 20`, reading `R_1, R_2, R_3` at `c_k` and the prime
angles' `sin`, `cos` from the fixed `k ≤ 20` tables of `EntryFreqX3Tab`. Here the five tables are arguments
(`ER1 ER2 ER3 ES EC : ℕ → IntervalRat`), and the theorem asks only that they enclose the true values at the three indices
it reads (`TabOK … 0`, `TabOK … n`, `TabOK … m`). The proof is `bre3_mem`'s, verbatim, with the table lemmas replaced by
those hypotheses. Rung XL-3 feeds it tables to `k = 100` (* `TabOK`: the five memberships at one index `k`.
* **`bre3G_mem`**: `4/log 3 · Bclosed3 n m ∈ BreIG … n m`, any `n, m`, from `TabOK` at `0, n, m` and `sideOK3 n m`.
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryBoxX3G

open EntrySeries EntryInterval EntryConst EntryClosed EntryClosedX3 SineForm EntryFreq EntryFreqX3 EntryFreqX3Vals
open EntryBox WeilBilinear EntryBoxX3

variable (ER1 ER2 ER3 ES EC : ℕ → IntervalRat)

/-- The five tables enclose the true values at index `k`. -/
def TabOK (k : ℕ) : Prop :=
  R1 (cc (Real.log 3) k) ∈ ER1 k ∧ R2 (cc (Real.log 3) k) ∈ ER2 k ∧ R3 (cc (Real.log 3) k) ∈ ER3 k ∧
    Real.sin (cc (Real.log 3) k * Real.log 2) ∈ ES k ∧ Real.cos (cc (Real.log 3) k * Real.log 2) ∈ EC k

def RsIG (n m : ℕ) : IntervalRat :=
  combI n m C3 (fun k => neg (ER2 k)) (fun k => add (mul l3I (ER1 k)) (ER3 k))

def PrIG (n m : ℕ) : IntervalRat :=
  mul (scale (1 / 2) (mul sqrt2I l2I)) (combI n m C3 ES (fun k => mul (sub l3I l2I) (EC k)))

/-- `Bclosed3 n m`, tables as parameters. -/
def BclIG (n m : ℕ) : IntervalRat :=
  add (add (add (add (add (poleI3 n m) (neg (PrIG ES EC n m))) (mul (neg (add EG logpiI)) (k0I3 n m)))
    (neg (IkI3 n m))) (RsIG ER1 ER2 ER3 n m)) (GI3 n m)

/-- `4/log 3 · Bclosed3 n m`, tables as parameters. -/
def BreIG (n m : ℕ) : IntervalRat := mul (divI (singleton 4) l3I) (BclIG ER1 ER2 ER3 ES EC n m)

variable {ER1 ER2 ER3 ES EC}

/-- **Every x = 3 entry in its interval**, any `n, m`, from tables that are right at `0`, `n`, `m`. -/
theorem bre3G_mem {n m : ℕ} (h0 : TabOK ER1 ER2 ER3 ES EC 0) (hn : TabOK ER1 ER2 ER3 ES EC n)
    (hm : TabOK ER1 ER2 ER3 ES EC m) (h : sideOK3 n m = true) :
    4 / Real.log 3 * Bclosed3 n m ∈ BreIG ER1 ER2 ER3 ES EC n m := by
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
      (fun c => (L - Real.log 2) * Real.cos (c * Real.log 2)) / 2) ∈ PrIG ES EC n m := by
    have hz0 : (L - Real.log 2) * Real.cos (0 * Real.log 2) ∈ mul (sub l3I l2I) (EC 0) := by
      have := mem_mul (mem_sub l3I_mem l2I_mem) h0.2.2.2.2; rwa [cc_zero] at this
    have hc := mem_combI (L := L) (n := n) (m := m) (S := fun c => Real.sin (c * Real.log 2))
      (Lc := fun c => (L - Real.log 2) * Real.cos (c * Real.log 2)) (C := C3) (SI := ES)
      (LcI := fun k => mul (sub l3I l2I) (EC k)) cn cm hn.2.2.2.1 hm.2.2.2.1 hz0
      (mem_mul (mem_sub l3I_mem l2I_mem) hm.2.2.2.2) hok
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
  have hR : Rsum L n m ∈ RsIG ER1 ER2 ER3 n m := by
    rw [Rsum_comb]
    have r0 : L * R1 0 + R3 0 ∈ add (mul l3I (ER1 0)) (ER3 0) := by
      have a := h0.1; have b := h0.2.2.1
      rw [cc_zero] at a b; exact mem_add (mem_mul l3I_mem a) b
    exact mem_combI cn cm (mem_neg hn.2.1) (mem_neg hm.2.1) r0
      (mem_add (mem_mul l3I_mem hm.1) hm.2.2.1) hok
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
  have hB : Bclosed3 n m ∈ BclIG ER1 ER2 ER3 ES EC n m := by
    rw [Bclosed3_split]
    have := mem_add (mem_add (mem_add (mem_add (mem_add hpole (mem_neg hpr)) hcst) (mem_neg hIk)) hR) hG
    push_cast at this
    convert this using 1 <;> first | rfl | ring
  have h4 : 4 / L ∈ divI (singleton 4) l3I := by
    have := mem_divI (mem_singleton (4 : ℚ)) l3I_mem hl3; push_cast at this; exact this
  exact mem_mul h4 hB

end ConnesCvS.EntryBoxX3G
