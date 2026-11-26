import LeanClassics.RobinSF7Defs
import LeanClassics.RobinSevenFree

/-!
# Soundness of the f7 witness walk (7-free Robin rung S2)

`PR7 n = ∏_{p < n} f7 p`. `wwalk_sound`: if `PR7 n ≤ R / 2^40` then `PR7 (n+f) ≤ wwalk f n R X / 2^40` for every
stream `X`. `chunk_good`: kernel pieces plus one log check extend `Good` (the bound, and `PR7 (p+1) < e^γ log p` at
every prime `p` met so far from 670 on). The chain itself is generated (`scripts/robin_walk_sf7/`).
-/

open Real Finset LeanClassics.Robin LeanClassics.RobinFiveFree LeanClassics.RobinPrimorialUncond
  LeanClassics.RobinSevenFree

noncomputable section

namespace LeanClassics.RobinSF7

/-- `∏_{p < n} f7 p`. -/
def PR7 (n : ℕ) : ℝ := ∏ p ∈ (range n).filter Nat.Prime, f7 p

lemma PR7_succ (n : ℕ) : PR7 (n + 1) = PR7 n * (if n.Prime then f7 n else 1) := by
  unfold PR7
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [prod_insert (by simp), mul_comm]
  · rw [mul_one]

lemma PR7_nonneg (n : ℕ) : 0 ≤ PR7 n := prod_nonneg fun p _ => (zero_le_one.trans (one_le_f7 p))

lemma PR7_two : PR7 2 = 1 := by
  have h : (range 2).filter Nat.Prime = ∅ := by decide
  simp [PR7, h]

lemma two_le_of_mem_small {d : ℕ} (hd : d ∈ small) : 2 ≤ d := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

lemma not_prime_of_dvd {n d : ℕ} (h2 : 2 ≤ d) (hdn : d < n) (hd : d ∣ n) : ¬ n.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

lemma not_prime_of_hasSmall {n : ℕ} (h : hasSmall n = true) : ¬ n.Prime := by
  unfold hasSmall at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, h⟩ := h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  exact not_prime_of_dvd (two_le_of_mem_small hd) h.2 (Nat.dvd_of_mod_eq_zero h.1)

lemma not_prime_of_valid {n w : ℕ} (h : valid n w = true) : ¬ n.Prime := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  exact not_prime_of_dvd h.1.1 h.1.2 (Nat.dvd_of_mod_eq_zero h.2)

lemma f7_eq_frac {n : ℕ} (hn : 1 ≤ n) :
    f7 n = ((n ^ 6 + n ^ 5 + n ^ 4 + n ^ 3 + n ^ 2 + n + 1 : ℕ) : ℝ) / ((n ^ 6 : ℕ) : ℝ) := by
  have h0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold f7
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  field_simp
  ring

/-- The rounded step bounds the exact one. -/
lemma mul_f7_le_incl {n R : ℕ} (hn : 1 ≤ n) : (R : ℝ) / 2 ^ 40 * f7 n ≤ (incl n R : ℝ) / 2 ^ 40 := by
  have hb1 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ hn
  set F := n ^ 6 + n ^ 5 + n ^ 4 + n ^ 3 + n ^ 2 + n + 1 with hF
  have hnat : R * F ≤ n ^ 6 * incl n R := by
    unfold incl
    rw [← hF]
    have h1 := Nat.div_add_mod (R * F + (n ^ 6 - 1)) (n ^ 6)
    have h2 := Nat.mod_lt (R * F + (n ^ 6 - 1)) (show 0 < n ^ 6 by omega)
    omega
  have hreal : (R : ℝ) * (F : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) * incl n R := by exact_mod_cast hnat
  have hbr : (0 : ℝ) < ((n ^ 6 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n ^ 6 by omega)
  rw [f7_eq_frac hn, ← hF, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hreal (show (0 : ℝ) ≤ 2 ^ 40 by norm_num)
  linarith

lemma PR7_step_le {n : ℕ} {r : ℝ} (hr : PR7 n ≤ r) (hnp : ¬ n.Prime) : PR7 (n + 1) ≤ r := by
  rw [PR7_succ, if_neg hnp, mul_one]; exact hr

/-- **Soundness of the witness walk**, for every stream `X`. -/
theorem wwalk_sound : ∀ (f n R X : ℕ), 1 ≤ n → PR7 n ≤ (R : ℝ) / 2 ^ 40 →
    PR7 (n + f) ≤ (wwalk f n R X : ℝ) / 2 ^ 40 := by
  intro f
  induction f with
  | zero => intro n R X _ h; simpa [wwalk] using h
  | succ f ih =>
    intro n R X hn h
    rw [show n + (f + 1) = n + 1 + f by ring]
    simp only [wwalk]
    cases hs : hasSmall n
    · simp only [Bool.cond_false]
      apply ih _ _ _ (by omega)
      cases hv : valid n (X % 4096)
      · simp only [Bool.cond_false]
        rw [PR7_succ]
        have hstep : PR7 n * (if n.Prime then f7 n else 1) ≤ (R : ℝ) / 2 ^ 40 * f7 n := by
          split_ifs
          · exact mul_le_mul_of_nonneg_right h (zero_le_one.trans (one_le_f7 n))
          · rw [mul_one]
            have h1 := one_le_f7 n
            have h0 : (0 : ℝ) ≤ R / 2 ^ 40 := by positivity
            nlinarith
        exact hstep.trans (mul_f7_le_incl hn)
      · simp only [Bool.cond_true]
        exact PR7_step_le h (not_prime_of_valid hv)
    · simp only [Bool.cond_true]
      exact ih _ _ _ (by omega) (PR7_step_le h (not_prime_of_hasSmall hs))

lemma PR7_mono {m n : ℕ} (h : m ≤ n) : PR7 m ≤ PR7 n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [PR7_succ]
    refine ih.trans ?_
    split_ifs
    · have := one_le_f7 ‹_›
      nlinarith [PR7_nonneg ‹_›]
    · rw [mul_one]

/-- The walk invariant at `s` with numerator `R`. -/
def Good (s R : ℕ) : Prop :=
  PR7 s ≤ (R : ℝ) / 2 ^ 40 ∧
    ∀ p, 670 ≤ p → p < s → p.Prime → PR7 (p + 1) < exp eulerMascheroniConstant * log p

/-- The per-chunk log check: `R' / 2^40 < 1.78095 · log s` (via the interval lower bound). -/
def logok (s R' : ℕ) : Bool := decide ((R' : ℚ) / 2 ^ 40 < 178095 / 100000 * (lg s).lo)

/-- A walk piece: the bound at `s` gives the bound at `e`. -/
def Bd (s e R R' : ℕ) : Prop := PR7 s ≤ (R : ℝ) / 2 ^ 40 → PR7 e ≤ (R' : ℝ) / 2 ^ 40

theorem bd_of_walk {f a e R R' X : ℕ} (ha : 1 ≤ a) (he : a + f = e) (hw : Nat.beq (wwalk f a R X) R' = true) :
    Bd a e R R' := fun h => by
  have hw' : wwalk f a R X = R' := Nat.eq_of_beq_eq_true hw
  rw [← he, ← hw']; exact wwalk_sound f a R X ha h

theorem bd_trans {a b c R1 R2 R3 : ℕ} (h1 : Bd a b R1 R2) (h2 : Bd b c R2 R3) : Bd a c R1 R3 :=
  fun h => h2 (h1 h)

/-- **One chunk**: a composed walk `[s, e)` and one log check at `s` extend `Good`. -/
theorem chunk_good {s e R R' : ℕ} (hs : 2 ≤ s) (hse : s ≤ e) (hb : Bd s e R R')
    (hl : logok s R' = true) (hP : Good s R) : Good e R' := by
  have hend : PR7 e ≤ (R' : ℝ) / 2 ^ 40 := hb hP.1
  refine ⟨hend, fun p h1 h2 hp => ?_⟩
  rcases Nat.lt_or_ge p s with h | h
  · exact hP.2 p h1 h hp
  have hpe : PR7 (p + 1) ≤ (R' : ℝ) / 2 ^ 40 := (PR7_mono (by omega)).trans hend
  have hc : ((R' : ℚ) / 2 ^ 40 : ℝ) < 178095 / 100000 * ((lg s).lo : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hl); push_cast at this; exact this
  have hs0 : (0 : ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlg := lg_lo hs0
  push_cast at hlg hc
  have hg := LeanClassics.EulerGammaBounds.exp_eulerMascheroniConstant_gt
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hl0 : 0 ≤ log (s : ℝ) := log_nonneg hsr
  have hsp : log (s : ℝ) ≤ log p := log_le_log (by linarith) (by exact_mod_cast h)
  have hgp := exp_pos eulerMascheroniConstant
  have : (178095 / 100000 : ℝ) * (lg s).lo ≤ exp eulerMascheroniConstant * log p := by nlinarith
  linarith

/-- The empty product at `2`: `PR7 2 ≤ 2^40 / 2^40`. -/
lemma start2 : PR7 2 ≤ ((2 ^ 40 : ℕ) : ℝ) / 2 ^ 40 := by
  rw [PR7_two]; norm_num

/-- `Good` at the start `670` holds vacuously in its second part. -/
theorem good_670 {R : ℕ} (h : PR7 670 ≤ (R : ℝ) / 2 ^ 40) : Good 670 R :=
  ⟨h, fun p h1 h2 _ => by omega⟩

end LeanClassics.RobinSF7
