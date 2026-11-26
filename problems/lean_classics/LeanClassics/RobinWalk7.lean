import LeanClassics.RobinWalk7Defs
import LeanClassics.RobinFiveFreeTheta

/-!
# Soundness of the E2' witness walk

`wwalk_sound`: if `∏_{p < n} f5 p ≤ R / 2^40` then `∏_{p < n+f} f5 p ≤ wwalk f n R X / 2^40`, for every stream `X`.
`chunk_good`: kernel-checked pieces (composed with `bd_trans`) plus one log check extend `Good` (the bound, and `∏_{p ≤ q} f5 p < e^γ log q`
at every prime `q` met so far, from 2000 on).
-/

open Real Finset LeanClassics.Robin LeanClassics.RobinFiveFree LeanClassics.RobinPrimorialUncond
  LeanClassics.RobinFiveFreeTheta

noncomputable section

namespace LeanClassics.RobinWalk7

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

lemma f5_eq {n : ℕ} (hn : 1 ≤ n) :
    f5 n = ((n ^ 4 + n ^ 3 + n ^ 2 + n + 1 : ℕ) : ℝ) / ((n ^ 4 : ℕ) : ℝ) := by
  have h0 : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                              linarith
  unfold f5
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  field_simp
  ring

/-- The rounded step bounds the exact one. -/
lemma mul_f5_le_incl {n R : ℕ} (hn : 1 ≤ n) : (R : ℝ) / 2 ^ 40 * f5 n ≤ (incl n R : ℝ) / 2 ^ 40 := by
  have hb1 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have hnat : R * (n ^ 4 + n ^ 3 + n ^ 2 + n + 1) ≤ n ^ 4 * incl n R := by
    unfold incl
    have h1 := Nat.div_add_mod (R * (n ^ 4 + n ^ 3 + n ^ 2 + n + 1) + (n ^ 4 - 1)) (n ^ 4)
    have h2 := Nat.mod_lt (R * (n ^ 4 + n ^ 3 + n ^ 2 + n + 1) + (n ^ 4 - 1)) (show 0 < n ^ 4 by omega)
    omega
  have hreal : (R : ℝ) * ((n : ℝ) ^ 4 + n ^ 3 + n ^ 2 + n + 1) ≤ (n : ℝ) ^ 4 * incl n R := by
    exact_mod_cast hnat
  have hbr : (0 : ℝ) < (n : ℝ) ^ 4 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                         positivity
  rw [f5_eq hn, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have := mul_le_mul_of_nonneg_right hreal (show (0 : ℝ) ≤ 2 ^ 40 by norm_num)
  linarith

lemma le_incl {n R : ℕ} (hn : 1 ≤ n) : (R : ℝ) / 2 ^ 40 ≤ (incl n R : ℝ) / 2 ^ 40 := by
  have h := mul_f5_le_incl (R := R) hn
  have h1 := one_le_f5 n
  have h0 : (0 : ℝ) ≤ R / 2 ^ 40 := by positivity
  nlinarith

lemma PR_step_le {n : ℕ} {r : ℝ} (hr : PR n ≤ r) (hnp : ¬ n.Prime) : PR (n + 1) ≤ r := by
  rw [PR_succ, if_neg hnp, mul_one]; exact hr

/-- **Soundness of the witness walk**, for every stream `X`. -/
theorem wwalk_sound : ∀ (f n R X : ℕ), 1 ≤ n → PR n ≤ (R : ℝ) / 2 ^ 40 →
    PR (n + f) ≤ (wwalk f n R X : ℝ) / 2 ^ 40 := by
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
        rw [PR_succ]
        have hstep : PR n * (if n.Prime then f5 n else 1) ≤ (R : ℝ) / 2 ^ 40 * f5 n := by
          split_ifs
          · exact mul_le_mul_of_nonneg_right h (zero_le_one.trans (one_le_f5 n))
          · rw [mul_one]
            have h1 := one_le_f5 n
            have h0 : (0 : ℝ) ≤ R / 2 ^ 40 := by positivity
            nlinarith
        exact hstep.trans (mul_f5_le_incl hn)
      · simp only [Bool.cond_true]
        exact PR_step_le h (not_prime_of_valid hv)
    · simp only [Bool.cond_true]
      exact ih _ _ _ (by omega) (PR_step_le h (not_prime_of_hasSmall hs))

lemma PR_mono {m n : ℕ} (h : m ≤ n) : PR m ≤ PR n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [PR_succ]
    refine ih.trans ?_
    split_ifs
    · have := one_le_f5 ‹_›
      nlinarith [PR_nonneg ‹_›]
    · rw [mul_one]

/-- The walk invariant at `s` with numerator `R`. -/
def Good (s R : ℕ) : Prop :=
  PR s ≤ (R : ℝ) / 2 ^ 40 ∧
    ∀ p, 2000 ≤ p → p < s → p.Prime → PR (p + 1) < exp eulerMascheroniConstant * log p

/-- The per-chunk log check: `R' / 2^40 < 1.78095 · log s` (via the interval lower bound). -/
def logok (s R' : ℕ) : Bool := decide ((R' : ℚ) / 2 ^ 40 < 178095 / 100000 * (lg s).lo)

/-- A walk piece: the bound at `s` gives the bound at `e`. -/
def Bd (s e R R' : ℕ) : Prop := PR s ≤ (R : ℝ) / 2 ^ 40 → PR e ≤ (R' : ℝ) / 2 ^ 40

theorem bd_of_walk {f a e R R' X : ℕ} (ha : 1 ≤ a) (he : a + f = e) (hw : Nat.beq (wwalk f a R X) R' = true) :
    Bd a e R R' := fun h => by
  have hw' : wwalk f a R X = R' := Nat.eq_of_beq_eq_true hw
  rw [← he, ← hw']; exact wwalk_sound f a R X ha h

theorem bd_trans {a b c R1 R2 R3 : ℕ} (h1 : Bd a b R1 R2) (h2 : Bd b c R2 R3) : Bd a c R1 R3 :=
  fun h => h2 (h1 h)

/-- **One chunk**: a composed walk `[s, e)` and one log check at `s` extend `Good`. -/
theorem chunk_good {s e R R' : ℕ} (hs : 2 ≤ s) (hse : s ≤ e) (hb : Bd s e R R')
    (hl : logok s R' = true) (hP : Good s R) : Good e R' := by
  have hend : PR e ≤ (R' : ℝ) / 2 ^ 40 := hb hP.1
  refine ⟨hend, fun p h1 h2 hp => ?_⟩
  rcases Nat.lt_or_ge p s with h | h
  · exact hP.2 p h1 h hp
  have hpe : PR (p + 1) ≤ (R' : ℝ) / 2 ^ 40 := (PR_mono (by omega)).trans hend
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

/-- The start: `Good 2000` from the existing walk to 2000 (`mst[8]` has denominator `2^40`). -/
theorem good_2000 : Good 2000 14392994983232 := by
  refine ⟨?_, fun p h1 h2 => by omega⟩
  have h := (midChunks 8 le_rfl).1
  have e : ((mst.getD 8 0 : ℚ) : ℝ) = ((14392994983232 : ℕ) : ℝ) / 2 ^ 40 := by
    norm_num [mst]
  rw [e] at h; exact h

end LeanClassics.RobinWalk7
