import LeanClassics.RobinFiveFree
import LeanClassics.MertensThirdTheta

/-!
# Robin's inequality for 5-free `n` from a Dusart-type bound on `θ` (explicit-PNT project, rung E1)

`RobinFiveFree` proves CLMS Theorem 5 under Rosser–Schoenfeld (`RSMertensThirdFrom 200`). Here the analytic input is
replaced by the explicit prime-counting bound

  `ThetaDusart 3 2000`: `|θ(x) − x| ≤ 3x/log² x` for every `x ≥ 2000`

(true; on [2000, 10⁷] the largest value of `|θ(x) − x| log² x / x` is about 2.29, and Dusart 2018 proves 0.2 from
3594641 on). `MertensThirdTheta.mertensProd_le` turns it into `∏_{p ≤ z} (1 − 1/p)⁻¹ ≤ e^γ log z · e^{0.0351}` for
`z ≥ 2000`, which beats the needed `1/0.96439`. The middle range `73 < P(n) < 2000` is a kernel walk
(`midWalk_all`): `∏_{p ≤ y} (1 + 1/p + … + 1/p⁴) < 1.78095 · log y` at every prime `73 < y < 2000`.

* `robinIneq_of_fiveFree_of_theta`: `ThetaDusart 3 2000` ⇒ every 5-free `n > 5040` satisfies Robin's inequality.
-/

open Real Finset LeanClassics.Robin LeanClassics.RobinFiveFree LeanClassics.RobinPrimorialUncond
open ArithmeticFunction (sigma)

noncomputable section

namespace LeanClassics.RobinFiveFreeTheta

/-! ### The middle range: a rounded walk over `n < 2000` -/

/-- `∏_{p < n} f5 p`. -/
def PR (n : ℕ) : ℝ := ∏ p ∈ (range n).filter Nat.Prime, f5 p

lemma PR_succ (n : ℕ) : PR (n + 1) = PR n * (if n.Prime then f5 n else 1) := by
  unfold PR
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [prod_insert (by simp), mul_comm]
  · rw [mul_one]

lemma PR_nonneg (n : ℕ) : 0 ≤ PR n := prod_nonneg fun p _ => (zero_le_one.trans (one_le_f5 p))

/-- One step of the walk. -/
def mstep (n : ℕ) (r : ℚ) : ℚ := if RobinMertensThird.PT n then up (r * f5Q n) else r

/-- The check at `n`: at a prime `n > 73`, the new bound is `< 1.78095 · log n`. -/
def mok (n : ℕ) (r : ℚ) : Bool :=
  !(decide (RobinMertensThird.PT n) && decide (73 < n)) || decide (mstep n r < 178095 / 100000 * (lg n).lo)

/-- `f` steps from `n` with bound `r`, ending `≤ R`. -/
def mwalk : ℕ → ℕ → ℚ → ℚ → Bool
  | 0, _, r, R => decide (r ≤ R)
  | f + 1, n, r, R => mok n r && mwalk f (n + 1) (mstep n r) R

lemma f5Q_cast (p : ℕ) : (f5Q p : ℝ) = f5 p := by simp [f5Q, f5]

lemma f5Q_nonneg (p : ℕ) : 0 ≤ f5Q p := by
  unfold f5Q; exact sum_nonneg fun i _ => by positivity

theorem mwalk_sound : ∀ (f n : ℕ) (r R : ℚ), n + f ≤ 2116 → PR n ≤ r → mwalk f n r R = true →
    PR (n + f) ≤ R ∧ ∀ p, n ≤ p → p < n + f → p.Prime → 73 < p →
      PR (p + 1) < exp eulerMascheroniConstant * log p := by
  intro f
  induction f with
  | zero =>
    intro n r R _ hr h
    simp only [mwalk, decide_eq_true_eq] at h
    refine ⟨by simpa using hr.trans (by exact_mod_cast h), fun p h1 h2 => by omega⟩
  | succ f ih =>
    intro n r R hn hr h
    simp only [mwalk, Bool.and_eq_true] at h
    obtain ⟨hok, hw⟩ := h
    have hn' : n < 2116 := by omega
    -- the new bound
    have hstep : PR (n + 1) ≤ (mstep n r : ℝ) := by
      rw [PR_succ]
      unfold mstep
      by_cases hp : n.Prime
      · have hpt : RobinMertensThird.PT n := (RobinMertensThird.PT_iff hn').mpr hp
        rw [if_pos hp, if_pos hpt]
        have h1 := le_up (r * f5Q n)
        push_cast at h1
        rw [f5Q_cast] at h1
        calc PR n * f5 n ≤ (r : ℝ) * f5 n := mul_le_mul_of_nonneg_right hr (zero_le_one.trans (one_le_f5 n))
          _ ≤ _ := h1
      · have hpt : ¬ RobinMertensThird.PT n := fun h => hp ((RobinMertensThird.PT_iff hn').mp h)
        rw [if_neg hp, if_neg hpt, mul_one]
        exact hr
    obtain ⟨hR, hall⟩ := ih (n + 1) (mstep n r) R (by omega) hstep hw
    refine ⟨by rwa [show n + (f + 1) = n + 1 + f by ring], fun p h1 h2 hp h73 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · -- the check at p = n
      have hpt : RobinMertensThird.PT n := (RobinMertensThird.PT_iff hn').mpr hp
      simp only [mok, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        decide_eq_true_eq] at hok
      rcases hok with (h | h) | h
      · exact absurd hpt h
      · exact absurd h73 h
      · have hc : ((mstep n r : ℚ) : ℝ) < 178095 / 100000 * ((lg n).lo : ℝ) := by
          have := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at this; exact this
        have hp0 : (0 : ℚ) < n := by exact_mod_cast hp.pos
        have hlg := lg_lo hp0
        push_cast at hlg
        have hg := LeanClassics.EulerGammaBounds.exp_eulerMascheroniConstant_gt
        have hl0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hp.one_lt.le)
        have : (178095 / 100000 : ℝ) * (lg n).lo ≤ exp eulerMascheroniConstant * log n := by nlinarith
        linarith
    · exact hall p (by omega) (by omega) hp h73

def mst : List ℚ := [1099511627776/1099511627776, 10524124383989/1099511627776, 11833034358298/1099511627776, 12563614845595/1099511627776, 13096419977691/1099511627776, 13525380941234/1099511627776, 13872531323797/1099511627776, 14157219354952/1099511627776, 14392994983232/1099511627776]

theorem midChunk0 : mwalk 250 0 (mst.getD 0 0) (mst.getD 1 0) = true := by decide +kernel
theorem midChunk1 : mwalk 250 250 (mst.getD 1 0) (mst.getD 2 0) = true := by decide +kernel
theorem midChunk2 : mwalk 250 500 (mst.getD 2 0) (mst.getD 3 0) = true := by decide +kernel
theorem midChunk3 : mwalk 250 750 (mst.getD 3 0) (mst.getD 4 0) = true := by decide +kernel
theorem midChunk4 : mwalk 250 1000 (mst.getD 4 0) (mst.getD 5 0) = true := by decide +kernel
theorem midChunk5 : mwalk 250 1250 (mst.getD 5 0) (mst.getD 6 0) = true := by decide +kernel
theorem midChunk6 : mwalk 250 1500 (mst.getD 6 0) (mst.getD 7 0) = true := by decide +kernel
theorem midChunk7 : mwalk 250 1750 (mst.getD 7 0) (mst.getD 8 0) = true := by decide +kernel

lemma midChunks : ∀ k, k ≤ 8 → PR (250 * k) ≤ ((mst.getD k 0 : ℚ) : ℝ) ∧
    ∀ p, p < 250 * k → p.Prime → 73 < p → PR (p + 1) < exp eulerMascheroniConstant * log p := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, fun p hp => by omega⟩
    have : PR 0 = 1 := by simp [PR]
    rw [this]; norm_num [mst]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hc : mwalk 250 (250 * k) (mst.getD k 0) (mst.getD (k + 1) 0) = true := by
      have hk7 : k < 8 := by omega
      interval_cases k
      · exact midChunk0
      · exact midChunk1
      · exact midChunk2
      · exact midChunk3
      · exact midChunk4
      · exact midChunk5
      · exact midChunk6
      · exact midChunk7
    obtain ⟨hR, hall⟩ := mwalk_sound 250 (250 * k) _ _ (by omega) h0 hc
    refine ⟨by rwa [show 250 * (k + 1) = 250 * k + 250 by ring], fun p hp hpr h73 => ?_⟩
    rcases Nat.lt_or_ge p (250 * k) with h | h
    · exact h1 p h hpr h73
    · exact hall p h (by omega) hpr h73

lemma S_eq_range (y : ℕ) : S (y : ℝ) = (range (y + 1)).filter Nat.Prime := by
  ext p; simp [mem_S]

/-- **The middle range**: `∏_{p ≤ y} f5 p < e^γ log y` at every prime `73 < y < 2000`. -/
theorem prod_f5_lt_mid {y : ℕ} (hy : y.Prime) (h73 : 73 < y) (h2000 : y < 2000) :
    ∏ p ∈ S (y : ℝ), f5 p < exp eulerMascheroniConstant * log y := by
  rw [S_eq_range]
  exact (midChunks 8 le_rfl).2 y (by omega) hy h73

theorem robinIneq_of_mid2 {n y : ℕ} (h5 : FiveFree n) (hy : y.Prime) (hy1 : 73 < y) (hy2 : y < 2000)
    (hP : ∀ p ∈ n.primeFactors, p ≤ y) (hyn : (y : ℝ) ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at hyn; have : (0 : ℝ) < y := by exact_mod_cast hy.pos
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h1 := sigma_div_le_prod_f5 hn0 h5
  have h2 := prod_f5_le_of_le (n := n) (y := (y : ℝ)) (fun p hp => by exact_mod_cast hP p hp)
  have h3 := prod_f5_lt_mid hy hy1 hy2
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy.pos
  have hlog : log (y : ℝ) ≤ log (log n) := log_le_log hyr hyn
  have hg := exp_pos eulerMascheroniConstant
  have h4 : (sigma 1 n : ℝ) / n < exp eulerMascheroniConstant * log (log n) := by
    calc (sigma 1 n : ℝ) / n ≤ _ := h1.trans h2
      _ < _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hg.le
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

/-! ### The upper range `P(n) ≥ 2000` from `ThetaDusart 3 2000` -/

lemma log_2000_ge : (76 / 10 : ℝ) ≤ log 2000 := by
  have : log (2000 : ℝ) = 4 * log 2 + 3 * log 5 := by
    rw [show (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  rw [this]; linarith [log_two_gt_d9, log_five_gt_d9]

theorem robinIneq_of_large_log2 (hθ : MertensThirdTheta.ThetaDusart 3 2000) {n : ℕ} (h5 : FiveFree n)
    (hP : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ log n) (hz : 2000 ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hz; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set z := log (n : ℝ) with hzdef
  have h1 := sigma_div_le_prod_f5 hn0 h5
  have h2 := prod_f5_le_of_le hP
  rw [prod_f5_eq] at h2
  have hQ := prod_one_sub_pow_five_le (y := z) (by linarith)
  have hM := MertensThirdTheta.mertensProd_le hθ (by norm_num) hz
  set L := log z with hL
  have hL76 : 76 / 10 ≤ L := log_2000_ge.trans (log_le_log (by norm_num) hz)
  have hL0 : 0 < L := by linarith
  set ε := 3 * (1 / (2 * L ^ 2) + 4 / (3 * L ^ 3)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεb : ε ≤ 3509 / 100000 := by
    have a1 : 1 / (2 * L ^ 2) ≤ 1 / (2 * (76 / 10) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have a2 : 4 / (3 * L ^ 3) ≤ 4 / (3 * (76 / 10) ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by have := pow_le_pow_left₀ (by norm_num) hL76 3; linarith)
    have : ε ≤ 3 * (1 / (2 * (76 / 10) ^ 2) + 4 / (3 * (76 / 10) ^ 3)) := by rw [hε]; linarith
    refine this.trans ?_; norm_num
  have hexp : exp ε ≤ 1 / (1 - ε) := Real.exp_bound_div_one_sub_of_interval hε0 (by linarith)
  have hk : (96439 / 100000 : ℝ) * exp ε < 1 := by
    have h1e : 0 < 1 - ε := by linarith
    calc (96439 / 100000 : ℝ) * exp ε ≤ 96439 / 100000 * (1 / (1 - ε)) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ < 1 := by rw [mul_one_div, div_lt_one h1e]; linarith
  have hQ0 : 0 ≤ ∏ p ∈ S z, (1 - ((p : ℝ)⁻¹) ^ 5) := prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_S.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : ((p : ℝ)⁻¹) ^ 5 ≤ 1 := pow_le_one₀ (by positivity) this
    linarith
  have hM0 : 0 ≤ Gronwall.mertensProd z := (Nicolas.mertensProd_pos z).le
  have hg := exp_pos eulerMascheroniConstant
  set g := exp eulerMascheroniConstant
  have h3 : (∏ p ∈ S z, (1 - ((p : ℝ)⁻¹) ^ 5)) * Gronwall.mertensProd z ≤
      96439 / 100000 * (g * L * exp ε) := mul_le_mul hQ hM hM0 (by norm_num)
  have h4 : (sigma 1 n : ℝ) / n < g * L := by
    calc (sigma 1 n : ℝ) / n ≤ _ := h1.trans h2
      _ ≤ _ := h3
      _ = (g * L) * (96439 / 100000 * exp ε) := by ring
      _ < (g * L) * 1 := mul_lt_mul_of_pos_left hk (by positivity)
      _ = g * L := mul_one _
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

/-! ### Assembly -/

/-- **Robin's inequality for every 5-free `n > 5040`, from `|θ(x) − x| ≤ 3x/log² x` (`x ≥ 2000`)**. -/
theorem robinIneq_of_fiveFree_of_theta (hθ : MertensThirdTheta.ThetaDusart 3 2000) :
    ∀ n : ℕ, FiveFree n → 5040 < n → RobinIneq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro h5 hn
  rcases Nat.lt_or_ge n 5760 with hsmall | hbig
  · exact RobinFinite.robinIneq_of_le_5759 hn (by omega)
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set q := n.primeFactors.max' hne with hq
  have hqmem : q ∈ n.primeFactors := max'_mem _ _
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hmax : ∀ p ∈ n.primeFactors, p ≤ q := fun p hp => le_max' _ _ hp
  rcases lt_or_ge (log (n : ℝ)) q with hlog | hlog
  · exact robinIneq_of_large_prime h5 hn hqp (Nat.dvd_of_mem_primeFactors hqmem) hlog
      fun m hm hm' h5m => IH m hm h5m hm'
  rcases Nat.lt_or_ge 73 q with h73 | h73
  · rcases Nat.lt_or_ge q 2000 with h2000 | h2000
    · exact robinIneq_of_mid2 h5 hqp h73 h2000 hmax hlog
    · have hz : (2000 : ℝ) ≤ log n := le_trans (by exact_mod_cast h2000) hlog
      exact robinIneq_of_large_log2 hθ h5 (fun p hp => le_trans (by exact_mod_cast hmax p hp) hlog) hz
  · exact robinIneq_of_small_primes h5 hbig fun p hp => (hmax p hp).trans h73

end LeanClassics.RobinFiveFreeTheta
