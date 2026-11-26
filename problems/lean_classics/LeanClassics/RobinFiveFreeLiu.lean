import LeanClassics.RobinWalk7Chain
import LeanClassics.ThetaBudgetQ

/-!
# 5-free Robin from Liu's half-plane and the two zero certificates (explicit-PNT rungs E2' + E1')

`RobinFiveFreeTheta` proved Robin's inequality for every 5-free `n > 5040` from `ThetaDusart 3 2000`, with a kernel
walk for `73 < P(n) < 2000`. Here the walk runs to `10 400 000` (`RobinWalk7.good_end`), so the θ input is needed
only from `e^{16.12} ≈ 1.002·10⁷` on, where `ThetaBudgetQ.thetaDusart_Q` gives `|θ(x) − x| ≤ 16.2 x / log² x`.

* `prod_f5_lt_upto`: `∏_{p ≤ y} (1 + 1/p + … + 1/p⁴) < e^γ log y` at every prime `73 < y < 10 400 000`.
* `robinIneq_of_fiveFree_of_thetaQ`: `ThetaDusart 16.2 e^{16.12}` ⇒ Robin for every 5-free `n > 5040`.
* `robinIneq_of_fiveFree_liu`: the same from `LiuHalfPlane`, `RHUpTo 12800` and `CertLowTable` (Prop hypotheses).
-/

open Real Finset LeanClassics.Robin LeanClassics.RobinFiveFree LeanClassics.RobinPrimorialUncond
  LeanClassics.RobinFiveFreeTheta
open ArithmeticFunction (sigma)

noncomputable section

namespace LeanClassics.RobinFiveFreeLiu

set_option leancert.trust "kernel"

/-- **The extended middle range**: `∏_{p ≤ y} f5 p < e^γ log y` at every prime `73 < y < 10 400 000`. -/
theorem prod_f5_lt_upto {y : ℕ} (hy : y.Prime) (h73 : 73 < y) (hY : y < 10400000) :
    ∏ p ∈ S (y : ℝ), f5 p < exp eulerMascheroniConstant * log y := by
  rcases Nat.lt_or_ge y 2000 with h | h
  · exact prod_f5_lt_mid hy h73 h
  · rw [S_eq_range]
    exact RobinWalk7.good_end.2 y h hY hy

theorem robinIneq_of_mid7 {n y : ℕ} (h5 : FiveFree n) (hy : y.Prime) (hy1 : 73 < y) (hy2 : y < 10400000)
    (hP : ∀ p ∈ n.primeFactors, p ≤ y) (hyn : (y : ℝ) ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at hyn; have : (0 : ℝ) < y := by exact_mod_cast hy.pos
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h1 := sigma_div_le_prod_f5 hn0 h5
  have h2 := prod_f5_le_of_le (n := n) (y := (y : ℝ)) (fun p hp => by exact_mod_cast hP p hp)
  have h3 := prod_f5_lt_upto hy hy1 hy2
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

lemma exp_1612_le : exp (1612 / 100 : ℝ) ≤ 10400000 := by leancert

lemma log_104_ge : (1615 / 100 : ℝ) ≤ log 10400000 := by leancert

/-- `0.96439 · e^ε < 1` for `0 ≤ ε ≤ 0.03619` (LeanCert, kernel). -/
lemma exp_small_lt : ∀ e ∈ Set.Icc (0 : ℝ) (3619 / 100000), 96439 / 100000 * exp e < 1 := by
  certify_bound 20 (trust := kernel)

theorem robinIneq_of_large_logQ (hθ : MertensThirdTheta.ThetaDusart (162 / 10) (exp (1612 / 100))) {n : ℕ}
    (h5 : FiveFree n) (hP : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ log n) (hz : 10400000 ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hz; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set z := log (n : ℝ) with hzdef
  have h1 := sigma_div_le_prod_f5 hn0 h5
  have h2 := prod_f5_le_of_le hP
  rw [prod_f5_eq] at h2
  have hQ := prod_one_sub_pow_five_le (y := z) (by linarith)
  have hY2 : (2 : ℝ) ≤ exp (1612 / 100) := by linarith [add_one_le_exp (1612 / 100 : ℝ)]
  have hM := MertensThirdTheta.mertensProd_le hθ hY2 (exp_1612_le.trans hz)
  set L := log z with hL
  have hL0' : (1615 / 100 : ℝ) ≤ L := log_104_ge.trans (log_le_log (by norm_num) hz)
  have hL0 : 0 < L := by linarith
  set ε := 162 / 10 * (1 / (2 * L ^ 2) + 4 / (3 * L ^ 3)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεb : ε ≤ 3619 / 100000 := by
    have a1 : 1 / (2 * L ^ 2) ≤ 1 / (2 * (1615 / 100) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have a2 : 4 / (3 * L ^ 3) ≤ 4 / (3 * (1615 / 100) ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by have := pow_le_pow_left₀ (by norm_num) hL0' 3; linarith)
    have : ε ≤ 162 / 10 * (1 / (2 * (1615 / 100) ^ 2) + 4 / (3 * (1615 / 100) ^ 3)) := by
      rw [hε]; nlinarith
    refine this.trans ?_; norm_num
  have hk : (96439 / 100000 : ℝ) * exp ε < 1 := exp_small_lt ε ⟨hε0, hεb⟩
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

/-- **Robin's inequality for every 5-free `n > 5040`, from `|θ(x) − x| ≤ 16.2 x/log² x` (`x ≥ e^{16.12}`)**. -/
theorem robinIneq_of_fiveFree_of_thetaQ (hθ : MertensThirdTheta.ThetaDusart (162 / 10) (exp (1612 / 100))) :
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
  · rcases Nat.lt_or_ge q 10400000 with hY | hY
    · exact robinIneq_of_mid7 h5 hqp h73 hY hmax hlog
    · have hz : (10400000 : ℝ) ≤ log n := le_trans (by exact_mod_cast hY) hlog
      exact robinIneq_of_large_logQ hθ h5 (fun p hp => le_trans (by exact_mod_cast hmax p hp) hlog) hz
  · exact robinIneq_of_small_primes h5 hbig fun p hp => (hmax p hp).trans h73

/-- **5-free Robin, conditional only on Liu's half-plane and the two zero certificates** (all Prop hypotheses). -/
theorem robinIneq_of_fiveFree_liu (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) : ∀ n : ℕ, FiveFree n → 5040 < n → RobinIneq n :=
  robinIneq_of_fiveFree_of_thetaQ (ThetaBudgetQ.thetaDusart_Q H hT hC)

end LeanClassics.RobinFiveFreeLiu
