/-
**Heat-flow rung D4c-5c-1: the reflected sums against HB's `ρ_j`.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed), main.tex sha256 143b57ba, Prop. two-density
(main.tex:1021-1047 and 1125-1144). `twoDensity_X` (D4c-5b) takes the reflected sums as the three budget terms
`G₀A₀`, `G₁A₀ + G₀c₁A₁` and `G₂A₀ + 2G₁c₁A₁ + G₀(c₂A₂ + κA₁)`, with `A_k = Σ_{n ≤ N} h_n (log n)^k n^{−σ_A}`
(`Aj`) at the cutoff `N = N(t,x)`. This file bounds all three, for `x ≥ X` and `0 ≤ t⁻ ≤ t ≤ 1/5`, by numbers that
depend on the row only through `t⁻`:

* `sum_rpow_le`: `Σ_{n=1}^N n^e ≤ N^{e+1}/(e+1) + N^e` (`e > 0`; Bernoulli's inequality, HB main.tex:1131);
* `Phi_anti`: `(log N + K)^m (N^{e+1−p}/(e+1) + N^{e−p})` decreases in `N` once `m/(log N + K) + e + 1 − p ≤ 0`
  (HB's monotone-in-`N₀` argument, main.tex:1138-1143);
* `hw_rpow_le`: the heat gain `h_n n^{−σ_A} ≤ n^e` with HB's `e = (p−1)/2 − 2.78t⁻` (eq. reflected-heat);
* `G0_le`: `G₀ = e^{−mp} ≤ 1.01 N^{−p}`; `bU_le`: `|γ'/γ| ≤ bU ≤ log N + 1.5709`;
* `rho_bounds`: the three budget terms are at most `ρ₀' = 1.01 Φ₀`, `ρ₁' = 1.01(1+c₁) Φ₁`,
  `ρ₂' = 1.01((1+c₁)² + 10⁻⁹) Φ₂`, `Φ_m = Φ m e N_*` at `N_* = 69098`.

Our `ρ₁'`, `ρ₂'` are smaller than HB's `ρ₁ = L_*ρ₀`, `ρ₂ = (L_*² + 10⁻⁹)ρ₀` (factor about `19` and `364` against `25.3`
and `640`), because `twoDensity_X` keeps `|γ'/γ|` and `|s_A'| log n` apart. No hypotheses, no `sorry`.
-/
import DbnConverse.HeatFlowPointBounds

open Complex Set LSeries

noncomputable section

namespace DbnConverse.HeatFlow.ReflectRho

open DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.TwoDensity DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.PointBounds

/-! ### `Σ n^e` and the monotone-in-`N` argument -/

/-- One step of the integral comparison: `N^{e+1}/(e+1) + N^e ≤ (N+1)^{e+1}/(e+1)` (Bernoulli). -/
lemma step_rpow {e : ℝ} (he : 0 < e) (N : ℕ) :
    (N : ℝ) ^ (e + 1) / (e + 1) + (N : ℝ) ^ e ≤ ((N : ℝ) + 1) ^ (e + 1) / (e + 1) := by
  have he1 : 0 < e + 1 := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    rw [Real.zero_rpow he1.ne', Real.zero_rpow he.ne']
    simp only [zero_div, add_zero]; positivity
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := (N : ℝ)
  have hb := one_add_mul_self_le_rpow_one_add (s := 1 / a) (by linarith [show (0 : ℝ) < 1 / a by positivity])
    (p := e + 1) (by linarith)
  have e1 : a + 1 = a * (1 + 1 / a) := by field_simp
  have e2 : (a + 1) ^ (e + 1) = a ^ (e + 1) * (1 + 1 / a) ^ (e + 1) := by
    rw [e1, Real.mul_rpow ha.le (by positivity)]
  have e3 : a ^ (e + 1) * (1 / a) = a ^ e := by
    rw [Real.rpow_add ha, Real.rpow_one]; field_simp
  have key : a ^ (e + 1) + (e + 1) * a ^ e ≤ (a + 1) ^ (e + 1) := by
    rw [e2]
    have h0 : 0 ≤ a ^ (e + 1) := by positivity
    calc a ^ (e + 1) + (e + 1) * a ^ e = a ^ (e + 1) * (1 + (e + 1) * (1 / a)) := by rw [← e3]; ring
      _ ≤ a ^ (e + 1) * (1 + 1 / a) ^ (e + 1) := mul_le_mul_of_nonneg_left hb h0
  rw [div_add' _ _ _ he1.ne', div_le_div_iff_of_pos_right he1]
  linarith

/-- **`Σ_{n=1}^N n^e ≤ N^{e+1}/(e+1) + N^e`** for `e > 0` (HB main.tex:1131). -/
theorem sum_rpow_le {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ e ≤ (N : ℝ) ^ (e + 1) / (e + 1) + (N : ℝ) ^ e := by
  induction N with
  | zero =>
    simp only [Nat.zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), Real.zero_rpow he.ne']; simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := step_rpow he N
    push_cast
    linarith

/-- `(A+d)^m e^{da} ≤ A^m` when `a ≤ −m/A` (the logarithmic factor loses to the power). -/
lemma key_decay {A d a : ℝ} (m : ℕ) (hA : 0 < A) (hd : 0 ≤ d) (ha : m / A + a ≤ 0) :
    (A + d) ^ m * Real.exp (d * a) ≤ A ^ m := by
  have h1 : A + d ≤ A * Real.exp (d / A) := by
    have := Real.add_one_le_exp (d / A)
    have e : A + d = A * (d / A + 1) := by field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left this hA.le
  have h2 : (A + d) ^ m ≤ A ^ m * Real.exp (m * (d / A)) := by
    calc (A + d) ^ m ≤ (A * Real.exp (d / A)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
      _ = A ^ m * Real.exp (m * (d / A)) := by rw [mul_pow, ← Real.exp_nat_mul]
  have h3 : Real.exp (m * (d / A)) * Real.exp (d * a) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have : m * (d / A) + d * a = d * (m / A + a) := by field_simp
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hd ha
  calc (A + d) ^ m * Real.exp (d * a) ≤ A ^ m * Real.exp (m * (d / A)) * Real.exp (d * a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = A ^ m * (Real.exp (m * (d / A)) * Real.exp (d * a)) := by ring
    _ ≤ A ^ m * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = A ^ m := mul_one _

/-- `N^{e+1−p}/(e+1) + N^{e−p}`: `N^{−p}` times the bound of `sum_rpow_le`. -/
def Ψ (e N : ℝ) : ℝ := N ^ (e + 1 - p) / (e + 1) + N ^ (e - p)

/-- `K = 1.5709 ≥ π/2 + 2·10⁻⁵`. -/
def K1 : ℝ := 1.5709

/-- `Φ_m(e, N) = (log N + K)^m Ψ(e, N)`. -/
def Φ (m : ℕ) (e N : ℝ) : ℝ := (Real.log N + K1) ^ m * Ψ e N

/-- **HB's monotone-in-`N₀` argument** (main.tex:1138-1143): `Φ_m(e, ·)` decreases on `[N_*, ∞)` once
`m/(log N_* + K) + e + 1 − p ≤ 0`. -/
theorem Phi_anti {m : ℕ} {e Ns N : ℝ} (hNs : 0 < Ns) (hN : Ns ≤ N) (hA : 0 < Real.log Ns + K1) (he : 0 < e)
    (hc : m / (Real.log Ns + K1) + (e + 1 - p) ≤ 0) : Φ m e N ≤ Φ m e Ns := by
  have hN0 : 0 < N := hNs.trans_le hN
  set A := Real.log Ns + K1
  set d := Real.log N - Real.log Ns
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log hNs hN)
  have hlog : Real.log N + K1 = A + d := by simp only [A, d]; ring
  have hpow : ∀ a : ℝ, N ^ a = Ns ^ a * Real.exp (d * a) := by
    intro a
    rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hNs, ← Real.exp_add]; congr 1; simp only [d]; ring
  have he1 : 0 < e + 1 := by linarith
  have hc0 : m / A + (e - p) ≤ 0 := by linarith
  have k1 := key_decay m hA hd hc
  have k0 := key_decay m hA hd hc0
  unfold Φ Ψ
  rw [hlog, hpow, hpow]
  have p1 : 0 ≤ Ns ^ (e + 1 - p) / (e + 1) := by positivity
  have p0 : 0 ≤ Ns ^ (e - p) := by positivity
  calc (A + d) ^ m * (Ns ^ (e + 1 - p) * Real.exp (d * (e + 1 - p)) / (e + 1) +
        Ns ^ (e - p) * Real.exp (d * (e - p)))
      = (A + d) ^ m * Real.exp (d * (e + 1 - p)) * (Ns ^ (e + 1 - p) / (e + 1)) +
        (A + d) ^ m * Real.exp (d * (e - p)) * Ns ^ (e - p) := by ring
    _ ≤ A ^ m * (Ns ^ (e + 1 - p) / (e + 1)) + A ^ m * Ns ^ (e - p) :=
        add_le_add (mul_le_mul_of_nonneg_right k1 p1) (mul_le_mul_of_nonneg_right k0 p0)
    _ = A ^ m * (Ns ^ (e + 1 - p) / (e + 1) + Ns ^ (e - p)) := by ring

/-! ### The sums `A_k` as finite sums -/

lemma norm_pf {t : ℝ} {N n : ℕ} (hn : n ≤ N) : ‖pf t N n‖ = hw t n := by
  simp only [pf, hn, ite_true, norm_real, Real.norm_eq_abs]
  exact abs_of_pos (Real.exp_pos _)

/-- `A_k = Σ_{n=1}^N h_n (log n)^k n^{−σ}`. -/
theorem Aj_eq (t : ℝ) (N : ℕ) (σ : ℝ) (k : ℕ) :
    Aj t N σ k = ∑ n ∈ Finset.Icc 1 N, hw t n * Real.log n ^ k * (n : ℝ) ^ (-σ) := by
  have hsupp : ∀ n ∉ Finset.Icc 1 N, ‖term (logMul^[k] (pf t N)) σ n‖ = 0 := by
    intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp
    · rw [norm_term_iter _ _ _ (by omega)]
      simp [pf, show ¬ n ≤ N by omega]
  rw [Aj, tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hn
  rw [norm_term_iter _ _ _ (by omega), norm_pf hn.2]

lemma Aj_nonneg (t : ℝ) (N : ℕ) (σ : ℝ) (k : ℕ) : 0 ≤ Aj t N σ k :=
  tsum_nonneg fun _ => norm_nonneg _

/-- `A_k ≤ (log N)^k A₀`. -/
theorem Aj_le_log (t : ℝ) (N : ℕ) (σ : ℝ) (k : ℕ) : Aj t N σ k ≤ Real.log N ^ k * Aj t N σ 0 := by
  rw [Aj_eq, Aj_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  simp only [Finset.mem_Icc] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlN : Real.log n ≤ Real.log N := Real.log_le_log hn0 (by exact_mod_cast hn.2)
  have hw0 : 0 ≤ hw t n := (Real.exp_pos _).le
  have hk : Real.log n ^ k ≤ Real.log N ^ k := pow_le_pow_left₀ hl hlN k
  have : 0 ≤ hw t n * (n : ℝ) ^ (-σ) := by positivity
  calc hw t n * Real.log n ^ k * (n : ℝ) ^ (-σ) = Real.log n ^ k * (hw t n * (n : ℝ) ^ (-σ)) := by ring
    _ ≤ Real.log N ^ k * (hw t n * (n : ℝ) ^ (-σ)) := mul_le_mul_of_nonneg_right hk this
    _ = Real.log N ^ k * (hw t n * Real.log n ^ 0 * (n : ℝ) ^ (-σ)) := by ring

/-! ### The heat gain and `G₀` -/

/-- HB's `e = (p−1)/2 − 2.78t⁻` (main.tex:1033). -/
def eR (tm : ℝ) : ℝ := (p - 1) / 2 - 2.78 * tm

lemma Lq8 {x : ℝ} (hx : X ≤ x) : 8 * 2.7858 ≤ Lq x := by
  have := (Lq_X).trans (Lq_mono hx); linarith

/-- **The heat gain** (eq. reflected-heat): `h_n n^{−σ_A} ≤ n^e` for `1 ≤ n ≤ N(t,x)`. -/
theorem hw_rpow_le {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Nz t x) : hw t n * (n : ℝ) ^ (-σA t x) ≤ (n : ℝ) ^ eR tm := by
  have ht : 0 ≤ t := htm.trans htmt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlL := log_le_of_le_Nz ht ht5 hx hn1 hn
  have hL := Lq8 hx
  have hx0 : 0 < x := X_pos.trans_le hx
  have h3x : 3 / x ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; have := X_ge; linarith
  rw [hw, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add, Real.exp_le_exp]
  set l := Real.log n
  -- t l² / 4 ≤ t l (L/2 + 10⁻⁹)/4
  have q1 : t * l ^ 2 / 4 ≤ t * l * (Lq x / 2 + 1 / 10 ^ 9) / 4 := by
    have : t * l * l ≤ t * l * (Lq x / 2 + 1 / 10 ^ 9) := mul_le_mul_of_nonneg_left hlL (by positivity)
    nlinarith
  have q2 : t * (Lq x / 2 + 1 / 10 ^ 9) / 4 - σA t x - eR tm ≤ 0 := by
    unfold σA eR
    have a1 : t * (8 * 2.7858) ≤ t * Lq x := mul_le_mul_of_nonneg_left hL ht
    have a2 : t * (3 / x) ≤ t * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h3x ht
    nlinarith
  have q3 : l * (t * (Lq x / 2 + 1 / 10 ^ 9) / 4 - σA t x - eR tm) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl q2
  nlinarith

/-- `e^x ≤ 1/(1−x)` for `x < 1`. -/
lemma exp_le_inv {a : ℝ} (ha : a < 1) : Real.exp a ≤ 1 / (1 - a) := by
  have h := Real.add_one_le_exp (-a)
  rw [le_div_iff₀ (by linarith)]
  have : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos a]

/-- **`G₀ = e^{−mp} ≤ 1.01 N^{−p}`** (HB: `|γ| ≤ e^{10⁻⁸y} Q^{−y/2}`, `Q^{1/2}` replaced by `N`). -/
theorem G0_le {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) :
    G0 t x p ≤ 1.01 * (Nz t x : ℝ) ^ (-p) := by
  have hN1 : 1 ≤ Nz t x := le_trans (by norm_num) (Nz_ge ht hx)
  have hN0 : (0 : ℝ) < Nz t x := by exact_mod_cast hN1
  have hlN := log_le_of_le_Nz ht ht5 hx hN1 le_rfl
  obtain ⟨s1, -, s3, -⟩ := small_X hx
  have hx0 : 0 < x := X_pos.trans_le hx
  have h3x : 3 / x ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; have := X_ge; linarith
  have hta : t / 2 * (aU x * a1U x) ≤ 1 / 10 ^ 10 := by
    have := mul_le_mul (show t / 2 ≤ 1 / 10 by linarith) s3 (by have := aU_nonneg hx; unfold a1U; positivity)
      (by norm_num)
    norm_num at this ⊢; linarith
  have hp : p = 61 / 20 := rfl
  have hexp : -(mγ t x * p) ≤ 4 / 10 ^ 9 + Real.log (Nz t x) * -p := by
    unfold mγ; rw [hp]; nlinarith
  calc G0 t x p = Real.exp (-(mγ t x * p)) := rfl
    _ ≤ Real.exp (4 / 10 ^ 9 + Real.log (Nz t x) * -p) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (4 / 10 ^ 9) * (Nz t x : ℝ) ^ (-p) := by rw [Real.exp_add, Real.rpow_def_of_pos hN0]
    _ ≤ 1.01 * (Nz t x : ℝ) ^ (-p) := by
        refine mul_le_mul_of_nonneg_right ((exp_le_inv (by norm_num)).trans (by norm_num)) (by positivity)

/-- **`G₀ A₀ ≤ 1.01 Ψ(e, N)`** with `N = N(t,x)`, `e = e(t⁻)`. -/
theorem G0A0_le {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) :
    G0 t x p * Aj t (Nz t x) (σA t x) 0 ≤ 1.01 * Ψ (eR tm) (Nz t x) := by
  have ht : 0 ≤ t := htm.trans htmt
  have hN1 : 1 ≤ Nz t x := le_trans (by norm_num) (Nz_ge ht hx)
  have hN0 : (0 : ℝ) < Nz t x := by exact_mod_cast hN1
  have he : 0 < eR tm := by unfold eR p; nlinarith
  set N := Nz t x
  have hsum : Aj t N (σA t x) 0 ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ eR tm := by
    rw [Aj_eq]
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    simpa using hw_rpow_le htm htmt ht5 hx hn.1 hn.2
  have hS := sum_rpow_le he N
  have hG := G0_le ht ht5 hx
  have hG0 : 0 ≤ G0 t x p := (Real.exp_pos _).le
  have hA0 := Aj_nonneg t N (σA t x) 0
  have hNp : 0 ≤ (N : ℝ) ^ (-p) := by positivity
  have e1 : (N : ℝ) ^ (-p) * ((N : ℝ) ^ (eR tm + 1) / (eR tm + 1) + (N : ℝ) ^ eR tm) = Ψ (eR tm) N := by
    unfold Ψ
    rw [mul_add, ← mul_div_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 2 <;> ring_nf
  calc G0 t x p * Aj t N (σA t x) 0 ≤ (1.01 * (N : ℝ) ^ (-p)) * Aj t N (σA t x) 0 :=
        mul_le_mul_of_nonneg_right hG hA0
    _ ≤ (1.01 * (N : ℝ) ^ (-p)) * ((N : ℝ) ^ (eR tm + 1) / (eR tm + 1) + (N : ℝ) ^ eR tm) :=
        mul_le_mul_of_nonneg_left (hsum.trans hS) (by positivity)
    _ = 1.01 * Ψ (eR tm) N := by rw [mul_assoc, e1]

/-! ### `|γ'/γ| ≤ bU ≤ log N + K` -/

/-- `L/2 ≤ log(N+1)`, `N = N(t,x)`. -/
lemma half_Lq_le {t x : ℝ} (ht : 0 ≤ t) (hx : X ≤ x) : Lq x / 2 ≤ Real.log ((Nz t x : ℝ) + 1) := by
  have hpi := Real.pi_pos
  have hQ := Q_ge hx
  set Q := x / (4 * Real.pi) with hQdef
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have h1 : Real.sqrt (Q + t / 16) < (Nz t x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : Real.sqrt Q ≤ Real.sqrt (Q + t / 16) := Real.sqrt_le_sqrt (by linarith [show 0 ≤ t / 16 by positivity])
  have h3 : Real.log (Real.sqrt Q) ≤ Real.log ((Nz t x : ℝ) + 1) :=
    Real.log_le_log (Real.sqrt_pos.mpr hQ0) (h2.trans h1.le)
  rw [Real.log_sqrt hQ0.le] at h3
  exact h3

/-- **`bU ≤ log N + K`** for `x ≥ X`, `0 ≤ t ≤ 1/5`. -/
theorem bU_le {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : bU t x ≤ Real.log (Nz t x) + K1 := by
  have hN := Nz_ge ht hx
  have hN69 : (69098 : ℝ) ≤ Nz t x := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < Nz t x := by linarith
  have hx0 : 0 < x := X_pos.trans_le hx
  have hX6 := X_ge
  have hpi := Real.pi_pos
  have hpi6 := Real.pi_lt_d6
  obtain ⟨s1, -, s3, -⟩ := small_X hx
  have hta : t / 2 * (aU x * a1U x) ≤ 1 / 10 ^ 10 := by
    have := mul_le_mul (show t / 2 ≤ 1 / 10 by linarith) s3 (by have := aU_nonneg hx; unfold a1U; positivity)
      (by norm_num)
    norm_num at this ⊢; linarith
  -- log((x/2+3)/(2π)) ≤ L + 6/x
  have l1 : Real.log ((x / 2 + 3) / (2 * Real.pi)) ≤ Lq x + 6 / x := by
    have e : (x / 2 + 3) / (2 * Real.pi) = x / (4 * Real.pi) * (1 + 6 / x) := by field_simp; ring
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 6 / x by positivity)
    unfold Lq; linarith
  -- log(N+1) ≤ log N + 1/N
  have l2 : Real.log ((Nz t x : ℝ) + 1) ≤ Real.log (Nz t x) + 1 / 69098 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((Nz t x : ℝ) + 1) / Nz t x by positivity)
    rw [Real.log_div (by positivity) hN0.ne'] at h
    have : ((Nz t x : ℝ) + 1) / Nz t x - 1 = 1 / Nz t x := by field_simp; ring
    have h' : 1 / (Nz t x : ℝ) ≤ 1 / 69098 := by gcongr
    linarith
  have l3 := half_Lq_le ht hx
  have h6x : 6 / x ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have h3x : 3 / x ≤ 1 / 10 ^ 10 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  unfold bU aU K1
  unfold aU at hta
  linarith

/-- `b1U ≤ 2·10⁻¹⁰`. -/
lemma b1U_le {t x : ℝ} (_ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : b1U t x ≤ 2 / 10 ^ 10 := by
  obtain ⟨s1, s2, -, s4⟩ := small_X hx
  have n1 : 0 ≤ a1U x := by have := X_pos; unfold a1U; have : 0 < x := this.trans_le hx; positivity
  have q0 : a1U x ^ 2 ≤ (1 / 10 ^ 10) ^ 2 := pow_le_pow_left₀ n1 s1 2
  have q1 : a1U x ^ 2 + aU x * a2U x ≤ 2 / 10 ^ 19 := by norm_num at q0 s4 ⊢; linarith
  have hx0 : 0 < x := X_pos.trans_le hx
  have n2 : 0 ≤ a1U x ^ 2 + aU x * a2U x := by
    have := aU_nonneg hx; have : 0 ≤ a2U x := by unfold a2U; positivity
    positivity
  have q2 := mul_le_mul (show t / 2 ≤ 1 / 10 by linarith) q1 n2 (by norm_num)
  unfold b1U; norm_num at q2 s1 ⊢; linarith

/-! ### The three reflected budget terms -/

/-- `N_* = 69098`. -/
def Ns : ℝ := 69098

/-- `ρ₀' = 1.01 Φ₀(e, N_*)`. -/
def rho0 (tm : ℝ) : ℝ := 1.01 * Φ 0 (eR tm) Ns
/-- `ρ₁' = 1.01 (1 + c₁) Φ₁(e, N_*)`. -/
def rho1 (tm : ℝ) : ℝ := 1.01 * (1 + c1) * Φ 1 (eR tm) Ns
/-- `ρ₂' = 1.01 ((1 + c₁)² + 10⁻⁹) Φ₂(e, N_*)`. -/
def rho2 (tm : ℝ) : ℝ := 1.01 * ((1 + c1) ^ 2 + 1 / 10 ^ 9) * Φ 2 (eR tm) Ns

lemma one_le_log_Ns : 1 ≤ Real.log Ns := by
  rw [Real.le_log_iff_exp_le (by norm_num [Ns])]
  have := Real.exp_one_lt_d9; norm_num [Ns]; linarith

lemma Phi_anti_row {m : ℕ} (hm : m ≤ 2) {tm : ℝ} (htm : 0 ≤ tm) (htm5 : tm ≤ 1 / 5) {N : ℝ} (hN : Ns ≤ N) :
    Φ m (eR tm) N ≤ Φ m (eR tm) Ns := by
  have h1 := one_le_log_Ns
  have hA : 0 < Real.log Ns + K1 := by unfold K1; linarith
  refine Phi_anti (by norm_num [Ns]) hN hA (by unfold eR p; nlinarith) ?_
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have : (m : ℝ) / (Real.log Ns + K1) ≤ 1 := by
    rw [div_le_one hA]; unfold K1; linarith
  unfold eR p; nlinarith

/-- **The reflected sums against `ρ_j`** (HB main.tex:1125-1144), for `x ≥ X`, `0 ≤ t⁻ ≤ t ≤ 1/5`. -/
theorem rho_bounds {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) :
    G0 t x p * Aj t (Nz t x) (σA t x) 0 ≤ rho0 tm ∧
    PointBounds.G1 t x * Aj t (Nz t x) (σA t x) 0 + G0 t x p * (c1 * Aj t (Nz t x) (σA t x) 1) ≤ rho1 tm ∧
    PointBounds.G2 t x * Aj t (Nz t x) (σA t x) 0 + 2 * (PointBounds.G1 t x * (c1 * Aj t (Nz t x) (σA t x) 1)) +
      G0 t x p * (c2 * Aj t (Nz t x) (σA t x) 2 + κs * Aj t (Nz t x) (σA t x) 1) ≤ rho2 tm := by
  have ht : 0 ≤ t := htm.trans htmt
  have htm5 : tm ≤ 1 / 5 := htmt.trans ht5
  set N := Nz t x
  have hN69 : Ns ≤ (N : ℝ) := by have := Nz_ge ht hx; unfold Ns; exact_mod_cast this
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num [Ns]) hN69
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by unfold Ns at hN69; linarith)
  set A0 := Aj t N (σA t x) 0
  set A1 := Aj t N (σA t x) 1
  set A2 := Aj t N (σA t x) 2
  set g := G0 t x p
  set B := Real.log N + K1
  have hK : 0 ≤ K1 := by norm_num [K1]
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.log N := one_le_log_Ns.trans (Real.log_le_log (by norm_num [Ns]) hN69)
    unfold B K1 at *; linarith
  have hB0 : 0 ≤ B := by linarith
  have hlB : Real.log N ≤ B := by unfold B; linarith
  have hg : 0 ≤ g := (Real.exp_pos _).le
  have hA0 : 0 ≤ A0 := Aj_nonneg _ _ _ _
  have hA1 : A1 ≤ Real.log N * A0 := by simpa using Aj_le_log t N (σA t x) 1
  have hA2 : A2 ≤ Real.log N ^ 2 * A0 := Aj_le_log t N (σA t x) 2
  have hA1' : 0 ≤ A1 := Aj_nonneg _ _ _ _
  have hgA := G0A0_le htm htmt ht5 hx
  have hbU := bU_le ht ht5 hx
  have hbU0 : 0 ≤ bU t x := by
    unfold bU; have := aU_nonneg hx; have : 0 ≤ a1U x := by
      have : 0 < x := X_pos.trans_le hx; unfold a1U; positivity
    positivity
  have hb1 := b1U_le ht ht5 hx
  have hb10 : 0 ≤ b1U t x := by
    unfold b1U; have := aU_nonneg hx; have hx0 : 0 < x := X_pos.trans_le hx
    have : 0 ≤ a1U x := by unfold a1U; positivity
    have : 0 ≤ a2U x := by unfold a2U; positivity
    positivity
  have he1 : 0 < eR tm + 1 := by unfold eR p; nlinarith
  have hΨ : 0 ≤ Ψ (eR tm) N := by unfold Ψ; positivity
  have hc1 : (0 : ℝ) ≤ c1 := by norm_num [c1]
  -- Φ at N and at N_*
  have P0 := Phi_anti_row (m := 0) (by norm_num) htm htm5 hN69
  have P1 := Phi_anti_row (m := 1) (by norm_num) htm htm5 hN69
  have P2 := Phi_anti_row (m := 2) (by norm_num) htm htm5 hN69
  unfold Φ at P0 P1 P2
  simp only [pow_zero, one_mul, pow_one] at P0 P1
  set Ψs := Ψ (eR tm) Ns
  refine ⟨?_, ?_, ?_⟩
  · unfold rho0 Φ; simp only [pow_zero, one_mul]
    calc g * A0 ≤ 1.01 * Ψ (eR tm) N := hgA
      _ ≤ 1.01 * Ψs := by linarith
  · -- G₁A₀ + G₀c₁A₁ ≤ g A₀ (1 + c₁) B
    have e : PointBounds.G1 t x * A0 + g * (c1 * A1) ≤ (1 + c1) * B * (g * A0) := by
      unfold PointBounds.G1
      have u1 := mul_le_mul_of_nonneg_right hbU (mul_nonneg hg hA0)
      have u2 := mul_le_mul_of_nonneg_left (hA1.trans (mul_le_mul_of_nonneg_right hlB hA0)) (mul_nonneg hg hc1)
      linear_combination u1 + u2
    have f : (1 + c1) * B * (g * A0) ≤ (1 + c1) * B * (1.01 * Ψ (eR tm) N) :=
      mul_le_mul_of_nonneg_left hgA (by positivity)
    unfold rho1 Φ; simp only [pow_one]
    have h1 : B * Ψ (eR tm) N ≤ (Real.log Ns + K1) * Ψs := P1
    calc PointBounds.G1 t x * A0 + g * (c1 * A1) ≤ (1 + c1) * B * (1.01 * Ψ (eR tm) N) := e.trans f
      _ = 1.01 * (1 + c1) * (B * Ψ (eR tm) N) := by ring
      _ ≤ 1.01 * (1 + c1) * ((Real.log Ns + K1) * Ψs) := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have hc2 : c2 ≤ c1 ^ 2 := by norm_num [c1, c2]
    have hc20 : (0 : ℝ) ≤ c2 := by norm_num [c2]
    set l := Real.log N
    set b := bU t x
    have hκ : κs * l ≤ 1 / 10 ^ 20 * B := by
      unfold κs; exact mul_le_mul_of_nonneg_left hlB (by norm_num)
    -- the bracket
    have br : b1U t x / 2 + b ^ 2 + 2 * b * c1 * l + c2 * l ^ 2 + κs * l ≤
        ((1 + c1) ^ 2 + 1 / 10 ^ 9) * B ^ 2 := by
      have q1 : b + c1 * l ≤ (1 + c1) * B := by
        have := mul_le_mul_of_nonneg_left hlB hc1
        linear_combination hbU + this
      have q2 : (b + c1 * l) ^ 2 ≤ ((1 + c1) * B) ^ 2 :=
        pow_le_pow_left₀ (by positivity) q1 2
      have q3 : c2 * l ^ 2 ≤ c1 ^ 2 * l ^ 2 :=
        mul_le_mul_of_nonneg_right hc2 (by positivity)
      have q4 : 1 / 10 ^ 10 + 1 / 10 ^ 20 * B ≤ 1 / 10 ^ 9 * B ^ 2 := by nlinarith
      linear_combination q2 + q3 + hκ + (1 / 2 : ℝ) * hb1 + q4
    have e : PointBounds.G2 t x * A0 + 2 * (PointBounds.G1 t x * (c1 * A1)) + g * (c2 * A2 + κs * A1) ≤
        ((1 + c1) ^ 2 + 1 / 10 ^ 9) * B ^ 2 * (g * A0) := by
      unfold PointBounds.G2 PointBounds.G1
      have hgA0 : 0 ≤ g * A0 := mul_nonneg hg hA0
      have v1 := mul_le_mul_of_nonneg_left hA1 (mul_nonneg (mul_nonneg hbU0 hg) hc1)
      have v2 := mul_le_mul_of_nonneg_left hA2 (mul_nonneg hg hc20)
      have v3 := mul_le_mul_of_nonneg_left hA1 (mul_nonneg hg (by norm_num [κs] : (0 : ℝ) ≤ κs))
      have v4 := mul_le_mul_of_nonneg_right br hgA0
      linear_combination 2 * v1 + v2 + v3 + v4
    have f : ((1 + c1) ^ 2 + 1 / 10 ^ 9) * B ^ 2 * (g * A0) ≤
        ((1 + c1) ^ 2 + 1 / 10 ^ 9) * B ^ 2 * (1.01 * Ψ (eR tm) N) :=
      mul_le_mul_of_nonneg_left hgA (by positivity)
    unfold rho2 Φ
    have h2 : B ^ 2 * Ψ (eR tm) N ≤ (Real.log Ns + K1) ^ 2 * Ψs := P2
    calc PointBounds.G2 t x * A0 + 2 * (PointBounds.G1 t x * (c1 * A1)) + g * (c2 * A2 + κs * A1)
        ≤ ((1 + c1) ^ 2 + 1 / 10 ^ 9) * B ^ 2 * (1.01 * Ψ (eR tm) N) := e.trans f
      _ = 1.01 * ((1 + c1) ^ 2 + 1 / 10 ^ 9) * (B ^ 2 * Ψ (eR tm) N) := by ring
      _ ≤ 1.01 * ((1 + c1) ^ 2 + 1 / 10 ^ 9) * ((Real.log Ns + K1) ^ 2 * Ψs) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end DbnConverse.HeatFlow.ReflectRho
