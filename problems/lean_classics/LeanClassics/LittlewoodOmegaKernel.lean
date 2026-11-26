/-
# Littlewood's Ω-results on the 1-line, part 1: a Fejér-product averaging kernel

For a finite set `S` of primes, `M ≥ 1` and a sign `w = ±1`, put
`Φ(t) = ∏_{p ∈ S} (1/M) |∑_{j<M} w^j e^{i j t log p}|² ≥ 0`.
Expanding the product, `Φ(t) e^{−it log n}` is a finite sum of `e^{iλt}` whose frequencies are
`λ = log A − log (B n)` with `A, B` products of `p^j`, `j < M`, `p ∈ S`. By unique factorisation
`λ = 0` exactly when `A = B n`, and otherwise `|λ| ≥ 1/(2Y)`, `Y = ∏_{p ∈ S} p^M`. Hence
(`mean_one`, `mean_pow_mem`, `mean_pow_not_mem`), for `T ≥ 0`,

* `∫_T^{2T} Φ = T + O(4 M^{|S|} Y)`,
* `∫_T^{2T} Φ(t) e^{−it log q^k} = T (M−k)/M · w^k + O(4 M^{|S|} Y)` for `q ∈ S`,
* `∫_T^{2T} Φ(t) e^{−it log q^k} = O(4 M^{|S|} Y)` for a prime `q ∉ S`,

each error a fixed constant, independent of `T`. This is a quantitative Kronecker theorem for the
logarithms of the primes in `S`, enough for both `w = 1` (all `p^{−it}` near `1`) and `w = −1`
(all near `−1`).
-/
import Mathlib

open Complex Real Finset MeasureTheory intervalIntegral

noncomputable section

namespace LeanClassics.LittlewoodOmega

/-- `ee x = e^{ix}`. -/
def ee (x : ℝ) : ℂ := Complex.exp (x * I)

lemma ee_add (a b : ℝ) : ee (a + b) = ee a * ee b := by
  simp [ee, add_mul, Complex.exp_add]

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  simp [ee, Complex.norm_exp_ofReal_mul_I]

lemma conj_ee (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  simp only [ee, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

lemma ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  simp only [ee]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

lemma continuous_ee : Continuous ee := by
  unfold ee; fun_prop

/-- `|∫_a^b e^{iλt} dt| ≤ 2/|λ|` for `λ ≠ 0`. -/
lemma norm_integral_ee_le (a b l : ℝ) (hl : l ≠ 0) :
    ‖∫ t in a..b, ee (l * t)‖ ≤ 2 / |l| := by
  have hc : (l : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hl) I_ne_zero
  have e : (fun t : ℝ => ee (l * t)) = fun t : ℝ => Complex.exp (((l : ℂ) * I) * t) := by
    funext t; simp only [ee]; push_cast; ring_nf
  rw [e, integral_exp_mul_complex hc, norm_div]
  have h1 : ‖Complex.exp ((l : ℂ) * I * b) - Complex.exp ((l : ℂ) * I * a)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hb : ‖Complex.exp ((l : ℂ) * I * b)‖ = 1 := by
      rw [show (l : ℂ) * I * b = ((l * b : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have ha : ‖Complex.exp ((l : ℂ) * I * a)‖ = 1 := by
      rw [show (l : ℂ) * I * a = ((l * a : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [ha, hb]; norm_num
  have h2 : ‖(l : ℂ) * I‖ = |l| := by simp
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (abs_nonneg l)

/-! ### The kernel -/

variable (S : Finset ℕ) (M : ℕ) (w : ℝ)

/-- One Fejér factor `|∑_{j<M} w^j e^{ijθ}|² / M`. -/
def fej (θ : ℝ) : ℝ := ‖∑ j ∈ range M, (w : ℂ) ^ j * ee (j * θ)‖ ^ 2 / M

/-- The kernel `Φ(t) = ∏_{p ∈ S} fej(t log p)`. -/
def Phi (t : ℝ) : ℝ := ∏ p ∈ S, fej M w (t * Real.log p)

lemma fej_nonneg (θ : ℝ) : 0 ≤ fej M w θ := by unfold fej; positivity

lemma Phi_nonneg (t : ℝ) : 0 ≤ Phi S M w t :=
  Finset.prod_nonneg fun _ _ => fej_nonneg M w _

lemma continuous_fej : Continuous (fej M w) := by
  unfold fej
  have := continuous_ee
  fun_prop

lemma continuous_Phi : Continuous (Phi S M w) := by
  unfold Phi
  have := continuous_fej M w
  fun_prop

/-- Expanding one factor: `fej θ = (1/M) ∑_{j,l<M} w^{j+l} e^{i(j−l)θ}`. -/
lemma fej_expand (θ : ℝ) :
    (fej M w θ : ℂ) = (1 / (M : ℂ)) * ∑ x ∈ range M ×ˢ range M,
      (w : ℂ) ^ (x.1 + x.2) * ee (((x.1 : ℝ) - x.2) * θ) := by
  unfold fej
  set v := ∑ j ∈ range M, (w : ℂ) ^ j * ee (j * θ)
  have hv : (‖v‖ : ℂ) ^ 2 = v * (starRingEnd ℂ) v := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  push_cast
  rw [hv, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, conj_ee, pow_add]
  have : ee (((j : ℝ) - l) * θ) = ee (j * θ) * ee (-(l * θ)) := by
    rw [← ee_add]; ring_nf
  rw [this]; ring

/-- Frequency of a multi-index. -/
def lam (X : S → ℕ × ℕ) : ℝ := ∑ p, (((X p).1 : ℝ) - (X p).2) * Real.log p

/-- Weight of a multi-index. -/
def coefX (X : S → ℕ × ℕ) : ℂ := ∏ p, (w : ℂ) ^ ((X p).1 + (X p).2)

/-- The full expansion `Φ(t) = M^{−|S|} ∑_X coefX X · e^{i t λ_X}`. -/
lemma Phi_expand (t : ℝ) :
    (Phi S M w t : ℂ) = ∑ X ∈ Fintype.piFinset (fun _ : S => range M ×ˢ range M),
      (1 / (M : ℂ)) ^ S.card * coefX S w X * ee (t * lam S X) := by
  unfold Phi
  push_cast
  rw [← Finset.prod_coe_sort]
  simp_rw [fej_expand]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 2
  unfold lam
  rw [Finset.mul_sum, ee_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  ring_nf

/-! ### Unique factorisation of the frequencies -/

variable {S}

/-- `A_X = ∏ p^{X₁}`. -/
def Aof (X : S → ℕ × ℕ) : ℕ := ∏ p : S, (p : ℕ) ^ (X p).1
/-- `B_X = ∏ p^{X₂}`. -/
def Bof (X : S → ℕ × ℕ) : ℕ := ∏ p : S, (p : ℕ) ^ (X p).2

variable (hS : ∀ p ∈ S, p.Prime)
include hS

lemma pos_of_mem {p : S} : 0 < (p : ℕ) := (hS p p.2).pos

lemma prod_pow_pos (e : S → ℕ) : 0 < ∏ p : S, (p : ℕ) ^ e p :=
  Finset.prod_pos fun p _ => pow_pos (pos_of_mem hS) _

lemma lam_eq (X : S → ℕ × ℕ) :
    lam S X = Real.log (Aof X) - Real.log (Bof X) := by
  unfold lam Aof Bof
  push_cast
  rw [Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast (pos_of_mem hS).ne')),
    Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast (pos_of_mem hS).ne')),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow, Real.log_pow]; ring

lemma factorization_prod_pow (e : S → ℕ) (q : S) :
    (∏ p : S, (p : ℕ) ^ e p).factorization q = e q := by
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (pos_of_mem hS).ne'),
    Finset.sum_apply']
  simp_rw [(hS _ (Subtype.prop _)).factorization_pow]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hb (Subtype.ext h)
  · simp

lemma prod_pow_inj {a b : S → ℕ} (h : ∏ p : S, (p : ℕ) ^ a p = ∏ p : S, (p : ℕ) ^ b p) :
    a = b := by
  funext q
  rw [← factorization_prod_pow hS a q, ← factorization_prod_pow hS b q, h]

/-- The frequency vanishes iff `X₁ = X₂ + e` coordinatewise, for `n = ∏ p^{e_p}`. -/
lemma A_eq_iff (X : S → ℕ × ℕ) (e : S → ℕ) :
    Aof X = Bof X * ∏ p : S, (p : ℕ) ^ e p ↔ ∀ p, (X p).1 = (X p).2 + e p := by
  have hB : Bof X * ∏ p : S, (p : ℕ) ^ e p = ∏ p : S, (p : ℕ) ^ ((X p).2 + e p) := by
    unfold Bof; rw [← Finset.prod_mul_distrib]; simp_rw [pow_add]
  rw [hB]
  constructor
  · intro h p
    exact congrFun (prod_pow_inj hS h) p
  · intro h
    unfold Aof
    exact Finset.prod_congr rfl fun p _ => by rw [h p]

omit hS in
/-- Separation of distinct integers on the log scale. -/
lemma log_sep {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) {Y : ℝ} (hY : (a : ℝ) ≤ Y) :
    1 / (2 * Y) ≤ |Real.log a - Real.log b| := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hY1 : 1 ≤ Y := ha'.trans hY
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · -- a < b
    have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    have hl := Real.one_sub_inv_le_log_of_pos (x := (b : ℝ) / a) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at hl
    have hnn : (0 : ℝ) ≤ 1 - a / b := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    refine le_trans ?_ hl
    rcases le_or_gt (b : ℝ) (2 * Y) with hb2 | hb2
    · rw [show (1 : ℝ) - a / b = (b - a) / b by field_simp]
      calc 1 / (2 * Y) ≤ 1 / b := one_div_le_one_div_of_le (by positivity) hb2
        _ ≤ (b - a) / b := div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have h1 : (a : ℝ) / b ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : 1 / (2 * Y) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  · -- b < a
    have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    have hl := Real.one_sub_inv_le_log_of_pos (x := (a : ℝ) / b) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at hl
    have hnn : (0 : ℝ) ≤ 1 - b / a := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    rw [abs_of_nonneg (by linarith)]
    refine le_trans ?_ hl
    rw [show (1 : ℝ) - b / a = (a - b) / a by field_simp]
    calc 1 / (2 * Y) ≤ 1 / a := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ (a - b) / a := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### The mean values -/

/-- `Y = ∏_{p ∈ S} p^M`. -/
def Ybd (S : Finset ℕ) : ℝ := ∏ p ∈ S, ((p : ℝ) ^ M)

lemma Aof_le (X : S → ℕ × ℕ) (hX : X ∈ Fintype.piFinset (fun _ : S => range M ×ˢ range M)) :
    (Aof X : ℝ) ≤ Ybd M S := by
  unfold Aof Ybd
  push_cast
  rw [← Finset.prod_coe_sort S]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
  have hx := Fintype.mem_piFinset.mp hX p
  simp only [Finset.mem_product, Finset.mem_range] at hx
  exact pow_le_pow_right₀ (by exact_mod_cast (pos_of_mem hS (p := p))) hx.1.le

/-- The general mean value: with `Z(n)` the multi-indices of zero frequency,
`‖∫_T^{2T} Φ(t) e^{−it log n} − T M^{−|S|} ∑_{X ∈ Z(n)} coefX X‖ ≤ 4 M^{|S|} Y`. -/
lemma mean_gen (hw : w ^ 2 = 1) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ t in T..2 * T, (Phi S M w t : ℂ) * ee (-(t * Real.log n))) -
        T * ((1 / (M : ℂ)) ^ S.card *
          ∑ X ∈ (Fintype.piFinset (fun _ : S => range M ×ˢ range M)).filter
            (fun X => Aof X = Bof X * n), coefX S w X)‖ ≤
      4 * (M : ℝ) ^ S.card * Ybd M S := by
  set P := Fintype.piFinset (fun _ : S => range M ×ˢ range M)
  have habs : |w| = 1 := by
    have := sq_abs w; rw [hw] at this
    nlinarith [abs_nonneg w, sq_nonneg (|w| - 1), sq_nonneg (|w| + 1)]
  have hcoef : ∀ X, ‖coefX S w X‖ = 1 := fun X => by
    unfold coefX; rw [norm_prod]; simp [habs]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hY0 : 0 < Ybd M S := by
    unfold Ybd; exact Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hS p hp).pos) _
  -- termwise integrals
  have hint : ∀ X : S → ℕ × ℕ, (∫ t in T..2 * T, ee (t * lam S X) * ee (-(t * Real.log n))) =
      ∫ t in T..2 * T, ee ((lam S X - Real.log n) * t) := fun X => by
    congr 1; funext t; rw [← ee_add]; ring_nf
  have hexp : (fun t => (Phi S M w t : ℂ) * ee (-(t * Real.log n))) = fun t =>
      ∑ X ∈ P, (1 / (M : ℂ)) ^ S.card * coefX S w X *
        (ee (t * lam S X) * ee (-(t * Real.log n))) := by
    funext t; rw [Phi_expand, Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ => by ring
  rw [hexp, intervalIntegral.integral_finsetSum (fun X _ => by
    apply Continuous.intervalIntegrable; have := continuous_ee; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, hint]
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- each term
  have hterm : ∀ X ∈ P, ‖(1 / (M : ℂ)) ^ S.card * coefX S w X *
      (∫ t in T..2 * T, ee ((lam S X - Real.log n) * t)) -
      T * ((1 / (M : ℂ)) ^ S.card * if Aof X = Bof X * n then coefX S w X else 0)‖ ≤
      (1 / (M : ℝ)) ^ S.card * (4 * Ybd M S) := by
    intro X hX
    have hA1 : 1 ≤ Aof X := prod_pow_pos hS _
    have hB1 : 1 ≤ Bof X := prod_pow_pos hS _
    have hlamX := lam_eq hS X
    by_cases hz : Aof X = Bof X * n
    · rw [if_pos hz]
      have : lam S X - Real.log n = 0 := by
        rw [hlamX, sub_sub, ← Real.log_mul (by exact_mod_cast (by omega : Bof X ≠ 0))
          (by exact_mod_cast (by omega : n ≠ 0))]
        rw [show ((Bof X : ℝ) * n) = ((Bof X * n : ℕ) : ℝ) by push_cast; ring, ← hz, sub_self]
      rw [this]
      simp only [zero_mul, ee_zero, intervalIntegral.integral_const]
      have : ((2 * T - T) • (1 : ℂ)) = (T : ℂ) := by
        rw [Complex.real_smul, mul_one]; push_cast; ring
      rw [this, show (1 / (M : ℂ)) ^ S.card * coefX S w X * (T : ℂ) -
        T * ((1 / (M : ℂ)) ^ S.card * coefX S w X) = 0 by ring, norm_zero]
      exact mul_nonneg (by positivity) (by linarith)
    · rw [if_neg hz, mul_zero, mul_zero, sub_zero, norm_mul, norm_mul, hcoef, mul_one]
      have hne : lam S X - Real.log n ≠ 0 := by
        rw [hlamX, sub_sub, ← Real.log_mul (by exact_mod_cast (by omega : Bof X ≠ 0))
          (by exact_mod_cast (by omega : n ≠ 0))]
        intro h0
        have h1 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hA1 : (0:ℝ) < Aof X))
          (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < (Bof X : ℝ) * n)) (sub_eq_zero.mp h0)
        exact hz (by exact_mod_cast h1)
      have hsep := log_sep (a := Aof X) (b := Bof X * n) hA1 (Nat.one_le_iff_ne_zero.mpr
        (by positivity)) hz (Aof_le M hS X hX)
      rw [show (1 / (M : ℂ)) ^ S.card = (((1 / (M : ℝ)) ^ S.card : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_integral_ee_le _ _ _ hne).trans ?_
      have hl : 1 / (2 * Ybd M S) ≤ |lam S X - Real.log n| := by
        rw [hlamX, sub_sub]; push_cast at hsep
        rwa [Real.log_mul (by exact_mod_cast (by omega : Bof X ≠ 0))
          (by exact_mod_cast (by omega : n ≠ 0))] at hsep
      rw [div_le_iff₀ (abs_pos.mpr hne)]
      calc (2 : ℝ) = 4 * Ybd M S * (1 / (2 * Ybd M S)) := by field_simp; ring
        _ ≤ 4 * Ybd M S * |lam S X - Real.log n| := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (P.card : ℝ) = (M : ℝ) ^ (2 * S.card) := by
      simp [P, Fintype.card_piFinset, Finset.card_product, pow_mul]
      ring
    rw [hcard, one_div, inv_pow, pow_mul]
    field_simp
    ring_nf
    exact le_rfl

/-- Summing the zero-frequency weights: for `n = ∏ p^{e_p}`,
`∑_{X ∈ Z(n)} coefX X = ∏_p (M − e_p) w^{e_p}`. -/
lemma zero_sum (hw : w ^ 2 = 1) (e : S → ℕ) :
    ∑ X ∈ (Fintype.piFinset (fun _ : S => range M ×ˢ range M)).filter
        (fun X => Aof X = Bof X * ∏ p : S, (p : ℕ) ^ e p), coefX S w X =
      ∏ p : S, (((M - e p : ℕ) : ℂ) * (w : ℂ) ^ e p) := by
  simp_rw [A_eq_iff hS]
  rw [Finset.sum_filter]
  unfold coefX
  have : ∀ X : S → ℕ × ℕ, (if ∀ p, (X p).1 = (X p).2 + e p then
      ∏ p, (w : ℂ) ^ ((X p).1 + (X p).2) else 0) =
      ∏ p, (if (X p).1 = (X p).2 + e p then (w : ℂ) ^ ((X p).1 + (X p).2) else 0) := by
    intro X
    rw [Finset.prod_ite_zero]
    simp
  simp_rw [this]
  rw [← Finset.prod_univ_sum (t := fun _ : S => range M ×ˢ range M)
    (f := fun p x => if x.1 = x.2 + e p then (w : ℂ) ^ (x.1 + x.2) else 0)]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hw2 : (w : ℂ) ^ 2 = 1 := by exact_mod_cast hw
  rw [Finset.sum_product_right]
  have : ∀ l ∈ range M, (∑ j ∈ range M, if j = l + e p then (w : ℂ) ^ (j + l) else 0) =
      if l + e p < M then (w : ℂ) ^ e p else 0 := by
    intro l _
    rw [Finset.sum_ite_eq' (range M) (l + e p)]
    simp only [Finset.mem_range]
    split_ifs
    · rw [show l + e p + l = e p + 2 * l by ring, pow_add, pow_mul, hw2, one_pow, mul_one]
    · rfl
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (range M).filter (fun l => l + e p < M) = range (M - e p) := by
    ext l; simp; omega
  rw [this, Finset.card_range]

/-- `∫_T^{2T} Φ = T + O(4 M^{|S|} Y)`. -/
lemma mean_one (hw : w ^ 2 = 1) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ‖(∫ t in T..2 * T, (Phi S M w t : ℂ)) - T‖ ≤ 4 * (M : ℝ) ^ S.card * Ybd M S := by
  have h := mean_gen M w hS hw hM hT (n := 1) le_rfl
  have hz := zero_sum M w hS hw (fun _ => 0)
  simp only [pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at hz
  simp only [Nat.cast_one, Real.log_one, mul_zero, neg_zero, ee_zero, mul_one] at h
  rw [hz] at h
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← mul_pow,
    show 1 / (M : ℂ) * M = 1 by field_simp, one_pow, mul_one] at h
  exact h

/-- For `q ∈ S`: `∫_T^{2T} Φ(t) e^{−it log q^k} = T (M−k)/M w^k + O(4 M^{|S|} Y)`. -/
lemma mean_pow_mem (hw : w ^ 2 = 1) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) {q : ℕ} (hq : q ∈ S)
    (k : ℕ) :
    ‖(∫ t in T..2 * T, (Phi S M w t : ℂ) * ee (-(t * Real.log (q ^ k : ℕ)))) -
        T * ((((M - k : ℕ) : ℂ) / M) * (w : ℂ) ^ k)‖ ≤ 4 * (M : ℝ) ^ S.card * Ybd M S := by
  set q' : S := ⟨q, hq⟩
  set e : S → ℕ := fun p => if p = q' then k else 0
  have hn : q ^ k = ∏ p : S, (p : ℕ) ^ e p := by
    simp only [e]
    have : ∀ p : S, (p : ℕ) ^ (if p = q' then k else 0) = if p = q' then (p : ℕ) ^ k else 1 := by
      intro p; split_ifs <;> simp
    simp_rw [this]
    rw [Fintype.prod_ite_eq']
  have h := mean_gen M w hS hw hM hT (n := q ^ k) (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (hS q hq).ne_zero))
  rw [hn, zero_sum M w hS hw e] at h
  rw [hn]
  have hp : ∏ p : S, (((M - e p : ℕ) : ℂ) * (w : ℂ) ^ e p) =
      (((M - k : ℕ) : ℂ) * (w : ℂ) ^ k) * (M : ℂ) ^ (S.card - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q')]
    congr 1
    · simp [e]
    · rw [Finset.prod_congr rfl (g := fun _ => (M : ℂ)) (fun p hp => by
        have : p ≠ q' := Finset.ne_of_mem_erase hp
        simp [e, this]), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_coe]
  rw [hp] at h
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hc : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hq⟩
  have : (1 / (M : ℂ)) ^ S.card * (((M - k : ℕ) : ℂ) * (w : ℂ) ^ k * (M : ℂ) ^ (S.card - 1)) =
      (((M - k : ℕ) : ℂ) / M) * (w : ℂ) ^ k := by
    obtain ⟨c, hc'⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by omega⟩
    rw [hc', Nat.add_sub_cancel, pow_succ, one_div, inv_pow]
    field_simp
  rw [this] at h
  exact h

/-- For a prime `q ∉ S` and `k ≥ 1`: `∫_T^{2T} Φ(t) e^{−it log q^k} = O(4 M^{|S|} Y)`. -/
lemma mean_pow_not_mem (hw : w ^ 2 = 1) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) {q : ℕ}
    (hq : q.Prime) (hqS : q ∉ S) {k : ℕ} (hk : 1 ≤ k) :
    ‖∫ t in T..2 * T, (Phi S M w t : ℂ) * ee (-(t * Real.log (q ^ k : ℕ)))‖ ≤
      4 * (M : ℝ) ^ S.card * Ybd M S := by
  have h := mean_gen M w hS hw hM hT (n := q ^ k) (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ hq.ne_zero))
  have hempty : (Fintype.piFinset (fun _ : S => range M ×ˢ range M)).filter
      (fun X => Aof X = Bof X * q ^ k) = ∅ := by
    refine Finset.filter_false_of_mem fun X _ hX => ?_
    have hd : q ∣ Aof X := by
      rw [hX]; exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
    unfold Aof at hd
    obtain ⟨p, _, hp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
    have := (Nat.prime_dvd_prime_iff_eq hq (hS p p.2)).mp (hq.dvd_of_dvd_pow hp)
    exact hqS (this ▸ p.2)
  rw [hempty, Finset.sum_empty, mul_zero, mul_zero, sub_zero] at h
  exact h

/-! ### Choosing a point from a positive weight -/

omit hS in
/-- If `Φ ≥ 0` is continuous with `∫Φ > 0` and `g` is continuous, some `t ∈ [a,b]` has
`g t ≥ (∫Φg)/(∫Φ)`. -/
lemma exists_ge_of_weight {Φ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hΦ : Continuous Φ)
    (hg : Continuous g) (hΦ0 : ∀ t, 0 ≤ Φ t) {c : ℝ}
    (hc : c * (∫ t in a..b, Φ t) < ∫ t in a..b, Φ t * g t) :
    ∃ t ∈ Set.Icc a b, c < g t := by
  by_contra hne
  push_neg at hne
  have : (∫ t in a..b, Φ t * g t) ≤ ∫ t in a..b, Φ t * c := by
    refine intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (hne t ht) (hΦ0 t)
  rw [intervalIntegral.integral_mul_const] at this
  linarith

omit hS in
lemma exists_le_of_weight {Φ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hΦ : Continuous Φ)
    (hg : Continuous g) (hΦ0 : ∀ t, 0 ≤ Φ t) {c : ℝ}
    (hc : (∫ t in a..b, Φ t * g t) < c * (∫ t in a..b, Φ t)) :
    ∃ t ∈ Set.Icc a b, g t < c := by
  obtain ⟨t, ht, h⟩ := exists_ge_of_weight (g := fun t => -g t) hab hΦ hg.neg hΦ0 (c := -c)
    (by
      have : (∫ t in a..b, Φ t * -g t) = -∫ t in a..b, Φ t * g t := by
        rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
      rw [this]; linarith)
  exact ⟨t, ht, by linarith⟩

end LeanClassics.LittlewoodOmega
