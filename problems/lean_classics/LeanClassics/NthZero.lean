/-
The n-th zero of the Riemann zeta function: γ_n ~ 2πn / log n.

Let γ_n be the ordinate of the n-th nontrivial zero of ζ in the upper half plane, the zeros being
listed by increasing imaginary part and counted with multiplicity. Equivalently
γ_n = inf {T : N(T) ≥ n}, where N(T) counts the zeros with 0 < Im ρ ≤ T. Then

  γ_n · log n / (2πn) → 1,   i.e.   γ_n ~ 2πn / log n.

This is the inversion of the Riemann–von Mangoldt formula N(T) = (T/2π) log(T/2π) − T/2π + O(log T)
(`LeanClassics.RvM.Ncount_zero_sub_F`): with h(T) = (T/2π) log T,
  * N(γ_n − 1) < n ≤ N(γ_n + 1), from the definition of the infimum and monotonicity of N;
  * so n / h(γ_n) → 1, since F(T ± 1) + O(log T) ~ h(T);
  * and log n = log h(γ_n) + o(1) = log γ_n + log log γ_n − log 2π + o(1) ~ log γ_n.

The final statements (`nth_zero_asymptotic`, `nth_zero_isEquivalent`) use only Mathlib's
`riemannZeta`, `analyticOrderAt`, `finsum` and `sInf`.
-/
import LeanClassics.RiemannVonMangoldt

open Filter Topology Asymptotics
open Zeta23 Zeta23.RvM LeanClassics.RvM

noncomputable section

namespace LeanClassics.NthZero

/-- h(T) = (T/2π) log T, the leading term of N(T). -/
def h (T : ℝ) : ℝ := T / (2 * Real.pi) * Real.log T

/-- γ_n = inf {T : N(T) ≥ n}: the ordinate of the n-th zero, counted with multiplicity. -/
def gammaN (n : ℕ) : ℝ := sInf {T : ℝ | n ≤ Ncount 0 T}

lemma h_pos {T : ℝ} (hT : 1 < T) : 0 < h T :=
  mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos hT)

lemma tendsto_h_atTop : Tendsto h atTop atTop := by
  have hpi : 0 < 2 * Real.pi := by positivity
  exact (tendsto_id.atTop_div_const hpi).atTop_mul_atTop₀ Real.tendsto_log_atTop

lemma tendsto_F_div_h : Tendsto (fun T => F T / h T) atTop (𝓝 1) := by
  have hk : Tendsto (fun T => 1 - (Real.log (2 * Real.pi) + 1) * (Real.log T)⁻¹) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul
      (Real.log (2 * Real.pi) + 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine hk.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hT0 : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos hT
  have hpi : 0 < 2 * Real.pi := by positivity
  have hl' := hl.ne'
  have hT0' := hT0.ne'
  unfold F h
  rw [Real.log_div hT0' hpi.ne']
  field_simp
  ring

lemma tendsto_log_div_h : Tendsto (fun T => Real.log T / h T) atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => 2 * Real.pi / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hl := (Real.log_pos hT).ne'
  have hT0 : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  unfold h
  field_simp

lemma tendsto_one_add_div (s : ℝ) : Tendsto (fun T : ℝ => 1 + s / T) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := s)).div_atTop tendsto_id)

lemma tendsto_log_shift_sub (s : ℝ) :
    Tendsto (fun T => Real.log (T + s) - Real.log T) atTop (𝓝 0) := by
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_one_add_div s)
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-s))] with T hT
  have hT0 : 0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hTs : 0 < T + s := by have := lt_of_le_of_lt (le_max_right _ _) hT; linarith
  simp only [Function.comp]
  rw [← Real.log_div hTs.ne' hT0.ne']
  congr 1
  field_simp

lemma tendsto_h_shift (s : ℝ) : Tendsto (fun T => h (T + s) / h T) atTop (𝓝 1) := by
  have hB : Tendsto (fun T => 1 + (Real.log (T + s) - Real.log T) * (Real.log T)⁻¹) atTop
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_log_shift_sub s).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop))
  have := (tendsto_one_add_div s).mul hB
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hT0 : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have hl := (Real.log_pos hT).ne'
  unfold h
  field_simp
  ring

/-- (F(T+s) + c log(T+s)) / h(T) → 1 for fixed s, c. -/
lemma tendsto_shift_div_h (s c : ℝ) :
    Tendsto (fun T => (F (T + s) + c * Real.log (T + s)) / h T) atTop (𝓝 1) := by
  have hs : Tendsto (fun T : ℝ => T + s) atTop atTop := tendsto_atTop_add_const_right _ s tendsto_id
  have h1 := (tendsto_F_div_h.comp hs).add ((tendsto_log_div_h.comp hs).const_mul c)
  have h2 := h1.mul (tendsto_h_shift s)
  simp only [mul_zero, add_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (1 - s)] with T hT hTs
  have hh := (h_pos (by linarith : 1 < T + s)).ne'
  have hh' := (h_pos hT).ne'
  simp only [Function.comp]
  field_simp

lemma tendsto_shift_atTop (s c : ℝ) :
    Tendsto (fun T => F (T + s) + c * Real.log (T + s)) atTop atTop := by
  have := Filter.Tendsto.pos_mul_atTop one_pos (tendsto_shift_div_h s c) tendsto_h_atTop
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  exact div_mul_cancel₀ _ (h_pos hT).ne'

lemma Ncount_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : Ncount 0 T = 0 := by
  unfold Ncount
  have : zerosIn 0 T = ∅ := by
    ext ρ
    simp only [zerosIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩
    linarith
  rw [this, finsum_mem_empty]

/-- **γ_n · log n / (2πn) → 1**, against zeta23's counting function. -/
theorem gammaN_tendsto :
    Tendsto (fun n : ℕ => gammaN n * Real.log n / (2 * Real.pi * n)) atTop (𝓝 1) := by
  obtain ⟨C, T₀, hRvM⟩ := Ncount_zero_sub_F
  have hne : ∀ n : ℕ, ({T : ℝ | n ≤ Ncount 0 T}).Nonempty := by
    intro n
    obtain ⟨T, hT1, hT2⟩ := (((tendsto_shift_atTop 0 (-C)).eventually_ge_atTop (n : ℝ)).and
      (eventually_ge_atTop T₀)).exists
    refine ⟨T, ?_⟩
    have h1 := (abs_le.1 (hRvM T hT2)).1
    simp only [add_zero] at hT1
    show n ≤ Ncount 0 T
    exact_mod_cast (show (n : ℝ) ≤ Ncount 0 T by linarith)
  have hbdd : ∀ n : ℕ, 1 ≤ n → BddBelow {T : ℝ | n ≤ Ncount 0 T} := by
    intro n hn
    refine ⟨0, fun T hT => ?_⟩
    by_contra hlt
    push Not at hlt
    have h0 := Ncount_zero_of_nonpos hlt.le
    simp only [Set.mem_ofPred_eq] at hT
    omega
  have hup : ∀ n : ℕ, ∀ T, gammaN n < T → n ≤ Ncount 0 T := by
    intro n T hT
    obtain ⟨T', hT'S, hT'T⟩ := exists_lt_of_csInf_lt (hne n) hT
    exact le_trans hT'S (Ncount_mono le_rfl hT'T.le)
  have hlow : ∀ n : ℕ, 1 ≤ n → ∀ T, T < gammaN n → Ncount 0 T < n := by
    intro n hn T hT
    have := notMem_of_lt_csInf hT (hbdd n hn)
    simpa using this
  have hγ : Tendsto gammaN atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [eventually_gt_atTop (Ncount 0 B)] with n hn
    by_contra hlt
    push Not at hlt
    have := hup n B hlt
    omega
  -- n / h(γ_n) → 1
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / h (gammaN n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_shift_div_h (-1) (-C)).comp hγ)
      ((tendsto_shift_div_h 1 C).comp hγ) ?_ ?_
    · filter_upwards [hγ.eventually_gt_atTop (max 2 (T₀ + 1)), eventually_ge_atTop 1]
        with n hn hn1
      have hg2 : 2 < gammaN n := lt_of_le_of_lt (le_max_left _ _) hn
      have hgT : T₀ + 1 < gammaN n := lt_of_le_of_lt (le_max_right _ _) hn
      have hh := h_pos (by linarith : 1 < gammaN n)
      simp only [Function.comp]
      rw [div_le_div_iff_of_pos_right hh]
      have h1 := (abs_le.1 (hRvM (gammaN n + -1) (by linarith))).1
      have h2' := hlow n hn1 (gammaN n + -1) (by linarith)
      have h2 : (Ncount 0 (gammaN n + -1) : ℝ) < n := by exact_mod_cast h2'
      linarith
    · filter_upwards [hγ.eventually_gt_atTop (max 2 T₀)] with n hn
      have hg2 : 2 < gammaN n := lt_of_le_of_lt (le_max_left _ _) hn
      have hgT : T₀ < gammaN n := lt_of_le_of_lt (le_max_right _ _) hn
      have hh := h_pos (by linarith : 1 < gammaN n)
      simp only [Function.comp]
      rw [div_le_div_iff_of_pos_right hh]
      have h1 := (abs_le.1 (hRvM (gammaN n + 1) (by linarith))).2
      have h2' := hup n (gammaN n + 1) (by linarith)
      have h2 : (n : ℝ) ≤ Ncount 0 (gammaN n + 1) := by exact_mod_cast h2'
      linarith
  -- log n / log γ_n → 1
  have hlogγ : Tendsto (fun n => Real.log (gammaN n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hγ
  have hinv := tendsto_inv_atTop_zero.comp hlogγ
  have hll := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlogγ
  have hlr : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / h (gammaN n))) atTop (𝓝 0) := by
    simpa using hr.log one_ne_zero
  have hq : Tendsto (fun n : ℕ => 1 + Real.log ((n : ℝ) / h (gammaN n)) * (Real.log (gammaN n))⁻¹
      - Real.log (2 * Real.pi) * (Real.log (gammaN n))⁻¹
      + Real.log (Real.log (gammaN n)) / Real.log (gammaN n)) atTop (𝓝 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).add (hlr.mul hinv)).sub
      (hinv.const_mul (Real.log (2 * Real.pi)))).add hll
    simpa using this
  have hfin := hq.mul (hr.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at hfin
  refine hfin.congr' ?_
  filter_upwards [hγ.eventually_gt_atTop 2, eventually_ge_atTop 1] with n hn hn1
  have hγ0 : 0 < gammaN n := by linarith
  have hlγ : 0 < Real.log (gammaN n) := Real.log_pos (by linarith)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hh := h_pos (by linarith : 1 < gammaN n)
  have hlogh : Real.log (h (gammaN n))
      = Real.log (gammaN n) - Real.log (2 * Real.pi) + Real.log (Real.log (gammaN n)) := by
    unfold h
    rw [Real.log_mul (div_pos hγ0 hpi).ne' hlγ.ne', Real.log_div hγ0.ne' hpi.ne']
  rw [Real.log_div hn0.ne' hh.ne', hlogh]
  have hlγ' := hlγ.ne'
  have hn0' := hn0.ne'
  have hpi' := hpi.ne'
  unfold h
  field_simp
  ring

/-- The counting function written with Mathlib's objects only. -/
lemma finsum_eq_Ncount (T : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderAt riemannZeta ρ).toNat) = Ncount 0 T := by
  have hset : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}
      = zerosIn 0 T := by
    ext ρ
    simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
  rw [hset]
  rfl

/-- **The n-th zero of ζ.** Let γ_n = inf {T : N(T) ≥ n}, where N(T) counts with multiplicity the
zeros ρ of the Riemann zeta function with 0 < Re ρ < 1 and 0 < Im ρ ≤ T; for n ≥ 1 this is the
ordinate of the n-th zero in the upper half of the critical strip, listed by height with
multiplicity. Then γ_n · log n / (2πn) → 1. -/
theorem nth_zero_asymptotic :
    Tendsto (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat}
        * Real.log n / (2 * Real.pi * n)) atTop (𝓝 1) := by
  simp only [finsum_eq_Ncount]
  exact gammaN_tendsto

/-- **γ_n ~ 2πn / log n**, as an asymptotic equivalence. -/
theorem nth_zero_isEquivalent :
    (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat})
      ~[atTop] (fun n : ℕ => 2 * Real.pi * n / Real.log n) := by
  simp only [finsum_eq_Ncount]
  refine isEquivalent_of_tendsto_one ?_
  refine gammaN_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hl' := hl.ne'
  change gammaN n * Real.log n / (2 * Real.pi * n) = gammaN n / (2 * Real.pi * n / Real.log n)
  field_simp

end LeanClassics.NthZero
