import Mathlib

/-!
Partial Li, rung L2 (problems/partial_li/LEAN_PLAN.md): zero sums from a zero-count bound, as in
problems/partial_li/PROOF.md §2. Abstract: a finite family of points with weights `m` and heights `h`,
counted by `cnt`. No ζ here; L3 instantiates the family with the zeros in a window.

* `abel_eq`: summation by parts, Σ m·G(h) = G(b)·C(b) − ∫ₐᵇ G′ C, for points in (a, b].
* `abel_le` / `abel_ge`: if G is decreasing, G(b) ≥ 0 and C ≤ U (resp. L ≤ C) on [a, b], the sum is at most
  G(b)U(b) − ∫ G′U (resp. at least G(b)L(b) − ∫ G′L), with ∫ G′U given by an antiderivative P.
* `sum_inv_pow_four_le`: with the two-sided count of a zero set obeying the Hasanalizade–Shen–Wong bound
  |N − M| ≤ E (M t = (t/2π) log(t/2πe), E t = 0.4 log t + 11), Σ_{T<γ≤R} γ⁻⁴ ≤ S4two T.
* `sum_inv_sq_ge`: likewise Σ_{Y<γ≤R} γ⁻² ≥ S2two Y + tail R, with `tendsto_tail` : tail R → 0.

(S4two, S2two are twice PROOF.md's S4up, S2lo: the count here is two-sided.)
-/

open Real MeasureTheory intervalIntegral Set Filter Topology

noncomputable section

namespace LeanClassics.PartialLi

/-! ### Summation by parts over a finite family -/

/-- Weighted count of the points of `s` at height ≤ t. -/
def cnt {ι : Type*} (s : Finset ι) (m h : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, m i * (if h i ≤ t then 1 else 0)

lemma ii_ind {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (x : ℝ) :
    IntervalIntegrable (fun t => g t * (if x ≤ t then 1 else 0)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have := ((hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).indicator (measurableSet_Ici (a := x))
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioc
  by_cases hx : x ≤ t <;> simp [indicator, hx]

lemma integral_ind {g : ℝ → ℝ} {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ∫ t in a..b, g t * (if x ≤ t then 1 else 0) = ∫ t in x..b, g t := by
  have hi := ii_ind (hax.trans hxb) hg x
  rw [← integral_add_adjacent_intervals (hi.mono_set (by
      rw [uIcc_of_le hax, uIcc_of_le (hax.trans hxb)]; exact Icc_subset_Icc le_rfl hxb))
    (hi.mono_set (by
      rw [uIcc_of_le hxb, uIcc_of_le (hax.trans hxb)]; exact Icc_subset_Icc hax le_rfl))]
  have h0 : ∫ t in a..x, g t * (if x ≤ t then 1 else 0) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (((countable_singleton x).ae_notMem volume).mono
      fun t ht hmem => ?_)]
    · simp
    · rw [uIoc_of_le hax] at hmem
      have : ¬ x ≤ t := fun h => ht (le_antisymm hmem.2 h)
      simp [this]
  rw [h0, zero_add]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hxb] at ht
  simp [ht.1]

lemma ii_cnt {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => g t * cnt s m h t) volume a b := by
  have e : (fun t => g t * cnt s m h t) =
      ∑ i ∈ s, fun t => m i * (g t * (if h i ≤ t then 1 else 0)) := by
    funext t; simp only [Finset.sum_apply, cnt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; exact IntervalIntegrable.sum s fun i _ => (ii_ind hab hg (h i)).const_mul (m i)

theorem abel_eq {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {G g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ i ∈ s, a < h i ∧ h i ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) (hg : ContinuousOn g (Icc a b)) :
    ∑ i ∈ s, m i * G (h i) = G b * cnt s m h b - ∫ t in a..b, g t * cnt s m h t := by
  have hcb : cnt s m h b = ∑ i ∈ s, m i := by
    unfold cnt; exact Finset.sum_congr rfl fun i hi => by simp [(hs i hi).2]
  have hint : ∀ i ∈ s, IntervalIntegrable
      (fun t => m i * (g t * (if h i ≤ t then 1 else 0))) volume a b :=
    fun i _ => (ii_ind hab hg (h i)).const_mul (m i)
  have hsplit : (fun t => g t * cnt s m h t) =
      fun t => ∑ i ∈ s, m i * (g t * (if h i ≤ t then 1 else 0)) := by
    funext t; unfold cnt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, integral_finsetSum hint, hcb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hsub : uIcc (h i) b ⊆ Icc a b := by
    rw [uIcc_of_le (hs i hi).2]; exact Icc_subset_Icc (hs i hi).1.le le_rfl
  rw [intervalIntegral.integral_const_mul, integral_ind (hs i hi).1.le (hs i hi).2 hg,
    integral_eq_sub_of_hasDerivAt (fun t ht => hG t (hsub ht)) ((hg.mono hsub).intervalIntegrable)]
  ring

theorem abel_le {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {G g U P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ i ∈ s, a < h i ∧ h i ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) (hg : ContinuousOn g (Icc a b))
    (hgn : ∀ t ∈ Icc a b, g t ≤ 0) (hGb : 0 ≤ G b)
    (hU : ContinuousOn U (Icc a b)) (hP : ∀ t ∈ Icc a b, HasDerivAt P (g t * U t) t)
    (hC : ∀ t ∈ Icc a b, cnt s m h t ≤ U t) :
    ∑ i ∈ s, m i * G (h i) ≤ G b * U b - (P b - P a) := by
  rw [abel_eq s m h hab hs hG hg]
  have hgU : IntervalIntegrable (fun t => g t * U t) volume a b := (hg.mul hU).intervalIntegrable_of_Icc hab
  have h1 : ∫ t in a..b, g t * U t ≤ ∫ t in a..b, g t * cnt s m h t :=
    integral_mono_on hab hgU (ii_cnt s m h hab hg)
      fun t ht => mul_le_mul_of_nonpos_left (hC t ht) (hgn t ht)
  have h2 : ∫ t in a..b, g t * U t = P b - P a :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hP t (by rwa [uIcc_of_le hab] at ht)) hgU
  have h3 := mul_le_mul_of_nonneg_left (hC b ⟨hab, le_rfl⟩) hGb
  linarith

theorem abel_ge {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {G g L P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ i ∈ s, a < h i ∧ h i ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) (hg : ContinuousOn g (Icc a b))
    (hgn : ∀ t ∈ Icc a b, g t ≤ 0) (hGb : 0 ≤ G b)
    (hL : ContinuousOn L (Icc a b)) (hP : ∀ t ∈ Icc a b, HasDerivAt P (g t * L t) t)
    (hC : ∀ t ∈ Icc a b, L t ≤ cnt s m h t) :
    G b * L b - (P b - P a) ≤ ∑ i ∈ s, m i * G (h i) := by
  rw [abel_eq s m h hab hs hG hg]
  have hgL : IntervalIntegrable (fun t => g t * L t) volume a b := (hg.mul hL).intervalIntegrable_of_Icc hab
  have h1 : ∫ t in a..b, g t * cnt s m h t ≤ ∫ t in a..b, g t * L t :=
    integral_mono_on hab (ii_cnt s m h hab hg) hgL
      fun t ht => mul_le_mul_of_nonpos_left (hC t ht) (hgn t ht)
  have h2 : ∫ t in a..b, g t * L t = P b - P a :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hP t (by rwa [uIcc_of_le hab] at ht)) hgL
  have h3 := mul_le_mul_of_nonneg_left (hC b ⟨hab, le_rfl⟩) hGb
  linarith

/-! ### The explicit count: main term M and error E -/

/-- M t = (t/2π)(log t − log 2π − 1), the Riemann–von Mangoldt main term. -/
def Mf (t : ℝ) : ℝ := t / (2 * π) * (log t - log (2 * π) - 1)

/-- E t = 0.4 log t + 11, the loosened Hasanalizade–Shen–Wong error (PROOF.md §1). -/
def Ef (t : ℝ) : ℝ := 2 / 5 * log t + 11

lemma hasDerivAt_Mf {t : ℝ} (ht : 0 < t) : HasDerivAt Mf ((log t - log (2 * π)) / (2 * π)) t := by
  have h := ((hasDerivAt_id t).div_const (2 * π)).mul
    (((Real.hasDerivAt_log ht.ne').sub_const (log (2 * π))).sub_const 1)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma hasDerivAt_Ef {t : ℝ} (ht : 0 < t) : HasDerivAt Ef (2 / 5 / t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').const_mul (2 / 5)).add_const 11
  refine h.congr_deriv ?_
  field_simp

lemma d_inv_pow {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    HasDerivAt (fun t : ℝ => (t ^ (k + 1))⁻¹) (-((k : ℝ) + 1) * (t ^ (k + 2))⁻¹) t := by
  have h := (hasDerivAt_pow (k + 1) t).inv (pow_ne_zero _ ht)
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-! ### Σ γ⁻⁴ over T < γ ≤ R -/

/-- Twice PROOF.md's S4up: (log(T/2π)/3 + 1/9)/(πT³) + (1.6 log T + 44.2)/T⁴. -/
def S4two (T : ℝ) : ℝ := ((log T - log (2 * π)) / 3 + 1 / 9) / (π * T ^ 3) + (8 / 5 * log T + 221 / 5) / T ^ 4

theorem sum_inv_pow_four_le {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {T R : ℝ}
    (hT : 2 * π ≤ T) (hTR : T ≤ R) (hs : ∀ i ∈ s, T < h i ∧ h i ≤ R)
    (hC : ∀ t ∈ Icc T R, cnt s m h t ≤ 2 * (Mf t - Mf T + Ef t + Ef T)) :
    ∑ i ∈ s, m i * (h i ^ 4)⁻¹ ≤ S4two T := by
  have hpi := Real.pi_pos
  have hpos : ∀ t ∈ Icc T R, 0 < t := fun t ht => by linarith [ht.1]
  set U : ℝ → ℝ := fun t => 2 * (Mf t - Mf T + Ef t + Ef T) with hUdef
  set K : ℝ → ℝ := fun t =>
    2 * (-(1 / (2 * π)) * (t ^ 3)⁻¹ * ((log t - log (2 * π)) / 3 + 1 / 9) - 1 / 10 * (t ^ 4)⁻¹)
    with hKdef
  have hU : ∀ t ∈ Icc T R,
      HasDerivAt U (2 * ((log t - log (2 * π)) / (2 * π) + 2 / 5 / t)) t := fun t ht => by
    have := ((((hasDerivAt_Mf (hpos t ht)).sub_const (Mf T)).add (hasDerivAt_Ef (hpos t ht))).add_const
      (Ef T)).const_mul 2
    simpa [U] using this
  have hG : ∀ t ∈ Icc T R, HasDerivAt (fun t : ℝ => (t ^ 4)⁻¹) (-4 * (t ^ 5)⁻¹) t := fun t ht => by
    have := d_inv_pow (hpos t ht).ne' 3; norm_num at this ⊢; exact this
  have hK : ∀ t ∈ Icc T R,
      HasDerivAt K ((t ^ 4)⁻¹ * (2 * ((log t - log (2 * π)) / (2 * π) + 2 / 5 / t))) t := fun t ht => by
    have ht0 := (hpos t ht).ne'
    have h3 := d_inv_pow ht0 2
    have h4 := d_inv_pow ht0 3
    have hl := (((Real.hasDerivAt_log ht0).sub_const (log (2 * π))).div_const 3).add_const (1 / 9)
    have := (((h3.const_mul (-(1 / (2 * π)))).mul hl).sub (h4.const_mul (1 / 10))).const_mul 2
    refine this.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hle := abel_le s m h (G := fun t => (t ^ 4)⁻¹) (g := fun t => -4 * (t ^ 5)⁻¹) (U := U)
    (P := fun t => (t ^ 4)⁻¹ * U t - K t) hTR hs hG
    (by
      apply ContinuousOn.mul continuousOn_const
      exact ((continuous_pow 5).continuousOn).inv₀ fun t ht => pow_ne_zero _ (hpos t ht).ne')
    (fun t ht => by
      have : 0 < (t ^ 5)⁻¹ := by have := hpos t ht; positivity
      linarith)
    (by have := hpos R ⟨hTR, le_rfl⟩; positivity)
    (fun t ht => (hU t ht).continuousAt.continuousWithinAt)
    (fun t ht => (((hG t ht).mul (hU t ht)).sub (hK t ht)).congr_deriv (by ring))
    hC
  have hR := hpos R ⟨hTR, le_rfl⟩
  have hT0 := hpos T ⟨le_rfl, hTR⟩
  have hKR : K R ≤ 0 := by
    have hlog : log (2 * π) ≤ log R := Real.log_le_log (by positivity) (hT.trans hTR)
    have h1 : 0 ≤ (1 / (2 * π)) * (R ^ 3)⁻¹ * ((log R - log (2 * π)) / 3 + 1 / 9) := by
      have : 0 ≤ (log R - log (2 * π)) / 3 + 1 / 9 := by linarith
      positivity
    have h2 : 0 ≤ 1 / 10 * (R ^ 4)⁻¹ := by positivity
    rw [hKdef]; simp only; linarith
  have heq : (T ^ 4)⁻¹ * U T - K T = S4two T := by
    rw [hUdef, hKdef]; simp only [S4two, Ef]; field_simp; ring
  linarith

/-! ### Σ γ⁻² over Y < γ ≤ R -/

/-- Twice PROOF.md's S2lo: (log(Y/2π) + 1)/(πY) − (1.6 log Y + 44.4)/Y². -/
def S2two (Y : ℝ) : ℝ := (log Y - log (2 * π) + 1) / (π * Y) - (8 / 5 * log Y + 222 / 5) / Y ^ 2

/-- The finite-R correction in `sum_inv_sq_ge`; it tends to 0 (`tendsto_tail`). -/
def tail (R : ℝ) : ℝ := -(1 / π) * R⁻¹ * (log R - log (2 * π) + 1) + 2 / 5 * (R ^ 2)⁻¹

theorem sum_inv_sq_ge {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {Y R : ℝ}
    (hY : 0 < Y) (hYR : Y ≤ R) (hs : ∀ i ∈ s, Y < h i ∧ h i ≤ R)
    (hC : ∀ t ∈ Icc Y R, 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤ cnt s m h t) :
    S2two Y + tail R ≤ ∑ i ∈ s, m i * (h i ^ 2)⁻¹ := by
  have hpi := Real.pi_pos
  have hpos : ∀ t ∈ Icc Y R, 0 < t := fun t ht => by linarith [ht.1]
  set L : ℝ → ℝ := fun t => 2 * (Mf t - Mf Y - Ef t - Ef Y) with hLdef
  have hL : ∀ t ∈ Icc Y R,
      HasDerivAt L (2 * ((log t - log (2 * π)) / (2 * π) - 2 / 5 / t)) t := fun t ht => by
    have := ((((hasDerivAt_Mf (hpos t ht)).sub_const (Mf Y)).sub (hasDerivAt_Ef (hpos t ht))).sub_const
      (Ef Y)).const_mul 2
    simpa [L] using this
  have hK : ∀ t ∈ Icc Y R,
      HasDerivAt tail ((t ^ 2)⁻¹ * (2 * ((log t - log (2 * π)) / (2 * π) - 2 / 5 / t))) t := fun t ht => by
    have ht0 := (hpos t ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h2 := d_inv_pow ht0 1
    have hl := ((Real.hasDerivAt_log ht0).sub_const (log (2 * π))).add_const 1
    have := ((h1.const_mul (-(1 / π))).mul hl).add (h2.const_mul (2 / 5))
    refine this.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hG2 : ∀ t ∈ Icc Y R, HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := fun t ht => by
    have := d_inv_pow (hpos t ht).ne' 1; norm_num at this ⊢; exact this
  have hge := abel_ge s m h (G := fun t => (t ^ 2)⁻¹) (g := fun t => -2 * (t ^ 3)⁻¹) (L := L)
    (P := fun t => (t ^ 2)⁻¹ * L t - tail t) hYR hs hG2
    (by
      apply ContinuousOn.mul continuousOn_const
      exact ((continuous_pow 3).continuousOn).inv₀ fun t ht => pow_ne_zero _ (hpos t ht).ne')
    (fun t ht => by
      have : 0 < (t ^ 3)⁻¹ := by have := hpos t ht; positivity
      linarith)
    (by have := hpos R ⟨hYR, le_rfl⟩; positivity)
    (fun t ht => (hL t ht).continuousAt.continuousWithinAt)
    (fun t ht => (((hG2 t ht).mul (hL t ht)).sub (hK t ht)).congr_deriv (by ring))
    hC
  have heq : (Y ^ 2)⁻¹ * L Y - tail Y = S2two Y := by
    rw [hLdef]; simp only [tail, S2two, Ef]; field_simp; ring
  linarith

theorem tendsto_tail : Tendsto tail atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => log R / R) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := ((h1.sub (h2.mul_const (log (2 * π) - 1))).const_mul (-(1 / π))).add (h3.const_mul (2 / 5))
  simp only [mul_zero, sub_zero, zero_mul, add_zero] at this
  refine this.congr' (Eventually.of_forall fun R => ?_)
  simp only [tail]
  ring

/-! ### Infinite families: tsum versions -/

section Family

variable {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite)

/-- Total weight at height ≤ t (for the zeros of ζ with h = |γ|: the two-sided count 2N(t)). -/
def Nf (t : ℝ) : ℝ := ∑ i ∈ (hfin t).toFinset, m i

/-- The points with a < h ≤ R. -/
def shell (a R : ℝ) : Finset ι := (hfin R).toFinset.filter (fun i => a < h i)

lemma mem_shell {a R : ℝ} {i : ι} : i ∈ shell h hfin a R ↔ a < h i ∧ h i ≤ R := by
  simp [shell, and_comm]

lemma cnt_shell {a R t : ℝ} (hat : a ≤ t) (htR : t ≤ R) :
    cnt (shell h hfin a R) m h t = Nf m h hfin t - Nf m h hfin a := by
  have e1 : cnt (shell h hfin a R) m h t = ∑ i ∈ (hfin t).toFinset.filter (fun i => a < h i), m i := by
    unfold cnt
    rw [show (∑ i ∈ shell h hfin a R, m i * (if h i ≤ t then 1 else 0)) =
        ∑ i ∈ (shell h hfin a R).filter (fun i => h i ≤ t), m i from by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, mem_shell, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h3, h1⟩; exact ⟨⟨h1, h3.trans htR⟩, h3⟩
  have e2 : (hfin t).toFinset.filter (fun i => ¬ a < h i) = (hfin a).toFinset := by
    ext i; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h2; exact ⟨h2.trans hat, h2⟩
  rw [e1, Nf, Nf, ← Finset.sum_filter_add_sum_filter_not (hfin t).toFinset (fun i => a < h i), e2]
  ring

/-- Every finite set of points with h > a lies in some shell. -/
lemma exists_shell (F : Finset ι) (a : ℝ) :
    ∃ R, a ≤ R ∧ ∀ i ∈ F, a < h i → i ∈ shell h hfin a R := by
  refine ⟨|a| + ∑ i ∈ F, |h i|, ?_, fun i hi hai => (mem_shell h hfin).2 ⟨hai, ?_⟩⟩
  · have := Finset.sum_nonneg (s := F) (fun i _ => abs_nonneg (h i)); linarith [le_abs_self a]
  · have h1 := Finset.single_le_sum (f := fun i => |h i|) (fun i _ => abs_nonneg (h i)) hi
    have h2 : h i ≤ |h i| := le_abs_self _
    have h3 : 0 ≤ |h i| := abs_nonneg _
    have : a < h i := hai
    nlinarith [abs_nonneg a, le_abs_self a]

/-- Σ_{h > T} m h⁻⁴ ≤ S4two T, given the upper count bound N(t) − N(T) ≤ 2(M t − M T + E t + E T), t ≥ T. -/
theorem tsum_inv_pow_four_le (hm : ∀ i, 0 ≤ m i) {T : ℝ} (hT : 2 * π ≤ T)
    (hN : ∀ t, T ≤ t → Nf m h hfin t - Nf m h hfin T ≤ 2 * (Mf t - Mf T + Ef t + Ef T)) :
    Summable (fun i => if T < h i then m i * (h i ^ 4)⁻¹ else 0) ∧
      ∑' i, (if T < h i then m i * (h i ^ 4)⁻¹ else 0) ≤ S4two T := by
  have hf0 : ∀ i, 0 ≤ (if T < h i then m i * (h i ^ 4)⁻¹ else 0) := fun i => by
    split_ifs with hi
    · have : 0 < h i := lt_of_lt_of_le (by positivity) (hT.trans hi.le)
      have := hm i; positivity
    · exact le_rfl
  have hF : ∀ F : Finset ι, ∑ i ∈ F, (if T < h i then m i * (h i ^ 4)⁻¹ else 0) ≤ S4two T := by
    intro F
    obtain ⟨R, hTR, hR⟩ := exists_shell h hfin F T
    calc ∑ i ∈ F, (if T < h i then m i * (h i ^ 4)⁻¹ else 0)
        ≤ ∑ i ∈ shell h hfin T R, (if T < h i then m i * (h i ^ 4)⁻¹ else 0) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i hi _ => ?_)
          · have hi' := Finset.mem_filter.1 hi
            exact Finset.mem_filter.2 ⟨hR i hi'.1 hi'.2, hi'.2⟩
          · have := hf0 i; rw [if_pos (Finset.mem_filter.1 hi).2] at this; exact this
      _ = ∑ i ∈ shell h hfin T R, m i * (h i ^ 4)⁻¹ :=
          Finset.sum_congr rfl fun i hi => if_pos ((mem_shell h hfin).1 hi).1
      _ ≤ S4two T := sum_inv_pow_four_le _ m h hT hTR (fun i hi => (mem_shell h hfin).1 hi)
          fun t ht => by rw [cnt_shell m h hfin ht.1 ht.2]; exact hN t ht.1
  have hs : Summable (fun i => if T < h i then m i * (h i ^ 4)⁻¹ else 0) :=
    summable_of_sum_le hf0 hF
  exact ⟨hs, hs.tsum_le_of_sum_le hF⟩

/-- Σ_{h > Y} m h⁻² ≥ S2two Y, given the lower count bound 2(M t − M Y − E t − E Y) ≤ N(t) − N(Y), t ≥ Y,
and summability. -/
theorem tsum_inv_sq_ge (hm : ∀ i, 0 ≤ m i) {Y : ℝ} (hY : 0 < Y)
    (hN : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤ Nf m h hfin t - Nf m h hfin Y)
    (hsum : Summable (fun i => if Y < h i then m i * (h i ^ 2)⁻¹ else 0)) :
    S2two Y ≤ ∑' i, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := by
  have hf0 : ∀ i, 0 ≤ (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := fun i => by
    split_ifs with hi
    · have := hm i; positivity
    · exact le_rfl
  have hR : ∀ R, Y ≤ R → S2two Y + tail R ≤ ∑' i, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := by
    intro R hYR
    calc S2two Y + tail R ≤ ∑ i ∈ shell h hfin Y R, m i * (h i ^ 2)⁻¹ :=
          sum_inv_sq_ge _ m h hY hYR (fun i hi => (mem_shell h hfin).1 hi)
            fun t ht => by rw [cnt_shell m h hfin ht.1 ht.2]; exact hN t ht.1
      _ = ∑ i ∈ shell h hfin Y R, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) :=
          (Finset.sum_congr rfl fun i hi => if_pos ((mem_shell h hfin).1 hi).1).symm
      _ ≤ _ := hsum.sum_le_tsum _ fun i _ => hf0 i
  have hlim : Tendsto (fun R => S2two Y + tail R) atTop (𝓝 (S2two Y)) := by
    simpa using tendsto_tail.const_add (S2two Y)
  exact le_of_tendsto hlim ((eventually_ge_atTop Y).mono hR)

end Family

end LeanClassics.PartialLi
