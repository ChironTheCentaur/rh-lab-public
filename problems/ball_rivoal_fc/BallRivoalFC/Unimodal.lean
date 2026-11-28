import BallRivoalFC.Sandwich

/-!
# Rung R7b: `R_n^{(D)}` is unimodal on `[n, ∞)`

Part of the formalisation of Sprang, arXiv:1802.09410v1, §2 Lemma 2.1 (ratio part), by the sandwich route of R7a.
Supplies the unimodality hypothesis `huni` of R7a's `tendsto_sprangRn_ratio_of_peak`. Mathlib only, no new hypotheses.
The single-sign-change step for `Q` replaces PLAN_R7's pairing / Descartes sketch for `N/M` monotone by a closed form:
`M/N = [sinh(Dμ)/sinh μ]·[sinh((3Dn+1)μ)/sinh(D(n+1)μ)]`, a product of two increasing sinh ratios.

`φ(t) = Σ_{i ≤ 3Dn} 1/(t − n + i/D) − (s+1) Σ_{j ≤ n} 1/(t + j)` is `(log R)'` on `(n, ∞)`. The proof:

* `xcoth_monotoneOn`, `sh_mul_le`: for `0 < q ≤ p`, `0 < μ₁ ≤ μ₂`, `sh p μ₁ · sh q μ₂ ≤ sh p μ₂ · sh q μ₁`
  (`sh a μ = e^{aμ} − e^{−aμ}`), i.e. `sinh(pμ)/sinh(qμ)` is increasing (`x coth x` is increasing since `sinh 2x ≥ 2x`).
* `sumM_mul_sh`, `sumN_mul_sh`: with `K = 3Dn`, `Σ_{i≤K} e^{−2iμ} = e^{−Kμ} sh(K+1)/sh 1` and
  `Σ_{j≤n} e^{−2D(n+j)μ} = e^{−Kμ} sh(Dn+D)/sh D`, so `M/N = [sh D/sh 1]·[sh(K+1)/sh(Dn+D)]` is increasing in `μ`
  (`sumN_mul_sumM_le`). In `y = e^{−2Dμ} ∈ (0,1)`: `{y : Q(y) ≥ 0}` is a down-set (`sprangQ_nonneg_of_le`), where
  `Q(y) = Σ_i y^{i/D} − (s+1) Σ_j y^{n+j}`.
* `sprangPhi_eq_integral`: `φ(t) = ∫_0^1 y^{t−n−1} Q(y) dy` (`integral_rpow`).
* `sprangPhi_nonpos_mono`: `φ(t₁) ≤ 0`, `n < t₁ ≤ t₂` ⇒ `φ(t₂) ≤ 0` (`y₀^{−(t−n)} φ(t)` is antitone, `y₀ = sup{Q ≥ 0}`).
* `sprangR_eq_exp`, `hasDerivAt_sprangL`: `R = C · exp L` on `(n, ∞)` with `L' = φ`.
* **`sprangR_unimodal` (R7b goal)**: for `1 ≤ D`, `1 ≤ n`, `3D+1 ≤ s` there is `p > n` with `φ > 0` on `(n, p)`,
  `φ ≤ 0` on `(p, ∞)`, `φ(p) = 0`, `R` monotone on `[n, p]` and antitone on `[p, ∞)`.
* `tendsto_sprangRn_ratio_of_small`: R7a's limit with `huni` discharged; only the peak-width hypothesis (R7c) remains.
* `sprangPeak`, `sprangPeak_spec`: a chosen peak with the properties above; `tendsto_sprangRn_ratio_of_peak_small`: the
  ratio limit from `R(sprangPeak) / r_n^{(D,D)} → 0` alone.
-/

namespace BallRivoalFC

open Finset Filter Topology Real

/-! ## `sinh(pμ)/sinh(qμ)` is increasing for `p ≥ q > 0` -/

/-- `sh a μ = e^{aμ} − e^{−aμ} = 2 sinh(aμ)`. -/
noncomputable def sh (a μ : ℝ) : ℝ := exp (a * μ) - exp (-(a * μ))

lemma sh_eq (a μ : ℝ) : sh a μ = 2 * sinh (a * μ) := by rw [sh, sinh_eq]; ring

lemma sh_pos {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) : 0 < sh a μ := by
  rw [sh_eq]; have := sinh_pos_iff.2 (mul_pos ha hμ); linarith

/-- `k(x) = x cosh x / sinh x` is monotone on `(0, ∞)`: `k' = (sinh x cosh x − x)/sinh² x ≥ 0`. -/
lemma xcoth_monotoneOn : MonotoneOn (fun x : ℝ => x * cosh x / sinh x) (Set.Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x * cosh x / sinh x)
      (((1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x) / sinh x ^ 2) x := fun x hx =>
    ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x) (sinh_pos_iff.2 hx).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro x hx
    rw [(hd x hx).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have h2 : 2 * x ≤ sinh (2 * x) := self_le_sinh_iff.2 (by linarith [hx.out])
    rw [sinh_two_mul] at h2
    have hc := cosh_sq x
    have : (1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x = sinh x * cosh x - x := by
      linear_combination (-x) * hc
    rw [this]; linarith

/-- `0 < q ≤ p`, `0 < μ₁ ≤ μ₂` ⇒ `sh p μ₁ · sh q μ₂ ≤ sh p μ₂ · sh q μ₁` (`sinh(pμ)/sinh(qμ)` is increasing). -/
lemma sh_mul_le {p q μ₁ μ₂ : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    sh p μ₁ * sh q μ₂ ≤ sh p μ₂ * sh q μ₁ := by
  have hp : 0 < p := hq.trans_le hqp
  set g : ℝ → ℝ := fun μ => log (sinh (p * μ)) - log (sinh (q * μ))
  have hd : ∀ μ : ℝ, 0 < μ → HasDerivAt g (p * cosh (p * μ) / sinh (p * μ) - q * cosh (q * μ) / sinh (q * μ)) μ := by
    intro μ hμ0
    have h1 := ((hasDerivAt_sinh (p * μ)).comp μ ((hasDerivAt_id μ).const_mul p)).log
      (sinh_pos_iff.2 (mul_pos hp hμ0)).ne'
    have h2 := ((hasDerivAt_sinh (q * μ)).comp μ ((hasDerivAt_id μ).const_mul q)).log
      (sinh_pos_iff.2 (mul_pos hq hμ0)).ne'
    convert h1.sub h2 using 1
    · funext y; simp only [g, Function.comp_def, Pi.sub_apply]
    · simp only [Function.comp_def, mul_one]; ring
  have hg : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro μ hμ0
      have hμ0' : (0 : ℝ) < μ := hμ0
      rw [(hd μ hμ0).deriv]
      have hk := xcoth_monotoneOn (Set.mem_Ioi.2 (mul_pos hq hμ0')) (Set.mem_Ioi.2 (mul_pos hp hμ0'))
        (mul_le_mul_of_nonneg_right hqp hμ0'.le)
      simp only at hk
      have e1 : p * cosh (p * μ) / sinh (p * μ) = (p * μ * cosh (p * μ) / sinh (p * μ)) / μ := by
        field_simp
      have e2 : q * cosh (q * μ) / sinh (q * μ) = (q * μ * cosh (q * μ) / sinh (q * μ)) / μ := by
        field_simp
      rw [e1, e2, ← sub_div]
      exact div_nonneg (sub_nonneg.2 hk) hμ0'.le
  have hle := hg (Set.mem_Ioi.2 hμ₁) (Set.mem_Ioi.2 (hμ₁.trans_le hμ)) hμ
  simp only [g] at hle
  have a1 := sinh_pos_iff.2 (mul_pos hp hμ₁)
  have a2 := sinh_pos_iff.2 (mul_pos hp (hμ₁.trans_le hμ))
  have b1 := sinh_pos_iff.2 (mul_pos hq hμ₁)
  have b2 := sinh_pos_iff.2 (mul_pos hq (hμ₁.trans_le hμ))
  have : log (sinh (p * μ₁) * sinh (q * μ₂)) ≤ log (sinh (p * μ₂) * sinh (q * μ₁)) := by
    rw [log_mul a1.ne' b2.ne', log_mul a2.ne' b1.ne']; linarith
  have h := (log_le_log_iff (mul_pos a1 b2) (mul_pos a2 b1)).1 this
  rw [sh_eq, sh_eq, sh_eq, sh_eq]
  nlinarith [h]

/-! ## The two geometric sums in `μ` coordinates -/

/-- `M̃(μ) = Σ_{i ≤ 3Dn} e^{−2iμ}`. -/
noncomputable def sumM (D n : ℕ) (μ : ℝ) : ℝ := ∑ i ∈ range (3 * D * n + 1), exp (-(2 * (i : ℝ) * μ))

/-- `Ñ(μ) = Σ_{j ≤ n} e^{−2D(n+j)μ}`. -/
noncomputable def sumN (D n : ℕ) (μ : ℝ) : ℝ := ∑ j ∈ range (n + 1), exp (-(2 * (D : ℝ) * ((n : ℝ) + j) * μ))

lemma sumN_pos (D n : ℕ) (μ : ℝ) : 0 < sumN D n μ :=
  sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.2 (Nat.succ_pos n)⟩

lemma sumM_pos (D n : ℕ) (μ : ℝ) : 0 < sumM D n μ :=
  sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.2 (Nat.succ_pos _)⟩

lemma sumM_mul_sh (D n : ℕ) (μ : ℝ) :
    sumM D n μ * sh 1 μ = exp (-((3 * D * n : ℕ) : ℝ) * μ) * sh ((3 * D * n : ℕ) + 1) μ := by
  unfold sumM sh
  set K := 3 * D * n
  have hterm : ∀ i : ℕ, exp (-(2 * (i : ℝ) * μ)) * (exp (1 * μ) - exp (-(1 * μ))) =
      exp (μ - 2 * (i : ℝ) * μ) - exp (μ - 2 * ((i + 1 : ℕ) : ℝ) * μ) := by
    intro i
    rw [mul_sub, ← exp_add, ← exp_add]; push_cast; ring_nf
  rw [sum_mul, sum_congr rfl fun i _ => hterm i,
    sum_range_sub' (fun i : ℕ => exp (μ - 2 * (i : ℝ) * μ)) (K + 1), mul_sub, ← exp_add, ← exp_add]
  push_cast; ring_nf

lemma sumN_mul_sh (D n : ℕ) (μ : ℝ) :
    sumN D n μ * sh D μ = exp (-((3 * D * n : ℕ) : ℝ) * μ) * sh ((D * n : ℕ) + D) μ := by
  unfold sumN sh
  have hterm : ∀ j : ℕ, exp (-(2 * (D : ℝ) * ((n : ℝ) + j) * μ)) * (exp (D * μ) - exp (-(D * μ))) =
      exp (D * μ - 2 * (D : ℝ) * ((n : ℝ) + j) * μ) -
        exp (D * μ - 2 * (D : ℝ) * ((n : ℝ) + ((j + 1 : ℕ) : ℝ)) * μ) := by
    intro j
    rw [mul_sub, ← exp_add, ← exp_add]; push_cast; ring_nf
  rw [sum_mul, sum_congr rfl fun j _ => hterm j,
    sum_range_sub' (fun j : ℕ => exp (D * μ - 2 * (D : ℝ) * ((n : ℝ) + j) * μ)) (n + 1), mul_sub, ← exp_add,
    ← exp_add]
  push_cast; ring_nf

/-- `M̃/Ñ` is increasing in `μ`: `0 < μ₂ ≤ μ₁` ⇒ `M̃(μ₂) Ñ(μ₁) ≤ M̃(μ₁) Ñ(μ₂)`. -/
lemma sumN_mul_sumM_le {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) {μ₁ μ₂ : ℝ} (h₂ : 0 < μ₂) (h : μ₂ ≤ μ₁) :
    sumM D n μ₂ * sumN D n μ₁ ≤ sumM D n μ₁ * sumN D n μ₂ := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h₁ : 0 < μ₁ := h₂.trans_le h
  set K : ℝ := ((3 * D * n : ℕ) : ℝ)
  set B : ℝ := ((D * n : ℕ) : ℝ) + D
  have hBK : B ≤ K + 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [B, K]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hn' (by linarith : (0 : ℝ) ≤ D)]
  have hB0 : 0 < B := by simp only [B]; positivity
  -- the two sinh-ratio monotonicities
  have S1 := sh_mul_le hB0 hBK h₂ h          -- sh(K+1) μ₂ · sh B μ₁ ≤ sh(K+1) μ₁ · sh B μ₂
  have S2 := sh_mul_le one_pos hD' h₂ h  -- sh D μ₂ · sh 1 μ₁ ≤ sh D μ₁ · sh 1 μ₂
  have m1 := sumM_mul_sh D n μ₁
  have m2 := sumM_mul_sh D n μ₂
  have n1 := sumN_mul_sh D n μ₁
  have n2 := sumN_mul_sh D n μ₂
  have p11 := sh_pos one_pos h₁
  have p12 := sh_pos one_pos h₂
  have pD1 := sh_pos (by linarith : (0 : ℝ) < D) h₁
  have pD2 := sh_pos (by linarith : (0 : ℝ) < D) h₂
  have hM1 := sumM_pos D n μ₁
  have hM2 := sumM_pos D n μ₂
  have hN1 := sumN_pos D n μ₁
  have hN2 := sumN_pos D n μ₂
  set E := exp (-K * μ₁) * exp (-K * μ₂)
  have hE : 0 < E := by positivity
  set a := sumM D n μ₂ * sumN D n μ₁
  set b := sumM D n μ₁ * sumN D n μ₂
  set α := sh 1 μ₂ * sh (D : ℝ) μ₁
  set β := sh 1 μ₁ * sh (D : ℝ) μ₂
  have ha : a * α = E * (sh (K + 1) μ₂ * sh B μ₁) := by
    simp only [a, α, E]
    calc sumM D n μ₂ * sumN D n μ₁ * (sh 1 μ₂ * sh (D : ℝ) μ₁)
        = (sumM D n μ₂ * sh 1 μ₂) * (sumN D n μ₁ * sh (D : ℝ) μ₁) := by ring
      _ = _ := by rw [m2, n1]; ring
  have hb : b * β = E * (sh (K + 1) μ₁ * sh B μ₂) := by
    simp only [b, β, E]
    calc sumM D n μ₁ * sumN D n μ₂ * (sh 1 μ₁ * sh (D : ℝ) μ₂)
        = (sumM D n μ₁ * sh 1 μ₁) * (sumN D n μ₂ * sh (D : ℝ) μ₂) := by ring
      _ = _ := by rw [m1, n2]; ring
  have hβα : β ≤ α := by simp only [α, β]; linarith [S2]
  have hα : 0 < α := mul_pos p12 pD1
  have hb0 : 0 ≤ b := by positivity
  have h1 : a * α ≤ b * β := by rw [ha, hb]; exact mul_le_mul_of_nonneg_left S1 hE.le
  have h2 : b * β ≤ b * α := mul_le_mul_of_nonneg_left hβα hb0
  exact le_of_mul_le_mul_right (h1.trans h2) hα

/-! ## `Q` on `(0, 1)` (a polynomial in `y^{1/D}`) and its single sign change -/

/-- `Q(y) = Σ_{i ≤ 3Dn} y^{i/D} − (s+1) Σ_{j ≤ n} y^{n+j}` (Sprang's `P` in `y = u^D`). -/
noncomputable def sprangQ (D n s : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ range (3 * D * n + 1), y ^ ((i : ℝ) / D) - ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), y ^ ((n : ℝ) + j)

lemma sprangQ_eq {D n s : ℕ} (hD : 1 ≤ D) {y : ℝ} (hy : 0 < y) :
    sprangQ D n s y = sumM D n (-log y / (2 * D)) - ((s : ℝ) + 1) * sumN D n (-log y / (2 * D)) := by
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  unfold sprangQ sumM sumN
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [rpow_def_of_pos hy]; congr 1; field_simp
  · congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [rpow_def_of_pos hy]; congr 1; field_simp

/-- `{y ∈ (0,1) : Q(y) ≥ 0}` is a down-set. -/
lemma sprangQ_nonneg_of_le {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h12 : y₁ ≤ y₂) (h₂ : y₂ < 1)
    (hQ : 0 ≤ sprangQ D n s y₂) : 0 ≤ sprangQ D n s y₁ := by
  have hD0 : (0 : ℝ) < 2 * D := by positivity
  have hy₂ : 0 < y₂ := h₁.trans_le h12
  set μ₁ := -log y₁ / (2 * D)
  set μ₂ := -log y₂ / (2 * D)
  have hl : log y₁ ≤ log y₂ := log_le_log h₁ h12
  have hl2 : log y₂ < 0 := log_neg hy₂ h₂
  have hμ₂ : 0 < μ₂ := div_pos (by linarith) hD0
  have hμ : μ₂ ≤ μ₁ := div_le_div_of_nonneg_right (by linarith) hD0.le
  rw [sprangQ_eq hD hy₂] at hQ
  rw [sprangQ_eq hD h₁]
  have key := sumN_mul_sumM_le hD hn hμ₂ hμ
  have hN1 := sumN_pos D n μ₁
  have hN2 := sumN_pos D n μ₂
  have hs : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  -- (s+1) Ñ₂ Ñ₁ ≤ M̃₂ Ñ₁ ≤ M̃₁ Ñ₂
  have : ((s : ℝ) + 1) * sumN D n μ₁ * sumN D n μ₂ ≤ sumM D n μ₁ * sumN D n μ₂ := by
    nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.1 hQ) hN1.le]
  nlinarith

/-! ## `φ` and its integral representation -/

/-- `φ(t) = Σ_{i ≤ 3Dn} 1/(t − n + i/D) − (s+1) Σ_{j ≤ n} 1/(t+j)`, which is `(log R_n^{(D)})'` on `(n, ∞)`. -/
noncomputable def sprangPhi (D n s : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (3 * D * n + 1), 1 / (t - n + (i : ℝ) / D) - ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), 1 / (t + j)

/-- The integrand: `F(t, y) = Σ_i y^{t−n+i/D−1} − (s+1) Σ_j y^{t+j−1}`. -/
noncomputable def sprangF (D n s : ℕ) (t y : ℝ) : ℝ :=
  ∑ i ∈ range (3 * D * n + 1), y ^ (t - n + (i : ℝ) / D - 1) -
    ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), y ^ (t + j - 1)

lemma integral_rpow_sub_one {e : ℝ} (he : 0 < e) : ∫ y in (0 : ℝ)..1, y ^ (e - 1) = 1 / e := by
  rw [integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, one_rpow, zero_rpow he.ne']
  ring

lemma intervalIntegrable_sprangF {D n s : ℕ} {t : ℝ} (ht : (n : ℝ) < t) :
    IntervalIntegrable (sprangF D n s t) MeasureTheory.volume 0 1 := by
  have h1 : IntervalIntegrable (fun y : ℝ => ∑ i ∈ range (3 * D * n + 1), y ^ (t - n + (i : ℝ) / D - 1))
      MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1) (range (3 * D * n + 1))
      (f := fun (i : ℕ) (y : ℝ) => y ^ (t - n + (i : ℝ) / D - 1)) (fun i _ => by
        apply intervalIntegral.intervalIntegrable_rpow'
        have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
        linarith)
    convert this using 1; ext y; simp [Finset.sum_apply]
  have h2 : IntervalIntegrable (fun y : ℝ => ∑ j ∈ range (n + 1), y ^ (t + j - 1)) MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1) (range (n + 1))
      (f := fun (j : ℕ) (y : ℝ) => y ^ (t + j - 1)) (fun j _ => by
        apply intervalIntegral.intervalIntegrable_rpow'
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith)
    convert this using 1; ext y; simp [Finset.sum_apply]
  exact h1.sub (h2.const_mul _)

/-- `φ(t) = ∫_0^1 F(t, y) dy` for `t > n`. -/
theorem sprangPhi_eq_integral {D n s : ℕ} {t : ℝ} (ht : (n : ℝ) < t) :
    sprangPhi D n s t = ∫ y in (0 : ℝ)..1, sprangF D n s t y := by
  have hi : ∀ i ∈ range (3 * D * n + 1),
      IntervalIntegrable (fun y : ℝ => y ^ (t - n + (i : ℝ) / D - 1)) MeasureTheory.volume 0 1 := fun i _ => by
    apply intervalIntegral.intervalIntegrable_rpow'
    have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
    linarith
  have hj : ∀ j ∈ range (n + 1),
      IntervalIntegrable (fun y : ℝ => y ^ (t + j - 1)) MeasureTheory.volume 0 1 := fun j _ => by
    apply intervalIntegral.intervalIntegrable_rpow'
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hI1 : IntervalIntegrable (fun y : ℝ => ∑ i ∈ range (3 * D * n + 1), y ^ (t - n + (i : ℝ) / D - 1))
      MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1) (range (3 * D * n + 1))
      (f := fun (i : ℕ) (y : ℝ) => y ^ (t - n + (i : ℝ) / D - 1)) hi
    convert this using 1; ext y; simp [Finset.sum_apply]
  have hI2 : IntervalIntegrable (fun y : ℝ => ∑ j ∈ range (n + 1), y ^ (t + j - 1)) MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := 0) (b := 1) (range (n + 1))
      (f := fun (j : ℕ) (y : ℝ) => y ^ (t + j - 1)) hj
    convert this using 1; ext y; simp [Finset.sum_apply]
  unfold sprangF sprangPhi
  rw [intervalIntegral.integral_sub hI1 (hI2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hi, intervalIntegral.integral_finsetSum hj]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
    rw [integral_rpow_sub_one (by linarith)]
  · congr 1
    refine sum_congr rfl fun j _ => ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [integral_rpow_sub_one (by linarith)]

/-- On `(0,1)`: `F(t, y) = y^{t−n−1} Q(y)`. -/
lemma sprangF_eq {D n s : ℕ} {t y : ℝ} (hy : 0 < y) :
    sprangF D n s t y = y ^ (t - n - 1) * sprangQ D n s y := by
  unfold sprangF sprangQ
  have e1 : ∀ i : ℕ, y ^ (t - n + (i : ℝ) / D - 1) = y ^ (t - n - 1) * y ^ ((i : ℝ) / D) := by
    intro i; rw [← rpow_add hy]; ring_nf
  have e2 : ∀ j : ℕ, y ^ (t + j - 1) = y ^ (t - n - 1) * y ^ ((n : ℝ) + j) := by
    intro j; rw [← rpow_add hy]; ring_nf
  simp_rw [e1, e2, ← mul_sum]
  ring

/-! ## Single sign change of `φ` -/

/-- `φ(t₁) ≤ 0` and `n < t₁ ≤ t₂` ⇒ `φ(t₂) ≤ 0`. -/
theorem sprangPhi_nonpos_mono {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) {t₁ t₂ : ℝ} (ht₁ : (n : ℝ) < t₁) (h12 : t₁ ≤ t₂)
    (hφ : sprangPhi D n s t₁ ≤ 0) : sprangPhi D n s t₂ ≤ 0 := by
  have ht₂ : (n : ℝ) < t₂ := ht₁.trans_le h12
  set S : Set ℝ := {y | y ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ sprangQ D n s y}
  by_cases hS : S.Nonempty
  · -- `y₀ = sup S`; `Q ≥ 0` below `y₀`, `Q < 0` above it.
    set y₀ := sSup S
    have hbdd : BddAbove S := ⟨1, fun y hy => hy.1.2.le⟩
    obtain ⟨z, hz⟩ := hS
    have hy₀ : 0 < y₀ := hz.1.1.trans_le (le_csSup hbdd hz)
    have below : ∀ y, 0 < y → y < y₀ → 0 ≤ sprangQ D n s y := by
      intro y hy hyy
      obtain ⟨w, hw, hyw⟩ := exists_lt_of_lt_csSup ⟨z, hz⟩ hyy
      exact sprangQ_nonneg_of_le hD hn hy hyw.le hw.1.2 hw.2
    have above : ∀ y, y < 1 → y₀ < y → sprangQ D n s y ≤ 0 := by
      intro y hy1 hyy
      by_contra hneg
      have hyS : y ∈ S := ⟨⟨hy₀.trans hyy, hy1⟩, le_of_lt (not_le.1 hneg)⟩
      exact absurd (le_csSup hbdd hyS) (not_le.2 hyy)
    -- ψ(t) = y₀^{−(t−n)} φ(t) is antitone
    have hrep : ∀ t, (n : ℝ) < t →
        y₀ ^ (-(t - n)) * sprangPhi D n s t = ∫ y in (0 : ℝ)..1, y₀ ^ (-(t - n)) * sprangF D n s t y := by
      intro t ht
      rw [sprangPhi_eq_integral ht, intervalIntegral.integral_const_mul]
    have hpt : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        y₀ ^ (-(t₂ - n)) * sprangF D n s t₂ y ≤ y₀ ^ (-(t₁ - n)) * sprangF D n s t₁ y := by
      intro y hy
      have hy0 := hy.1
      have form : ∀ t : ℝ, y₀ ^ (-(t - n)) * sprangF D n s t y =
          (y / y₀) ^ (t - n) * (y ^ (-1 : ℝ) * sprangQ D n s y) := by
        intro t
        rw [sprangF_eq hy0, div_rpow hy0.le hy₀.le, rpow_neg hy₀.le,
          show t - n - 1 = (t - n) + (-1 : ℝ) by ring, rpow_add hy0]
        field_simp
      rw [form, form]
      have hw : 0 < y / y₀ := div_pos hy0 hy₀
      have hyi : 0 < y ^ (-1 : ℝ) := rpow_pos_of_pos hy0 _
      have he : t₁ - n ≤ t₂ - n := by linarith
      rcases lt_trichotomy y y₀ with hlt | heq | hgt
      · have hw1 : y / y₀ ≤ 1 := (div_le_one hy₀).2 hlt.le
        exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hw hw1 he)
          (mul_nonneg hyi.le (below y hy0 hlt))
      · rw [heq, div_self hy₀.ne', one_rpow, one_rpow]
      · have hw1 : 1 ≤ y / y₀ := (one_le_div hy₀).2 hgt.le
        exact mul_le_mul_of_nonpos_right (rpow_le_rpow_of_exponent_le hw1 he)
          (mul_nonpos_of_nonneg_of_nonpos hyi.le (above y hy.2 hgt))
    have hint : ∫ y in (0 : ℝ)..1, y₀ ^ (-(t₂ - n)) * sprangF D n s t₂ y ≤
        ∫ y in (0 : ℝ)..1, y₀ ^ (-(t₁ - n)) * sprangF D n s t₁ y :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((intervalIntegrable_sprangF ht₂).const_mul _) ((intervalIntegrable_sprangF ht₁).const_mul _) hpt
    rw [← hrep t₂ ht₂, ← hrep t₁ ht₁] at hint
    have hc1 : 0 < y₀ ^ (-(t₁ - n)) := rpow_pos_of_pos hy₀ _
    have hc2 : 0 < y₀ ^ (-(t₂ - n)) := rpow_pos_of_pos hy₀ _
    have : y₀ ^ (-(t₂ - n)) * sprangPhi D n s t₂ ≤ 0 :=
      hint.trans (mul_nonpos_of_nonneg_of_nonpos hc1.le hφ)
    by_contra hpos
    exact absurd this (not_le.2 (mul_pos hc2 (not_le.1 hpos)))
  · -- `Q < 0` on all of `(0,1)`: `φ ≤ 0` everywhere.
    rw [Set.not_nonempty_iff_eq_empty] at hS
    have hneg : ∀ y ∈ Set.Ioo (0 : ℝ) 1, sprangF D n s t₂ y ≤ 0 := by
      intro y hy
      rw [sprangF_eq hy.1]
      have : ¬ (0 ≤ sprangQ D n s y) := fun h => by
        have : y ∈ S := ⟨hy, h⟩
        rw [hS] at this; exact this
      exact mul_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hy.1 _).le (le_of_lt (not_le.1 this))
    rw [sprangPhi_eq_integral ht₂]
    have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (intervalIntegrable_sprangF ht₂)
      (intervalIntegrable_const (c := (0 : ℝ))) hneg
    simpa using this

/-! ## `φ` is positive just right of `n` and negative far out -/

lemma sprangPhi_pos_near {D n s : ℕ} (hn : 1 ≤ n) :
    0 < sprangPhi D n s ((n : ℝ) + n / (2 * ((s : ℝ) + 1) * (n + 1))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set B : ℝ := ((s : ℝ) + 1) * (n + 1)
  have hB : 0 < B := by positivity
  set δ : ℝ := n / (2 * ((s : ℝ) + 1) * (n + 1))
  have hδ : δ = n / (2 * B) := by simp only [δ, B]; ring
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  unfold sprangPhi
  -- first sum ≥ its `i = 0` term `1/δ = 2B/n`
  have h1 : 1 / δ ≤ ∑ i ∈ range (3 * D * n + 1), 1 / ((n : ℝ) + δ - n + (i : ℝ) / D) := by
    have := single_le_sum (f := fun i : ℕ => 1 / ((n : ℝ) + δ - n + (i : ℝ) / D))
      (fun i _ => by
        have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
        exact (one_div_pos.2 (by linarith)).le) (mem_range.2 (Nat.succ_pos (3 * D * n)))
    simpa using this
  -- second sum ≤ (n+1)/n
  have h2 : ∑ j ∈ range (n + 1), 1 / ((n : ℝ) + δ + j) ≤ (n + 1) * (1 / n) := by
    have : ∀ j ∈ range (n + 1), 1 / ((n : ℝ) + δ + j) ≤ 1 / n := fun j _ => by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have := sum_le_sum this
    simpa using this
  have h3 : 1 / δ = 2 * B / n := by rw [hδ]; field_simp
  have h4 : ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), 1 / ((n : ℝ) + δ + j) ≤ B / n := by
    calc ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), 1 / ((n : ℝ) + δ + j) ≤ ((s : ℝ) + 1) * ((n + 1) * (1 / n)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B / n := by simp only [B]; ring
  have h5 : B / n < 2 * B / n := by
    rw [div_lt_div_iff_of_pos_right (by linarith)]; linarith
  linarith

lemma sprangPhi_nonpos_far {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) :
    sprangPhi D n s ((n : ℝ) * ((3 * D * n + 1 : ℕ) + ((s : ℝ) + 1) * (n + 1))) ≤ 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := ((3 * D * n + 1 : ℕ) : ℝ)
  set B : ℝ := ((s : ℝ) + 1) * (n + 1)
  set T : ℝ := (n : ℝ) * (A + B)
  have hA : 1 ≤ A := by simp only [A]; exact_mod_cast Nat.succ_pos _
  have hBA : A + 1 ≤ B := by
    simp only [A, B]
    have : (3 * D + 2 : ℝ) ≤ (s : ℝ) + 1 := by
      have : (3 * D + 1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    push_cast
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith
  have hTn : (n : ℝ) < T := by simp only [T]; nlinarith
  unfold sprangPhi
  have h1 : ∑ i ∈ range (3 * D * n + 1), 1 / (T - n + (i : ℝ) / D) ≤ A * (1 / (T - n)) := by
    have : ∀ i ∈ range (3 * D * n + 1), 1 / (T - n + (i : ℝ) / D) ≤ 1 / (T - n) := fun i _ => by
      have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have := sum_le_sum this
    simpa [A] using this
  have h2 : (n + 1) * (1 / (T + n)) ≤ ∑ j ∈ range (n + 1), 1 / (T + j) := by
    have : ∀ j ∈ range (n + 1), 1 / (T + n) ≤ 1 / (T + j) := fun j hj => by
      have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have := sum_le_sum this
    simpa using this
  have hT1 : 0 < T - n := by linarith
  have hT2 : 0 < T + n := by linarith
  -- A/(T−n) ≤ B/(T+n) ⟸ A(T+n) ≤ B(T−n) ⟸ (B−A)T ≥ n(A+B)
  have key : A * (1 / (T - n)) ≤ ((s : ℝ) + 1) * ((n + 1) * (1 / (T + n))) := by
    rw [show ((s : ℝ) + 1) * ((n + 1) * (1 / (T + n))) = B / (T + n) by simp only [B]; ring, mul_one_div,
      div_le_div_iff₀ hT1 hT2]
    have : (B - A) * T ≥ n * (A + B) := by
      simp only [T]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B - A - 1) (by positivity : (0 : ℝ) ≤ n * (A + B))]
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)
  linarith

/-! ## `R = C · exp L` with `L' = φ` -/

/-- `L(t) = Σ_i log(t − n + i/D) − (s+1) Σ_j log(t + j)`. -/
noncomputable def sprangL (D n s : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (3 * D * n + 1), log (t - n + (i : ℝ) / D) - ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), log (t + j)

theorem hasDerivAt_sprangL {D n s : ℕ} {t : ℝ} (ht : (n : ℝ) < t) :
    HasDerivAt (sprangL D n s) (sprangPhi D n s t) t := by
  unfold sprangL sprangPhi
  have h1 : HasDerivAt (fun t : ℝ => ∑ i ∈ range (3 * D * n + 1), log (t - n + (i : ℝ) / D))
      (∑ i ∈ range (3 * D * n + 1), 1 / (t - n + (i : ℝ) / D)) t := by
    have := HasDerivAt.fun_sum (u := range (3 * D * n + 1)) (A := fun (i : ℕ) (t : ℝ) => log (t - n + (i : ℝ) / D))
      (A' := fun i : ℕ => 1 / (t - n + (i : ℝ) / D)) (x := t) fun i _ => by
        have hpos : 0 < t - n + (i : ℝ) / D := by
          have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
          linarith
        have := (((hasDerivAt_id t).sub_const (n : ℝ)).add_const ((i : ℝ) / D)).log hpos.ne'
        simpa using this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => ∑ j ∈ range (n + 1), log (t + j)) (∑ j ∈ range (n + 1), 1 / (t + j)) t := by
    have := HasDerivAt.fun_sum (u := range (n + 1)) (A := fun (j : ℕ) (t : ℝ) => log (t + j))
      (A' := fun j : ℕ => 1 / (t + j)) (x := t) fun j _ => by
        have hpos : 0 < t + j := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
        have := ((hasDerivAt_id t).add_const (j : ℝ)).log hpos.ne'
        simpa using this
    exact this
  exact h1.sub (h2.const_mul _)

/-- The constant of `R_n^{(D)}`. -/
noncomputable def sprangC (D n s : ℕ) : ℝ := (D : ℝ) ^ (6 * (D - 1) * n) * (n.factorial : ℝ) ^ (s - (3 * D - 1))

lemma sprangC_pos {D : ℕ} (hD : 1 ≤ D) (n s : ℕ) : 0 < sprangC D n s := by
  have : (0 : ℝ) < D := by exact_mod_cast hD
  unfold sprangC; positivity

theorem sprangR_eq_exp {D n s : ℕ} {t : ℝ} (ht : (n : ℝ) < t) :
    sprangR D n s t = sprangC D n s * exp (sprangL D n s t) := by
  have hi : ∀ i ∈ range (3 * D * n + 1), 0 < t - n + (i : ℝ) / D := fun i _ => by
    have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
    linarith
  have hj : ∀ j ∈ range (n + 1), 0 < t + j := fun j _ => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  unfold sprangR sprangC sprangL
  rw [exp_sub, exp_sum, show ((s : ℝ) + 1) = ((s + 1 : ℕ) : ℝ) by push_cast; ring, exp_nat_mul, exp_sum,
    prod_congr rfl fun i hi' => exp_log (hi i hi'), prod_congr rfl fun j hj' => exp_log (hj j hj'), prod_pow]
  ring

lemma sprangR_self {D n s : ℕ} : sprangR D n s n = 0 := by
  unfold sprangR
  rw [prod_eq_zero (i := 0) (mem_range.2 (Nat.succ_pos _)) (by simp)]
  simp

/-! ## R7b: unimodality -/

/-- **R7b.** For `1 ≤ D`, `1 ≤ n`, `3D+1 ≤ s` there is a peak `p > n`: `φ > 0` on `(n, p)`, `φ ≤ 0` on `(p, ∞)`,
`φ(p) = 0`, and `R_n^{(D)}` is monotone on `[n, p]` and antitone on `[p, ∞)`. -/
theorem sprangR_unimodal {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) :
    ∃ p : ℝ, (n : ℝ) < p ∧ (∀ t, (n : ℝ) < t → t < p → 0 < sprangPhi D n s t) ∧
      (∀ t, p < t → sprangPhi D n s t ≤ 0) ∧ sprangPhi D n s p = 0 ∧
      MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) p) ∧ AntitoneOn (sprangR D n s) (Set.Ici p) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set U : Set ℝ := {t | (n : ℝ) < t ∧ 0 < sprangPhi D n s t}
  set T := (n : ℝ) * ((3 * D * n + 1 : ℕ) + ((s : ℝ) + 1) * (n + 1))
  have hTφ := sprangPhi_nonpos_far hD hn hs
  have hTn : (n : ℝ) < T := by
    simp only [T]
    have : (1 : ℝ) ≤ ((3 * D * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith [(by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (n + 1))]
  have hUT : ∀ t ∈ U, t < T := by
    intro t ht
    by_contra h
    exact absurd (sprangPhi_nonpos_mono hD hn hTn (not_lt.1 h) hTφ) (not_le.2 ht.2)
  set t₀ := (n : ℝ) + n / (2 * ((s : ℝ) + 1) * (n + 1))
  have ht₀ : t₀ ∈ U := ⟨by simp only [t₀]; have : (0 : ℝ) < n / (2 * ((s : ℝ) + 1) * (n + 1)) := by positivity
                           linarith, sprangPhi_pos_near hn⟩
  have hbdd : BddAbove U := ⟨T, fun t ht => (hUT t ht).le⟩
  set p := sSup U
  have hnp : (n : ℝ) < p := ht₀.1.trans_le (le_csSup hbdd ht₀)
  -- φ > 0 on (n, p)
  have hpos : ∀ t, (n : ℝ) < t → t < p → 0 < sprangPhi D n s t := by
    intro t ht htp
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ htp
    by_contra h
    exact absurd (sprangPhi_nonpos_mono hD hn ht htu.le (not_lt.1 h)) (not_le.2 hu.2)
  -- φ ≤ 0 on (p, ∞)
  have hneg : ∀ t, p < t → sprangPhi D n s t ≤ 0 := by
    intro t htp
    by_contra h
    exact absurd (le_csSup hbdd ⟨hnp.trans htp, not_le.1 h⟩) (not_le.2 htp)
  have hderiv : ∀ t, (n : ℝ) < t → HasDerivAt (sprangL D n s) (sprangPhi D n s t) t :=
    fun t ht => hasDerivAt_sprangL ht
  -- φ continuous at p, hence φ(p) = 0
  have hcontφ : ContinuousAt (sprangPhi D n s) p := by
    unfold sprangPhi
    have hi : ∀ i ∈ range (3 * D * n + 1), p - n + (i : ℝ) / D ≠ 0 := fun i _ => by
      have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
      linarith
    have hj : ∀ j ∈ range (n + 1), p + j ≠ 0 := fun j _ => by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    apply ContinuousAt.sub
    · exact tendsto_finsetSum _ fun i hi' =>
        continuousAt_const.div ((continuousAt_id.sub continuousAt_const).add continuousAt_const) (hi i hi')
    · exact continuousAt_const.mul (tendsto_finsetSum _ fun j hj' =>
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (hj j hj'))
  have hp0 : sprangPhi D n s p = 0 := by
    apply le_antisymm
    · -- limit from the right of values ≤ 0
      have hlim : Tendsto (sprangPhi D n s) (𝓝[>] p) (𝓝 (sprangPhi D n s p)) := hcontφ.tendsto.mono_left
        nhdsWithin_le_nhds
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hneg t ht)
    · have hlim : Tendsto (sprangPhi D n s) (𝓝[<] p) (𝓝 (sprangPhi D n s p)) := hcontφ.tendsto.mono_left
        nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      have : ∀ᶠ t in 𝓝[<] p, (n : ℝ) < t := by
        have : Set.Ioo (n : ℝ) p ∈ 𝓝[<] p := Ioo_mem_nhdsLT hnp
        filter_upwards [this] with t ht using ht.1
      filter_upwards [this, self_mem_nhdsWithin] with t ht htp using (hpos t ht htp).le
  refine ⟨p, hnp, hpos, hneg, hp0, ?_, ?_⟩
  · -- monotone on [n, p]
    have hL : MonotoneOn (sprangL D n s) (Set.Ioc (n : ℝ) p) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      · exact fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc]; exact fun t ht => (hderiv t ht.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]; intro t ht
        rw [(hderiv t ht.1).deriv]; exact (hpos t ht.1 ht.2).le
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with hxn | hxn
    · rw [← hxn, sprangR_self]; exact sprangR_nonneg hn hy.1
    · have hyn : (n : ℝ) < y := hxn.trans_le hxy
      rw [sprangR_eq_exp hxn, sprangR_eq_exp hyn]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hL ⟨hxn, hx.2⟩ ⟨hyn, hy.2⟩ hxy)) (sprangC_pos hD n s).le
  · -- antitone on [p, ∞)
    have hL : AntitoneOn (sprangL D n s) (Set.Ici p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun t ht => (hderiv t (hnp.trans_le ht)).continuousAt.continuousWithinAt
      · rw [interior_Ici]; exact fun t ht => (hderiv t (hnp.trans ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro t ht
        rw [(hderiv t (hnp.trans ht)).deriv]; exact hneg t ht
    intro x hx y hy hxy
    rw [sprangR_eq_exp (hnp.trans_le hx), sprangR_eq_exp (hnp.trans_le hy)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (hL hx hy hxy)) (sprangC_pos hD n s).le

/-- R7a's limit with unimodality discharged: if the peak is `o(r_n^{(D,D)})` along some choice of peaks, the ratio
tends to `1`. R7c supplies the peak width. -/
theorem tendsto_sprangRn_ratio_of_small {D s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hs : 3 * D + 1 ≤ s) (p : ℕ → ℝ)
    (hp : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ p n ∧ MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) (p n)) ∧
      AntitoneOn (sprangR D n s) (Set.Ici (p n)))
    (hsmall : Tendsto (fun n => sprangR D n s (p n) / sprangRn D n s D) atTop (𝓝 0)) :
    Tendsto (fun n => sprangRn D n s j / sprangRn D n s D) atTop (𝓝 1) :=
  tendsto_sprangRn_ratio_of_peak hD hj hs p
    (by filter_upwards [eventually_ge_atTop 1] with n hn using hp n hn) hsmall

/-- A canonical peak: for `n ≥ 1` the `p` of `sprangR_unimodal`, `n` otherwise. -/
noncomputable def sprangPeak (D n s : ℕ) : ℝ :=
  if h : 1 ≤ D ∧ 1 ≤ n ∧ 3 * D + 1 ≤ s then (sprangR_unimodal h.1 h.2.1 h.2.2).choose else n

theorem sprangPeak_spec {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) :
    (n : ℝ) < sprangPeak D n s ∧
      (∀ t, (n : ℝ) < t → t < sprangPeak D n s → 0 < sprangPhi D n s t) ∧
      (∀ t, sprangPeak D n s < t → sprangPhi D n s t ≤ 0) ∧ sprangPhi D n s (sprangPeak D n s) = 0 ∧
      MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) (sprangPeak D n s)) ∧
      AntitoneOn (sprangR D n s) (Set.Ici (sprangPeak D n s)) := by
  have h : 1 ≤ D ∧ 1 ≤ n ∧ 3 * D + 1 ≤ s := ⟨hD, hn, hs⟩
  unfold sprangPeak
  rw [dif_pos h]
  exact (sprangR_unimodal h.1 h.2.1 h.2.2).choose_spec

/-- **R7b, limit form.** With the canonical peak, `R(p_n) / r_n^{(D,D)} → 0` (R7c) gives the ratio limit. -/
theorem tendsto_sprangRn_ratio_of_peak_small {D s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hs : 3 * D + 1 ≤ s)
    (hsmall : Tendsto (fun n => sprangR D n s (sprangPeak D n s) / sprangRn D n s D) atTop (𝓝 0)) :
    Tendsto (fun n => sprangRn D n s j / sprangRn D n s D) atTop (𝓝 1) :=
  tendsto_sprangRn_ratio_of_small hD hj hs (fun n => sprangPeak D n s)
    (fun n hn => by
      obtain ⟨h1, -, -, -, h5, h6⟩ := sprangPeak_spec hD hn hs
      exact ⟨h1.le, h5, h6⟩) hsmall

end BallRivoalFC
