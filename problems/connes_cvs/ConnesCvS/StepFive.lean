import ConnesCvS.LemmaPhi
import ConnesCvS.UnimodalSine

/-!
# Lean rung K-L5a: K2g Step 5' and the antitone autocorrelation (x = 2, every N, given W1-W3)

`problems/connes_approximants/AUTOCORR_K2G.md` section 1, Step 5', on the `k` of K-L3:
`k = autocorr (cut L (cosPoly L N a))` with the end coefficients `EndCoeffs N a w s`.

* `pf`, `pD`: `p = ψ - w_N σ`, `p' = ψ' - w_N σ'` (`p' ≥ 0` is `TrigSums.pDeriv_nonneg`, so `p ≥ 0` on `[0, π]`).
* **`Qf_ge`**: `Q(θ) ≥ 1/4 + w_N² Φ_N(θ) ≥ 1/4` on `[0, π]` under W1 (`w > 0`), W2 (nonincreasing), W3 (convex),
  via `LemmaPhi.phi_nonneg`. W4 is not used.
* `autocorr_deriv_le`: on `(0, L)`, `k' ≤ -s²/4` (PQ form for `u ≤ L/2`, Q form beyond, `P ≥ 0` by
  `TrigSums.P_nonneg`).
* **`autocorr_decr`**: `k(v) ≤ k(u) - (s²/4)(v - u)` for `0 ≤ u ≤ v ≤ L`, so `k` is strictly decreasing when `s ≠ 0`.
* **`integral_autocorr_sin_pos_of_W`**: `0 < ∫_0^L k(u) sin(t u) du` for every `t > 0`, `N ≥ 1`, `s ≠ 0`
  (Lemma 4's hypothesis, via `SineAntitone.integral_sin_pos`).

Hypotheses are exactly `EndCoeffs` and W1-W3 on `w`, as Lean hypotheses (no `sorry`). Not here (K-L5b): the bridge
from K-L1's `ℤ`-indexed `ξ` / `window_sign` (which supplies W1 and `s > 0`) to `EndCoeffs`, and W2/W3 as named Props.
-/

open Real intervalIntegral MeasureTheory Set Finset

namespace ConnesCvS.StepFive

open TrigSums AutocorrSplit LemmaPhi SineForm Autocorr

/-- `p = ψ - w_N σ_N`. -/
noncomputable def pf (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ := psi w N θ - w N * sigma N θ

/-- `p' = ψ' - w_N σ_N'`. -/
noncomputable def pD (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ := psiD w N θ - w N * sinSum N θ

lemma hasDerivAt_pf (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : HasDerivAt (pf w N) (pD w N θ) θ :=
  (hasDerivAt_psi w N θ).sub ((hasDerivAt_sigma N θ).const_mul (w N))

lemma continuous_pf (w : ℕ → ℝ) (N : ℕ) : Continuous (pf w N) := by
  have := continuous_psi w N; have := continuous_sigma N; unfold pf; fun_prop

lemma continuous_pD (w : ℕ → ℝ) (N : ℕ) : Continuous (pD w N) := by
  have := continuous_psiD w N; have := continuous_sinSum N; unfold pD; fun_prop

lemma pD_nonneg (w : ℕ → ℝ) (N : ℕ)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ pD w N θ :=
  pDeriv_nonneg w N W2 W3 h0 hπ

lemma pf_zero (w : ℕ → ℝ) (N : ℕ) : pf w N 0 = 0 := by simp [pf, psi_zero, sigma_zero]

lemma pf_nonneg (w : ℕ → ℝ) (N : ℕ)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ pf w N θ := by
  have := le_of_hasDerivAt_nonneg h0 (fun x _ => hasDerivAt_pf w N x)
    (fun x hx => pD_nonneg w N W2 W3 hx.1.le (by linarith [hx.2]))
  rwa [pf_zero] at this

/-- The convolution in `Q` is at least `w_N² Φ_N(θ)` on `[0, π]`. -/
theorem conv_ge_phi (w : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) (W1 : ∀ j ∈ Finset.Icc 1 N, 0 < w j)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    w N ^ 2 * Phi N θ ≤ ∫ τ in (0 : ℝ)..θ, psi w N τ * psiD w N (θ - τ) := by
  set c := w N with hc
  have hc0 : 0 ≤ c := (W1 N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).le
  have hf : Continuous fun τ => psi w N τ * psiD w N (θ - τ) := by
    have := continuous_psi w N; have := continuous_psiD w N; fun_prop
  have hΦc : Continuous fun x => psi (fun _ => 1) N x * psiD (fun _ => 1) N (θ - x) := by
    have := continuous_psi (fun _ => (1 : ℝ)) N; have := continuous_psiD (fun _ => (1 : ℝ)) N; fun_prop
  have h := sub_le_integral hf h0
    (F := fun τ => -(c * (pf w N τ * sigma N (θ - τ)))
      + c ^ 2 * ∫ x in (0 : ℝ)..τ, psi (fun _ => 1) N x * psiD (fun _ => 1) N (θ - x))
    (F' := fun τ => -(c * (pD w N τ * sigma N (θ - τ) + pf w N τ * -sinSum N (θ - τ)))
      + c ^ 2 * (psi (fun _ => 1) N τ * psiD (fun _ => 1) N (θ - τ)))
    (fun τ _ => (((hasDerivAt_pf w N τ).mul (hasDerivAt_sub_left (hasDerivAt_sigma N (θ - τ)))).const_mul c).neg.add
      (((hΦc.integral_hasStrictDerivAt 0 τ).hasDerivAt).const_mul (c ^ 2)))
    (fun τ hτ => by
      have hτ0 : 0 ≤ τ := hτ.1.le
      have hτπ : τ ≤ π := by linarith [hτ.2]
      have hx0 : 0 ≤ θ - τ := by linarith [hτ.2]
      have hxπ : θ - τ ≤ π := by linarith [hτ.1]
      have e1 : psi w N τ = pf w N τ + c * sigma N τ := by simp only [pf, hc]; ring
      have e2 : psiD w N (θ - τ) = pD w N (θ - τ) + c * sinSum N (θ - τ) := by simp only [pD, hc]; ring
      have hp := pf_nonneg w N W2 W3 hτ0 hτπ
      have hpd := pD_nonneg w N W2 W3 hx0 hxπ
      have hpd' := pD_nonneg w N W2 W3 hτ0 hτπ
      have hs := sigma_nonneg N τ
      have hs' := sigma_nonneg N (θ - τ)
      have k1 := mul_nonneg hp hpd
      have k2 := mul_nonneg hc0 (mul_nonneg hs hpd)
      have k3 := mul_nonneg hc0 (mul_nonneg hpd' hs')
      rw [e1, e2, psiD_one]
      change -(c * (pD w N τ * sigma N (θ - τ) + pf w N τ * -sinSum N (θ - τ))) +
          c ^ 2 * (sigma N τ * sinSum N (θ - τ)) ≤ _
      nlinarith)
  simp only [sub_self, sigma_zero, pf_zero, mul_zero, zero_mul, neg_zero, integral_same, zero_add, sub_zero] at h
  exact h

/-- **K2g Step 5'.** `Q(θ) ≥ 1/4` on `[0, π]` under W1-W3 (no W4). -/
theorem Qf_ge (w : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) (W1 : ∀ j ∈ Finset.Icc 1 N, 0 < w j)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 1 / 4 ≤ Qf w N θ := by
  have h1 := conv_ge_phi w N hN W1 W2 W3 h0 hπ
  have h2 := mul_nonneg (sq_nonneg (w N)) (phi_nonneg N h0 hπ)
  have h3 := psi_nonneg w N W1 θ
  unfold Qf
  linarith

/-- On `(0, L)`, `k' ≤ -s²/4`. -/
theorem autocorr_deriv_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {a w : ℕ → ℝ} {s : ℝ}
    (hE : EndCoeffs N a w s) (W1 : ∀ j ∈ Finset.Icc 1 N, 0 < w j)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {u : ℝ} (hu : u ∈ Ioo 0 L) :
    ∃ d, HasDerivAt (autocorr (cut L (cosPoly L N a))) d u ∧ d ≤ -(s ^ 2 / 4) := by
  have hs2 := sq_nonneg s
  by_cases hhalf : u ≤ L / 2
  · refine ⟨_, hasDerivAt_autocorr_PQ hL hE hu, ?_⟩
    have h0 : 0 ≤ 2 * π * u / L := by have := hu.1; positivity
    have hπ : 2 * π * u / L ≤ π := by
      rw [div_le_iff₀ hL]; nlinarith [pi_pos]
    have hQ := Qf_ge w N hN W1 W2 W3 h0 hπ
    have hP : 0 ≤ Pf w N (2 * π * u / L) :=
      mul_nonneg pi_pos.le (P_nonneg w N W1 W2 h0 hπ)
    nlinarith
  · push Not at hhalf
    refine ⟨_, hasDerivAt_autocorr_Q hL hE hu, ?_⟩
    have h0 : 0 ≤ 2 * π * (L - u) / L := div_nonneg (by nlinarith [pi_pos, hu.2]) hL.le
    have hπ : 2 * π * (L - u) / L ≤ π := by
      rw [div_le_iff₀ hL]; nlinarith [pi_pos]
    have hQ := Qf_ge w N hN W1 W2 W3 h0 hπ
    nlinarith

/-- **`k` decreases at rate at least `s²/4` on `[0, L]`.** -/
theorem autocorr_decr {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {a w : ℕ → ℝ} {s : ℝ}
    (hE : EndCoeffs N a w s) (W1 : ∀ j ∈ Finset.Icc 1 N, 0 < w j)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) :
    autocorr (cut L (cosPoly L N a)) v ≤ autocorr (cut L (cosPoly L N a)) u - s ^ 2 / 4 * (v - u) := by
  set k := autocorr (cut L (cosPoly L N a))
  have hkc : ContinuousOn k (Icc 0 L) :=
    (continuousOn_autocorr_cut (continuous_cosPoly L N a)).mono Icc_subset_Ici_self
  have hanti : AntitoneOn (fun x => k x + s ^ 2 / 4 * x) (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
    · exact hkc.add (by fun_prop)
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, hd, _⟩ := autocorr_deriv_le hL hN hE W1 W2 W3 hx
      have hd2 : HasDerivAt (fun y => k y + s ^ 2 / 4 * y) (d + s ^ 2 / 4 * 1) x :=
        hd.add ((hasDerivAt_id' x).const_mul _)
      exact hd2.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨d, hd, hdle⟩ := autocorr_deriv_le hL hN hE W1 W2 W3 hx
      have hd2 : HasDerivAt (fun y => k y + s ^ 2 / 4 * y) (d + s ^ 2 / 4 * 1) x :=
        hd.add ((hasDerivAt_id' x).const_mul _)
      rw [hd2.deriv]
      linarith
  have := hanti ⟨hu, by linarith⟩ ⟨by linarith, hv⟩ huv
  simp only at this
  linarith

/-- `k(u) = 0` for `u ≥ L`. -/
lemma autocorr_zero_of_ge {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : L ≤ u) :
    autocorr (cut L (cosPoly L N a)) u = 0 := by
  have hsupp : ∀ x, L / 2 < |x| → cut L (cosPoly L N a) x = 0 := fun x hx => cut_supp x hx
  have hcont := continuousOn_autocorr_cut (L := L) (continuous_cosPoly L N a)
  rcases hu.lt_or_eq with h | h
  · exact UnimodalSine.autocorr_eq_zero_of_ge hsupp h
  · subst h
    have hsub : Ioi L ⊆ Ici 0 := fun v hv => le_of_lt (lt_trans hL hv)
    have hcw : ContinuousWithinAt (autocorr (cut L (cosPoly L N a))) (Ioi L) L :=
      (hcont L (mem_Ici.mpr hL.le)).mono hsub
    have h1 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin L (Ioi L))
        (nhds (autocorr (cut L (cosPoly L N a)) L)) :=
      hcw.tendsto.congr' (eventually_nhdsWithin_of_forall fun v hv =>
        UnimodalSine.autocorr_eq_zero_of_ge hsupp hv)
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **Lemma 4's hypothesis at x = 2 for every `N`, given W1-W3.** `0 < ∫_0^L k(u) sin(t u) du` for every `t > 0`. -/
theorem integral_autocorr_sin_pos_of_W {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N)
    {a w : ℕ → ℝ} {s : ℝ} (hs : s ≠ 0) (hE : EndCoeffs N a w s) (W1 : ∀ j ∈ Finset.Icc 1 N, 0 < w j)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2)) :
    0 < ∫ u in (0 : ℝ)..L, autocorr (cut L (cosPoly L N a)) u * sin (t * u) := by
  have hdec := fun {u v : ℝ} => autocorr_decr hL hN hE W1 W2 W3 (u := u) (v := v)
  have hzero := fun {u : ℝ} => autocorr_zero_of_ge hL N a (u := u)
  have hs2 : 0 < s ^ 2 := by positivity
  refine SineAntitone.integral_sin_pos hL ht (continuousOn_autocorr_cut (continuous_cosPoly L N a)) ?_
    (fun u hu => hzero hu) ?_
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    by_cases hyL : y ≤ L
    · have := hdec hx hxy hyL
      nlinarith
    · push Not at hyL
      rw [hzero hyL.le]
      by_cases hxL : x ≤ L
      · have := hdec hx hxL le_rfl
        rw [hzero le_rfl] at this
        nlinarith
      · push Not at hxL; rw [hzero hxL.le]
  · have := hdec le_rfl hL.le le_rfl
    rw [hzero le_rfl] at this
    nlinarith

end ConnesCvS.StepFive
