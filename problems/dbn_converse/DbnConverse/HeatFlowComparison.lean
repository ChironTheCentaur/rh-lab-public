/-
**Heat-flow rung R3a: the comparison assembly** (pure assembly; no analysis of `H_t`).

The method is R. Hakimoglu-Brown's, arXiv:2610.12803 (not refereed), building on Polymath15; the step table is
theirs, machine-checked in `HeatFlowCertificate.lean` (R2). This file chains the 24 rows of that table through R1's
scalar first-contact comparison `le_barrier` and the gate `barrier_le_iff_gate`:

* `step_le`: one row. If `f` is continuous and non-increasing on `[t₀, t₀ + d]`, `f t₀ ≤ q₀`, the gate
  `2 + k q₀ ≤ e^{kd}(2 + k q₁)` holds, `b ≤ q₁`, and at every `x ∈ [t₀, t₀ + d)` with `b < f x ≤ q₀` the lower right
  Dini derivative of `f` is at most `−2 − k f x`, then `f (t₀ + d) ≤ q₁`. (If `f` ends at or below `b` there is
  nothing to do; otherwise monotonicity keeps `b < f ≤ q₀` on the whole interval and `le_barrier` applies.)
* `le_final`: the 24 rows chained: `f 0 ≤ 9/16` and the row hypotheses `RowDini f i` give `f t_24 ≤ 1/25`.

The two analytic hypotheses on `f` that are NOT proved here, and are what `f = M`, `M t = sup (Im z)²` over zeros of
`H_t`, has to satisfy (HEATFLOW_SCOPE.md sec E; HB main.tex:644-671, 1206-1255):
* continuity of `f` on `[0, t_24]` and `RowDini f i` (the zero dynamics with HB's `C_i`, `G_i` bounds: rungs R4/R5);
* `f` non-increasing (de Bruijn 1950, Thm 13 at a general time; `HeatFlowLambda.lean` takes it as a named Prop and
  derives monotonicity of `M` from it).
This is a machine-checked REDUCTION (math-lab progress item 3), the same shape as Gordon's Lean companion; it is not
a Λ bound and not a record.
-/
import DbnConverse.HeatFlowCertificate

open Real Set Filter Topology

noncomputable section

namespace DbnConverse.HeatFlow.Comparison

open DbnConverse.HeatFlow DbnConverse.HeatFlow.Certificate

/-! ### One row -/

/-- **One row of the comparison.** `f` continuous and non-increasing on `[t₀, t₀ + d]`, `f t₀ ≤ q₀`, the gate holds
and `b ≤ q₁`; the Dini bound `D⁺f ≤ −2 − k f` is needed only where `b < f x ≤ q₀`. Then `f (t₀ + d) ≤ q₁`. -/
theorem step_le {f : ℝ → ℝ} {k t₀ d q₀ q₁ b : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (hc : ContinuousOn f (Icc t₀ (t₀ + d))) (ha : AntitoneOn f (Icc t₀ (t₀ + d)))
    (h₀ : f t₀ ≤ q₀) (hbq : b ≤ q₁)
    (hgate : 2 + k * q₀ ≤ exp (k * d) * (2 + k * q₁))
    (hdini : ∀ x ∈ Ico t₀ (t₀ + d), b < f x → f x ≤ q₀ →
      ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) :
    f (t₀ + d) ≤ q₁ := by
  by_cases hend' : f (t₀ + d) ≤ b
  · linarith
  have hend : b < f (t₀ + d) := not_le.mp hend'
  have hmem : t₀ + d ∈ Icc t₀ (t₀ + d) := ⟨by linarith, le_rfl⟩
  have hst : t₀ ∈ Icc t₀ (t₀ + d) := ⟨le_rfl, by linarith⟩
  have hb : ∀ x ∈ Icc t₀ (t₀ + d), b < f x := fun x hx => lt_of_lt_of_le hend (ha hx hmem hx.2)
  have hq : ∀ x ∈ Icc t₀ (t₀ + d), f x ≤ q₀ := fun x hx => le_trans (ha hst hx hx.1) h₀
  have hle := le_barrier hk hc h₀
    (fun x hx _ => hdini x hx (hb x (Ico_subset_Icc_self hx)) (hq x (Ico_subset_Icc_self hx))) (t₀ + d) hmem
  exact hle.trans ((barrier_le_iff_gate hk).2 hgate)

/-! ### The table as functions of the row index -/

/-- Row heights `q_i` of HB's table (`HeatFlowCertificate`), with `q_24 = 1/25`. -/
def qRow : ℕ → ℝ
  | 0 => q0
  | 1 => q1
  | 2 => q2
  | 3 => q3
  | 4 => q4
  | 5 => q5
  | 6 => q6
  | 7 => q7
  | 8 => q8
  | 9 => q9
  | 10 => q10
  | 11 => q11
  | 12 => q12
  | 13 => q13
  | 14 => q14
  | 15 => q15
  | 16 => q16
  | 17 => q17
  | 18 => q18
  | 19 => q19
  | 20 => q20
  | 21 => q21
  | 22 => q22
  | 23 => q23
  | _ => 1 / 25

/-- Row rates `k_i = stepRate p q_i λ_i μ_i C_i G_i` (eq. new-k); unused beyond row 23. -/
def kRow : ℕ → ℝ
  | 0 => stepRate p q0 lam0 mu0 C0 G0
  | 1 => stepRate p q1 lam1 mu1 C1 G1
  | 2 => stepRate p q2 lam2 mu2 C2 G2
  | 3 => stepRate p q3 lam3 mu3 C3 G3
  | 4 => stepRate p q4 lam4 mu4 C4 G4
  | 5 => stepRate p q5 lam5 mu5 C5 G5
  | 6 => stepRate p q6 lam6 mu6 C6 G6
  | 7 => stepRate p q7 lam7 mu7 C7 G7
  | 8 => stepRate p q8 lam8 mu8 C8 G8
  | 9 => stepRate p q9 lam9 mu9 C9 G9
  | 10 => stepRate p q10 lam10 mu10 C10 G10
  | 11 => stepRate p q11 lam11 mu11 C11 G11
  | 12 => stepRate p q12 lam12 mu12 C12 G12
  | 13 => stepRate p q13 lam13 mu13 C13 G13
  | 14 => stepRate p q14 lam14 mu14 C14 G14
  | 15 => stepRate p q15 lam15 mu15 C15 G15
  | 16 => stepRate p q16 lam16 mu16 C16 G16
  | 17 => stepRate p q17 lam17 mu17 C17 G17
  | 18 => stepRate p q18 lam18 mu18 C18 G18
  | 19 => stepRate p q19 lam19 mu19 C19 G19
  | 20 => stepRate p q20 lam20 mu20 C20 G20
  | 21 => stepRate p q21 lam21 mu21 C21 G21
  | 22 => stepRate p q22 lam22 mu22 C22 G22
  | 23 => stepRate p q23 lam23 mu23 C23 G23
  | _ => 1

/-- Step lengths `d_i`: `1/200` for rows `0..22`, `463/100000` for row 23 (as in `gate_i`). -/
def dRow : ℕ → ℝ
  | 23 => 463 / 100000
  | _ => 1 / 200

/-- Row start times `t_i = d_0 + ... + d_{i-1}`. -/
def tRow (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, dRow j

lemma dRow_pos (i : ℕ) : 0 < dRow i := by
  unfold dRow; split <;> norm_num

lemma tRow_zero : tRow 0 = 0 := by simp [tRow]

lemma tRow_succ (i : ℕ) : tRow (i + 1) = tRow i + dRow i := by
  simp [tRow, Finset.sum_range_succ]

lemma tRow_nonneg (i : ℕ) : 0 ≤ tRow i :=
  Finset.sum_nonneg fun j _ => (dRow_pos j).le

lemma tRow_mono {i j : ℕ} (h : i ≤ j) : tRow i ≤ tRow j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => (dRow_pos k).le

/-- `t_24 = 23·(1/200) + 463/100000`, the time in `table_final`. -/
lemma tRow_24 : tRow 24 = 23 * (1 / 200 : ℝ) + (463 / 100000 : ℝ) := by
  simp only [tRow, Finset.sum_range_succ, Finset.sum_range_zero, dRow]
  norm_num

lemma qRow_zero : qRow 0 = 9 / 16 := table_final.1

lemma qRow_24 : qRow 24 = 1 / 25 := rfl

lemma kRow_pos {i : ℕ} (hi : i < 24) : 0 < kRow i := by
  interval_cases i
  · exact stepRate_pos_0
  · exact stepRate_pos_1
  · exact stepRate_pos_2
  · exact stepRate_pos_3
  · exact stepRate_pos_4
  · exact stepRate_pos_5
  · exact stepRate_pos_6
  · exact stepRate_pos_7
  · exact stepRate_pos_8
  · exact stepRate_pos_9
  · exact stepRate_pos_10
  · exact stepRate_pos_11
  · exact stepRate_pos_12
  · exact stepRate_pos_13
  · exact stepRate_pos_14
  · exact stepRate_pos_15
  · exact stepRate_pos_16
  · exact stepRate_pos_17
  · exact stepRate_pos_18
  · exact stepRate_pos_19
  · exact stepRate_pos_20
  · exact stepRate_pos_21
  · exact stepRate_pos_22
  · exact stepRate_pos_23

/-- The 24 gates of `HeatFlowCertificate`, indexed. -/
lemma gate_row {i : ℕ} (hi : i < 24) :
    2 + kRow i * qRow i ≤ exp (kRow i * dRow i) * (2 + kRow i * qRow (i + 1)) := by
  interval_cases i
  · exact gate_0
  · exact gate_1
  · exact gate_2
  · exact gate_3
  · exact gate_4
  · exact gate_5
  · exact gate_6
  · exact gate_7
  · exact gate_8
  · exact gate_9
  · exact gate_10
  · exact gate_11
  · exact gate_12
  · exact gate_13
  · exact gate_14
  · exact gate_15
  · exact gate_16
  · exact gate_17
  · exact gate_18
  · exact gate_19
  · exact gate_20
  · exact gate_21
  · exact gate_22
  · exact gate_23

/-- Every target height is at least `1/25`. -/
lemma qRow_ge {i : ℕ} (hi : i ≤ 24) : 1 / 25 ≤ qRow i := by
  interval_cases i <;> simp only [qRow] <;> norm_num [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13,
    q14, q15, q16, q17, q18, q19, q20, q21, q22, q23]

/-! ### The chained comparison -/

/-- **Row hypothesis (H2) for row `i`.** On `[t_i, t_{i+1})`, wherever `1/25 < f x ≤ q_i`, the lower right Dini
derivative of `f` at `x` is at most `−2 − k_i f x` (stated, as in `le_barrier`, as: for every `r > −2 − k_i f x`,
slopes below `r` occur arbitrarily close to the right of `x`). For `f = M` this is HB's `q' ≤ −2 − kq`
(main.tex:1231) at the top zero, i.e. R1's `sq_velocity_le` fed by `collective_step` with the row-`i` bounds
`S ≥ C_i`, `∂_pS ≤ G_i`; its proof needs the zero dynamics of `H_t` (R4) and those bounds (R5). -/
def RowDini (f : ℝ → ℝ) (i : ℕ) : Prop :=
  ∀ x ∈ Ico (tRow i) (tRow (i + 1)), 1 / 25 < f x → f x ≤ qRow i →
    ∀ r, -2 - kRow i * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r

/-- **The table chained.** If `f` is continuous and non-increasing on `[0, t_24]`, `f 0 ≤ 9/16`, and every row
hypothesis holds, then `f t_i ≤ q_i` for every `i ≤ 24`. -/
theorem le_qRow {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 (tRow 24))) (ha : AntitoneOn f (Icc 0 (tRow 24)))
    (h0 : f 0 ≤ 9 / 16) (hdini : ∀ i < 24, RowDini f i) : ∀ i ≤ 24, f (tRow i) ≤ qRow i := by
  intro i
  induction i with
  | zero => intro _; rw [tRow_zero, qRow_zero]; exact h0
  | succ i ih =>
    intro hi
    have hi' : i < 24 := by omega
    have hsub : Icc (tRow i) (tRow i + dRow i) ⊆ Icc 0 (tRow 24) := by
      intro x hx
      refine ⟨(tRow_nonneg i).trans hx.1, hx.2.trans ?_⟩
      rw [← tRow_succ]; exact tRow_mono hi
    rw [tRow_succ]
    refine step_le (b := 1 / 25) (kRow_pos hi') (dRow_pos i).le (hc.mono hsub) (ha.mono hsub)
      (ih hi'.le) (qRow_ge hi) (gate_row hi') ?_
    intro x hx
    rw [← tRow_succ] at hx
    exact hdini i hi' x hx

/-- **R3a.** Under (H1) continuity, (H4) monotonicity, (H3) `f 0 ≤ 9/16` and (H2) the 24 row hypotheses,
`f t_24 ≤ 1/25`. -/
theorem le_final {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 (tRow 24))) (ha : AntitoneOn f (Icc 0 (tRow 24)))
    (h0 : f 0 ≤ 9 / 16) (hdini : ∀ i < 24, RowDini f i) : f (tRow 24) ≤ 1 / 25 :=
  le_qRow hc ha h0 hdini 24 le_rfl

/-- `t_24 + (1/25)/2 = 13963/100000` (from `table_final`). -/
lemma tRow_24_add : tRow 24 + (1 / 25 : ℝ) / 2 = 13963 / 100000 := by
  rw [tRow_24]; exact table_final.2

end DbnConverse.HeatFlow.Comparison
