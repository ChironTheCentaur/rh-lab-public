/-
# Heat flow D4c-5c-2: one row of HB's two-density table from twelve named scalars

Hakimoglu-Brown arXiv:2610.12803, Prop. two-density (main.tex:1065-1185), row `i` of Table kernel-steps with
`t⁻ = t_i`, `t⁺ = t_{i+1}`. `twoDensity_X` (D4c-5b) and `rho_bounds` (D4c-5c-1) leave, per row, twelve scalars:

* `finPart t⁺ u 65536 k` (`k = 0,1,2`): HB's finite part of `δ_k`, a 65535-term sum;
* `tailVal u₈ k` (`k = 0,1,2`): the closed-form integral tail, `tailPart ≤ tailVal` proved here (`tailPart_le_tailVal`);
* `Zs u`, `psiS u`, `psi2S u`: `ζ(u)`, `−ζ'/ζ(u)`, `(ζ'/ζ)'(u)` as Dirichlet series;
* `rho0/1/2 t⁻`: the reflected budgets of D4c-5c-1 (closed forms in `69098^e`).

`RowScalars t⁻ t⁺ r` (**named hypothesis, NOT proved in Lean**) says each is at most the matching field of
`r : RowNums`. The numbers are certified in ball arithmetic by `gen/gen_heatflow_rows.py` and re-checked by
`gen/check_heatflow_rows.py`; the kernel route (LeanCert / partial sums + integral tails) is a later rung.

`RowArith i r` is the pure rational arithmetic (budgets `e_j`, `ε_j`, `C* ≥ C_i`, `G* ≤ G_i`) that `norm_num` proves
per row in `HeatFlowRowTable.lean`. **`twoDensity_of_row`**: `ApproxDisk X`, `RowScalars` and `RowArith` give
`TwoDensity X i`. No other hypotheses, no `sorry`.
-/
import DbnConverse.HeatFlowReflectRho

open Complex Set LSeries

noncomputable section

namespace DbnConverse.HeatFlow.Rows

open DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.TwoDensity DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.ReflectRho
  DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Danskin

/-- HB's integral tail of `δ_k` in closed form at `N₁ = 65536` (the right side of `tailPart_le_closed`). -/
def tailVal (u8 : ℝ) (k : ℕ) : ℝ :=
  ((65536 : ℕ) : ℝ) ^ (-(u8 - 1)) * tailPoly (u8 - 1) k (Real.log ((65536 : ℕ) : ℝ))

/-- `tailPart u₈ 65536 k ≤ tailVal u₈ k` for `u₈ ≥ 81/40`, `k ≤ 2`. -/
theorem tailPart_le_tailVal {u8 : ℝ} (hu : 81 / 40 ≤ u8) {k : ℕ} (hk : k ≤ 2) :
    tailPart u8 65536 k ≤ tailVal u8 k := by
  refine tailPart_le_closed (by linarith) hk ?_
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have h1 : (k : ℝ) / u8 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc Real.exp (k / u8) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
    _ ≤ ((65536 : ℕ) : ℝ) := by have := Real.exp_one_lt_d9; push_cast; linarith

/-- Twelve per-row upper bounds: `finPart` (`f0..f2`), `tailVal` (`g0..g2`), `Zs`, `psiS`, `psi2S`, `rho0..2`. -/
structure RowNums where
  f0 : ℝ
  f1 : ℝ
  f2 : ℝ
  g0 : ℝ
  g1 : ℝ
  g2 : ℝ
  z : ℝ
  ψ : ℝ
  ψ2 : ℝ
  r0 : ℝ
  r1 : ℝ
  r2 : ℝ

/-- **Named hypothesis (NOT proved in Lean):** the row's twelve scalars are at most the fields of `r`
(`u = 81/40 + 5.57t⁻`, `u₈ = 81/40 + 2.78t⁻`, `N₁ = 65536`). Certified per row by `gen/check_heatflow_rows.py`. -/
def RowScalars (tm tp : ℝ) (r : RowNums) : Prop :=
  finPart tp (uR tm) 65536 0 ≤ r.f0 ∧ finPart tp (uR tm) 65536 1 ≤ r.f1 ∧ finPart tp (uR tm) 65536 2 ≤ r.f2 ∧
  tailVal (u8R tm) 0 ≤ r.g0 ∧ tailVal (u8R tm) 1 ≤ r.g1 ∧ tailVal (u8R tm) 2 ≤ r.g2 ∧
  Zs (uR tm) ≤ r.z ∧ psiS (uR tm) ≤ r.ψ ∧ psi2S (uR tm) ≤ r.ψ2 ∧
  rho0 tm ≤ r.r0 ∧ rho1 tm ≤ r.r1 ∧ rho2 tm ≤ r.r2

/-- Budget `e₀ = δ₀ + ρ₀ + 10⁻⁶`. -/
def e0R (r : RowNums) : ℝ := r.f0 + r.g0 + r.r0 + 1 / 10 ^ 6
/-- Budget `e₁ = c₁δ₁ + ρ₁ + 4·10⁻⁵`. -/
def e1R (r : RowNums) : ℝ := c1 * (r.f1 + r.g1) + r.r1 + 4 / 10 ^ 5
/-- Budget `e₂ = c₂δ₂ + κδ₁ + ρ₂ + 16·10⁻⁴`. -/
def e2R (r : RowNums) : ℝ := c2 * (r.f2 + r.g2) + κs * (r.f1 + r.g1) + r.r2 + 16 / 10 ^ 4
/-- `ε₀ = Z e₀`. -/
def ε0R (r : RowNums) : ℝ := r.z * e0R r
/-- `ε₁ = Z(e₁ + c₁ψ e₀)`. -/
def ε1R (r : RowNums) : ℝ := r.z * (e1R r + c1 * r.ψ * e0R r)
/-- `ε₂ = Z(e₂ + 2c₁ψ e₁ + (κψ + c₂(ψ₂ + ψ²)) e₀)`. -/
def ε2R (r : RowNums) : ℝ :=
  r.z * (e2R r + 2 * (c1 * r.ψ) * e1R r + (κs * r.ψ + c2 * (r.ψ2 + r.ψ ^ 2)) * e0R r)

/-- The row arithmetic (rationals only): budgets nonnegative, `ε₀ < 1`, `ψ ≤ 1`, `C* ≥ C_i`, `G* ≤ G_i`. -/
def RowArith (i : ℕ) (r : RowNums) : Prop :=
  0 ≤ e0R r ∧ 0 ≤ e1R r ∧ 0 ≤ e2R r ∧ ε0R r < 1 ∧ r.ψ ≤ 1 ∧
  CRow i ≤ 5.5716 - 1 / 10 ^ 6 - c1 * r.ψ - ε1R r / (1 - ε0R r) ∧
  c2 * r.ψ2 + ε2R r / (1 - ε0R r) + (ε1R r / (1 - ε0R r)) ^ 2 + 2 / 10 ^ 10 ≤ GRow i

lemma tRow_le_fifth {i : ℕ} (hi : i < 24) : tRow (i + 1) ≤ 1 / 5 := by
  have := tRow_mono (show i + 1 ≤ 24 by omega)
  rw [tRow_24] at this; linarith

/-- **Row `i` of Prop. two-density at `x ≥ X`** from `ApproxDisk X`, the row scalars and the row arithmetic. -/
theorem twoDensity_of_row {i : ℕ} (hi : i < 24) {r : RowNums} (happ : ApproxDisk X)
    (hs : RowScalars (tRow i) (tRow (i + 1)) r) (ha : RowArith i r) : LogDeriv.TwoDensity X i := by
  obtain ⟨hf0, hf1, hf2, hg0, hg1, hg2, hz, hψ, hψ2, hr0, hr1, hr2⟩ := hs
  obtain ⟨he0n, he1n, he2n, hE0, hψ1, hC, hG⟩ := ha
  intro t ht x hx
  have htm : 0 ≤ tRow i := tRow_nonneg i
  have htp5 := tRow_le_fifth hi
  have hu8 : 81 / 40 ≤ u8R (tRow i) := by unfold u8R; linarith
  have t0 := tailPart_le_tailVal hu8 (k := 0) (by norm_num)
  have t1 := tailPart_le_tailVal hu8 (k := 1) (by norm_num)
  have t2 := tailPart_le_tailVal hu8 (k := 2) (by norm_num)
  obtain ⟨ρ0, ρ1, ρ2⟩ := rho_bounds htm ht.1 (ht.2.trans htp5) hx
  have hZ0 : 0 ≤ Zs (uR (tRow i)) := tsum_nonneg fun _ => norm_nonneg _
  have hP0 : 0 ≤ psiS (uR (tRow i)) := tsum_nonneg fun _ => norm_nonneg _
  have hP20 : 0 ≤ psi2S (uR (tRow i)) := tsum_nonneg fun _ => norm_nonneg _
  have hc1 : (0 : ℝ) ≤ c1 := by norm_num [c1]
  have hc2 : (0 : ℝ) ≤ c2 := by norm_num [c2]
  have hκ : (0 : ℝ) ≤ κs := by norm_num [κs]
  set u := uR (tRow i)
  set tp := tRow (i + 1)
  set u8 := u8R (tRow i)
  have hD1 : Dj tp u u8 65536 1 ≤ r.f1 + r.g1 := by unfold Dj; linarith
  have hD2 : Dj tp u u8 65536 2 ≤ r.f2 + r.g2 := by unfold Dj; linarith
  have m1 := mul_le_mul_of_nonneg_left hD1 hc1
  have m2 := mul_le_mul_of_nonneg_left hD2 hc2
  have m3 := mul_le_mul_of_nonneg_left hD1 hκ
  have hzn : 0 ≤ r.z := hZ0.trans hz
  have cψ := mul_le_mul_of_nonneg_left hψ hc1
  have hsq : psiS u ^ 2 ≤ r.ψ ^ 2 := pow_le_pow_left₀ hP0 hψ 2
  have key := twoDensity_X (e0 := e0R r) (e1 := e1R r) (e2 := e2R r) (ε0 := ε0R r) (ε1 := ε1R r)
    (ε2 := ε2R r) htm ht.1 ht.2 htp5 hx happ (hψ.trans hψ1)
    (by unfold Dj e0R; linarith) (by unfold e1R; linarith) (by unfold e2R; linarith)
    (by unfold ε0R; exact mul_le_mul_of_nonneg_right hz he0n) hE0
    (by
      unfold ε1R
      refine mul_le_mul hz ?_ (by have := mul_nonneg (mul_nonneg hc1 hP0) he0n; linarith) hzn
      have := mul_le_mul_of_nonneg_right cψ he0n; linarith)
    (by
      unfold ε2R
      have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cψ (by norm_num : (0 : ℝ) ≤ 2)) he1n
      have a2 : κs * psiS u + c2 * (psi2S u + psiS u ^ 2) ≤ κs * r.ψ + c2 * (r.ψ2 + r.ψ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hψ hκ
        have := mul_le_mul_of_nonneg_left (add_le_add hψ2 hsq) hc2
        linarith
      have a3 := mul_le_mul_of_nonneg_right a2 he0n
      have n1 : 0 ≤ 2 * (c1 * psiS u) * e1R r := by positivity
      have n2 : 0 ≤ (κs * psiS u + c2 * (psi2S u + psiS u ^ 2)) * e0R r := by positivity
      refine mul_le_mul hz ?_ (by linarith) hzn
      linarith)
  refine ⟨hC.trans ?_, le_trans ?_ hG⟩
  · linarith [key.1]
  · have := mul_le_mul_of_nonneg_left hψ2 hc2
    linarith [key.2]

end DbnConverse.HeatFlow.Rows
