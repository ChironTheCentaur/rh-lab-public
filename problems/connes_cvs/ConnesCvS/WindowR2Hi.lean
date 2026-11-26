import ConnesCvS.WindowR2Low
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Lean rung W-6: the analytic R2 rows `j ≥ 8` for every `N ≥ 21` (Connes x = 2)

Written model: AUTOCORR_K2F.md section 3.4, with
J0 = 8 and Lean's constants (`α = α*`, `η = 1/625`, `m = −1/50`, `μ < 1/50`, `ℓ_1`, `S̄` from `WindowR2Low`). Design and
float mirror: project folder `connes-w23-2026-11-19/W6/`.

For `i = 1, 2` the row `V_ij = (−1)^i Δ^i U_j` is `β_ij + Σ_k κ_ijk w_k` (`WindowR2Low.V_eq`). Split
`K_lk = 1/(2(l+k)) + 2α/(lk) − E_lk` (`E_kk = 0`). Then

* Hilbert part: every column is `≥ 0`; keep only `k = 1`: `H_i(j) w_1`.
* `α` part: `2α D_i(j) Σ_k w_k/k ≥ 2α D_i S̄ w_1` (`D_1 = 1/(j(j+1))`, `D_2 = 2/(j(j+1)(j+2))`; (S)).
* `ε` part, column `k`:
  - stencil `j ≤ k ≤ j+i`: `|E_lk| ≤ 4η/j³`, `w_k ≤ C_c w_1`;
  - otherwise `E_lk = ε_l (1/(l−k) − 1/(l+k)) − ε_k (1/(l−k) + 1/(l+k))`; the `ε_k` part is differenced in `j`
    (`2k ≤ j`: `≤ η L_i/j^(i+1) · w_k/k`; `2k > j`: `ε_k ≤ 8η/j³`, telescoping in the distance to the stencil, `w_k ≤ C_c w_1`);
    the `ε_l` part is not (`|ε_l| ≤ η/j³`; `2k/|l²−k²| ≤ (8/3)/k` off `(l/2, 2l)`, `≤ (4/3)/|l−k|` on it, harmonic sum
    `≤ 2(1 + log l)` against `w_k ≤ C_w/(log(l/2) + c_0) w_1`).
* `w_k ≤ C_w w_1/(log k + c_0)` for `k ≥ 5`: (C) (`WindowR2Low.wC_le`) with `b_k ≤ 1/4` and `ã_k ≥ log k − log log 2 − …`
  (`WindowR1Tail.R_lo`).

Scaled by `j^(i+1)` every piece is bounded by its value at `j = 8`; the result is a rational inequality.

| Lean name | statement |
|---|---|
| `w_le_log` | `w_k ≤ C_w w_1/(log k + c_0)`, `5 ≤ k ≤ N` |
| `epsCol_le` | the `ε` column bound, every `k ≤ N` |
| **`row_hi`** | `V_ij ≥ 0`, `i = 1, 2`, `j ≥ 8`, `j + i ≤ N`, every `N ≥ 21` |
| **`r2Hi`** | `WindowR2Low.R2Hi`, no hypothesis |
| **`I_neg_ground_weil`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0`, **no hypothesis** |

No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.WindowR2Hi

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest OddRowsLow WindowShape LemmaEX2 GroundLower WindowR2Low

/-! ## 1. Constants -/

/-- `c_0`: `ã_k − μ ≥ log k + c_0` for `k ≥ 5`. -/
def c0Q : ℚ := 27 / 100
/-- `C_w = 1/(4 ℓ_1) + P S̄`. -/
def CwQ : ℚ := 1 / (4 * ellQ 1) + PQ * SbarQ
/-- Lower bound of `log 2`. -/
def l2Q : ℚ := 6931471803 / 10000000000
/-- `ρ ≥ (1 + log l)/(log(l/2) + c_0)` for `l ≥ 8`. -/
def rhoQ : ℚ := 19 / 10
/-- `C_c = C_w/(2 log 2 + c_0)` (upper bound). -/
def CcQ : ℚ := CwQ / (2 * l2Q + c0Q)

lemma log2_gt : (l2Q : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; unfold l2Q; push_cast; linarith

lemma CwQ_pos : (0 : ℝ) < CwQ := by
  have : (0 : ℚ) < CwQ := by unfold CwQ PQ etaQ SbarQ ellQ ellL; norm_num
  exact_mod_cast this

/-! ## 2. The kernel split -/

/-- `E_lk` with `E_kk = 0`. -/
def Ed (l k : ℕ) : ℝ := if l = k then 0 else Eeps bW alphaStar l k

/-- `ε_n`. -/
abbrev ep (n : ℕ) : ℝ := epsOf bW alphaStar n

lemma Kx_split {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    Kx l k = 1 / (2 * ((l : ℝ) + k)) + 2 * alphaStar / k * (1 / (l : ℝ)) - Ed l k := by
  have hl0 : (l : ℝ) ≠ 0 := by have : (0 : ℝ) < l := by exact_mod_cast hl
                               exact this.ne'
  have hk0 : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  by_cases h : l = k
  · subst h; rw [Kx_diag hl]; unfold Ed; rw [if_pos rfl]; field_simp; ring
  · rw [Kx_offE hl hk h]; unfold Ed; rw [if_neg h]; field_simp

lemma combR_lin (i : ℕ) (f g h : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    combR i (fun x => f x + c * g x - h x) j = combR i f j + c * combR i g j - combR i h j := by
  unfold combR; split_ifs <;> ring

/-- `κ_ijk = Hilbert + (2α/k) D_i − combR E`. -/
lemma kap_split {i j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    combR i (fun x => Kx x k) j = combR i (fun x => 1 / (2 * ((x : ℝ) + k))) j +
      2 * alphaStar / k * combR i (fun x => 1 / (x : ℝ)) j - combR i (fun x => Ed x k) j := by
  rw [← combR_lin]
  unfold combR
  split_ifs
  · dsimp only; rw [Kx_split hj hk, Kx_split (l := j + 1) (by omega) hk]
  · dsimp only; rw [Kx_split hj hk, Kx_split (l := j + 1) (by omega) hk, Kx_split (l := j + 2) (by omega) hk]

/-! ## 3. Hilbert and `α` parts -/

lemma hil_nonneg {i j : ℕ} (hi : i = 1 ∨ i = 2) (k : ℕ) (hj : 1 ≤ j) :
    0 ≤ combR i (fun x => 1 / (2 * ((x : ℝ) + k))) j := by
  have hc : (0 : ℝ) < (j : ℝ) + k := by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
                                        positivity
  rcases hi with rfl | rfl
  · rw [combR_one]; push_cast
    have e : 1 / (2 * ((j : ℝ) + k)) - 1 / (2 * ((j : ℝ) + 1 + k)) = 1 / (2 * ((j + k) * (j + k + 1))) := by
      field_simp; ring
    rw [e]; positivity
  · rw [combR_two]; push_cast
    have e : 1 / (2 * ((j : ℝ) + k)) - 2 * (1 / (2 * ((j : ℝ) + 1 + k))) + 1 / (2 * ((j : ℝ) + 2 + k)) =
        1 / ((j + k) * (j + k + 1) * (j + k + 2)) := by field_simp; ring
    rw [e]; positivity

/-- `H_i(j)`: the `k = 1` Hilbert column. -/
def Hh (i : ℕ) (x : ℝ) : ℝ := if i = 1 then 1 / (2 * ((x + 1) * (x + 2))) else 1 / ((x + 1) * (x + 2) * (x + 3))

lemma hil_one {i j : ℕ} (hi : i = 1 ∨ i = 2) (hj : 1 ≤ j) :
    combR i (fun x => 1 / (2 * ((x : ℝ) + (1 : ℕ)))) j = Hh i j := by
  have hc : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases hi with rfl | rfl
  · rw [combR_one]; unfold Hh; simp only [if_pos rfl]; push_cast; field_simp; ring
  · rw [combR_two]; unfold Hh; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]; push_cast; field_simp; ring

/-- `D_i(j) = (−1)^i Δ^i (1/j)`. -/
def Dd (i : ℕ) (x : ℝ) : ℝ := if i = 1 then 1 / (x * (x + 1)) else 2 / (x * (x + 1) * (x + 2))

lemma D_eq {i j : ℕ} (hi : i = 1 ∨ i = 2) (hj : 1 ≤ j) : combR i (fun x => 1 / (x : ℝ)) j = Dd i j := by
  have hc : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases hi with rfl | rfl
  · rw [combR_one]; unfold Dd; simp only [if_pos rfl]; push_cast; field_simp; ring
  · rw [combR_two]; unfold Dd; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]; push_cast; field_simp; ring

lemma D_pos {i : ℕ} {x : ℝ} (hx : 0 < x) : 0 < Dd i x := by unfold Dd; split_ifs <;> positivity

/-! ## 4. Weight bounds for large `k` -/

lemma ep_le {n : ℕ} (hn : 1 ≤ n) : |ep n| ≤ etaE / (n : ℝ) ^ 3 := eps_le hn

lemma b_le_quarter {k : ℕ} (hk : 1 ≤ k) : bW k ≤ 1 / 4 := by
  have he := ep_le hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hα := le_aHi
  have e : bW k = 1 / 4 + alphaStar / k + ep k := by unfold ep epsOf; ring
  have h3 : etaE / (k : ℝ) ^ 3 ≤ etaE / k := by
    apply div_le_div_of_nonneg_left etaE_pos.le hk0
    nlinarith [pow_le_pow_right₀ hk1 (show 1 ≤ 3 by norm_num)]
  have h4 : alphaStar / k + etaE / k ≤ 0 := by
    rw [← add_div]; apply div_nonpos_of_nonpos_of_nonneg _ hk0.le
    unfold aHi at hα; unfold etaE; push_cast at hα; linarith
  rw [e]; linarith [(abs_le.1 he).2]

/-- `ã_k − μ ≥ log k + c_0`, `k ≥ 5`. -/
lemma atil_ge {k : ℕ} (hk : 5 ≤ k) {μ : ℝ} (hμ : μ < 1 / 50) :
    Real.log k + c0Q ≤ atil aW bW alphaStar k - μ := by
  have hR := WindowR1Tail.R_lo (m := k) (by omega)
  rw [WindowR1.atil_alpha]
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : Real.log (Real.log 2) ≤ Real.log 2 - 1 := Real.log_le_sub_one_of_pos (Real.log_pos (by norm_num))
  have hL2 := Real.log_two_lt_d9
  have hα := aLo_le
  have hk2 : (25 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have a1 : 12 * (1 / (82 * (k : ℝ) ^ 2)) ≤ 12 / 2050 := by
    rw [mul_one_div]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have a2 : 2 * ((aLo : ℚ) : ℝ) / 25 ≤ 2 * alphaStar / (k : ℝ) ^ 2 := by
    have hneg : 2 * ((aLo : ℚ) : ℝ) ≤ 0 := by unfold aLo; push_cast; norm_num
    calc 2 * ((aLo : ℚ) : ℝ) / 25 ≤ 2 * ((aLo : ℚ) : ℝ) / (k : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      _ ≤ 2 * alphaStar / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold c0Q aLo at *; push_cast at *; norm_num at *
  linarith

variable {N : ℕ} {μ : ℝ} {w : ℕ → ℝ}

/-- `w_k (log y + c_0) ≤ C_w w_1` for `0 < y ≤ k`, `k ≥ 5`. -/
theorem w_le_log (h : RowEq N μ w) (hμ : -1 / 50 ≤ μ) (hμ' : μ < 1 / 50) (hN : 1 ≤ N) {k : ℕ} (hk : 5 ≤ k)
    (hkN : k ≤ N) {y : ℝ} (hy : 0 < y) (hyk : y ≤ k) : w k * (Real.log y + c0Q) ≤ (CwQ : ℝ) * w 1 := by
  have hC := wC_le h hμ hN (show 1 ≤ k by omega) hkN
  have hb := b_le_quarter (show 1 ≤ k by omega)
  have ha := atil_ge hk hμ'
  have hwk := (h.1 k (by omega) hkN).le
  have hw1 := (h.1 1 le_rfl hN).le
  have hl1 := ell1_pos
  have hlog : Real.log y ≤ Real.log k := Real.log_le_log hy hyk
  have h1 : w k * (Real.log y + c0Q) ≤ (atil aW bW alphaStar k - μ) * w k := by nlinarith
  have h2 : bW k / ellQ 1 ≤ 1 / (4 * ellQ 1) := by
    rw [div_le_div_iff₀ hl1 (by positivity)]; nlinarith
  have h3 : (bW k / ellQ 1 + PQ * SbarQ) * w 1 ≤ (CwQ : ℝ) * w 1 := by
    apply mul_le_mul_of_nonneg_right _ hw1; unfold CwQ; push_cast; linarith
  linarith

/-- `w_k ≤ C_c w_1`, `5 ≤ k ≤ N`. -/
theorem w_le_Cc (h : RowEq N μ w) (hμ : -1 / 50 ≤ μ) (hμ' : μ < 1 / 50) (hN : 1 ≤ N) {k : ℕ} (hk : 5 ≤ k)
    (hkN : k ≤ N) : w k ≤ (CcQ : ℝ) * w 1 := by
  have h4 := w_le_log h hμ hμ' hN hk hkN (y := 4) (by norm_num) (by exact_mod_cast (show 4 ≤ k by omega))
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl := log2_gt
  have hpos : (0 : ℝ) < 2 * l2Q + c0Q := by unfold l2Q c0Q; push_cast; norm_num
  have hwk := (h.1 k (by omega) hkN).le
  have h5 : w k * (2 * l2Q + c0Q) ≤ (CwQ : ℝ) * w 1 := by rw [hl4] at h4; nlinarith
  unfold CcQ; push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith

/-! ## 5. Summation lemmas -/

/-- Two-sided reflection: a sum over `k` of `f(dist(k, [a, b]))` is at most twice a bound on the partial sums of `f`. -/
lemma sum_two_sided (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (F : ℝ) (hF : ∀ D, ∑ d ∈ Icc 1 D, f d ≤ F) (a b N : ℕ) :
    ∑ k ∈ Icc 1 N, (if k < a then f (a - k) else if b < k then f (k - b) else 0) ≤ 2 * F := by
  have hpt : ∀ k ∈ Icc 1 N, (if k < a then f (a - k) else if b < k then f (k - b) else 0) ≤
      (if k < a then f (a - k) else 0) + (if b < k then f (k - b) else 0) := by
    intro k _; split_ifs <;> linarith [hf (a - k), hf (k - b)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hL : ∑ k ∈ (Icc 1 N).filter (· < a), f (a - k) ≤ F := by
    rw [← Finset.sum_image (g := fun k => a - k) (f := f)]
    · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf d)).trans (hF a)
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have := Finset.mem_filter.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx y hy hxy
      have := Finset.mem_filter.mp hx; have := Finset.mem_filter.mp hy
      simp only at hxy; omega
  have hR : ∑ k ∈ (Icc 1 N).filter (b < ·), f (k - b) ≤ F := by
    rw [← Finset.sum_image (g := fun k => k - b) (f := f)]
    · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf d)).trans (hF N)
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have h1 := Finset.mem_filter.mp hk
      have h2 := Finset.mem_Icc.mp h1.1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx y hy hxy
      have := Finset.mem_filter.mp hx; have := Finset.mem_filter.mp hy
      simp only at hxy; omega
  linarith

/-- The differenced kernel at distance `d` from the stencil. -/
def fI (i d : ℕ) : ℝ := if i = 1 then 1 / ((d : ℝ) * (d + 1)) else 2 / ((d : ℝ) * (d + 1) * (d + 2))

/-- Partial sums of `fI`: `1` (`i = 1`), `1/2` (`i = 2`). -/
def FI (i : ℕ) : ℝ := if i = 1 then 1 else 1 / 2

lemma fI_nonneg (i d : ℕ) : 0 ≤ fI i d := by unfold fI; split_ifs <;> positivity

lemma fI_sum (i : ℕ) (D : ℕ) : ∑ d ∈ Icc 1 D, fI i d ≤ FI i := by
  have key : ∀ D : ℕ, ∑ d ∈ Icc 1 D, fI i d = FI i - (if i = 1 then 1 / ((D : ℝ) + 1)
      else 1 / (((D : ℝ) + 1) * (D + 2))) := by
    intro D
    induction D with
    | zero => unfold FI; split_ifs <;> simp <;> norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      unfold fI FI; split_ifs <;> push_cast <;> field_simp <;> ring
  rw [key D]
  have : 0 ≤ (if i = 1 then 1 / ((D : ℝ) + 1) else 1 / (((D : ℝ) + 1) * (D + 2))) := by split_ifs <;> positivity
  linarith

lemma u_sum (j N : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Icc 1 N, 1 / (((j : ℝ) + k - 1) * (j + k)) ≤ 1 / (j : ℝ) := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have key : ∀ N : ℕ, ∑ k ∈ Icc 1 N, 1 / (((j : ℝ) + k - 1) * (j + k)) = 1 / (j : ℝ) - 1 / ((j : ℝ) + N) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      have h1 : (0 : ℝ) < (j : ℝ) + n := by positivity
      have h2 : (j : ℝ) + (n + 1) - 1 = j + n := by ring
      rw [h2]; field_simp; ring
  rw [key N]
  have : 0 ≤ 1 / ((j : ℝ) + N) := by positivity
  linarith

/-- The harmonic piece: `1/|l − k|` on `l/2 < k < 2l`, `k ≠ l`. -/
def mid (l k : ℕ) : ℝ := if l < 2 * k ∧ k < 2 * l ∧ k ≠ l then 1 / |(l : ℝ) - k| else 0

lemma mid_nonneg (l k : ℕ) : 0 ≤ mid l k := by unfold mid; split_ifs <;> positivity

lemma mid_sum (l N : ℕ) : ∑ k ∈ Icc 1 N, mid l k ≤ 2 * (1 + Real.log l) := by
  set g : ℕ → ℝ := fun d => if d ≤ l then 1 / (d : ℝ) else 0
  have hg : ∀ d, 0 ≤ g d := fun d => by simp only [g]; split_ifs <;> positivity
  have hG : ∀ D, ∑ d ∈ Icc 1 D, g d ≤ 1 + Real.log l := by
    intro D
    have h1 : ∑ d ∈ Icc 1 D, g d ≤ ∑ d ∈ Icc 1 l, (1 / (d : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 D) (· ≤ l)]
      have e2 : ∑ d ∈ (Icc 1 D).filter (fun d => ¬ d ≤ l), g d = 0 :=
        Finset.sum_eq_zero fun d hd => by simp only [g]; rw [if_neg (Finset.mem_filter.mp hd).2]
      rw [e2, add_zero]
      calc ∑ d ∈ (Icc 1 D).filter (· ≤ l), g d = ∑ d ∈ (Icc 1 D).filter (· ≤ l), 1 / (d : ℝ) :=
            Finset.sum_congr rfl fun d hd => by simp only [g]; rw [if_pos (Finset.mem_filter.mp hd).2]
        _ ≤ ∑ d ∈ Icc 1 l, 1 / (d : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd; have := Finset.mem_filter.mp hd; have := Finset.mem_Icc.mp this.1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro d _ _; positivity
    have h2 : ∑ d ∈ Icc 1 l, (1 / (d : ℝ)) = ((harmonic l : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    have h3 := harmonic_le_one_add_log l
    linarith
  have hpt : ∀ k ∈ Icc 1 N, mid l k ≤ (if k < l then g (l - k) else if l < k then g (k - l) else 0) := by
    intro k _
    unfold mid
    by_cases h1 : l < 2 * k ∧ k < 2 * l ∧ k ≠ l
    · rw [if_pos h1]
      by_cases h2 : k < l
      · rw [if_pos h2]; simp only [g]; rw [if_pos (by omega)]
        have hkl : (k : ℝ) < l := by exact_mod_cast h2
        rw [abs_of_pos (by linarith), Nat.cast_sub h2.le]
      · have h3 : l < k := by omega
        rw [if_neg h2, if_pos h3]; simp only [g]; rw [if_pos (by omega)]
        have hkl : (l : ℝ) < k := by exact_mod_cast h3
        rw [abs_of_neg (by linarith), Nat.cast_sub h3.le, neg_sub]
    · rw [if_neg h1]; split_ifs <;> first | exact hg _ | exact le_rfl
  exact (Finset.sum_le_sum hpt).trans (sum_two_sided g hg _ hG l l N)

/-- The stencil indicator sums to at most `i + 1`. -/
lemma TD_sum (i j N : ℕ) :
    ∑ k ∈ Icc 1 N, (if j ≤ k ∧ k ≤ j + i then (1 : ℝ) else 0) ≤ (i : ℝ) + 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Icc 1 N).filter (fun k => j ≤ k ∧ k ≤ j + i)).card ≤ i + 1 := by
    calc _ ≤ (Icc j (j + i)).card := by
          apply Finset.card_le_card; intro k hk
          exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
      _ = i + 1 := by simp; omega
  exact_mod_cast this

/-! ## 6. The `ε` columns -/

/-- `Σ_m |c_m| f(j + m)`. -/
def combAR (i : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := if i = 1 then f j + f (j + 1) else f j + 2 * f (j + 1) + f (j + 2)

/-- `Σ_m |c_m|`. -/
def pw (i : ℕ) : ℝ := if i = 1 then 2 else 4

/-- `i!`. -/
def fi (i : ℕ) : ℝ := if i = 1 then 1 else 2

lemma abs_combR_le {i : ℕ} (hi : i = 1 ∨ i = 2) (f : ℕ → ℝ) (j : ℕ) :
    |combR i f j| ≤ combAR i (fun x => |f x|) j := by
  rcases hi with rfl | rfl
  · rw [combR_one]; unfold combAR; simp only [if_pos rfl]
    exact (abs_sub _ _)
  · rw [combR_two]; unfold combAR; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]
    calc |f j - 2 * f (j + 1) + f (j + 2)| ≤ |f j - 2 * f (j + 1)| + |f (j + 2)| := abs_add_le _ _
      _ ≤ |f j| + |2 * f (j + 1)| + |f (j + 2)| := by linarith [abs_sub (f j) (2 * f (j + 1))]
      _ = _ := by rw [abs_mul]; norm_num

lemma combAR_mono {i : ℕ} (hi : i = 1 ∨ i = 2) {f g : ℕ → ℝ} {j : ℕ}
    (hfg : ∀ m, m ≤ i → f (j + m) ≤ g (j + m)) : combAR i f j ≤ combAR i g j := by
  have h0 := hfg 0 (by omega); have h1 := hfg 1 (by omega)
  simp only [add_zero] at h0
  rcases hi with rfl | rfl
  · unfold combAR; simp only [if_true]; linarith
  · have h2 := hfg 2 le_rfl
    unfold combAR; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]; linarith

lemma combAR_nonneg {i : ℕ} {f : ℕ → ℝ} {j : ℕ} (hf : ∀ m, m ≤ 2 → 0 ≤ f (j + m)) : 0 ≤ combAR i f j := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 le_rfl
  simp only [add_zero] at h0
  unfold combAR; split_ifs <;> linarith

lemma combAR_lin (i : ℕ) (f g : ℕ → ℝ) (a b : ℝ) (j : ℕ) :
    combAR i (fun x => a * f x + b * g x) j = a * combAR i f j + b * combAR i g j := by
  unfold combAR; split_ifs <;> ring

lemma combAR_const (i : ℕ) (c : ℝ) (j : ℕ) : combAR i (fun _ => c) j = pw i * c := by
  unfold combAR pw; split_ifs <;> ring

lemma pw_pos (i : ℕ) : 0 < pw i := by unfold pw; split_ifs <;> norm_num

lemma ep_le_j {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : |ep n| ≤ etaE / (j : ℝ) ^ 3 := by
  refine (ep_le (by omega)).trans ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  apply div_le_div_of_nonneg_left etaE_pos.le (by positivity)
  have : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have : (0 : ℝ) ≤ j := by positivity
  exact pow_le_pow_left₀ this ‹_› 3

/-- `|E_lk| ≤ 4η/j³` for `l, k ≥ j`. -/
lemma Ed_le {j l k : ℕ} (hj : 1 ≤ j) (hl : j ≤ l) (hk : j ≤ k) : |Ed l k| ≤ 4 * etaE / (j : ℝ) ^ 3 := by
  have hη : 0 ≤ etaE / (j : ℝ) ^ 3 := div_nonneg etaE_pos.le (by positivity)
  unfold Ed
  split_ifs with h
  · simp; unfold etaE; positivity
  · have hE := Eeps_le bW alphaStar (j := l) (k := k) (by omega) (by omega) h
    have hl1 := ep_le_j hj hl; have hk1 := ep_le_j hj hk
    have hd : (1 : ℝ) ≤ |(l : ℝ) - k| := by
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h'
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h'
        rw [abs_of_nonneg (by linarith)]; linarith
    have hs : (2 : ℝ) ≤ (l : ℝ) + k := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have h1 : 1 / |(l : ℝ) - k| + 1 / ((l : ℝ) + k) ≤ 2 := by
      have a : 1 / |(l : ℝ) - k| ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
      have b : 1 / ((l : ℝ) + k) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    calc |Eeps bW alphaStar l k| ≤ (|ep l| + |ep k|) * (1 / |(l : ℝ) - k| + 1 / ((l : ℝ) + k)) := hE
      _ ≤ (etaE / (j : ℝ) ^ 3 + etaE / (j : ℝ) ^ 3) * 2 :=
          mul_le_mul (add_le_add hl1 hk1) h1 (by positivity) (by positivity)
      _ = 4 * etaE / (j : ℝ) ^ 3 := by ring

/-- `h_k(l) = 1/(l − k) − 1/(l + k)` and `g_k(l) = 1/(l − k) + 1/(l + k)`. -/
def hfun (k : ℕ) (l : ℕ) : ℝ := 1 / ((l : ℝ) - k) - 1 / ((l : ℝ) + k)
def gfun (k : ℕ) (l : ℕ) : ℝ := 1 / ((l : ℝ) - k) + 1 / ((l : ℝ) + k)

lemma Ed_split {l k : ℕ} (h : l ≠ k) : Ed l k = ep l * hfun k l - ep k * gfun k l := by
  unfold Ed hfun gfun Eeps; rw [if_neg h]; ring

lemma combR_Ed_split {i j k : ℕ} (hi : i = 1 ∨ i = 2) (hk : ¬ (j ≤ k ∧ k ≤ j + i)) :
    combR i (fun x => Ed x k) j = combR i (fun x => ep x * hfun k x) j - ep k * combR i (gfun k) j := by
  rcases hi with rfl | rfl
  · simp only [combR_one]
    rw [Ed_split (by omega), Ed_split (l := j + 1) (by omega)]; ring
  · simp only [combR_two]
    rw [Ed_split (by omega), Ed_split (l := j + 1) (by omega), Ed_split (l := j + 2) (by omega)]; ring

/-- Distance kernel to the stencil `[j, j + i]`. -/
def distI (i j k : ℕ) : ℝ := if k < j then fI i (j - k) else if j + i < k then fI i (k - (j + i)) else 0

/-- `u_k = 1/((j + k − 1)(j + k))`. -/
def uu (j k : ℕ) : ℝ := 1 / (((j : ℝ) + k - 1) * (j + k))

/-- `L_i = i! (2^(i+1) + 1)`. -/
def Lo (i : ℕ) : ℝ := if i = 1 then 5 else 18

lemma g_one {j k : ℕ} (hj : 1 ≤ j) (hk : ¬ (j ≤ k ∧ k ≤ j + 1)) :
    combR 1 (gfun k) j = 1 / (((j : ℝ) - k) * ((j : ℝ) + 1 - k)) + 1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1)) := by
  have h0 : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show j ≠ k by omega))
  have h1 : (j : ℝ) + 1 - k ≠ 0 := by
    have : ((j + 1 : ℕ) : ℝ) ≠ k := by exact_mod_cast (show j + 1 ≠ k by omega)
    push_cast at this; exact sub_ne_zero.mpr this
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h2 : (j : ℝ) + k ≠ 0 := by positivity
  have h3 : (j : ℝ) + k + 1 ≠ 0 := by positivity
  rw [combR_one]; unfold gfun; push_cast
  have h3' : (j : ℝ) + 1 + k ≠ 0 := by positivity
  field_simp
  ring

lemma g_two {j k : ℕ} (hj : 1 ≤ j) (hk : ¬ (j ≤ k ∧ k ≤ j + 2)) :
    combR 2 (gfun k) j = 2 / (((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k)) +
      2 / (((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2)) := by
  have h0 : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show j ≠ k by omega))
  have h1 : (j : ℝ) + 1 - k ≠ 0 := by
    have : ((j + 1 : ℕ) : ℝ) ≠ k := by exact_mod_cast (show j + 1 ≠ k by omega)
    push_cast at this; exact sub_ne_zero.mpr this
  have h2 : (j : ℝ) + 2 - k ≠ 0 := by
    have : ((j + 2 : ℕ) : ℝ) ≠ k := by exact_mod_cast (show j + 2 ≠ k by omega)
    push_cast at this; exact sub_ne_zero.mpr this
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h3 : (j : ℝ) + k ≠ 0 := by positivity
  have h4 : (j : ℝ) + k + 1 ≠ 0 := by positivity
  have h5 : (j : ℝ) + k + 2 ≠ 0 := by positivity
  rw [combR_two]; unfold gfun; push_cast
  have h4' : (j : ℝ) + 1 + k ≠ 0 := by positivity
  have h5' : (j : ℝ) + 2 + k ≠ 0 := by positivity
  field_simp
  ring

lemma g_low {i j k : ℕ} (hi : i = 1 ∨ i = 2) (hj : 1 ≤ j) (hk : 1 ≤ k) (h2k : 2 * k ≤ j) :
    |combR i (gfun k) j| ≤ Lo i / (j : ℝ) ^ (i + 1) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 2 * (k : ℝ) ≤ j := by exact_mod_cast h2k
  set a : ℝ := (j : ℝ) - k with ha
  have ha0 : 0 < a := by linarith
  have haj : (j : ℝ) ≤ 2 * a := by linarith
  rcases hi with rfl | rfl
  · rw [g_one hj (by omega)]
    have e1 : (j : ℝ) + 1 - k = a + 1 := by rw [ha]; ring
    rw [e1]
    have p1 : 1 / (a * (a + 1)) ≤ 4 / (j : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have p2 : 1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1)) ≤ 1 / (j : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [abs_of_nonneg (by positivity)]
    have e5 : Lo 1 / (j : ℝ) ^ (1 + 1) = 4 / (j : ℝ) ^ 2 + 1 / (j : ℝ) ^ 2 := by unfold Lo; simp; ring
    rw [e5]; linarith
  · rw [g_two hj (by omega)]
    have e1 : (j : ℝ) + 1 - k = a + 1 := by rw [ha]; ring
    have e2 : (j : ℝ) + 2 - k = a + 2 := by rw [ha]; ring
    rw [e1, e2]
    have p1 : 2 / (a * (a + 1) * (a + 2)) ≤ 16 / (j : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (j : ℝ) ^ 3 ≤ 8 * a ^ 3 := by nlinarith [pow_le_pow_left₀ hj0.le haj 3]
      nlinarith [mul_pos ha0 ha0, mul_pos (mul_pos ha0 ha0) ha0]
    have p2 : 2 / (((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2)) ≤ 2 / (j : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (j : ℝ) ^ 3 ≤ ((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2) := by
        have h1 : (j : ℝ) ≤ (j : ℝ) + k := by linarith
        have h2 : (j : ℝ) ≤ (j : ℝ) + k + 1 := by linarith
        have h3 : (j : ℝ) ≤ (j : ℝ) + k + 2 := by linarith
        calc (j : ℝ) ^ 3 = j * j * j := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 hj0.le (by linarith)) h3 hj0.le (by positivity)
      nlinarith
    rw [abs_of_nonneg (by positivity)]
    have e5 : Lo 2 / (j : ℝ) ^ (2 + 1) = 16 / (j : ℝ) ^ 3 + 2 / (j : ℝ) ^ 3 := by unfold Lo; simp; ring
    rw [e5]; linarith

lemma uu_ge_one {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1)) ≤ uu j k := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold uu
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith

lemma g_high {i j k : ℕ} (hi : i = 1 ∨ i = 2) (hj : 1 ≤ j) (hk : 1 ≤ k) (hst : ¬ (j ≤ k ∧ k ≤ j + i)) :
    |combR i (gfun k) j| ≤ distI i j k + fi i * uu j k := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu := uu_ge_one hj hk
  rcases hi with rfl | rfl
  · rw [g_one hj hst]
    have hQ : 0 ≤ 1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1)) := by positivity
    have hP : |1 / (((j : ℝ) - k) * ((j : ℝ) + 1 - k))| = distI 1 j k := by
      unfold distI fI
      by_cases h1 : k < j
      · rw [if_pos h1, if_pos rfl, Nat.cast_sub h1.le]
        have : (k : ℝ) < j := by exact_mod_cast h1
        rw [abs_of_pos (by apply div_pos one_pos; nlinarith)]
        congr 1; ring
      · have h2 : j + 1 < k := by omega
        rw [if_neg h1, if_pos h2, if_pos rfl, Nat.cast_sub h2.le]
        have : (j : ℝ) + 1 < k := by exact_mod_cast h2
        rw [abs_of_pos (by apply div_pos one_pos; nlinarith)]
        push_cast; congr 1; ring
    calc _ ≤ |1 / (((j : ℝ) - k) * ((j : ℝ) + 1 - k))| + |1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1))| := abs_add_le _ _
      _ ≤ _ := by rw [hP, abs_of_nonneg hQ, show fi 1 = 1 by simp [fi]]; linarith
  · rw [g_two hj hst]
    have hQ0 : 0 ≤ 2 / (((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2)) := by positivity
    have hQ : 2 / (((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2)) ≤ 2 * uu j k := by
      have : 2 / (((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2)) ≤
          2 * (1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1))) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos (show (0:ℝ) < (j:ℝ)+k by linarith) (show (0:ℝ) < (j:ℝ)+k+1 by linarith)]
      linarith
    have hP : |2 / (((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k))| = distI 2 j k := by
      unfold distI fI
      simp only [show (2 : ℕ) ≠ 1 by decide, if_false]
      by_cases h1 : k < j
      · rw [if_pos h1, Nat.cast_sub h1.le]
        have : (k : ℝ) < j := by exact_mod_cast h1
        have hp : 0 < ((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k) := by
          have a : 0 < (j : ℝ) - k := by linarith
          have b : 0 < (j : ℝ) + 1 - k := by linarith
          have c : 0 < (j : ℝ) + 2 - k := by linarith
          positivity
        rw [abs_of_pos (div_pos two_pos hp)]
        congr 1; ring
      · have h2 : j + 2 < k := by omega
        rw [if_neg h1, if_pos h2, Nat.cast_sub h2.le]
        have : (j : ℝ) + 2 < k := by exact_mod_cast h2
        have hp : ((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k) < 0 := by
          have a : 0 < (k : ℝ) - j := by linarith
          have b : 0 < (k : ℝ) - j - 1 := by linarith
          have c : 0 < (k : ℝ) - j - 2 := by linarith
          have : ((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k) = -(((k : ℝ) - j) * ((k : ℝ) - j - 1) * ((k : ℝ) - j - 2)) := by ring
          rw [this]; have := mul_pos (mul_pos a b) c; linarith
        rw [abs_of_neg (div_neg_of_pos_of_neg two_pos hp)]
        push_cast
        have e : ((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k) =
            -(((k : ℝ) - (j + 2)) * ((k : ℝ) - (j + 2) + 1) * ((k : ℝ) - (j + 2) + 2)) := by ring
        rw [e, div_neg, neg_neg]
    calc _ ≤ |2 / (((j : ℝ) - k) * ((j : ℝ) + 1 - k) * ((j : ℝ) + 2 - k))| +
          |2 / (((j : ℝ) + k) * ((j : ℝ) + k + 1) * ((j : ℝ) + k + 2))| := abs_add_le _ _
      _ ≤ _ := by rw [hP, abs_of_nonneg hQ0, show fi 2 = 2 by simp [fi]]; linarith

/-- The undifferenced `ε_l` part, one `l`. -/
theorem h_col (h : RowEq N μ w) (hμ : -1 / 50 ≤ μ) (hμ' : μ < 1 / 50) (hN : 1 ≤ N) {l k : ℕ} (hl8 : 8 ≤ l)
    (hlk : l ≠ k) (hk : 1 ≤ k) (hkN : k ≤ N) :
    |hfun k l| * w k ≤ 8 / 3 * (w k / k) +
      w 1 * (4 / 3 * ((CwQ : ℝ) / (Real.log ((l : ℝ) / 2) + c0Q)) * mid l k) := by
  have hl0 : (8 : ℝ) ≤ l := by exact_mod_cast hl8
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwk := (h.1 k hk hkN).le
  have hw1 := (h.1 1 le_rfl hN).le
  have hd : (l : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlk)
  have he : hfun k l = 2 * k / (((l : ℝ) - k) * ((l : ℝ) + k)) := by
    unfold hfun; field_simp; ring
  have habs : |hfun k l| = 2 * k / (|(l : ℝ) - k| * ((l : ℝ) + k)) := by
    rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * k), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < l + k)]
  have hdpos : 0 < |(l : ℝ) - k| := abs_pos.mpr hd
  have hlog4 : 0 < Real.log ((l : ℝ) / 2) + c0Q := by
    have : 0 < Real.log ((l : ℝ) / 2) := Real.log_pos (by linarith)
    unfold c0Q; push_cast; linarith
  have hC0 := CwQ_pos
  have hmid0 := mid_nonneg l k
  have hrest : 0 ≤ w 1 * (4 / 3 * ((CwQ : ℝ) / (Real.log ((l : ℝ) / 2) + c0Q)) * mid l k) := by positivity
  have hS : 0 ≤ 8 / 3 * (w k / k) := by positivity
  by_cases h1 : 2 * k ≤ l
  · have h1' : 2 * (k : ℝ) ≤ l := by exact_mod_cast h1
    have hd' : |(l : ℝ) - k| = l - k := abs_of_pos (by linarith)
    rw [habs, hd']
    have : 2 * (k : ℝ) / (((l : ℝ) - k) * ((l : ℝ) + k)) ≤ 8 / 3 / k := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
    have := mul_le_mul_of_nonneg_right this hwk
    have e : 8 / 3 / (k : ℝ) * w k = 8 / 3 * (w k / k) := by ring
    linarith
  · by_cases h2 : 2 * l ≤ k
    · have h2' : 2 * (l : ℝ) ≤ k := by exact_mod_cast h2
      have hd' : |(l : ℝ) - k| = k - l := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
      rw [habs, hd']
      have : 2 * (k : ℝ) / (((k : ℝ) - l) * ((l : ℝ) + k)) ≤ 8 / 3 / k := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_right this hwk
      have e : 8 / 3 / (k : ℝ) * w k = 8 / 3 * (w k / k) := by ring
      linarith
    · have hm : l < 2 * k ∧ k < 2 * l ∧ k ≠ l := ⟨by omega, by omega, fun e => hlk e.symm⟩
      have hmid : mid l k = 1 / |(l : ℝ) - k| := by unfold mid; rw [if_pos hm]
      have hk5 : 5 ≤ k := by omega
      have hy : (l : ℝ) / 2 ≤ k := by have : (l : ℝ) < 2 * k := by exact_mod_cast hm.1
                                      linarith
      have hW := w_le_log h hμ hμ' hN hk5 hkN (y := (l : ℝ) / 2) (by positivity) hy
      have hb : 2 * (k : ℝ) / (|(l : ℝ) - k| * ((l : ℝ) + k)) ≤ 4 / 3 / |(l : ℝ) - k| := by
        rw [div_le_div_iff₀ (by positivity) hdpos]
        have : (k : ℝ) < 2 * l := by exact_mod_cast hm.2.1
        nlinarith
      rw [habs, hmid]
      have hwk' : w k ≤ (CwQ : ℝ) * w 1 / (Real.log ((l : ℝ) / 2) + c0Q) := by
        rw [le_div_iff₀ hlog4]; linarith
      calc 2 * (k : ℝ) / (|(l : ℝ) - k| * ((l : ℝ) + k)) * w k ≤ 4 / 3 / |(l : ℝ) - k| * w k :=
            mul_le_mul_of_nonneg_right hb hwk
        _ ≤ 4 / 3 / |(l : ℝ) - k| * ((CwQ : ℝ) * w 1 / (Real.log ((l : ℝ) / 2) + c0Q)) :=
            mul_le_mul_of_nonneg_left hwk' (by positivity)
        _ = w 1 * (4 / 3 * ((CwQ : ℝ) / (Real.log ((l : ℝ) / 2) + c0Q)) * (1 / |(l : ℝ) - k|)) := by
            field_simp
        _ ≤ _ := by linarith

/-- `C_w/(log(l/2) + c_0)`. -/
def omegaL (l : ℕ) : ℝ := (CwQ : ℝ) / (Real.log ((l : ℝ) / 2) + c0Q)

lemma omegaL_nonneg {l : ℕ} (hl : 8 ≤ l) : 0 ≤ omegaL l := by
  have hl0 : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have : 0 < Real.log ((l : ℝ) / 2) := Real.log_pos (by linarith)
  have := CwQ_pos
  unfold omegaL c0Q; push_cast; apply div_nonneg this.le; linarith

/-- `ω_l (1 + log l) ≤ C_w ρ` for `l ≥ 8`. -/
lemma omega_log {l : ℕ} (hl : 8 ≤ l) : omegaL l * (1 + Real.log l) ≤ (CwQ : ℝ) * rhoQ := by
  have hl0 : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog8 : 3 * Real.log 2 ≤ Real.log l := by
    rw [← Real.log_rpow (by norm_num)]; apply Real.log_le_log (by positivity); norm_num; linarith
  have hl2 : Real.log ((l : ℝ) / 2) = Real.log l - Real.log 2 := Real.log_div (by positivity) (by norm_num)
  have h2 := log2_gt
  have h2u := Real.log_two_lt_d9
  have hC := CwQ_pos
  have hpos : 0 < Real.log ((l : ℝ) / 2) + c0Q := by
    rw [hl2]; unfold l2Q at h2; unfold c0Q; push_cast at h2 ⊢; linarith
  unfold omegaL
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have key : 1 + Real.log l ≤ (rhoQ : ℝ) * (Real.log ((l : ℝ) / 2) + c0Q) := by
    rw [hl2]; unfold rhoQ c0Q l2Q at *; push_cast at *; norm_num at *; nlinarith
  nlinarith

/-- The coefficient of `w_k/k`. -/
def Aco (i : ℕ) (x : ℝ) : ℝ := etaE * Lo i / x ^ (i + 1) + etaE / x ^ 3 * (8 / 3) * pw i

/-- The stencil indicator. -/
def TD (i j k : ℕ) : ℝ := if j ≤ k ∧ k ≤ j + i then 1 else 0

/-- The coefficient of `w_1`. -/
def Tk (i j k : ℕ) : ℝ :=
  pw i * 4 * etaE * CcQ / (j : ℝ) ^ 3 * TD i j k + 8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k) +
    etaE / (j : ℝ) ^ 3 * (4 / 3) * combAR i (fun l => omegaL l * mid l k) j

lemma Lo_nonneg (i : ℕ) : 0 ≤ Lo i := by unfold Lo; split_ifs <;> norm_num
lemma fi_pos (i : ℕ) : 0 < fi i := by unfold fi; split_ifs <;> norm_num
lemma CcQ_nonneg : (0 : ℝ) ≤ CcQ := by
  have : (0 : ℚ) ≤ CcQ := by unfold CcQ CwQ l2Q c0Q PQ etaQ SbarQ ellQ ellL; norm_num
  exact_mod_cast this
lemma distI_nonneg (i j k : ℕ) : 0 ≤ distI i j k := by
  unfold distI; split_ifs <;> first | exact fI_nonneg _ _ | exact le_rfl
lemma uu_nonneg {j k : ℕ} (hj : 1 ≤ j) : 0 ≤ uu j k := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold uu; apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma combAR_mul_right (i : ℕ) (f : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    combAR i f j * c = combAR i (fun l => f l * c) j := by unfold combAR; split_ifs <;> ring

lemma Aco_nonneg (i j : ℕ) : 0 ≤ Aco i (j : ℝ) := by
  have := Lo_nonneg i; have := pw_pos i; have := etaE_pos
  unfold Aco; positivity

lemma Tk_nonneg {i j k : ℕ} (hj8 : 8 ≤ j) : 0 ≤ Tk i j k := by
  have := pw_pos i; have := etaE_pos; have := CcQ_nonneg; have := fi_pos i
  have := distI_nonneg i j k; have := uu_nonneg (j := j) (k := k) (by omega)
  have hT : 0 ≤ TD i j k := by unfold TD; split_ifs <;> norm_num
  have hc : 0 ≤ combAR i (fun l => omegaL l * mid l k) j :=
    combAR_nonneg fun m _ => mul_nonneg (omegaL_nonneg (by omega)) (mid_nonneg _ _)
  unfold Tk; positivity

/-- **The `ε` column bound**, every `k ≤ N`. -/
theorem epsCol (h : RowEq N μ w) (hμ : -1 / 50 ≤ μ) (hμ' : μ < 1 / 50) {i j : ℕ} (hi : i = 1 ∨ i = 2)
    (hj8 : 8 ≤ j) (hjN : j + i ≤ N) {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    |combR i (fun x => Ed x k) j| * w k ≤ Aco i j * (w k / k) + w 1 * Tk i j k := by
  have hN : 1 ≤ N := by omega
  have hj1 : 1 ≤ j := by omega
  have hj0 : (8 : ℝ) ≤ j := by exact_mod_cast hj8
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwk := (h.1 k hk hkN).le
  have hw1 := (h.1 1 le_rfl hN).le
  have hη := etaE_pos
  have hA := Aco_nonneg i j
  have hpw := pw_pos i
  have hCc := CcQ_nonneg
  have hfi := fi_pos i
  have hdist := distI_nonneg i j k
  have huu := uu_nonneg (j := j) (k := k) hj1
  have hcomb : 0 ≤ combAR i (fun l => omegaL l * mid l k) j :=
    combAR_nonneg fun m _ => mul_nonneg (omegaL_nonneg (by omega)) (mid_nonneg _ _)
  have hwkk : 0 ≤ w k / k := by positivity
  have hj3 : (0 : ℝ) < (j : ℝ) ^ 3 := by positivity
  by_cases hst : j ≤ k ∧ k ≤ j + i
  · have hE : |combR i (fun x => Ed x k) j| ≤ pw i * (4 * etaE / (j : ℝ) ^ 3) := by
      refine (abs_combR_le hi _ _).trans ?_
      rw [← combAR_const]
      exact combAR_mono hi fun m _ => Ed_le hj1 (by omega) hst.1
    have hwc := w_le_Cc h hμ hμ' hN (show 5 ≤ k by omega) hkN
    have hTD : TD i j k = 1 := by unfold TD; rw [if_pos hst]
    have h1 : |combR i (fun x => Ed x k) j| * w k ≤ pw i * (4 * etaE / (j : ℝ) ^ 3) * (CcQ * w 1) :=
      mul_le_mul hE hwc hwk (by positivity)
    have h2 : 0 ≤ w 1 * (8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k) +
        etaE / (j : ℝ) ^ 3 * (4 / 3) * combAR i (fun l => omegaL l * mid l k) j) := by positivity
    have e : w 1 * Tk i j k = pw i * (4 * etaE / (j : ℝ) ^ 3) * (CcQ * w 1) +
        w 1 * (8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k) +
        etaE / (j : ℝ) ^ 3 * (4 / 3) * combAR i (fun l => omegaL l * mid l k) j) := by
      unfold Tk; rw [hTD]; ring
    nlinarith [mul_nonneg hA hwkk]
  · rw [combR_Ed_split hi hst]
    -- the `ε_l` part
    have hF2 : |combR i (fun x => ep x * hfun k x) j| * w k ≤
        etaE / (j : ℝ) ^ 3 * (8 / 3 * pw i * (w k / k) +
          w 1 * (4 / 3 * combAR i (fun l => omegaL l * mid l k) j)) := by
      have a := mul_le_mul_of_nonneg_right (abs_combR_le hi (fun x => ep x * hfun k x) j) hwk
      refine a.trans ?_
      rw [combAR_mul_right]
      have b : combAR i (fun l => |ep l * hfun k l| * w k) j ≤
          combAR i (fun l => etaE / (j : ℝ) ^ 3 * (8 / 3) * (w k / k) +
            etaE / (j : ℝ) ^ 3 * (w 1 * (4 / 3)) * (omegaL l * mid l k)) j := by
        apply combAR_mono hi
        intro m hm
        have hl8 : 8 ≤ j + m := by omega
        have hlk : j + m ≠ k := by
          intro e; apply hst; constructor <;> omega
        have hc := h_col h hμ hμ' hN hl8 hlk hk hkN
        have he := ep_le_j hj1 (show j ≤ j + m by omega)
        rw [abs_mul, mul_assoc]
        have hpos : 0 ≤ |hfun k (j + m)| * w k := by positivity
        calc |ep (j + m)| * (|hfun k (j + m)| * w k) ≤ etaE / (j : ℝ) ^ 3 * (|hfun k (j + m)| * w k) :=
              mul_le_mul_of_nonneg_right he hpos
          _ ≤ etaE / (j : ℝ) ^ 3 * (8 / 3 * (w k / k) +
                w 1 * (4 / 3 * ((CwQ : ℝ) / (Real.log (((j + m : ℕ) : ℝ) / 2) + c0Q)) * mid (j + m) k)) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = _ := by unfold omegaL; ring
      refine b.trans (le_of_eq ?_)
      rw [combAR_lin, combAR_const]
      ring
    -- the `ε_k` part
    have hF1 : |ep k * combR i (gfun k) j| * w k ≤ Aco i j * (w k / k) - etaE / (j : ℝ) ^ 3 * (8 / 3) * pw i * (w k / k) +
        w 1 * (8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k)) := by
      have hAe : Aco i j - etaE / (j : ℝ) ^ 3 * (8 / 3) * pw i = etaE * Lo i / (j : ℝ) ^ (i + 1) := by
        unfold Aco; ring
      have hek := ep_le hk
      rw [abs_mul]
      by_cases h2k : 2 * k ≤ j
      · have hg := g_low hi hj1 hk h2k
        have hk3 : etaE / (k : ℝ) ^ 3 ≤ etaE / k := by
          apply div_le_div_of_nonneg_left hη.le (by positivity)
          nlinarith [pow_le_pow_right₀ hk0 (show 1 ≤ 3 by norm_num)]
        have h1 : |ep k| * |combR i (gfun k) j| * w k ≤ etaE / k * (Lo i / (j : ℝ) ^ (i + 1)) * w k :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hek.trans hk3) hg (abs_nonneg _) (by positivity)) hwk
        have e : etaE / k * (Lo i / (j : ℝ) ^ (i + 1)) * w k = etaE * Lo i / (j : ℝ) ^ (i + 1) * (w k / k) := by
          field_simp
        have h3 : 0 ≤ w 1 * (8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k)) := by positivity
        have e2 : Aco i j * (w k / k) - etaE / (j : ℝ) ^ 3 * (8 / 3) * pw i * (w k / k) =
            etaE * Lo i / (j : ℝ) ^ (i + 1) * (w k / k) := by rw [← hAe]; ring
        linarith
      · have hk5 : 5 ≤ k := by omega
        have hg := g_high hi hj1 hk hst
        have hk8 : etaE / (k : ℝ) ^ 3 ≤ 8 * etaE / (j : ℝ) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) hj3]
          have : (j : ℝ) < 2 * k := by exact_mod_cast (show j < 2 * k by omega)
          have : (j : ℝ) ^ 3 ≤ (2 * (k : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) this.le 3
          nlinarith
        have hwc := w_le_Cc h hμ hμ' hN hk5 hkN
        have h1 : |ep k| * |combR i (gfun k) j| * w k ≤
            8 * etaE / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k) * (CcQ * w 1) :=
          mul_le_mul (mul_le_mul (hek.trans hk8) hg (abs_nonneg _) (by positivity)) hwc hwk (by positivity)
        have e : 8 * etaE / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k) * (CcQ * w 1) =
            w 1 * (8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k)) := by ring
        have h3 : 0 ≤ etaE * Lo i / (j : ℝ) ^ (i + 1) * (w k / k) := by
          have := Lo_nonneg i; positivity
        have e2 : Aco i j * (w k / k) - etaE / (j : ℝ) ^ 3 * (8 / 3) * pw i * (w k / k) =
            etaE * Lo i / (j : ℝ) ^ (i + 1) * (w k / k) := by rw [← hAe]; ring
        linarith
    have htri : |combR i (fun x => ep x * hfun k x) j - ep k * combR i (gfun k) j| * w k ≤
        |combR i (fun x => ep x * hfun k x) j| * w k + |ep k * combR i (gfun k) j| * w k := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_sub _ _) hwk
    have hTD : TD i j k = 0 := by unfold TD; rw [if_neg hst]
    have eT : w 1 * Tk i j k = w 1 * (8 * etaE * CcQ / (j : ℝ) ^ 3 * (distI i j k + fi i * uu j k)) +
        etaE / (j : ℝ) ^ 3 * (w 1 * (4 / 3 * combAR i (fun l => omegaL l * mid l k) j)) := by
      unfold Tk; rw [hTD]; ring
    have eA : etaE / (j : ℝ) ^ 3 * (8 / 3 * pw i * (w k / k) + w 1 * (4 / 3 * combAR i (fun l => omegaL l * mid l k) j)) =
        etaE / (j : ℝ) ^ 3 * (8 / 3) * pw i * (w k / k) +
        etaE / (j : ℝ) ^ 3 * (w 1 * (4 / 3 * combAR i (fun l => omegaL l * mid l k) j)) := by ring
    linarith

/-! ## 7. Summing the columns -/

/-- The total `w_1` coefficient. -/
def Gt (i : ℕ) (x : ℝ) : ℝ :=
  pw i * 4 * etaE * CcQ / x ^ 3 * ((i : ℝ) + 1) + 8 * etaE * CcQ / x ^ 3 * (2 * FI i + fi i * (1 / x)) +
    etaE / x ^ 3 * (4 / 3) * (pw i * (2 * ((CwQ : ℝ) * rhoQ)))

lemma sum_combAR (i : ℕ) (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (j : ℕ) :
    ∑ k ∈ s, combAR i (fun l => F l k) j = combAR i (fun l => ∑ k ∈ s, F l k) j := by
  unfold combAR; split_ifs <;> simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **The `ε` part, summed**. -/
theorem epsSum (h : RowEq N μ w) (hμ : -1 / 50 ≤ μ) (hμ' : μ < 1 / 50) {i j : ℕ} (hi : i = 1 ∨ i = 2)
    (hj8 : 8 ≤ j) (hjN : j + i ≤ N) :
    ∑ k ∈ Icc 1 N, |combR i (fun x => Ed x k) j| * w k ≤ Aco i j * (SbarQ * w 1) + w 1 * Gt i j := by
  have hN : 1 ≤ N := by omega
  have hj1 : 1 ≤ j := by omega
  have hw1 := (h.1 1 le_rfl hN).le
  have hη := etaE_pos
  have hpw := pw_pos i
  have hCc := CcQ_nonneg
  have hfi := fi_pos i
  have hj0 : (8 : ℝ) ≤ j := by exact_mod_cast hj8
  have hcol := Finset.sum_le_sum (fun k hk => epsCol h hμ hμ' hi hj8 hjN (Finset.mem_Icc.mp hk).1
    (Finset.mem_Icc.mp hk).2)
  refine hcol.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS := sumS_le h hμ hN
  have hA1 : Aco i j * ∑ k ∈ Icc 1 N, w k / k ≤ Aco i j * (SbarQ * w 1) :=
    mul_le_mul_of_nonneg_left hS (Aco_nonneg i j)
  -- the `w_1` coefficients
  have hTD := TD_sum i j N
  have hdist : ∑ k ∈ Icc 1 N, distI i j k ≤ 2 * FI i := by
    have := sum_two_sided (fI i) (fI_nonneg i) (FI i) (fI_sum i) j (j + i) N
    unfold distI; exact this
  have huu : ∑ k ∈ Icc 1 N, uu j k ≤ 1 / (j : ℝ) := u_sum j N hj1
  have hmid : ∑ k ∈ Icc 1 N, combAR i (fun l => omegaL l * mid l k) j ≤ pw i * (2 * ((CwQ : ℝ) * rhoQ)) := by
    rw [sum_combAR, ← combAR_const]
    apply combAR_mono hi
    intro m _
    have hl : 8 ≤ j + m := by omega
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (mid_sum (j + m) N) (omegaL_nonneg hl)
    have h2 := omega_log hl
    linarith
  have hT : ∑ k ∈ Icc 1 N, Tk i j k ≤ Gt i j := by
    unfold Tk Gt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    replace hTD : ∑ k ∈ Icc 1 N, TD i j k ≤ (i : ℝ) + 1 := by unfold TD; exact hTD
    have c1 : 0 ≤ pw i * 4 * etaE * CcQ / (j : ℝ) ^ 3 := by positivity
    have c2 : 0 ≤ 8 * etaE * CcQ / (j : ℝ) ^ 3 := by positivity
    have c3 : 0 ≤ etaE / (j : ℝ) ^ 3 * (4 / 3) := by positivity
    have d1 := mul_le_mul_of_nonneg_left hTD c1
    have d2 : ∑ k ∈ Icc 1 N, distI i j k + fi i * ∑ k ∈ Icc 1 N, uu j k ≤ 2 * FI i + fi i * (1 / (j : ℝ)) := by
      have := mul_le_mul_of_nonneg_left huu hfi.le; linarith
    have d2' := mul_le_mul_of_nonneg_left d2 c2
    have d3 := mul_le_mul_of_nonneg_left hmid c3
    linarith
  have hT' := mul_le_mul_of_nonneg_left hT hw1
  linarith

/-! ## 8. The rows `j ≥ 8` -/

lemma combR_b {i j : ℕ} (hi : i = 1 ∨ i = 2) (hj : 1 ≤ j) :
    alphaStar * Dd i j - pw i * etaE / (j : ℝ) ^ 3 ≤ combR i (fun x => bW x) j := by
  have hb : ∀ x : ℕ, bW x = 1 / 4 + alphaStar * (1 / (x : ℝ)) + ep x := fun x => by unfold ep epsOf; ring
  have e : combR i (fun x => bW x) j = alphaStar * combR i (fun x => 1 / (x : ℝ)) j + combR i ep j := by
    simp only [hb]; unfold combR; split_ifs <;> ring
  rw [e, D_eq hi hj]
  have he : |combR i ep j| ≤ pw i * (etaE / (j : ℝ) ^ 3) := by
    refine (abs_combR_le hi _ _).trans ?_
    rw [← combAR_const]
    exact combAR_mono hi fun m _ => ep_le_j hj (by omega)
  have : pw i * etaE / (j : ℝ) ^ 3 = pw i * (etaE / (j : ℝ) ^ 3) := by ring
  linarith [(abs_le.1 he).1]

/-! ## 9. The rational envelope at `j = 8` -/

def fiQ (i : ℕ) : ℚ := if i = 1 then 1 else 2
def pwQ (i : ℕ) : ℚ := if i = 1 then 2 else 4
def LoQ (i : ℕ) : ℚ := if i = 1 then 5 else 18
def FIQ (i : ℕ) : ℚ := if i = 1 then 1 else 1 / 2
/-- Bound of `j^(i+1)/j³` for `j ≥ 8`. -/
def s3Q (i : ℕ) : ℚ := if i = 1 then 1 / 8 else 1
/-- `j^(i+1) H_i(j)` at `j = 8` (its minimum over `j ≥ 8`). -/
def HstQ (i : ℕ) : ℚ := if i = 1 then 16 / 45 else 256 / 495
/-- Bound of `j^(i+1) Aco`. -/
def AbQ (i : ℕ) : ℚ := etaQ * LoQ i + etaQ * (8 / 3) * pwQ i * s3Q i
/-- Bound of `j^(i+1) Gt`. -/
def GbQ (i : ℕ) : ℚ := s3Q i * (pwQ i * 4 * etaQ * CcQ * ((i : ℚ) + 1) + 8 * etaQ * CcQ * (2 * FIQ i + fiQ i / 8) +
  etaQ * (4 / 3) * (pwQ i * (2 * (CwQ * rhoQ))))
/-- The core: `j^(i+1)` times the `w_1` bracket, lower bound. -/
def coreHi (i : ℕ) : ℚ := HstQ i + 2 * aLo * fiQ i * SbarQ - AbQ i * SbarQ - GbQ i

/-- **The rational check** (kernel `decide`). -/
theorem final_spec : (0 ≤ coreHi 1 ∧ 0 < aLo * fiQ 1 - pwQ 1 * etaQ * s3Q 1 + ellQ 1 * coreHi 1) ∧
    (0 ≤ coreHi 2 ∧ 0 < aLo * fiQ 2 - pwQ 2 * etaQ * s3Q 2 + ellQ 1 * coreHi 2) := by
  decide +kernel

/-- Abstract combination: from the scaled bounds to `V ≥ 0`. -/
lemma combine {s α D H A G P S w1 fi Hst Ab Gb Pb l1 : ℝ} (hs : 0 < s) (hD0 : 0 ≤ s * D) (hD : s * D ≤ fi)
    (hfi : 0 ≤ fi) (hα : (aLo : ℝ) ≤ α) (hα0 : α ≤ 0) (hS : 0 ≤ S) (hH : Hst ≤ s * H) (hA : s * A ≤ Ab)
    (hG : s * G ≤ Gb) (hP : s * P ≤ Pb) (hl1 : 0 < l1) (hw : l1 ≤ w1)
    (hcore : 0 ≤ Hst + 2 * (aLo : ℝ) * fi * S - Ab * S - Gb)
    (hfin : 0 ≤ (aLo : ℝ) * fi - Pb + l1 * (Hst + 2 * (aLo : ℝ) * fi * S - Ab * S - Gb)) :
    0 ≤ α * D - P + w1 * (H + 2 * α * D * S - A * S - G) := by
  have hw0 : 0 ≤ w1 := hl1.le.trans hw
  have h1 : α * fi ≤ α * (s * D) := mul_le_mul_of_nonpos_left hD hα0
  have h2 : (aLo : ℝ) * fi ≤ α * fi := mul_le_mul_of_nonneg_right hα hfi
  have hbr : Hst + 2 * (aLo : ℝ) * fi * S - Ab * S - Gb ≤ s * H + 2 * α * (s * D) * S - (s * A) * S - s * G := by
    have a1 : 2 * (aLo : ℝ) * fi * S ≤ 2 * α * (s * D) * S := by nlinarith
    have a2 : (s * A) * S ≤ Ab * S := mul_le_mul_of_nonneg_right hA hS
    linarith
  have hsc : s * (α * D - P + w1 * (H + 2 * α * D * S - A * S - G)) =
      α * (s * D) - s * P + w1 * (s * H + 2 * α * (s * D) * S - (s * A) * S - s * G) := by ring
  have hmain : 0 ≤ s * (α * D - P + w1 * (H + 2 * α * D * S - A * S - G)) := by
    rw [hsc]
    have b1 := mul_le_mul_of_nonneg_left hbr hw0
    have b2 := mul_le_mul_of_nonneg_right hw hcore
    linarith
  by_contra hneg
  have := mul_neg_of_pos_of_neg hs (lt_of_not_ge hneg)
  linarith

lemma cast_aux (i : ℕ) (hi : i = 1 ∨ i = 2) :
    (fi i = (fiQ i : ℝ)) ∧ (pw i = (pwQ i : ℝ)) ∧ (Lo i = (LoQ i : ℝ)) ∧ (FI i = (FIQ i : ℝ)) := by
  rcases hi with rfl | rfl <;> simp [fi, fiQ, pw, pwQ, Lo, LoQ, FI, FIQ] <;> norm_num

/-- **The envelope**: the `j ≥ 8` row bound is `≥ 0`. -/
theorem envelope {i : ℕ} (hi : i = 1 ∨ i = 2) {x : ℝ} (hx : 8 ≤ x) {α : ℝ} (hα : (aLo : ℝ) ≤ α) (hα0 : α ≤ 0)
    {w1 : ℝ} (hw1 : (ellQ 1 : ℝ) ≤ w1) :
    0 ≤ α * Dd i x - pw i * etaE / x ^ 3 + w1 * (Hh i x + 2 * α * Dd i x * SbarQ - Aco i x * SbarQ - Gt i x) := by
  have hx0 : 0 < x := by linarith
  have hη : etaE = ((etaQ : ℚ) : ℝ) := by unfold etaE etaQ; push_cast; ring
  have hCc := CcQ_nonneg
  have hC := CwQ_pos
  have hρ : (0 : ℝ) ≤ rhoQ := by unfold rhoQ; norm_num
  obtain ⟨⟨c1, f1⟩, ⟨c2, f2⟩⟩ := final_spec
  have hl1 := ell1_pos
  have hS : (0 : ℝ) ≤ SbarQ := by unfold SbarQ; norm_num
  obtain ⟨efi, epw, eLo, eFI⟩ := cast_aux i hi
  rcases hi with rfl | rfl
  · -- i = 1, s = x²
    have hc := (Rat.cast_le (K := ℝ)).mpr c1
    have hf := (Rat.cast_lt (K := ℝ)).mpr f1
    unfold coreHi GbQ AbQ HstQ s3Q at hc hf
    simp only [fiQ, pwQ, LoQ, FIQ, if_true] at hc hf
    push_cast at hc hf
    refine combine (s := x ^ 2) (fi := 1) (Hst := 16 / 45)
      (Ab := etaE * 5 + etaE * (8 / 3) * 2 * (1 / 8))
      (Gb := 1 / 8 * (2 * 4 * etaE * CcQ * (1 + 1) + 8 * etaE * CcQ * (2 * 1 + 1 / 8) +
        etaE * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ)))))
      (Pb := 2 * etaE * (1 / 8)) (l1 := ellQ 1) (by positivity) ?_ ?_ (by norm_num) hα hα0 hS ?_ ?_ ?_ ?_ hl1 hw1 ?_ ?_
    · unfold Dd; simp only [if_true]; positivity
    · unfold Dd; simp only [if_true]; rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    · unfold Hh; simp only [if_true]; rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    · unfold Aco; rw [epw, eLo]; simp only [pwQ, LoQ, if_true]; push_cast
      have e : x ^ 2 * (etaE * 5 / x ^ (1 + 1) + etaE / x ^ 3 * (8 / 3) * 2) = etaE * 5 + etaE * (8 / 3) * 2 * (1 / x) := by
        field_simp; try ring
      rw [e]
      have : 1 / x ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx
      nlinarith [etaE_pos]
    · unfold Gt; rw [epw, efi, eFI]; simp only [pwQ, fiQ, FIQ, if_true]; push_cast
      have e : x ^ 2 * (2 * 4 * etaE * CcQ / x ^ 3 * (1 + 1) + 8 * etaE * CcQ / x ^ 3 * (2 * 1 + 1 * (1 / x)) +
          etaE / x ^ 3 * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ)))) =
          (1 / x) * (2 * 4 * etaE * CcQ * (1 + 1) + 8 * etaE * CcQ * (2 * 1 + 1 * (1 / x)) +
            etaE * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ)))) := by field_simp; try ring
      rw [e]
      have h8 : 1 / x ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx
      have h0 : 0 ≤ 1 / x := by positivity
      have hin : 2 * 4 * etaE * CcQ * (1 + 1) + 8 * etaE * CcQ * (2 * 1 + 1 * (1 / x)) +
          etaE * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ))) ≤ 2 * 4 * etaE * CcQ * (1 + 1) + 8 * etaE * CcQ * (2 * 1 + 1 / 8) +
          etaE * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ))) := by
        have := mul_le_mul_of_nonneg_left h8 (by have := etaE_pos; positivity : (0 : ℝ) ≤ 8 * etaE * CcQ)
        linarith
      have hin0 : 0 ≤ 2 * 4 * etaE * CcQ * (1 + 1) + 8 * etaE * CcQ * (2 * 1 + 1 / 8) +
          etaE * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ))) := by have := etaE_pos; positivity
      calc _ ≤ 1 / x * (2 * 4 * etaE * CcQ * (1 + 1) + 8 * etaE * CcQ * (2 * 1 + 1 / 8) +
            etaE * (4 / 3) * (2 * (2 * ((CwQ : ℝ) * rhoQ)))) := mul_le_mul_of_nonneg_left hin h0
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 hin0
    · rw [epw]; simp only [pwQ, if_true]; push_cast
      have e : x ^ 2 * (2 * etaE / x ^ 3) = 2 * etaE * (1 / x) := by field_simp; try ring
      rw [e]
      have : 1 / x ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx
      nlinarith [etaE_pos]
    · rw [hη]; linarith
    · rw [hη]; linarith
  · -- i = 2, s = x³
    have hc := (Rat.cast_le (K := ℝ)).mpr c2
    have hf := (Rat.cast_lt (K := ℝ)).mpr f2
    unfold coreHi GbQ AbQ HstQ s3Q at hc hf
    simp only [fiQ, pwQ, LoQ, FIQ, show (2 : ℕ) ≠ 1 by decide, if_false] at hc hf
    push_cast at hc hf
    refine combine (s := x ^ 3) (fi := 2) (Hst := 256 / 495)
      (Ab := etaE * 18 + etaE * (8 / 3) * 4 * 1)
      (Gb := 1 * (4 * 4 * etaE * CcQ * (2 + 1) + 8 * etaE * CcQ * (2 * (1 / 2) + 2 / 8) +
        etaE * (4 / 3) * (4 * (2 * ((CwQ : ℝ) * rhoQ)))))
      (Pb := 4 * etaE * 1) (l1 := ellQ 1) (by positivity) ?_ ?_ (by norm_num) hα hα0 hS ?_ ?_ ?_ ?_ hl1 hw1 ?_ ?_
    · unfold Dd; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]; positivity
    · unfold Dd; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    · unfold Hh; simp only [show (2 : ℕ) ≠ 1 by decide, if_false]
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg (x - 8), mul_pos hx0 hx0]
    · unfold Aco; rw [epw, eLo]; simp only [pwQ, LoQ, show (2 : ℕ) ≠ 1 by decide, if_false]; push_cast
      have e : x ^ 3 * (etaE * 18 / x ^ (2 + 1) + etaE / x ^ 3 * (8 / 3) * 4) = etaE * 18 + etaE * (8 / 3) * 4 * 1 := by
        field_simp; try ring
      rw [e]
    · unfold Gt; rw [epw, efi, eFI]; simp only [pwQ, fiQ, FIQ, show (2 : ℕ) ≠ 1 by decide, if_false]; push_cast
      have e : x ^ 3 * (4 * 4 * etaE * CcQ / x ^ 3 * (2 + 1) + 8 * etaE * CcQ / x ^ 3 * (2 * (1 / 2) + 2 * (1 / x)) +
          etaE / x ^ 3 * (4 / 3) * (4 * (2 * ((CwQ : ℝ) * rhoQ)))) =
          4 * 4 * etaE * CcQ * (2 + 1) + 8 * etaE * CcQ * (2 * (1 / 2) + 2 * (1 / x)) +
            etaE * (4 / 3) * (4 * (2 * ((CwQ : ℝ) * rhoQ))) := by field_simp; try ring
      rw [e]
      have h8 : 1 / x ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx
      have := mul_le_mul_of_nonneg_left h8 (by have := etaE_pos; positivity : (0 : ℝ) ≤ 8 * etaE * CcQ * 2)
      linarith
    · rw [epw]; simp only [pwQ, show (2 : ℕ) ≠ 1 by decide, if_false]; push_cast
      have e : x ^ 3 * (4 * etaE / x ^ 3) = 4 * etaE * 1 := by field_simp
      rw [e]
    · rw [hη]; linarith
    · rw [hη]; linarith

/-! ## 10. The rows, `R2Hi`, and the chain -/

/-- **The analytic rows**: `V_ij ≥ 0` for `i = 1, 2`, `8 ≤ j`, `j + i ≤ N`, every `N`. -/
theorem row_hi (h : RowEq N μ w) (hμ : -1 / 50 ≤ μ) (hμ' : μ < 1 / 50) {i j : ℕ} (hi : i = 1 ∨ i = 2)
    (hj8 : 8 ≤ j) (hjN : j + i ≤ N) :
    0 ≤ combR i (fun x => (atil aW bW alphaStar x - μ) * w x) j := by
  have hN : 1 ≤ N := by omega
  have hj1 : 1 ≤ j := by omega
  have hj0 : (8 : ℝ) ≤ j := by exact_mod_cast hj8
  have hjpos : (0 : ℝ) < j := by linarith
  have hw1 := (h.1 1 le_rfl hN)
  rw [V_eq h hi hj1 hjN]
  have hk : ∀ k ∈ Icc 1 N, combR i (fun x => Kx x k) j * w k =
      combR i (fun x => 1 / (2 * ((x : ℝ) + k))) j * w k + 2 * alphaStar * Dd i j * (w k / k) -
        combR i (fun x => Ed x k) j * w k := by
    intro k hk'
    rw [kap_split hj1 (Finset.mem_Icc.mp hk').1, D_eq hi hj1]
    ring
  rw [Finset.sum_congr rfl hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Hilbert part
  have hHil : Hh i j * w 1 ≤ ∑ k ∈ Icc 1 N, combR i (fun x => 1 / (2 * ((x : ℝ) + k))) j * w k := by
    rw [Icc_split1 hN]
    have h1 := hil_one hi hj1
    simp only [Nat.cast_one] at h1 ⊢
    rw [h1]
    have : 0 ≤ ∑ k ∈ Icc 2 N, combR i (fun x => 1 / (2 * ((x : ℝ) + k))) j * w k :=
      Finset.sum_nonneg fun k hk' => mul_nonneg (hil_nonneg hi k hj1)
        (h.1 k (by have := (Finset.mem_Icc.mp hk').1; omega) (Finset.mem_Icc.mp hk').2).le
    linarith
  -- α part
  have hDpos : 0 < Dd i j := D_pos hjpos
  have hα0 := alpha_nonpos
  have hS := sumS_le h hμ hN
  have hAl : 2 * alphaStar * Dd i j * (SbarQ * w 1) ≤ 2 * alphaStar * Dd i j * ∑ k ∈ Icc 1 N, w k / k :=
    mul_le_mul_of_nonpos_left hS (by nlinarith)
  -- ε part
  have hE := epsSum h hμ hμ' hi hj8 hjN
  have hE' : ∑ k ∈ Icc 1 N, combR i (fun x => Ed x k) j * w k ≤
      ∑ k ∈ Icc 1 N, |combR i (fun x => Ed x k) j| * w k :=
    Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_right (le_abs_self _)
      (h.1 k (Finset.mem_Icc.mp hk').1 (Finset.mem_Icc.mp hk').2).le
  -- b part
  have hb := combR_b hi hj1
  -- envelope
  have hl := ell_le h hμ le_rfl hN (by norm_num)
  have henv := envelope hi hj0 aLo_le hα0 (w1 := w 1) hl
  have e : w 1 * (Hh i j + 2 * alphaStar * Dd i j * SbarQ - Aco i j * SbarQ - Gt i j) =
      Hh i j * w 1 + 2 * alphaStar * Dd i j * (SbarQ * w 1) - (Aco i j * (SbarQ * w 1) + w 1 * Gt i j) := by ring
  rw [e] at henv
  linarith

/-- **`R2Hi`, discharged** (no hypothesis). -/
theorem r2Hi : R2Hi := by
  intro N μ w hN h hμ hμ' j hj
  refine ⟨fun hjN => ?_, fun hjN => ?_⟩
  · have := row_hi h hμ hμ' (Or.inl rfl) hj hjN
    rw [combR_one] at this; linarith
  · have := row_hi h hμ hμ' (Or.inr rfl) hj hjN
    rw [combR_two] at this; linarith

/-- **Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice,
with no hypothesis.** -/
theorem I_neg_ground_weil {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ {t : ℝ}, 0 < t → Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 :=
  I_neg_ground_weil_R2Hi hN r2Hi

end ConnesCvS.WindowR2Hi
