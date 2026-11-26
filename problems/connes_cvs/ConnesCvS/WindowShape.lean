import ConnesCvS.OddRowsHi

/-!
# Lean rung W-1: W2 and W3 reduced to the two shape conditions R1, R2 (Connes x = 2, every `N`)

Lean version of the reduction in `problems/connes_approximants/AUTOCORR_K2F.md` section 1. With `w = wOf N ξ` the window weights (`(O_N − μ) w = b` by K2b, `WindowSign.window_sign`), any real `α`, and
`ã_j = a_j − (b_j − 1/4)/j + 2α/j²` (`atil`), put `U_j = (ã_j − μ) w_j` (`Uof`). Then
* **R1** (`R1Shape`): `ã_1 − μ > 0`, `ã` nondecreasing and concave on `1..N`;
* **R2** (`R2Shape`): `U` nonincreasing and convex on `1..N`

give W2 and W3: `w = U · (1/(ã − μ))`, Lemma HM makes `1/(ã − μ)` nonincreasing and convex, Lemma P makes the product
of two nonnegative nonincreasing convex sequences nonincreasing and convex.

| Lean name | statement |
|---|---|
| `NonincOn`, `ConvOn`, `NondecOn`, `ConcOn` | shapes of `f : ℕ → ℝ` on `1..N` (the index ranges of `WindowW2`/`WindowW3`) |
| `shape_mul` | **Lemma P**: `f, g ≥ 0` nonincreasing and convex on `1..N` ⇒ `f g` nonincreasing and convex |
| `shape_inv` | **Lemma HM**: `c > 0` nondecreasing and concave on `1..N` ⇒ `1/c` nonincreasing and convex |
| `shape_div` | `w > 0`, `c > 0` nondecreasing concave, `c w` nonincreasing convex ⇒ `w` nonincreasing and convex |
| `atil`, `Uof`, `Kof` | `ã`, `U`, and the kernel of the identity `U_j = b_j + Σ_k K_jk w_k` |
| `Uof_eq` | **the identity** (AUTOCORR_K2F.md section 1), from the row equation of `window_sign` |
| `Kof_diag`, `Kof_offdiag` | `K_jj = 1/(4j) + 2α/j²`; for `j ≠ k`: `K_jk = 1/(2(j+k)) + 2α/(jk) − E^ε_jk`, `ε_n = b_n − 1/4 − α/n` |
| `R1Shape`, `R2Shape` | **named Props** R1, R2 (K2F section 2 resp. 3; Lean discharge is rungs W-3 resp. W-2/W-4/W-5/W-6) |
| **`window_w23_of_shapes`** | under the K2b hypotheses H1–H3: R1 ∧ R2 ⇒ `WindowW2 N ξ ∧ WindowW3 N ξ` |
| **`I_neg_ground_weil_R12`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given H3, R1, R2 (W2, W3 gone) |
| **`I_neg_ground_weil_shapes`** | the same with H3 discharged by `OddRowsHi.oddPD_x2`: the chain given only R1, R2 |
| `shapes_satisfiable` | non-vacuity of `shape_div`'s hypotheses (a strictly shaped example) |

No `sorry`, no new axiom; R1 and R2 are hypotheses (named `Prop`s), never assumed globally.
-/

open Finset

noncomputable section

namespace ConnesCvS.WindowShape

open WindowSign EveryNX2

/-! ## Shapes on `1..N` -/

/-- `f` nonincreasing on `1..N`. -/
def NonincOn (N : ℕ) (f : ℕ → ℝ) : Prop := ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → f (j + 1) ≤ f j

/-- `f` convex on `1..N` (nonnegative second differences). -/
def ConvOn (N : ℕ) (f : ℕ → ℝ) : Prop := ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ f j - 2 * f (j + 1) + f (j + 2)

/-- `f` nondecreasing on `1..N`. -/
def NondecOn (N : ℕ) (f : ℕ → ℝ) : Prop := ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → f j ≤ f (j + 1)

/-- `f` concave on `1..N` (nonpositive second differences). -/
def ConcOn (N : ℕ) (f : ℕ → ℝ) : Prop := ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → f j - 2 * f (j + 1) + f (j + 2) ≤ 0

/-- **Lemma P.** The product of two nonnegative, nonincreasing, convex sequences on `1..N` is nonincreasing and
convex. (Second difference: `D²(fg)_j = f_j D²g_j + g_{j+1} D²f_j + (f_j − f_{j+2})(g_{j+1} − g_{j+2})`.) -/
theorem shape_mul {N : ℕ} {f g : ℕ → ℝ} (hf0 : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ f j) (hg0 : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ g j)
    (hf2 : NonincOn N f) (hf3 : ConvOn N f) (hg2 : NonincOn N g) (hg3 : ConvOn N g) :
    NonincOn N (fun j => f j * g j) ∧ ConvOn N (fun j => f j * g j) := by
  refine ⟨fun j hj hjN => ?_, fun j hj hjN => ?_⟩
  · have a1 := hf2 j hj hjN
    have b1 := hg2 j hj hjN
    have f1 := hf0 (j + 1) (by omega) hjN
    have g0 := hg0 j hj (by omega)
    show f (j + 1) * g (j + 1) ≤ f j * g j
    nlinarith [mul_le_mul_of_nonneg_left b1 f1, mul_le_mul_of_nonneg_right a1 g0]
  · have a1 := hf2 j hj (by omega)
    have a2 := hf2 (j + 1) (by omega) hjN
    have b2 := hg2 (j + 1) (by omega) hjN
    have cf := hf3 j hj hjN
    have cg := hg3 j hj hjN
    have f0 := hf0 j hj (by omega)
    have g1 := hg0 (j + 1) (by omega) (by omega)
    show 0 ≤ f j * g j - 2 * (f (j + 1) * g (j + 1)) + f (j + 2) * g (j + 2)
    have key : f j * g j - 2 * (f (j + 1) * g (j + 1)) + f (j + 2) * g (j + 2) =
        f j * (g j - 2 * g (j + 1) + g (j + 2)) + g (j + 1) * (f j - 2 * f (j + 1) + f (j + 2)) +
          (f j - f (j + 2)) * (g (j + 1) - g (j + 2)) := by ring
    rw [key]
    have e1 := mul_nonneg f0 cg
    have e2 := mul_nonneg g1 cf
    have e3 := mul_nonneg (show 0 ≤ f j - f (j + 2) by linarith) (show 0 ≤ g (j + 1) - g (j + 2) by linarith)
    linarith

/-- **Lemma HM.** If `c > 0` is nondecreasing and concave on `1..N`, then `1/c` is nonincreasing and convex there:
`1/c_{j+1} ≤ 2/(c_j + c_{j+2}) ≤ (1/c_j + 1/c_{j+2})/2`. -/
theorem shape_inv {N : ℕ} {c : ℕ → ℝ} (hc : ∀ j, 1 ≤ j → j ≤ N → 0 < c j) (h2 : NondecOn N c) (h3 : ConcOn N c) :
    NonincOn N (fun j => 1 / c j) ∧ ConvOn N (fun j => 1 / c j) := by
  refine ⟨fun j hj hjN => ?_, fun j hj hjN => ?_⟩
  · show 1 / c (j + 1) ≤ 1 / c j
    exact one_div_le_one_div_of_le (hc j hj (by omega)) (h2 j hj hjN)
  · have p0 := hc j hj (by omega)
    have p1 := hc (j + 1) (by omega) (by omega)
    have p2 := hc (j + 2) (by omega) hjN
    have cc := h3 j hj hjN
    show 0 ≤ 1 / c j - 2 * (1 / c (j + 1)) + 1 / c (j + 2)
    -- clear denominators: c0 c1 c2 · (…) = c1 c2 − 2 c0 c2 + c0 c1
    have key : 1 / c j - 2 * (1 / c (j + 1)) + 1 / c (j + 2) =
        (c (j + 1) * c (j + 2) - 2 * (c j * c (j + 2)) + c j * c (j + 1)) / (c j * c (j + 1) * c (j + 2)) := by
      field_simp
    rw [key]
    apply div_nonneg _ (by positivity)
    -- c1 (c0 + c2) ≥ (c0 + c2)²/2 ≥ 2 c0 c2
    have hs : 0 < c j + c (j + 2) := by linarith
    have h1 : (c j + c (j + 2)) / 2 ≤ c (j + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, sq_nonneg (c j - c (j + 2))]

/-- **The reduction.** `w > 0` and `c > 0` on `1..N`, `c` nondecreasing and concave, `U = c w` nonincreasing and
convex ⇒ `w` nonincreasing and convex. -/
theorem shape_div {N : ℕ} {w c : ℕ → ℝ} (hw : ∀ j, 1 ≤ j → j ≤ N → 0 < w j) (hc : ∀ j, 1 ≤ j → j ≤ N → 0 < c j)
    (hc2 : NondecOn N c) (hc3 : ConcOn N c) (hU2 : NonincOn N (fun j => c j * w j))
    (hU3 : ConvOn N (fun j => c j * w j)) : NonincOn N w ∧ ConvOn N w := by
  obtain ⟨i2, i3⟩ := shape_inv hc hc2 hc3
  have hU0 : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ c j * w j := fun j h1 h2 => (mul_pos (hc j h1 h2) (hw j h1 h2)).le
  have hi0 : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ 1 / c j := fun j h1 h2 => (one_div_pos.mpr (hc j h1 h2)).le
  obtain ⟨p2, p3⟩ := shape_mul hU0 hi0 hU2 hU3 i2 i3
  have e : ∀ j, 1 ≤ j → j ≤ N → c j * w j * (1 / c j) = w j := fun j h1 h2 => by
    have := (hc j h1 h2).ne'; field_simp
  refine ⟨fun j hj hjN => ?_, fun j hj hjN => ?_⟩
  · have := p2 j hj hjN
    simp only at this
    rwa [e j hj (by omega), e (j + 1) (by omega) hjN] at this
  · have := p3 j hj hjN
    simp only at this
    rwa [e j hj (by omega), e (j + 1) (by omega) (by omega), e (j + 2) (by omega) hjN] at this

/-! ## The Connes data: `ã`, `U`, and the kernel `K` -/

/-- `ã_n = a_n − (b_n − 1/4)/n + 2α/n²` (AUTOCORR_K2F.md section 1, without `μ`). -/
def atil (a b : ℤ → ℝ) (α : ℝ) (n : ℕ) : ℝ := a n - (b n - 1 / 4) / n + 2 * α / (n : ℝ) ^ 2

/-- `U_j = (ã_j − μ) w_j`. -/
def Uof (N : ℕ) (a b : ℤ → ℝ) (α μ : ℝ) (ξ : ℤ → ℝ) (n : ℕ) : ℝ := (atil a b α n - μ) * wOf N ξ n

/-- The kernel of the identity `U_j = b_j + Σ_k K_jk w_k`: `K_jj = ã_j − O_jj`, `K_jk = −O_jk` (`j ≠ k`). -/
def Kof (a b : ℤ → ℝ) (α : ℝ) (j k : ℕ) : ℝ :=
  if j = k then atil a b α j - oddM a b j j else -oddM a b j k

/-- `ε_n = b_n − 1/4 − α/n`. -/
def epsOf (b : ℤ → ℝ) (α : ℝ) (n : ℕ) : ℝ := b n - 1 / 4 - α / n

/-- `E^ε_jk = (ε_j − ε_k)/(j − k) − (ε_j + ε_k)/(j + k)`. -/
def Eeps (b : ℤ → ℝ) (α : ℝ) (j k : ℕ) : ℝ :=
  (epsOf b α j - epsOf b α k) / ((j : ℝ) - k) - (epsOf b α j + epsOf b α k) / ((j : ℝ) + k)

lemma oddM_diag {a b : ℤ → ℝ} {j : ℤ} (hj : 1 ≤ j) (hb : b (-j) = -b j) : oddM a b j j = a j - b j / j := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hne : j ≠ -j := by omega
  unfold oddM cvsMatrix
  rw [if_pos rfl, if_neg hne, hb]
  push_cast
  field_simp

/-- `K_jj = 1/(4j) + 2α/j²` (`b` odd). -/
theorem Kof_diag {a b : ℤ → ℝ} (α : ℝ) {j : ℕ} (hj : 1 ≤ j) (hb : b (-(j : ℤ)) = -b j) :
    Kof a b α j j = 1 / (4 * j) + 2 * α / (j : ℝ) ^ 2 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  unfold Kof
  rw [if_pos rfl, oddM_diag (by exact_mod_cast hj) hb]
  unfold atil
  push_cast
  field_simp
  ring

/-- `K_jk = 1/(2(j + k)) + 2α/(jk) − E^ε_jk` for `j ≠ k` (`b` odd): the Hilbert, `α` and `ε` parts of the
kernel (AUTOCORR_K2F.md section 3). -/
theorem Kof_offdiag {a b : ℤ → ℝ} (α : ℝ) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    (hb : b (-(k : ℤ)) = -b k) :
    Kof a b α j k = 1 / (2 * ((j : ℝ) + k)) + 2 * α / ((j : ℝ) * k) - Eeps b α j k := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hd : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
  have hs : (j : ℝ) + k ≠ 0 := by positivity
  have hjkZ : (j : ℤ) ≠ k := by exact_mod_cast hjk
  unfold Kof
  rw [if_neg hjk, oddM_eq (by exact_mod_cast hj) (by exact_mod_cast hk) hjkZ hb]
  unfold Eeps epsOf
  push_cast
  field_simp
  ring

/-- **The identity** `U_j = b_j + Σ_{k ≤ N} K_jk w_k` (AUTOCORR_K2F.md section 1), from the row equation
`Σ_k O_jk w_k − μ w_j = b_j` (the output of `window_sign`). -/
theorem Uof_eq {N : ℕ} {a b ξ : ℤ → ℝ} {α μ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N)
    (hrow : ∑ k ∈ pos N, oddM a b j k * (-(k * ξ k) / sN N ξ) - μ * (-(((j : ℤ) : ℝ) * ξ j) / sN N ξ) = b j) :
    Uof N a b α μ ξ j = b j + ∑ k ∈ Finset.Icc 1 N, Kof a b α j k * wOf N ξ k := by
  -- reindex the ℤ-sum over `pos N` as a ℕ-sum over `Icc 1 N`
  have hre : ∑ k ∈ pos N, oddM a b j k * (-(k * ξ k) / sN N ξ) =
      ∑ k ∈ Finset.Icc 1 N, oddM a b j k * wOf N ξ k := by
    rw [sum_pos_eq N (fun k : ℤ => oddM a b j k * (-(k * ξ k) / sN N ξ))]
    simp [wOf]
  have hmu : -(((j : ℤ) : ℝ) * ξ j) / sN N ξ = wOf N ξ j := by simp [wOf]
  rw [hre, hmu] at hrow
  have hsplit : ∑ k ∈ Finset.Icc 1 N, Kof a b α j k * wOf N ξ k =
      atil a b α j * wOf N ξ j - ∑ k ∈ Finset.Icc 1 N, oddM a b j k * wOf N ξ k := by
    have hjm : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj, hjN⟩
    have e1 : ∑ k ∈ Finset.Icc 1 N, Kof a b α j k * wOf N ξ k =
        ∑ k ∈ Finset.Icc 1 N, ((if j = k then atil a b α j * wOf N ξ k else 0) - oddM a b j k * wOf N ξ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold Kof
      split_ifs with h
      · subst h; ring
      · ring
    rw [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [hjm]
  rw [hsplit]
  unfold Uof
  linarith

/-! ## Named Props R1, R2 and the reduction -/

/-- **R1 (named Prop).** `ã_1 − μ > 0` and `ã` nondecreasing and concave on `1..N` (AUTOCORR_K2F.md section 2 proves it
for every `n` at x = 2, Arb + written; Lean discharge: rung W-3). -/
def R1Shape (N : ℕ) (a b : ℤ → ℝ) (α μ : ℝ) : Prop :=
  0 < atil a b α 1 - μ ∧ NondecOn N (atil a b α) ∧ ConcOn N (atil a b α)

/-- **R2 (named Prop).** `U = (ã − μ) w` nonincreasing and convex on `1..N` (AUTOCORR_K2F.md section 3 for `N ≥ 400`;
gate K1 = 20 and `N ≤ 19` in W_PLAN.md; Lean discharge: rungs W-2, W-4, W-5, W-6). -/
def R2Shape (N : ℕ) (a b : ℤ → ℝ) (α μ : ℝ) (ξ : ℤ → ℝ) : Prop :=
  NonincOn N (Uof N a b α μ ξ) ∧ ConvOn N (Uof N a b α μ ξ)

lemma atil_pos {N : ℕ} {a b : ℤ → ℝ} {α μ : ℝ} (h : R1Shape N a b α μ) :
    ∀ j, 1 ≤ j → j ≤ N → 0 < atil a b α j - μ := by
  intro j hj hjN
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h.1
    · have := h.2.1 n hn hjN
      linarith [ih hn (by omega)]

/-- **W2 and W3 from R1 and R2**, under the hypotheses of K2b (`window_sign`). -/
theorem window_w23_of_shapes {N : ℕ} {a b ξ : ℤ → ℝ} {α μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    (H2 : ∀ j ∈ pos N, 0 < b j) (H3 : OddPD N a b μ)
    (R1 : R1Shape N a b α μ) (R2 : R2Shape N a b α μ ξ) : WindowW2 N ξ ∧ WindowW3 N ξ := by
  obtain ⟨-, -, -, -, -, hw, -⟩ := window_sign hb hξ heig hne h0 H1 H2 H3
  have hwpos : ∀ j, 1 ≤ j → j ≤ N → 0 < wOf N ξ j := by
    intro j hj hjN
    have hm : (j : ℤ) ∈ pos N := Finset.mem_Icc.mpr ⟨by exact_mod_cast hj, by exact_mod_cast hjN⟩
    have := (hw j hm).1
    simpa [wOf] using this
  have hc2 : NondecOn N (fun j => atil a b α j - μ) := fun j h1 h2 => by
    have := R1.2.1 j h1 h2; simp only; linarith
  have hc3 : ConcOn N (fun j => atil a b α j - μ) := fun j h1 h2 => by
    have := R1.2.2 j h1 h2; simp only; linarith
  obtain ⟨w2, w3⟩ := shape_div hwpos (atil_pos R1) hc2 hc3 R2.1 R2.2
  exact ⟨w2, w3⟩

/-! ## The x = 2 chain with W2, W3 replaced by R1, R2 -/

/-- **Connes's x = 2 ground state, every `N ≥ 1`:** `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice, given
H3 (`OddPD`, closed by `OddRowsHi.oddPD_x2`, R1 and R2 (named Props, any `α`). W2 and W3 are no longer
hypotheses. -/
theorem I_neg_ground_weil_R12 {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (WeilGround.SW_herm N).eigenvalues j) ∧
      ∀ {t α : ℝ}, 0 < t → OddPD N WeilCvS.aW WeilCvS.bW μ →
        R1Shape N WeilCvS.aW WeilCvS.bW α μ → R2Shape N WeilCvS.aW WeilCvS.bW α μ ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := LemmaAX2.I_neg_ground_weil_noA hN
  refine ⟨ξ, μ, hev, hW, hne, h0, hmin, fun {t α} ht H3 R1 R2 hlat hF => ?_⟩
  have hξ : ∀ i ∈ idx N, ξ (-i) = ξ i := fun i _ => hev i
  obtain ⟨W2, W3⟩ := window_w23_of_shapes (fun i _ => WeilCvS.bW_odd i) hξ (WeilCvS.heig_of_weilEig hξ hW) hne h0
    (fun j hj _ => LemmaAX2.H1_x2 j hj)
    (fun j hj => LemmaAX2.H2_x2 j (Finset.mem_Icc.mp hj).1) H3 R1 R2
  exact hI ht H3 W2 W3 hlat hF

/-- **The x = 2 chain given only R1 and R2**: H3 discharged by `OddRowsHi.oddPD_x2`. For every `N ≥ 1` the
ground state of Connes's x = 2 form truncated at `N` has `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice,
given the named Props `R1Shape`, `R2Shape` (any `α`). -/
theorem I_neg_ground_weil_shapes {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ {t α : ℝ}, 0 < t →
        R1Shape N WeilCvS.aW WeilCvS.bW α μ → R2Shape N WeilCvS.aW WeilCvS.bW α μ ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := I_neg_ground_weil_R12 hN
  exact ⟨ξ, μ, hev, hW, hne, h0, fun ht R1 R2 hlat hF => hI ht (OddRowsHi.oddPD_x2 hN hmin) R1 R2 hlat hF⟩

/-! ## Non-vacuity -/

/-- The hypotheses of `shape_div` are satisfiable with strict shapes: `N = 3`, `c_j = j` (increasing, linear),
`w_j = 1/j²` (so `c w = 1/j`, decreasing and convex). -/
theorem shapes_satisfiable :
    ∃ (w c : ℕ → ℝ), (∀ j, 1 ≤ j → j ≤ 3 → 0 < w j) ∧ (∀ j, 1 ≤ j → j ≤ 3 → 0 < c j) ∧ NondecOn 3 c ∧ ConcOn 3 c ∧
      NonincOn 3 (fun j => c j * w j) ∧ ConvOn 3 (fun j => c j * w j) ∧ w 2 < w 1 := by
  refine ⟨fun j => 1 / ((j : ℝ) ^ 2), fun j => j, fun j hj _ => by positivity, fun j hj _ => by simp only; exact_mod_cast (show 0 < j by omega),
    fun j _ _ => by push_cast; linarith, fun j _ _ => by push_cast; linarith, ?_, ?_, by norm_num⟩
  · intro j hj hjN
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> norm_num
  · intro j hj hjN
    have : j = 1 := by omega
    subst this; norm_num

end ConnesCvS.WindowShape
