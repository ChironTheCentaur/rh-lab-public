/-
Per-zero majorants and their combination over the zeros of `ξ` (under RH).

Write `γ` for the ordinate of a zero `1/2 + iγ`. For a point `s_e = k + iτ` (`k ≥ 2`) let
  `H_e(γ) = a/(a² + (τ-γ)²) + a/(a² + (τ+γ)²)`,  `a = k - 1/2`,
so that `Σ_ρ H_e(γ_ρ) = Re L(s_e) + Re L(conj s_e) = 2 Re L(s_e)` (`hasSum_Hr`). A per-zero inequality
`f(γ) ≤ Σ_e λ_e H_e(γ)` with `λ_e ≥ 0` then gives `Σ_ρ f(γ_ρ) ≤ Σ_e 2 λ_e U_e` whenever
`Re L(s_e) ≤ U_e` (`sum_le_wbound`). The per-zero inequalities for `|γ| ≥ 12` are checked in
`w = 1/|γ| ∈ [0, 1/12]` after multiplying by `γ²` (`eval_wsumE` and friends).
-/
import Speiser.ExtExpr

open Complex ComplexConjugate LeanCert LeanCert.Core

namespace Speiser

/-- An exterior point `(k, τ, U)` with the claimed bound `Re L(k + iτ) ≤ U`. -/
abbrev Pt := ℕ × ℚ × ℚ

/-- `H(γ)` for the point `k + iτ`. -/
noncomputable def Hr (k : ℕ) (τ γ : ℝ) : ℝ :=
  ((k : ℝ) - 1 / 2) / (((k : ℝ) - 1 / 2) ^ 2 + (τ - γ) ^ 2) +
    ((k : ℝ) - 1 / 2) / (((k : ℝ) - 1 / 2) ^ 2 + (τ + γ) ^ 2)

theorem Hr_neg (k : ℕ) (τ γ : ℝ) : Hr k τ (-γ) = Hr k τ γ := by
  unfold Hr; rw [add_comm]; ring_nf

theorem Hr_abs (k : ℕ) (τ γ : ℝ) : Hr k τ |γ| = Hr k τ γ := by
  rcases abs_cases γ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exact Hr_neg k τ γ

theorem riemannXi_ne_of_one_lt {s : ℂ} (hs : 1 < s.re) : riemannXi s ≠ 0 :=
  SpeiserLean.riemannXi_ne_zero_of_riemannZeta (by linarith) (by rintro rfl; simp at hs)
    (riemannZeta_ne_zero_of_one_lt_re hs)

/-- `Σ_ρ H(γ_ρ) = 2 Re L(k + iτ)` under RH. -/
theorem hasSum_Hr (hRH : RiemannHypothesis) (k : ℕ) (hk : 2 ≤ k) (τ : ℝ) :
    HasSum (fun p : Zero => Hr k τ (zr p).im) (2 * (L ((k : ℂ) + τ * I)).re) := by
  set s : ℂ := (k : ℂ) + τ * I with hs
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hre : s.re = k := by simp [hs]
  have him : s.im = τ := by simp [hs]
  have h1 : 1 < s.re := by rw [hre]; linarith
  have h1' : 1 < (conj s).re := by rw [Complex.conj_re]; exact h1
  have A := hasSum_re_L_RH hRH (riemannXi_ne_of_one_lt h1)
  have B := hasSum_re_L_RH hRH (riemannXi_ne_of_one_lt h1')
  rw [re_L_conj] at B
  have := A.add B
  rw [show (L s).re + (L s).re = 2 * (L s).re by ring] at this
  refine this.congr_fun (fun p => ?_)
  simp only [Hr, Complex.conj_re, Complex.conj_im, hre, him]
  ring_nf

/-- `Σ_e λ_e H_e(γ)`. -/
noncomputable def wsum (l : List (Pt × ℚ)) (γ : ℝ) : ℝ :=
  (l.map fun e => (e.2 : ℝ) * Hr e.1.1 e.1.2.1 γ).sum

/-- `Σ_e 2 λ_e U_e`. -/
def wbound (l : List (Pt × ℚ)) : ℚ := (l.map fun e => 2 * e.2 * e.1.2.2).sum

/-- Every point of `l` satisfies its exterior bound, has `k ≥ 2` and a nonnegative weight. -/
def ExtValid (l : List (Pt × ℚ)) : Prop :=
  ∀ e ∈ l, 2 ≤ e.1.1 ∧ 0 ≤ e.2 ∧ (L ((e.1.1 : ℂ) + (e.1.2.1 : ℝ) * I)).re ≤ e.1.2.2

theorem hasSum_wsum (hRH : RiemannHypothesis) :
    ∀ l : List (Pt × ℚ), ExtValid l →
      ∃ S, HasSum (fun p : Zero => wsum l (zr p).im) S ∧ S ≤ wbound l := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨0, by simp [wsum, hasSum_zero], by simp [wbound]⟩
  | cons e l ih =>
    intro hv
    obtain ⟨S, hS, hSle⟩ := ih (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))
    obtain ⟨hk, hl0, hU⟩ := hv e List.mem_cons_self
    have hH := (hasSum_Hr hRH e.1.1 hk (e.1.2.1 : ℝ)).mul_left (e.2 : ℝ)
    refine ⟨(e.2 : ℝ) * (2 * (L ((e.1.1 : ℂ) + (e.1.2.1 : ℝ) * I)).re) + S, ?_, ?_⟩
    · have := hH.add hS
      refine this.congr_fun (fun p => ?_)
      simp [wsum]
    · have hl0' : (0 : ℝ) ≤ e.2 := by exact_mod_cast hl0
      have : (e.2 : ℝ) * (2 * (L ((e.1.1 : ℂ) + (e.1.2.1 : ℝ) * I)).re) ≤ e.2 * (2 * e.1.2.2) :=
        mul_le_mul_of_nonneg_left (by linarith) hl0'
      have hw : ((wbound (e :: l) : ℚ) : ℝ) = 2 * (e.2 : ℝ) * e.1.2.2 + (wbound l : ℝ) := by
        simp only [wbound, List.map_cons, List.sum_cons]; push_cast; ring
      rw [hw]
      linarith

/-- **Combination.** A zero sum dominated termwise by `Σ_e λ_e H_e` is at most `Σ_e 2 λ_e U_e`. -/
theorem sum_le_wbound (hRH : RiemannHypothesis) (l : List (Pt × ℚ)) (hv : ExtValid l)
    {f : Zero → ℝ} {A : ℝ} (hf : HasSum f A) (hle : ∀ p, f p ≤ wsum l (zr p).im) :
    A ≤ wbound l := by
  obtain ⟨S, hS, hSle⟩ := hasSum_wsum hRH l hv
  exact le_trans (hasSum_le hle hf hS) hSle

/-- **Zero-free window.** If `Re L(k + iτ) ≤ U < a/(a² + d²)` then no zero has `|γ|` within `d`
of `τ`. -/
theorem no_zero_near (hRH : RiemannHypothesis) (k : ℕ) (hk : 2 ≤ k) (τ U d : ℝ)
    (hU : (L ((k : ℂ) + τ * I)).re ≤ U)
    (hd : U < ((k : ℝ) - 1 / 2) / (((k : ℝ) - 1 / 2) ^ 2 + d ^ 2)) (p : Zero) :
    ¬ (τ - d ≤ |(zr p).im| ∧ |(zr p).im| ≤ τ + d) := by
  rintro ⟨h1, h2⟩
  set s : ℂ := (k : ℂ) + τ * I with hs
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hre : s.re = k := by simp [hs]
  have him : s.im = τ := by simp [hs]
  have h1s : 1 < s.re := by rw [hre]; linarith
  have h1' : 1 < (conj s).re := by rw [Complex.conj_re]; exact h1s
  set a : ℝ := (k : ℝ) - 1 / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hnn : ∀ (z : ℂ), 1 < z.re → ∀ q : Zero,
      0 ≤ (z.re - 1 / 2) / ((z.re - 1 / 2) ^ 2 + (z.im - (zr q).im) ^ 2) := by
    intro z hz q; apply div_nonneg (by linarith); positivity
  have hsq : (τ - |(zr p).im|) ^ 2 ≤ d ^ 2 := by
    rw [sq_le_sq]; rw [abs_le]; constructor <;> [skip; skip] <;>
      (rcases le_total 0 d with hd0 | hd0 <;> simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith)
  have key : a / (a ^ 2 + d ^ 2) ≤ a / (a ^ 2 + (τ - |(zr p).im|) ^ 2) :=
    div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  rcases abs_cases (zr p).im with ⟨hab, _⟩ | ⟨hab, _⟩
  · have hA := hasSum_re_L_RH hRH (riemannXi_ne_of_one_lt h1s)
    have ht := le_hasSum hA p (fun q _ => hnn s h1s q)
    rw [hre, him, ← ha, ← hab] at ht
    linarith
  · have hA := hasSum_re_L_RH hRH (riemannXi_ne_of_one_lt h1')
    have ht := le_hasSum hA p (fun q _ => hnn (conj s) h1' q)
    rw [re_L_conj, Complex.conj_re, Complex.conj_im, hre, him, ← ha] at ht
    have e : (-τ - (zr p).im) ^ 2 = (τ - |(zr p).im|) ^ 2 := by rw [hab]; ring
    rw [e] at ht
    linarith

/-! ### Per-zero majorants -/

/-- **Real-part majorant.** For `-1/2 < x < 0`, `|t| ≤ T` and `|γ| ≥ T + 1`. -/
theorem maj_re (x t γ T : ℝ) (hx : -1 / 2 < x) (hx0 : x < 0) (ht : |t| ≤ T)
    (hg : T + 1 ≤ |γ|) :
    -x / (x ^ 2 + (t - γ) ^ 2) ≤ (1 / 2) / (1 / 4 + (|γ| - T) ^ 2) := by
  set y := -x with hy
  set d := |t - γ| with hd
  have hd1 : |γ| - T ≤ d := by
    have := abs_sub_abs_le_abs_sub γ t
    rw [abs_sub_comm γ t] at this
    linarith
  have hd0 : 1 ≤ d := by linarith
  have hx2 : x ^ 2 = y ^ 2 := by rw [hy]; ring
  have hd2 : (t - γ) ^ 2 = d ^ 2 := by rw [hd, sq_abs]
  rw [hx2, hd2]
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 / 2 := by linarith
  have s1 : y / (y ^ 2 + d ^ 2) ≤ (1 / 2) / (1 / 4 + d ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - y) (by nlinarith : (0 : ℝ) ≤ d ^ 2 - y / 2)]
  have s2 : (1 / 2) / (1 / 4 + d ^ 2) ≤ (1 / 2) / (1 / 4 + (|γ| - T) ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : 0 ≤ |γ| - T := by linarith
    nlinarith
  linarith

theorem maj_im_pos (x t g T : ℝ) (hx : x ^ 2 < 1 / 4) (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hg : T + 1 ≤ g) :
    (g - t) / (x ^ 2 + (t - g) ^ 2) - (g + t) / (x ^ 2 + (t + g) ^ 2) ≤
      1 / (g - T) - (g + T) / (1 / 4 + (g + T) ^ 2) := by
  have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : (g - t) / (x ^ 2 + (t - g) ^ 2) ≤ 1 / (g - T) := by
    have hgt : 0 < g - t := by linarith
    have e1 : (g - t) / (x ^ 2 + (t - g) ^ 2) ≤ (g - t) / (g - t) ^ 2 := by
      apply div_le_div_of_nonneg_left hgt.le (pow_pos hgt 2); nlinarith
    have e2 : (g - t) / (g - t) ^ 2 = 1 / (g - t) := by field_simp
    have e3 : 1 / (g - t) ≤ 1 / (g - T) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have h2 : (g + T) / (1 / 4 + (g + T) ^ 2) ≤ (g + t) / (x ^ 2 + (t + g) ^ 2) := by
    have e1 : (g + t) / (1 / 4 + (g + t) ^ 2) ≤ (g + t) / (x ^ 2 + (t + g) ^ 2) := by
      have htg : 0 < t + g := by linarith
      apply div_le_div_of_nonneg_left (by linarith) (by positivity); nlinarith
    have e2 : (g + T) / (1 / 4 + (g + T) ^ 2) ≤ (g + t) / (1 / 4 + (g + t) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T - t)
        (by nlinarith : (0 : ℝ) ≤ (g + t) * (g + T) - 1 / 4)]
    linarith
  linarith

/-- **Imaginary-part majorant.** For `x² < 1/4`, `0 ≤ t ≤ T` and `|γ| ≥ T + 1`. -/
theorem maj_im (x t γ T : ℝ) (hx : x ^ 2 < 1 / 4) (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hg : T + 1 ≤ |γ|) :
    (γ - t) / (x ^ 2 + (t - γ) ^ 2) - (γ + t) / (x ^ 2 + (t + γ) ^ 2) ≤
      1 / (|γ| - T) - (|γ| + T) / (1 / 4 + (|γ| + T) ^ 2) := by
  have h := maj_im_pos x t |γ| T hx ht0 ht hg
  rcases abs_cases γ with ⟨hab, _⟩ | ⟨hab, _⟩
  · rw [hab] at h ⊢; exact h
  · rw [hab] at h ⊢
    have e : (γ - t) / (x ^ 2 + (t - γ) ^ 2) - (γ + t) / (x ^ 2 + (t + γ) ^ 2) =
        (-γ - t) / (x ^ 2 + (t - -γ) ^ 2) - (-γ + t) / (x ^ 2 + (t + -γ) ^ 2) := by ring_nf
    rw [e]; exact h

/-! ### Per-zero inequalities in `w = 1/|γ|` -/

namespace E

/-- `γ² H(γ)` in `w = 1/γ`. -/
def hWE (k : ℕ) (τ : ℚ) : Expr :=
  let a := c ((k : ℚ) - 1 / 2)
  let w := Expr.var 0
  .add (dv a (.add (sq (.mul a w)) (sq (sub (.mul (c τ) w) (c 1)))))
    (dv a (.add (sq (.mul a w)) (sq (.add (.mul (c τ) w) (c 1)))))

/-- `γ² Σ_e λ_e H_e(γ)` in `w = 1/γ`. -/
def wsumE : List (Pt × ℚ) → Expr
  | [] => c 0
  | e :: l => .add (.mul (c e.2) (hWE e.1.1 e.1.2.1)) (wsumE l)

/-- `γ² (1/2)/(1/4 + (γ - T)²)` in `w = 1/γ`. -/
def rWE (T : ℚ) : Expr :=
  let w := Expr.var 0
  dv (c (1 / 2)) (.add (.mul (c (1 / 4)) (sq w)) (sq (sub (c 1) (.mul (c T) w))))

/-- `γ² (1/2)(1/(γ - T) - (γ + T)/(1/4 + (γ + T)²))` in `w = 1/γ`. -/
def bWE (T : ℚ) : Expr :=
  let w := Expr.var 0
  .mul (c (1 / 2)) (dv (.add (.add (.mul (c (1 / 4)) w) (c (2 * T))) (.mul (c (2 * T ^ 2)) w))
    (.mul (sub (c 1) (.mul (c T) w)) (.add (.mul (c (1 / 4)) (sq w)) (sq (.add (c 1) (.mul (c T) w))))))

theorem eval_hWE (k : ℕ) (hk : 1 ≤ k) (τ : ℚ) {g : ℝ} (hg : 0 < g) :
    Expr.eval (env1 g⁻¹) (hWE k τ) = g ^ 2 * Hr k τ g := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (k : ℝ) - 1 / 2 := by linarith
  simp only [hWE, Expr.eval, eval_dv, eval_sq, eval_sub, eval_c, env1, ↓reduceIte, Hr]
  push_cast
  have p1 : 0 < ((k : ℝ) - 1 / 2) ^ 2 + ((τ : ℝ) - g) ^ 2 := by positivity
  have p2 : 0 < ((k : ℝ) - 1 / 2) ^ 2 + ((τ : ℝ) + g) ^ 2 := by positivity
  field_simp

theorem eval_wsumE (l : List (Pt × ℚ)) (hk : ∀ e ∈ l, 1 ≤ e.1.1) {g : ℝ} (hg : 0 < g) :
    Expr.eval (env1 g⁻¹) (wsumE l) = g ^ 2 * wsum l g := by
  induction l with
  | nil => simp [wsumE, wsum]
  | cons e l ih =>
    have h1 := eval_hWE e.1.1 (hk e List.mem_cons_self) e.1.2.1 hg
    have h2 := ih (fun e' he' => hk e' (List.mem_cons_of_mem _ he'))
    simp only [wsumE, Expr.eval, eval_c, h1, h2, wsum, List.map_cons, List.sum_cons]
    ring

theorem eval_rWE (T : ℚ) {g : ℝ} (hg : 0 < g) :
    Expr.eval (env1 g⁻¹) (rWE T) = g ^ 2 * ((1 / 2) / (1 / 4 + (g - T) ^ 2)) := by
  simp only [rWE, Expr.eval, eval_dv, eval_sq, eval_sub, eval_c, env1, ↓reduceIte]
  push_cast
  have p1 : 0 < 1 / 4 + (g - (T : ℝ)) ^ 2 := by positivity
  field_simp

theorem eval_bWE (T : ℚ) {g : ℝ} (hg : 0 < g) (hT : (T : ℝ) < g) (hT0 : 0 ≤ (T : ℝ)) :
    Expr.eval (env1 g⁻¹) (bWE T) =
      g ^ 2 * ((1 / 2) * (1 / (g - T) - (g + T) / (1 / 4 + (g + T) ^ 2))) := by
  simp only [bWE, Expr.eval, eval_dv, eval_sq, eval_sub, eval_c, env1, ↓reduceIte]
  push_cast
  have p0 : 0 < g - T := by linarith
  have p1 : 0 < 1 / 4 + (g + (T : ℝ)) ^ 2 := by positivity
  have p2 : 0 < g * g - T * g := by nlinarith
  field_simp
  ring

end E

theorem wsum_abs (l : List (Pt × ℚ)) (γ : ℝ) : wsum l |γ| = wsum l γ := by
  simp [wsum, Hr_abs]

/-- A checked per-zero certificate for the real part: `(1/2)/(1/4 + (|γ| - T)²) ≤ Σ λ H(γ)`
for `|γ| ≥ 12`. -/
theorem perzero_re (l : List (Pt × ℚ)) (hk : ∀ e ∈ l, 1 ≤ e.1.1) (T : ℚ) (n : ℕ)
    (hc : low1 (E.sub (E.wsumE l) (E.rWE T)) 0 n 0 (1 / 12) = true) (γ : ℝ) (hγ : 12 ≤ |γ|) :
    (1 / 2) / (1 / 4 + (|γ| - T) ^ 2) ≤ wsum l γ := by
  set g := |γ|
  have hg : 0 < g := by linarith
  have h := low1_sound _ _ n 0 (1 / 12) hc g⁻¹ (by push_cast; positivity)
    (by push_cast; rw [inv_le_comm₀ hg (by norm_num)]; linarith)
  rw [E.eval_sub, E.eval_wsumE l hk hg, E.eval_rWE T hg, wsum_abs] at h
  push_cast at h
  have hg2 : 0 < g ^ 2 := by positivity
  nlinarith

/-- A checked per-zero certificate for the imaginary part. -/
theorem perzero_im (l : List (Pt × ℚ)) (hk : ∀ e ∈ l, 1 ≤ e.1.1) (T : ℚ) (hT : (T : ℝ) < 12)
    (hT0 : 0 ≤ (T : ℝ)) (n : ℕ)
    (hc : low1 (E.sub (E.wsumE l) (E.bWE T)) 0 n 0 (1 / 12) = true) (γ : ℝ) (hγ : 12 ≤ |γ|) :
    (1 / 2) * (1 / (|γ| - T) - (|γ| + T) / (1 / 4 + (|γ| + T) ^ 2)) ≤ wsum l γ := by
  set g := |γ|
  have hg : 0 < g := by linarith
  have h := low1_sound _ _ n 0 (1 / 12) hc g⁻¹ (by push_cast; positivity)
    (by push_cast; rw [inv_le_comm₀ hg (by norm_num)]; linarith)
  rw [E.eval_sub, E.eval_wsumE l hk hg, E.eval_bWE T hg (by linarith) hT0, wsum_abs] at h
  push_cast at h
  have hg2 : 0 < g ^ 2 := by positivity
  nlinarith

end Speiser
