/-
**Horizontal monotonicity of `|η|`** (Matiyasevich, Saidak, Zvengrowski, "Horizontal monotonicity of the
modulus of the zeta function, L-functions, and related functions", Acta Arith. 166 (2014) 189-200,
Theorems 1.3 and 1.4 / 3.4 for the Dirichlet eta function `η(s) = (1 - 2^{1-s}) ζ(s)`):

* Theorem 1.3: for `|t| ≥ 8`, `σ < 1/2` (at a non-zero of `ζ`), `Re η'/η < Re ζ'/ζ < Re ξ'/ξ`;
* Theorem 1.4: for `|t| ≥ 8`, `σ ↦ |η(σ + it)|` is strictly decreasing on `σ ≤ 0`, and extending this to
  `σ ≤ 1/2` is equivalent to RH. The same is proved here for `ζ` on the closed half-plane `σ ≤ 1/2`
  ( had the open one).

Route. `η'/η = ζ'/ζ + log 2 · u/(1 - u)` with `u = 2^{1-s}`; for `σ < 1` one has `|u| > 1`, so
`Re (u/(1-u)) = (Re u - |u|²)/|1-u|² < 0`. The ζ statements of `Speiser.Horizontal` then give
`Re η'/η < 0`, and `d/dσ |η|² = 2 |η|² Re η'/η`. Conversely a zero of `ζ` with `0 < β < 1/2` is a zero
of `η`, and a modulus that is `0` at `β` cannot strictly decrease to the right of `β`.

`dirichletEta` is defined as `(1 - 2^{1-s}) ζ(s)`; `hasSum_dirichletEta` checks it is the alternating
series `∑ (-1)^n/(n+1)^s` for `Re s > 1`.
-/
import Speiser.Horizontal

open Complex ComplexConjugate

noncomputable section

namespace Speiser.Eta

open Speiser Speiser.Horizontal

/-- The factor `1 - 2^{1-s}`. -/
def etaFactor (s : ℂ) : ℂ := 1 - (2 : ℂ) ^ (1 - s)

/-- The Dirichlet eta function `η(s) = (1 - 2^{1-s}) ζ(s)`. -/
def dirichletEta (s : ℂ) : ℂ := etaFactor s * riemannZeta s

/-! ### `η` is the alternating zeta series -/

theorem two_mul_cpow (k : ℕ) (s : ℂ) :
    ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s = (2 : ℂ) ^ s * ((k : ℂ) + 1) ^ s := by
  have e : ((2 * k + 1 : ℕ) + 1 : ℂ) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
  push_cast; rfl

/-- For `Re s > 1`, `η(s) = ∑_{n ≥ 0} (-1)^n / (n+1)^s`. -/
theorem hasSum_dirichletEta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) (dirichletEta s) := by
  set a : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with ha
  have hsum : Summable a := by
    have := (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
    have := (summable_nat_add_iff 1).mpr this
    simpa [ha] using this
  have hA : HasSum a (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; exact hsum.hasSum
  have hodd_eq : (fun k : ℕ => a (2 * k + 1)) = fun k => (2 : ℂ) ^ (-s) * a k := by
    funext k
    simp only [ha]
    rw [show (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 * k + 1 : ℕ) + 1 : ℂ) from rfl, two_mul_cpow,
      Complex.cpow_neg]
    field_simp
  have hO : HasSum (fun k : ℕ => a (2 * k + 1)) ((2 : ℂ) ^ (-s) * riemannZeta s) := by
    rw [hodd_eq]; exact hA.mul_left _
  have hE' : HasSum (fun k : ℕ => a (2 * k)) (∑' k : ℕ, a (2 * k)) :=
    (hsum.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))).hasSum
  have hEv : ∑' k : ℕ, a (2 * k) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    have := (hE'.even_add_odd hO).unique hA
    linear_combination this
  rw [hEv] at hE'
  set g : ℕ → ℂ := fun n => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s with hg
  have he : HasSum (fun k : ℕ => g (2 * k)) (riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s) := by
    convert hE' using 1
    funext k
    simp [hg, ha, pow_mul, div_eq_mul_inv]
  have ho : HasSum (fun k : ℕ => g (2 * k + 1)) (-((2 : ℂ) ^ (-s) * riemannZeta s)) := by
    have e : (fun k : ℕ => g (2 * k + 1)) = fun k => -a (2 * k + 1) := by
      funext k
      simp [hg, ha, pow_succ, pow_mul, div_eq_mul_inv]
    rw [e]
    exact hO.neg
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hval : riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s + -((2 : ℂ) ^ (-s) * riemannZeta s) =
      dirichletEta s := by
    unfold dirichletEta etaFactor; rw [h2]; ring
  rw [← hval]
  exact he.even_add_odd ho

/-! ### The factor `1 - 2^{1-s}` -/

theorem one_lt_norm_two_cpow {s : ℂ} (hs : s.re < 1) : 1 < ‖(2 : ℂ) ^ (1 - s)‖ := by
  have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - s)
  push_cast at this
  rw [this]
  apply Real.one_lt_rpow (by norm_num)
  simp; linarith

theorem etaFactor_ne_zero {s : ℂ} (hs : s.re < 1) : etaFactor s ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ^ (1 - s) = 1 := by unfold etaFactor at h; linear_combination -h
  have := one_lt_norm_two_cpow hs
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

theorem hasDerivAt_etaFactor (s : ℂ) :
    HasDerivAt etaFactor ((2 : ℂ) ^ (1 - s) * Complex.log 2) s := by
  have h := ((hasDerivAt_id s).const_sub 1).const_cpow (c := (2 : ℂ)) (Or.inl two_ne_zero)
  have h2 := h.const_sub 1
  simp only [id] at h2
  have e : (2 : ℂ) ^ (1 - s) * Complex.log 2 = -((2 : ℂ) ^ (1 - s) * Complex.log 2 * -1) := by ring
  rw [e]
  exact h2

theorem differentiableAt_dirichletEta {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ dirichletEta s :=
  (hasDerivAt_etaFactor s).differentiableAt.mul (differentiableAt_riemannZeta hs)

theorem dirichletEta_ne_zero {s : ℂ} (hs : s.re < 1) (hζ : riemannZeta s ≠ 0) : dirichletEta s ≠ 0 :=
  mul_ne_zero (etaFactor_ne_zero hs) hζ

/-- `η'/η = ζ'/ζ + log 2 · u/(1 - u)`, `u = 2^{1-s}`. -/
theorem logDeriv_dirichletEta {s : ℂ} (hs : s.re < 1) (hζ : riemannZeta s ≠ 0) :
    deriv dirichletEta s / dirichletEta s = deriv riemannZeta s / riemannZeta s +
      Complex.log 2 * ((2 : ℂ) ^ (1 - s) / (1 - (2 : ℂ) ^ (1 - s))) := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hd : HasDerivAt dirichletEta
      ((2 : ℂ) ^ (1 - s) * Complex.log 2 * riemannZeta s + etaFactor s * deriv riemannZeta s) s :=
    (hasDerivAt_etaFactor s).mul (differentiableAt_riemannZeta hs1).hasDerivAt
  have hF := etaFactor_ne_zero hs
  rw [hd.deriv]
  unfold dirichletEta
  have hF' : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := hF
  unfold etaFactor at hF ⊢
  field_simp
  ring

/-- `Re (u/(1 - u)) < 0` when `|u| > 1`. -/
theorem re_div_one_sub_neg {u : ℂ} (hu : 1 < ‖u‖) : (u / (1 - u)).re < 0 := by
  have hu1 : 1 - u ≠ 0 := by
    intro h; rw [show u = 1 by linear_combination -h, norm_one] at hu; exact lt_irrefl _ hu
  have hD := Complex.normSq_pos.mpr hu1
  rw [Complex.div_re]
  have hre := Complex.re_le_norm u
  have hn : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnum : u.re * (1 - u).re + u.im * (1 - u).im < 0 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  rw [← add_div]
  exact div_neg_of_neg_of_pos hnum hD

/-- `Re η'/η < Re ζ'/ζ` for `σ < 1` at a non-zero of `ζ`. -/
theorem re_logDeriv_eta_lt {s : ℂ} (hs : s.re < 1) (hζ : riemannZeta s ≠ 0) :
    (deriv dirichletEta s / dirichletEta s).re < (deriv riemannZeta s / riemannZeta s).re := by
  rw [logDeriv_dirichletEta hs hζ, Complex.add_re]
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [hlog, Complex.re_ofReal_mul]
  have h1 := re_div_one_sub_neg (one_lt_norm_two_cpow hs)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- **MSZ Theorem 1.3.** For `|t| ≥ 8`, `σ < 1/2` and `ζ(s) ≠ 0`: `Re η'/η < Re ζ'/ζ < Re ξ'/ξ`. -/
theorem re_logDeriv_chain {s : ℂ} (hσ : s.re < 1 / 2) (ht : 8 ≤ |s.im|) (hζ : riemannZeta s ≠ 0) :
    (deriv dirichletEta s / dirichletEta s).re < (deriv riemannZeta s / riemannZeta s).re ∧
      (deriv riemannZeta s / riemannZeta s).re < (logDeriv riemannXi s).re := by
  have him : s.im ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  refine ⟨re_logDeriv_eta_lt (by linarith) hζ, ?_⟩
  rw [logDeriv_riemannZeta_eq' him hζ, Complex.sub_re]
  have := re_Gf_pos s hσ.le ht
  linarith

/-! ### From the sign to monotonicity, for any function along a horizontal line -/

theorem hasDerivAt_normSq_line {f : ℂ → ℂ} (t σ : ℝ) (hf : DifferentiableAt ℂ f ((σ : ℂ) + t * I)) :
    HasDerivAt (fun σ : ℝ => ‖f ((σ : ℂ) + t * I)‖ ^ 2)
      (2 * inner ℝ (f ((σ : ℂ) + t * I)) (deriv f ((σ : ℂ) + t * I))) σ := by
  have h := (hf.hasDerivAt.comp (σ : ℂ) ((hasDerivAt_id (σ : ℂ)).add_const (t * I)))
  simp only [mul_one] at h
  exact h.comp_ofReal.norm_sq

/-- If `f` is differentiable along `σ ∈ S` (convex) at height `t`, and `f ≠ 0`, `Re f'/f < 0` on the interior of
`S`, then `|f(σ + it)|` strictly decreases on `S`. -/
theorem strictAntiOn_norm_of_re_neg {f : ℂ → ℂ} {t : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hd : ∀ σ ∈ S, DifferentiableAt ℂ f ((σ : ℂ) + t * I))
    (hneg : ∀ σ ∈ interior S, f ((σ : ℂ) + t * I) ≠ 0 ∧
      (deriv f ((σ : ℂ) + t * I) / f ((σ : ℂ) + t * I)).re < 0) :
    StrictAntiOn (fun σ : ℝ => ‖f ((σ : ℂ) + t * I)‖) S := by
  have hsq : StrictAntiOn (fun σ : ℝ => ‖f ((σ : ℂ) + t * I)‖ ^ 2) S := by
    apply strictAntiOn_of_deriv_neg hS
    · intro σ hσ
      exact (hasDerivAt_normSq_line t σ (hd σ hσ)).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [(hasDerivAt_normSq_line t σ (hd σ (interior_subset hσ))).deriv]
      obtain ⟨hf0, hre⟩ := hneg σ hσ
      rw [inner_deriv_eq (f := f) hf0]
      have := Complex.normSq_pos.mpr hf0
      nlinarith
  intro x hx y hy hxy
  have := hsq hx hy hxy
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

theorem differentiableAt_zeta_line {t σ : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ riemannZeta ((σ : ℂ) + t * I) := by
  apply differentiableAt_riemannZeta
  intro h; have := congrArg Complex.im h; simp at this; exact ht this

theorem differentiableAt_eta_line {t σ : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ dirichletEta ((σ : ℂ) + t * I) := by
  apply differentiableAt_dirichletEta
  intro h; have := congrArg Complex.im h; simp at this; exact ht this

theorem re_logDeriv_eta_neg_of {s : ℂ} (hs : s.re < 1)
    (h : riemannZeta s ≠ 0 ∧ (deriv riemannZeta s / riemannZeta s).re < 0) :
    dirichletEta s ≠ 0 ∧ (deriv dirichletEta s / dirichletEta s).re < 0 :=
  ⟨dirichletEta_ne_zero hs h.1, (re_logDeriv_eta_lt hs h.1).trans h.2⟩

/-! ### Main theorems -/

/-- **MSZ Theorem 1.4 for `η`, unconditional part.** For `|t| ≥ 8`, `σ ↦ |η(σ + it)|` is strictly decreasing on
`σ ≤ 0`. -/
theorem strictAntiOn_norm_eta_nonpos {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic 0) := by
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  refine strictAntiOn_norm_of_re_neg (convex_Iic 0) (fun σ _ => differentiableAt_eta_line ht0)
    (fun σ hσ => ?_)
  have hσ' : σ ≤ 0 := by rw [interior_Iic] at hσ; exact le_of_lt hσ
  exact re_logDeriv_eta_neg_of (by simp; linarith)
    (re_logDeriv_neg_left (by simpa using hσ') (by simpa using ht))

/-- Under RH, for `|t| ≥ 8`, `σ ↦ |ζ(σ + it)|` is strictly decreasing on the closed half-line `σ ≤ 1/2`. -/
theorem strictAntiOn_norm_zeta_Iic_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) := by
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  refine strictAntiOn_norm_of_re_neg (convex_Iic _) (fun σ _ => differentiableAt_zeta_line ht0)
    (fun σ hσ => ?_)
  rw [interior_Iic] at hσ
  exact re_logDeriv_neg_of_RH hRH (by simpa using hσ) (by simpa using ht)

/-- Under RH, for `|t| ≥ 8`, `σ ↦ |η(σ + it)|` is strictly decreasing on `σ ≤ 1/2`. -/
theorem strictAntiOn_norm_eta_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) := by
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  refine strictAntiOn_norm_of_re_neg (convex_Iic _) (fun σ _ => differentiableAt_eta_line ht0)
    (fun σ hσ => ?_)
  rw [interior_Iic] at hσ
  have hσ' : σ < 1 / 2 := hσ
  exact re_logDeriv_eta_neg_of (by simp; linarith)
    (re_logDeriv_neg_of_RH hRH (by simpa using hσ) (by simpa using ht))

/-- A function vanishing at every zero of `ζ` in `0 < σ < 1/2` whose modulus strictly decreases on
`0 < σ < 1/2` for every `|t| ≥ 8` forces RH. -/
theorem riemannHypothesis_of_strictAntiOn_strip_of_vanish {f : ℂ → ℂ}
    (hf : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 / 2 → f ρ = 0)
    (h : ∀ t : ℝ, 8 ≤ |t| → StrictAntiOn (fun σ : ℝ => ‖f ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2))) :
    RiemannHypothesis := by
  rw [Speiser.Converse.riemannHypothesis_iff_strip]
  have key : ∀ ρ : ℂ, riemannXi ρ = 0 → ¬ ρ.re < 1 / 2 := by
    intro ρ hρ hlt
    have h0 := SpeiserLean.riemannXi_zero_re_pos hρ
    have hγ := Speiser.LowZeros.twelve_lt_abs_im hρ
    have hζ := SpeiserLean.riemannZeta_eq_zero_of_riemannXi hρ h0
    have hf0 := hf ρ hζ h0 hlt
    have hmono := h ρ.im (by linarith)
    have hx : ρ.re ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨h0, hlt⟩
    have hy : (ρ.re + 1 / 2) / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have := hmono hx hy (by linarith)
    have hρeq : ((ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I = ρ := Complex.re_add_im ρ
    simp only [hρeq, hf0, norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  intro ρ hζ h0 h1
  have hξ : riemannXi ρ = 0 := by
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    rw [SpeiserLean.riemannXi_eq_completedZetaFactor h0 hρ1]
    unfold Kadiri.completedZetaFactor; rw [hζ, mul_zero]
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exact absurd hlt (key ρ hξ)
  · exact heq
  · have hξ' := Speiser.Converse.riemannXi_refl_zero hξ
    have : (1 - conj ρ).re < 1 / 2 := by simp; linarith
    exact absurd this (key _ hξ')

theorem riemannHypothesis_of_strictAntiOn_eta_strip
    (h : ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2))) :
    RiemannHypothesis :=
  riemannHypothesis_of_strictAntiOn_strip_of_vanish
    (fun ρ hζ _ _ => by unfold dirichletEta; rw [hζ, mul_zero]) h

/-- **MSZ Theorem 1.4 for `η`.** RH holds iff, for every `|t| ≥ 8`, `σ ↦ |η(σ + it)|` is strictly decreasing
on `σ ≤ 1/2`. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_eta :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) := by
  refine ⟨fun hRH t ht => strictAntiOn_norm_eta_of_RH hRH ht, fun h => ?_⟩
  exact riemannHypothesis_of_strictAntiOn_eta_strip (fun t ht =>
    (h t ht).mono (fun σ hσ => Set.mem_Iic.mpr hσ.2.le))

/-- The same with the open half-line `σ < 1/2`. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_eta_Iio :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) := by
  refine ⟨fun hRH t ht => (strictAntiOn_norm_eta_of_RH hRH ht).mono (fun σ hσ => Set.mem_Iic.mpr
    (le_of_lt hσ)), fun h => ?_⟩
  exact riemannHypothesis_of_strictAntiOn_eta_strip (fun t ht =>
    (h t ht).mono (fun σ hσ => Set.mem_Iio.mpr hσ.2))

/-- The same with the strip half `0 < σ < 1/2`. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_eta_strip :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2)) := by
  refine ⟨fun hRH t ht => (strictAntiOn_norm_eta_of_RH hRH ht).mono (fun σ hσ => Set.mem_Iic.mpr
    hσ.2.le), riemannHypothesis_of_strictAntiOn_eta_strip⟩

/-- **MSZ Theorem 1.4 for `ζ`, closed form.** RH holds iff, for every `|t| ≥ 8`, `σ ↦ |ζ(σ + it)|` is strictly
decreasing on `σ ≤ 1/2`. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_zeta_Iic :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) := by
  refine ⟨fun hRH t ht => strictAntiOn_norm_zeta_Iic_of_RH hRH ht, fun h => ?_⟩
  exact riemannHypothesis_of_strictAntiOn_strip (fun t ht =>
    (h t ht).mono (fun σ hσ => Set.mem_Iic.mpr hσ.2.le))

end Speiser.Eta
