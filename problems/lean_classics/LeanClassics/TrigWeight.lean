import Mathlib

/-!
# A positive trigonometric weight and its means (zeta-free)

For frequencies `g : ι → ℝ` and phases `φ : ι → ℝ` (finite `ι`), the weight
`w(v) = ∏ᵢ (1 − cos(gᵢ v + φᵢ)) ≥ 0` expands into `3^|ι|` exponentials `e^{i λ_σ v}` with
`λ_σ = Σ σᵢ gᵢ`, `σ ∈ {−1,0,1}^ι`, and coefficients of total absolute value `2^|ι|`. If no integer combination
`Σ ℓᵢ gᵢ` with the coefficient profile of `Profile` (every `|ℓᵢ| ≤ 1` except one `|ℓ_k| ≤ 2`, not all zero) is
smaller than `μ > 0` in absolute value, then over any interval of length `X`:

* `abs_integral_w_sub_le`: `|∫ w − X| ≤ 2^{|ι|+1}/μ`;
* `abs_integral_w_cos_add_le`: `|∫ w(v) cos(g_k v + φ_k) dv + X/2| ≤ 2^{|ι|+1}/μ`;
* `sum_le_of_forall_ge`: if `Σᵢ rᵢ cos(gᵢ v + φᵢ) ≥ −L` on the whole interval (`rᵢ ≥ 0`, `L ≥ 0`) and
  `X ≥ 16 · 2^{|ι|}/μ`, then `Σᵢ rᵢ ≤ 3L`.

The last is Kronecker's alignment in averaged form: the bound at EVERY point of the interval, weighted by `w`,
forces all the cosines to sit at their minimum at once.
-/

open Complex MeasureTheory intervalIntegral

noncomputable section

namespace LeanClassics.TrigWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every coefficient in `{−1, 0, 1}` except at most one in `{−2, …, 2}`. -/
def Profile (ℓ : ι → ℤ) : Prop := ∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1

/-- The weight `∏ᵢ (1 − cos(gᵢ v + φᵢ))`. -/
def w (g φ : ι → ℝ) (v : ℝ) : ℝ := ∏ i, (1 - Real.cos (g i * v + φ i))

lemma w_nonneg (g φ : ι → ℝ) (v : ℝ) : 0 ≤ w g φ v :=
  Finset.prod_nonneg fun i _ => by linarith [Real.cos_le_one (g i * v + φ i)]

lemma continuous_w (g φ : ι → ℝ) : Continuous (w g φ) := by
  unfold w; fun_prop

/-- The three exponents. -/
def J : Finset ℤ := {-1, 0, 1}

/-- `1 − cos θ = −e^{−iθ}/2 + 1 − e^{iθ}/2`. -/
def cf (j : ℤ) : ℂ := if j = 0 then 1 else -1 / 2

lemma one_sub_cos_eq (θ : ℝ) :
    ((1 - Real.cos θ : ℝ) : ℂ) = ∑ j ∈ J, cf j * cexp (I * j * θ) := by
  have hJ : J = {-1, 0, 1} := rfl
  rw [hJ, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have c1 : cf (-1) = -1 / 2 := rfl
  have c0 : cf 0 = 1 := rfl
  have c2 : cf 1 = -1 / 2 := rfl
  rw [c1, c0, c2, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show I * (-1 : ℂ) * θ = -(θ * I) by ring, show I * (1 : ℂ) * θ = θ * I by ring, mul_zero, zero_mul,
    Complex.exp_zero]
  ring

lemma sum_norm_cf : ∑ j ∈ J, ‖cf j‖ = 2 := by
  have hJ : J = {-1, 0, 1} := rfl
  rw [hJ, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have c1 : cf (-1) = -1 / 2 := rfl
  have c0 : cf 0 = 1 := rfl
  have c2 : cf 1 = -1 / 2 := rfl
  rw [c1, c0, c2, norm_div, norm_neg, norm_one, Complex.norm_ofNat]
  norm_num

/-- `λ_σ = Σ σᵢ gᵢ`. -/
def lam (g : ι → ℝ) (σ : ι → ℤ) : ℝ := ∑ i, (σ i : ℝ) * g i

/-- `C_σ e^{i Σ σᵢ φᵢ}`. -/
def coef (φ : ι → ℝ) (σ : ι → ℤ) : ℂ := (∏ i, cf (σ i)) * cexp (I * (lam φ σ : ℝ))

/-- The sign patterns `{−1, 0, 1}^ι`. -/
def P : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => J

lemma norm_coef (φ : ι → ℝ) (σ : ι → ℤ) : ‖coef φ σ‖ = ∏ i, ‖cf (σ i)‖ := by
  rw [coef, norm_mul, norm_prod, show I * ((lam φ σ : ℝ) : ℂ) = ((lam φ σ : ℝ) : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma sum_norm_coef (φ : ι → ℝ) : ∑ σ ∈ (P : Finset (ι → ℤ)), ‖coef φ σ‖ = 2 ^ Fintype.card ι := by
  simp_rw [norm_coef]
  rw [P, ← Finset.prod_univ_sum (fun _ : ι => J) (fun _ j => ‖cf j‖)]
  simp [sum_norm_cf]

/-- **Expansion.** `w(v) = Σ_σ C_σ e^{iΣσφ} e^{i λ_σ v}`. -/
lemma w_eq_sum (g φ : ι → ℝ) (v : ℝ) :
    ((w g φ v : ℝ) : ℂ) = ∑ σ ∈ (P : Finset (ι → ℤ)), coef φ σ * cexp (I * (lam g σ : ℝ) * v) := by
  rw [w, Complex.ofReal_prod]
  simp_rw [one_sub_cos_eq]
  rw [Finset.prod_univ_sum (fun _ : ι => J) (fun i j => cf j * cexp (I * j * (g i * v + φ i : ℝ)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, coef, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [lam]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### The basic integral -/

lemma norm_integral_cexp_le {lam' : ℝ} (h : lam' ≠ 0) (a b : ℝ) :
    ‖∫ v in a..b, cexp (I * lam' * v)‖ ≤ 2 / |lam'| := by
  have hc : I * (lam' : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast h)
  rw [integral_exp_mul_complex hc, norm_div]
  have hn : ‖I * (lam' : ℂ)‖ = |lam'| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  rw [hn]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have e : ∀ x : ℝ, ‖cexp (I * lam' * x)‖ = 1 := fun x => by
    rw [show I * (lam' : ℂ) * x = ((lam' * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc ‖cexp (I * lam' * b) - cexp (I * lam' * a)‖ ≤ ‖cexp (I * lam' * b)‖ + ‖cexp (I * lam' * a)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [e, e]; norm_num

lemma integral_cexp_zero (a b : ℝ) : ∫ v in a..b, cexp (I * ((0 : ℝ) : ℂ) * v) = ((b - a : ℝ) : ℂ) := by
  simp

/-- `‖∫ e^{iλv} − [λ = 0](b − a)‖ ≤ 2/μ` when `λ = 0` or `|λ| ≥ μ`. -/
lemma norm_integral_cexp_sub_le {μ lam' : ℝ} (hμ : 0 < μ) (h : lam' = 0 ∨ μ ≤ |lam'|) (a b : ℝ) :
    ‖(∫ v in a..b, cexp (I * lam' * v)) - (if lam' = 0 then ((b - a : ℝ) : ℂ) else 0)‖ ≤ 2 / μ := by
  rcases h with h | h
  · subst h; rw [if_pos rfl, integral_cexp_zero, sub_self, norm_zero]; positivity
  · have h0 : lam' ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; linarith
    rw [if_neg h0, sub_zero]
    exact (norm_integral_cexp_le h0 a b).trans (div_le_div_of_nonneg_left (by norm_num) hμ h)

lemma intervalIntegrable_cexp (lam' a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => cexp (I * lam' * v)) volume a b :=
  (by fun_prop : Continuous fun v : ℝ => cexp (I * lam' * v)).intervalIntegrable a b

/-- A finite sum of exponentials, against its zero-frequency part. -/
lemma norm_sum_integral_sub_le {τ : Type*} (s : Finset τ) (c : τ → ℂ) (fr : τ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hfr : ∀ t ∈ s, fr t = 0 ∨ μ ≤ |fr t|) (a b : ℝ) :
    ‖(∫ v in a..b, ∑ t ∈ s, c t * cexp (I * (fr t : ℝ) * v)) -
        ∑ t ∈ s, c t * (if fr t = 0 then ((b - a : ℝ) : ℂ) else 0)‖ ≤ (∑ t ∈ s, ‖c t‖) * (2 / μ) := by
  rw [intervalIntegral.integral_finsetSum (fun t _ => (intervalIntegrable_cexp _ a b).const_mul _),
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [intervalIntegral.integral_const_mul, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_cexp_sub_le hμ (hfr t ht) a b) (norm_nonneg _)

/-! ### The profile hypothesis -/

variable {g φ : ι → ℝ} {μ : ℝ}

/-- No profile combination is smaller than `μ`. -/
def Sep (g : ι → ℝ) (μ : ℝ) : Prop := ∀ ℓ : ι → ℤ, ℓ ≠ 0 → Profile ℓ → μ ≤ |lam g ℓ|

lemma mem_J {j : ℤ} : j ∈ J ↔ |j| ≤ 1 := by
  simp only [J, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h) <;> subst h <;> decide
  · intro h; rw [abs_le] at h; omega

lemma mem_P {σ : ι → ℤ} : σ ∈ (P : Finset (ι → ℤ)) ↔ ∀ i, |σ i| ≤ 1 := by
  simp only [P, Fintype.mem_piFinset, mem_J]

lemma sep_of_mem_P (hs : Sep g μ) {σ : ι → ℤ} (hσ : σ ∈ (P : Finset (ι → ℤ))) :
    lam g σ = 0 ∨ μ ≤ |lam g σ| := by
  by_cases h0 : σ = 0
  · left; subst h0; simp [lam]
  · right
    obtain ⟨k, -⟩ := Function.ne_iff.mp h0
    exact hs σ h0 ⟨k, (mem_P.mp hσ k).trans (by norm_num), fun i _ => mem_P.mp hσ i⟩

lemma lam_eq_zero_iff (hμ : 0 < μ) (hs : Sep g μ) {σ : ι → ℤ} (hσ : σ ∈ (P : Finset (ι → ℤ))) :
    lam g σ = 0 ↔ σ = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨k, -⟩ := Function.ne_iff.mp h0
    have := hs σ h0 ⟨k, (mem_P.mp hσ k).trans (by norm_num), fun i _ => mem_P.mp hσ i⟩
    rw [h, abs_zero] at this; linarith
  · rintro rfl; simp [lam]

lemma zero_mem_P : (0 : ι → ℤ) ∈ (P : Finset (ι → ℤ)) := mem_P.mpr fun i => by simp

lemma coef_zero (φ : ι → ℝ) : coef φ 0 = 1 := by
  simp [coef, cf, lam]

/-! ### The mean of `w` -/

/-- **`|∫ w − X| ≤ 2^{|ι|+1}/μ`.** -/
theorem abs_integral_w_sub_le (hμ : 0 < μ) (hs : Sep g μ) (a b : ℝ) :
    |(∫ v in a..b, w g φ v) - (b - a)| ≤ 2 ^ (Fintype.card ι + 1) / μ := by
  have hC : ((∫ v in a..b, w g φ v : ℝ) : ℂ) =
      ∫ v in a..b, ∑ σ ∈ (P : Finset (ι → ℤ)), coef φ σ * cexp (I * (lam g σ : ℝ) * v) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun v _ => w_eq_sum g φ v
  have hmain : ∑ σ ∈ (P : Finset (ι → ℤ)), coef φ σ * (if lam g σ = 0 then ((b - a : ℝ) : ℂ) else 0) =
      ((b - a : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single_of_mem 0 zero_mem_P]
    · rw [coef_zero, one_mul, if_pos (by simp [lam])]
    · intro σ hσ h0
      rw [if_neg (fun h => h0 ((lam_eq_zero_iff hμ hs hσ).mp h)), mul_zero]
  have h := norm_sum_integral_sub_le (P : Finset (ι → ℤ)) (coef φ) (lam g) hμ
    (fun σ hσ => sep_of_mem_P hs hσ) a b
  rw [← hC, hmain, sum_norm_coef, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [pow_succ]; ring

/-! ### The mean of `w cos θ_k` -/

/-- The two exponents of `cos`. -/
def J₂ : Finset ℤ := {-1, 1}

lemma cos_eq (θ : ℝ) : ((Real.cos θ : ℝ) : ℂ) = ∑ j ∈ J₂, (1 / 2 : ℂ) * cexp (I * j * θ) := by
  simp only [J₂]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show I * (-1 : ℂ) * θ = -(θ * I) by ring, show I * (1 : ℂ) * θ = θ * I by ring]
  ring

/-- `σ + j eₖ`. -/
def shift (k : ι) (σ : ι → ℤ) (j : ℤ) : ι → ℤ := σ + Pi.single k j

lemma lam_shift (g : ι → ℝ) (k : ι) (σ : ι → ℤ) (j : ℤ) :
    lam g (shift k σ j) = lam g σ + j * g k := by
  simp only [lam, shift, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Pi.single_apply, hik]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma profile_shift {k : ι} {σ : ι → ℤ} (hσ : σ ∈ (P : Finset (ι → ℤ))) {j : ℤ} (hj : j ∈ J₂) :
    Profile (shift k σ j) := by
  have hj1 : |j| ≤ 1 := by
    simp only [J₂, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h <;> subst h <;> decide
  refine ⟨k, ?_, fun i hik => ?_⟩
  · simp only [shift, Pi.add_apply, Pi.single_eq_same]
    have := mem_P.mp hσ k
    calc |σ k + j| ≤ |σ k| + |j| := abs_add_le _ _
      _ ≤ 2 := by linarith
  · simp only [shift, Pi.add_apply, Pi.single_apply, if_neg hik, add_zero]
    exact mem_P.mp hσ i

lemma shift_eq_zero_iff {k : ι} {σ : ι → ℤ} {j : ℤ} : shift k σ j = 0 ↔ σ = Pi.single k (-j) := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [shift, Pi.add_apply, Pi.zero_apply] at this
    by_cases hik : i = k
    · subst hik; simp only [Pi.single_eq_same] at this ⊢; omega
    · simp only [Pi.single_apply, if_neg hik] at this ⊢; omega
  · rintro rfl
    funext i
    simp only [shift, Pi.add_apply, Pi.zero_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Pi.single_apply, hik]

lemma single_mem_P (k : ι) {j : ℤ} (hj : j ∈ J₂) : (Pi.single k (-j) : ι → ℤ) ∈ (P : Finset (ι → ℤ)) := by
  refine mem_P.mpr fun i => ?_
  by_cases hik : i = k
  · subst hik
    simp only [Pi.single_eq_same, abs_neg]
    simp only [J₂, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h <;> subst h <;> decide
  · simp [Pi.single_apply, hik]

lemma coef_single (φ : ι → ℝ) (k : ι) {j : ℤ} (hj : j ∈ J₂) :
    coef φ (Pi.single k (-j)) * cexp (I * j * φ k) = -1 / 2 := by
  have hj0 : -j ≠ 0 := by
    simp only [J₂, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h <;> subst h <;> decide
  have hprod : ∏ i, cf ((Pi.single k (-j) : ι → ℤ) i) = -1 / 2 := by
    rw [Finset.prod_eq_single k]
    · simp [cf, hj0]
    · intro i _ hik; simp [Pi.single_apply, hik, cf]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hlam : lam φ (Pi.single k (-j)) = -j * φ k := by
    simp only [lam]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_apply, hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [coef, hprod, hlam, mul_assoc, ← Complex.exp_add]
  push_cast
  rw [show I * (-(j : ℂ) * φ k) + I * j * φ k = 0 by ring, Complex.exp_zero, mul_one]

/-- **`|∫ w(v) cos(g_k v + φ_k) dv + X/2| ≤ 2^{|ι|+1}/μ`.** -/
theorem abs_integral_w_cos_add_le (hμ : 0 < μ) (hs : Sep g μ) (k : ι) (a b : ℝ) :
    |(∫ v in a..b, w g φ v * Real.cos (g k * v + φ k)) + (b - a) / 2| ≤ 2 ^ (Fintype.card ι + 1) / μ := by
  set s := (P : Finset (ι → ℤ)) ×ˢ J₂
  set c : (ι → ℤ) × ℤ → ℂ := fun t => coef φ t.1 * ((1 / 2 : ℂ) * cexp (I * t.2 * φ k))
  set fr : (ι → ℤ) × ℤ → ℝ := fun t => lam g (shift k t.1 t.2)
  have hpt : ∀ v : ℝ, ((w g φ v * Real.cos (g k * v + φ k) : ℝ) : ℂ) =
      ∑ t ∈ s, c t * cexp (I * (fr t : ℝ) * v) := by
    intro v
    rw [Complex.ofReal_mul, w_eq_sum, cos_eq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [c, fr, lam_shift]
    push_cast
    rw [show coef φ σ * cexp (I * (lam g σ : ℂ) * v) * ((1 / 2 : ℂ) * cexp (I * j * (g k * v + φ k))) =
      coef φ σ * ((1 / 2 : ℂ) * cexp (I * j * φ k)) * (cexp (I * (lam g σ : ℂ) * v) *
        cexp (I * j * (g k * v))) by
        rw [show I * (j : ℂ) * (g k * v + φ k) = I * j * (g k * v) + I * j * φ k by ring,
          Complex.exp_add]; ring]
    rw [← Complex.exp_add]
    congr 2; ring
  have hC : ((∫ v in a..b, w g φ v * Real.cos (g k * v + φ k) : ℝ) : ℂ) =
      ∫ v in a..b, ∑ t ∈ s, c t * cexp (I * (fr t : ℝ) * v) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun v _ => hpt v
  have hfr : ∀ t ∈ s, fr t = 0 ∨ μ ≤ |fr t| := by
    intro t ht
    obtain ⟨hσ, hj⟩ := Finset.mem_product.mp ht
    by_cases h0 : shift k t.1 t.2 = 0
    · left; simp only [fr, h0]; simp [lam]
    · right; exact hs _ h0 (profile_shift hσ hj)
  have hmain : ∑ t ∈ s, c t * (if fr t = 0 then ((b - a : ℝ) : ℂ) else 0) = -(((b - a) / 2 : ℝ) : ℂ) := by
    have hz : ∀ t ∈ s, fr t = 0 ↔ t.1 = Pi.single k (-t.2) := by
      intro t ht
      obtain ⟨hσ, hj⟩ := Finset.mem_product.mp ht
      rw [← shift_eq_zero_iff]
      constructor
      · intro h
        by_contra h0
        have := hs _ h0 (profile_shift hσ hj)
        simp only [fr] at h
        rw [h, abs_zero] at this; linarith
      · intro h; simp only [fr, h]; simp [lam]
    rw [Finset.sum_congr rfl fun t ht => by rw [if_congr (hz t ht) rfl rfl]]
    rw [Finset.sum_product]
    rw [Finset.sum_comm]
    have hj : ∀ j ∈ J₂, ∑ σ ∈ (P : Finset (ι → ℤ)), c (σ, j) *
        (if σ = Pi.single k (-j) then ((b - a : ℝ) : ℂ) else 0) = -1 / 4 * ((b - a : ℝ) : ℂ) := by
      intro j hj
      rw [Finset.sum_eq_single_of_mem _ (single_mem_P k hj)]
      · rw [if_pos rfl]
        simp only [c]
        rw [show coef φ (Pi.single k (-j)) * ((1 / 2 : ℂ) * cexp (I * j * φ k)) =
          (1 / 2 : ℂ) * (coef φ (Pi.single k (-j)) * cexp (I * j * φ k)) by ring, coef_single φ k hj]
        ring
      · intro σ _ h; rw [if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hj]
    simp only [J₂]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; ring
  have h := norm_sum_integral_sub_le s c fr hμ hfr a b
  rw [← hC, hmain, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  have hsum : ∑ t ∈ s, ‖c t‖ = 2 ^ Fintype.card ι := by
    rw [Finset.sum_product]
    have : ∀ σ ∈ (P : Finset (ι → ℤ)), ∑ j ∈ J₂, ‖c (σ, j)‖ = ‖coef φ σ‖ := by
      intro σ _
      simp only [c, J₂]
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [norm_mul]
      have e : ∀ x : ℝ, ‖cexp (I * x)‖ = 1 := fun x => by
        rw [show I * (x : ℂ) = (x : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
      have e1 : ‖cexp (I * ((-1 : ℤ) : ℂ) * φ k)‖ = 1 := by
        rw [show I * ((-1 : ℤ) : ℂ) * (φ k : ℂ) = I * ((-φ k : ℝ) : ℂ) by push_cast; ring, e]
      have e2 : ‖cexp (I * ((1 : ℤ) : ℂ) * φ k)‖ = 1 := by
        rw [show I * ((1 : ℤ) : ℂ) * (φ k : ℂ) = I * ((φ k : ℝ) : ℂ) by push_cast; ring, e]
      rw [e1, e2, norm_div, norm_one, Complex.norm_ofNat]
      ring
    rw [Finset.sum_congr rfl this, sum_norm_coef]
  rw [hsum, pow_succ]; ring

/-! ### The weight argument -/

/-- **Averaged alignment.** If `Σᵢ rᵢ cos(gᵢ v + φᵢ) ≥ −L` at every point of `[a, a + X]`, with `rᵢ ≥ 0`,
`L ≥ 0` and `X ≥ 16 · 2^{|ι|}/μ`, then `Σᵢ rᵢ ≤ 3L`. -/
theorem sum_le_of_forall_ge (hμ : 0 < μ) (hs : Sep g μ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {L : ℝ}
    (hL : 0 ≤ L) {a X : ℝ} (hX : 16 * 2 ^ Fintype.card ι / μ ≤ X)
    (hpt : ∀ v ∈ Set.Icc a (a + X), -L ≤ ∑ i, r i * Real.cos (g i * v + φ i)) :
    ∑ i, r i ≤ 3 * L := by
  set E := 2 ^ (Fintype.card ι + 1) / μ
  have hE : E ≤ X / 8 := by
    have : E = (16 * 2 ^ Fintype.card ι / μ) / 8 := by simp only [E]; rw [pow_succ]; ring
    rw [this]; linarith
  have hE0 : 0 ≤ E := by positivity
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hab : a ≤ a + X := by linarith
  have hb : a + X - a = X := by ring
  -- the two means
  have hw := abs_integral_w_sub_le (φ := φ) hμ hs a (a + X)
  rw [hb] at hw
  have hwc : ∀ k, (∫ v in a..a + X, w g φ v * Real.cos (g k * v + φ k)) ≤ -(X / 2) + E := by
    intro k
    have h := abs_integral_w_cos_add_le (φ := φ) hμ hs k a (a + X)
    rw [hb] at h
    linarith [le_abs_self ((∫ v in a..a + X, w g φ v * Real.cos (g k * v + φ k)) + X / 2)]
  -- integrability
  have hcw : ∀ k, IntervalIntegrable (fun v => w g φ v * Real.cos (g k * v + φ k)) volume a (a + X) :=
    fun k => ((continuous_w g φ).mul (by fun_prop)).intervalIntegrable _ _
  have hI : (∫ v in a..a + X, w g φ v * ∑ i, r i * Real.cos (g i * v + φ i)) =
      ∑ i, r i * ∫ v in a..a + X, w g φ v * Real.cos (g i * v + φ i) := by
    have e : (fun v => w g φ v * ∑ i, r i * Real.cos (g i * v + φ i)) =
        fun v => ∑ i, r i * (w g φ v * Real.cos (g i * v + φ i)) := by
      funext v; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, intervalIntegral.integral_finsetSum (fun i _ => (hcw i).const_mul (r i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have hup : (∫ v in a..a + X, w g φ v * ∑ i, r i * Real.cos (g i * v + φ i)) ≤
      (∑ i, r i) * (-(X / 2) + E) := by
    rw [hI, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwc i) (hr i)
  have hlow : (∫ v in a..a + X, w g φ v * -L) ≤
      ∫ v in a..a + X, w g φ v * ∑ i, r i * Real.cos (g i * v + φ i) := by
    refine intervalIntegral.integral_mono_on hab
      (((continuous_w g φ).mul continuous_const).intervalIntegrable _ _)
      (((continuous_w g φ).mul (by fun_prop)).intervalIntegrable _ _) fun v hv => ?_
    exact mul_le_mul_of_nonneg_left (hpt v hv) (w_nonneg g φ v)
  rw [intervalIntegral.integral_mul_const] at hlow
  have hwle : (∫ v in a..a + X, w g φ v) ≤ X + E := by linarith [le_abs_self ((∫ v in a..a + X, w g φ v) - X)]
  have hr0 : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr i
  -- −L (X + E) ≤ (Σ r)(−X/2 + E)
  have h1 : -L * (X + E) ≤ (∑ i, r i) * (-(X / 2) + E) := by
    have := mul_le_mul_of_nonneg_left hwle hL
    nlinarith
  have h2 : (∑ i, r i) * (-(X / 2) + E) ≤ (∑ i, r i) * (-(3 * X / 8)) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  have h3 : L * (X + E) ≤ L * (9 * X / 8) := mul_le_mul_of_nonneg_left (by linarith) hL
  nlinarith

end LeanClassics.TrigWeight
