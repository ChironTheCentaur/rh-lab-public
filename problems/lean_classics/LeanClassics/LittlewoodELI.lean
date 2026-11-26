import LeanClassics.PiLiRate
import LeanClassics.PiLiPsiRate
import LeanClassics.ZeroReciprocal
import LeanClassics.TrigWeight
import LeanClassics.LittlewoodBigO

/-!
# Littlewood's rate is not the truth under an effective linear independence hypothesis

`ELI2`: for some `A ∈ ℕ`, `C > 0` and arbitrarily large `T`, every integer combination `Σ ℓ_γ γ` of distinct
positive zero ordinates `γ < T`, not all `ℓ_γ = 0`, with every `|ℓ_γ| ≤ 1` except one `|ℓ_γ| ≤ 2`, has
`|Σ ℓ_γ γ| ≥ C e^{−T^A}`. It follows from Lamzouri's effective LI conjecture (`eli2_of_eli`; Lamzouri,
arXiv:2311.04860, Conj. 1.1, where every `|ℓ_γ| ≤ N(T)`), and asks only for coefficients up to 2.

* `false_of_rate_ELI2`: under RH and `ELI2`, `π(n) ≤ Li(n) + (a κc(n) + b) √n/log n` for all large `n` is
  impossible, for EVERY `a, b ≥ 0` (`κc = c₀ log log log`).
* `not_psi_isBigO_rate_of_ELI2`: `ELI2 ⇒ ψ(x) − x ≠ O(√x log log log x)`; the same for `θ`
  (`not_theta_isBigO_rate_of_ELI2`); under RH also for `π(n) − Li(n)` at `√n log log log n / log n`
  (`not_primeCounting_isBigO_rate_of_ELI2`). `not_psi_isBigO_rate_of_ELI`: the same from Lamzouri's `ELI`.

Proof (refereed in littlewood-bigo-2026-10-27/REFEREE.md). Ingham–Littlewood as in `PiLiRate.false_of_rate`, but
the Dirichlet alignment at one point is replaced by an average: the Fejér-averaged explicit formula
`A(v) = Σ_{|γ|<T} m_ρ (1 − |γ|/T) e^{iγv} K̂(γ)/(1/2 + iγ)` satisfies `Re A(v) ≥ −(B + D + 2)` at EVERY far
`v`, and `Re A(v) = Σ_g r_g cos(g v + φ_g)` over the distinct `g = |γ|`, `r_g ≥ 0` (the conjugate terms pair up
because `K` is real; no multiplicity symmetry is needed). `TrigWeight.sum_le_of_forall_ge` (the weight
`Π(1 − cos(g v + φ_g))`, whose off-diagonal frequencies are exactly the `ELI2` combinations) gives
`Σ_g r_g ≤ 3(B + D + 2)`. But `Σ_g r_g ≥ (1/5) Σ_{1<γ≤T/2} m/γ ≍ (log T)²/(20π)` (`ZeroRecip.sum_mult_div_im_eq`),
while `D = O(log T)` because `ELI2` keeps `log log v = O(log T)` on the averaging window. Contradiction.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.LittlewoodELI

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham LeanClassics.PiLiSqrt LeanClassics.PiLiRate
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "𝒵" => zetaZeroConfig.carrier

/-! ### The hypotheses -/

/-- `g` is a positive ordinate `< T` of a nontrivial zero. -/
def IsOrd (T g : ℝ) : Prop := 0 < g ∧ g < T ∧ ∃ ρ : 𝒵, (ρ : ℂ).im = g

/-- **ELI₂.** For some `A ∈ ℕ`, `C > 0` and arbitrarily large `T`: for every finite set `G` of positive zero
ordinates `< T` and every `ℓ : G → ℤ`, not zero, with every `|ℓ_γ| ≤ 1` except one `|ℓ_k| ≤ 2`,
`|Σ_γ ℓ_γ γ| ≥ C e^{−T^A}`. -/
def ELI2 : Prop :=
  ∃ (A : ℕ) (C : ℝ), 0 < C ∧ ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) →
    ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) →
      C * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|

/-- **Lamzouri's effective LI** (arXiv:2311.04860, Conj. 1.1): for every `ε > 0` there is `C > 0` such that for
all `T ≥ 2`, every nonzero integer combination of distinct positive zero ordinates `≤ T` with all
`|ℓ_γ| ≤ N(T)` has `|Σ ℓ_γ γ| ≥ C e^{−T^{1+ε}}`. -/
def ELI : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ G : Finset ℝ,
    (∀ g ∈ G, 0 < g ∧ g ≤ T ∧ ∃ ρ : 𝒵, (ρ : ℂ).im = g) →
    ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∀ i, (|ℓ i| : ℝ) ≤ Zeta23.Ncount 0 T) →
      C * Real.exp (-(T ^ (1 + ε))) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|

lemma eventually_two_le_Ncount : ∀ᶠ T : ℝ in atTop, (2 : ℝ) ≤ Zeta23.Ncount 0 T := by
  have h : Tendsto (fun t : ℝ => t / (2 * π) * Real.log t / 2) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => t * Real.log t) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
    have h2 := h1.atTop_div_const (show (0:ℝ) < 4 * π by positivity)
    refine h2.congr fun t => ?_
    field_simp; ring
  filter_upwards [eventually_Ncount_ge, h.eventually_ge_atTop 2] with T h1 h2
  linarith

/-- **ELI ⇒ ELI₂**: the hypothesis used here is no stronger than Lamzouri's. -/
theorem eli2_of_eli (h : ELI) : ELI2 := by
  obtain ⟨C, hC, hE⟩ := h 1 one_pos
  refine ⟨2, C, hC, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_two_le_Ncount] with T hT hN
  intro G hG ℓ hℓ hprof
  have hpow : T ^ ((1 : ℝ) + 1) = T ^ (2 : ℕ) := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have := hE T hT G (fun g hg => ⟨(hG g hg).1, (hG g hg).2.1.le, (hG g hg).2.2⟩) ℓ hℓ fun i => by
    obtain ⟨k, hk, hi⟩ := hprof
    have : |ℓ i| ≤ 2 := by
      by_cases hik : i = k
      · rw [hik]; exact hk
      · exact (hi i hik).trans (by norm_num)
    have : (|ℓ i| : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  rwa [hpow] at this

/-! ### The coefficient `a(g) = (1 − |g|/T) K̂(g)/(1/2 + ig)` -/

/-- `a_T(g) = tri_T(g) K̂_δ(g)/(1/2 + ig)`. -/
def aa (T δ g : ℝ) : ℂ := (tri T g : ℂ) * Khat δ g / ((1 / 2 : ℂ) + I * g)

lemma tri_neg (T g : ℝ) : tri T (-g) = tri T g := by simp [tri, abs_neg]

lemma Khat_neg (δ g : ℝ) : Khat δ (-g) = (starRingEnd ℂ) (Khat δ g) := by
  rw [Khat, Khat, Zeta23.paperFT_def, Zeta23.paperFT_def, ← integral_conj]
  congr 1; ext u
  rw [map_mul, ← Complex.exp_conj]
  simp only [KC, Complex.conj_ofReal, map_mul, Complex.conj_I]
  push_cast; ring_nf

lemma aa_neg (T δ g : ℝ) : aa T δ (-g) = (starRingEnd ℂ) (aa T δ g) := by
  rw [aa, aa, tri_neg, Khat_neg, map_div₀, map_mul, Complex.conj_ofReal]
  congr 1
  simp [map_add, Complex.conj_I, map_ofNat]

/-- `Re(z e^{it}) = |z| cos(t + arg z)`. -/
lemma re_mul_exp (z : ℂ) (t : ℝ) : (z * cexp (I * t)).re = ‖z‖ * Real.cos (t + Complex.arg z) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, show (Complex.arg z : ℂ) * I + I * t = ((t + Complex.arg z : ℝ) : ℂ) * I by
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Pairing.** `Re(tri(γ) zterm(v, γ)) = |a(|γ|)| cos(|γ| v + arg a(|γ|))`. -/
lemma re_tri_zterm (T δ v γ : ℝ) :
    ((tri T γ : ℂ) * zterm δ v γ).re = ‖aa T δ |γ|‖ * Real.cos (|γ| * v + Complex.arg (aa T δ |γ|)) := by
  have e : (tri T γ : ℂ) * zterm δ v γ = aa T δ γ * cexp (I * ((γ * v : ℝ) : ℂ)) := by
    simp only [zterm, aa]; push_cast; ring
  rw [e]
  rcases le_or_gt 0 γ with h | h
  · rw [abs_of_nonneg h, re_mul_exp]
  · rw [abs_of_neg h]
    have e2 : aa T δ γ * cexp (I * ((γ * v : ℝ) : ℂ)) =
        (starRingEnd ℂ) (aa T δ (-γ) * cexp (I * ((-γ * v : ℝ) : ℂ))) := by
      rw [map_mul, ← Complex.exp_conj, aa_neg, Complex.conj_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 2; push_cast; ring
    rw [e2, Complex.conj_re, re_mul_exp]

/-- **The coefficient is large on `[1, T/2]`.** `|a_T(γ)| ≥ 1/(5γ)` for `1 ≤ γ ≤ T/2`, `δ = 1/(2T)`. -/
lemma norm_aa_ge {T γ : ℝ} (hT : 0 < T) (hγ1 : 1 ≤ γ) (hγT : γ ≤ T / 2) :
    1 / (5 * γ) ≤ ‖aa T (1 / (2 * T)) γ‖ := by
  set δ := 1 / (2 * T) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith
  have hγ0 : 0 < γ := by linarith
  -- `Re(K̂ e^{iγw}(1/2 − iγ)) ≥ γ/2` at `w = π/(2γ) − δ/2`
  set w := π / (2 * γ) - δ / 2 with hw
  have hre : γ / 2 ≤ (Khat δ γ * cexp (I * γ * w) * ((1 / 2 : ℂ) - I * γ)).re := by
    rw [re_Khat_mul hδ hδ1]
    have hb : ∀ x, K δ x * (γ / 2) ≤
        K δ x * (Real.cos (γ * (x + w)) / 2 + γ * Real.sin (γ * (x + w))) := by
      intro x
      by_cases hx : x ∈ Icc 0 δ
      · refine mul_le_mul_of_nonneg_left ?_ (K_nonneg hδ x)
        set t := γ * (x - δ / 2) with ht
        have hθ : γ * (x + w) = t + π / 2 := by
          have h2 : γ * (π / (2 * γ)) = π / 2 := by field_simp
          rw [ht, hw]; linear_combination h2
        have hta : |t| ≤ 1 / 8 := by
          rw [ht, abs_mul, abs_of_pos hγ0]
          have h1 : |x - δ / 2| ≤ δ / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          have h2 : γ * (δ / 2) ≤ 1 / 8 := by
            rw [hδdef]
            have : γ * (1 / (2 * T) / 2) = γ / (4 * T) := by field_simp; norm_num
            rw [this, div_le_iff₀ (by positivity)]; linarith
          calc γ * |x - δ / 2| ≤ γ * (δ / 2) := mul_le_mul_of_nonneg_left h1 hγ0.le
            _ ≤ 1 / 8 := h2
        rw [hθ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        have hs : Real.sin t ≤ 1 / 8 := (le_abs_self _).trans ((Real.abs_sin_le_abs (x := t)).trans hta)
        have hc : 1 - 1 / 128 ≤ Real.cos t := by
          have := Real.one_sub_sq_div_two_le_cos (x := t)
          have hsq : t ^ 2 ≤ 1 / 64 := by
            have := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) hta 2
            linarith
          linarith
        nlinarith
      · simp [K_eq_zero hδ hx]
    have hi1 : Integrable fun x => K δ x * (γ / 2) := (integrable_K hδ hδ1).mul_const _
    have hi2 : Integrable fun x => K δ x * (Real.cos (γ * (x + w)) / 2 + γ * Real.sin (γ * (x + w))) :=
      (contDiff_K.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        ((Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => K_support hδ hδ1 x
          (by simpa [KC] using hx)).mul_right)
    refine le_trans ?_ (integral_mono hi1 hi2 hb)
    rw [integral_mul_const]
    have := one_le_integral_K hδ hδ1
    nlinarith
  -- so `‖K̂‖ ‖1/2 − iγ‖ ≥ γ/2`
  have hnorm : γ / 2 ≤ ‖Khat δ γ‖ * ‖(1 / 2 : ℂ) - I * γ‖ := by
    refine hre.trans ((Complex.re_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul, norm_mul, show I * (γ : ℂ) * (w : ℂ) = ((γ * w : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs : ‖(1 / 2 : ℂ) - I * γ‖ = ‖(1 / 2 : ℂ) + I * γ‖ := by
    rw [← Complex.norm_conj ((1 / 2 : ℂ) + I * γ)]
    congr 1; simp [map_add, Complex.conj_I, map_ofNat]; ring
  have hsq : ‖(1 / 2 : ℂ) + I * γ‖ ^ 2 = 1 / 4 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  set s := ‖(1 / 2 : ℂ) + I * γ‖ with hsdef
  have hs0 : 0 < s := by
    have : 0 < s ^ 2 := by rw [hsq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; simp at this)
  have hs2 : s ^ 2 ≤ 5 / 4 * γ ^ 2 := by rw [hsq]; nlinarith
  have htri : 1 / 2 ≤ tri T γ := by
    rw [tri_eq hT (by rw [abs_of_pos hγ0]; linarith), abs_of_pos hγ0]
    have : γ / T ≤ 1 / 2 := by rw [div_le_iff₀ hT]; linarith
    linarith
  rw [aa, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _), ← hsdef]
  rw [hs] at hnorm
  -- `‖K̂‖/s ≥ (γ/2)/s² ≥ 2/(5γ)`
  have hK : γ / 2 / s ≤ ‖Khat δ γ‖ := by rw [div_le_iff₀ hs0]; exact hnorm
  have hK2 : 2 / (5 * γ) ≤ ‖Khat δ γ‖ / s := by
    rw [le_div_iff₀ hs0]
    have h1 : 2 / (5 * γ) * s ≤ γ / 2 / s := by
      rw [le_div_iff₀ hs0, mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  calc 1 / (5 * γ) = 1 / 2 * (2 / (5 * γ)) := by field_simp
    _ ≤ tri T γ * (‖Khat δ γ‖ / s) :=
        mul_le_mul htri hK2 (by positivity) (tri_nonneg _)
    _ = tri T γ * ‖Khat δ γ‖ / s := by ring

/-! ### Grouping the zeros by `|γ|` -/

lemma sum_fiber {S : Finset 𝒵} {G : Finset ℝ} (hG : G = S.image fun ρ : 𝒵 => |(ρ : ℂ).im|) (F : ℝ → ℝ) :
    ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) * F |(ρ : ℂ).im| =
      ∑ i : G, (∑ ρ ∈ S.filter (fun ρ : 𝒵 => |(ρ : ℂ).im| = i), (zeroMult (ρ : ℂ) : ℝ)) * F i := by
  rw [Finset.sum_coe_sort G (fun g => (∑ ρ ∈ S.filter (fun ρ : 𝒵 => |(ρ : ℂ).im| = g),
    (zeroMult (ρ : ℂ) : ℝ)) * F g)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := G) (g := fun ρ : 𝒵 => |(ρ : ℂ).im|)
    (fun ρ hρ => by rw [hG]; exact Finset.mem_image_of_mem _ hρ)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [(Finset.mem_filter.mp hρ).2]

/-- The window sum `Σ_{1<γ≤T/2}` as a sum over the window finset. -/
lemma W_eq_sum_filter (g : ℂ → ℝ) {T : ℝ} (S : Finset 𝒵) (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) :
    LeanClassics.RvM.W g 1 (T / 2) =
      ∑ ρ ∈ S.filter (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2), g ρ := by
  set S' := S.filter (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2)
  have hset : (Zeta23.zerosIn_finite 1 (T / 2)).toFinset = S'.map (Function.Embedding.subtype _) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Zeta23.zerosIn, Set.mem_ofPred_eq, Finset.mem_map,
      Function.Embedding.coe_subtype, S', Finset.mem_filter]
    constructor
    · rintro ⟨hz, h1, h2⟩
      refine ⟨⟨z, hz⟩, ⟨(hS _).mpr ?_, h1, h2⟩, rfl⟩
      rw [abs_lt]; constructor <;> simp <;> linarith
    · rintro ⟨ρ, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨ρ.2, h1, h2⟩
  rw [LeanClassics.RvM.W, hset, Finset.sum_map]
  rfl

/-- `|γ|` of a zero is a positive ordinate. -/
lemma isOrd_abs {T : ℝ} (ρ : 𝒵) (hρ : |(ρ : ℂ).im| < T) : IsOrd T |(ρ : ℂ).im| := by
  have h0 := LeanClassics.VonKoch.im_ne_zero ρ
  refine ⟨abs_pos.mpr h0, hρ, ?_⟩
  rcases le_or_gt 0 (ρ : ℂ).im with h | h
  · exact ⟨ρ, (abs_of_nonneg h).symm⟩
  · have hz : IsNontrivialZero ((starRingEnd ℂ) (ρ : ℂ)) := by
      have h2 : IsNontrivialZero (ρ : ℂ) := ρ.2
      refine ⟨by rw [_root_.riemannZeta_conj, h2.1, map_zero], by simpa using h2.2.1, by simpa using h2.2.2⟩
    exact ⟨⟨_, hz⟩, by simp [abs_of_neg h]⟩

/-! ### The closing inequality -/

lemma eventually_quad (c K₁ K₀ : ℝ) :
    ∀ᶠ u : ℝ in atTop, K₁ * u + K₀ < (u - c) ^ 2 / (20 * π) := by
  filter_upwards [eventually_ge_atTop (c + 20 * π * (|K₁| + |K₀| + |c * K₁| + 1) + 1)] with u hu
  have hπ := Real.pi_pos
  set M := |K₁| + |K₀| + |c * K₁| + 1
  have hM : 0 < M := by positivity
  have h1 : 1 ≤ u - c := by nlinarith [mul_pos hπ hM]
  have h2 : 20 * π * M ≤ u - c := by linarith
  have h3 : (u - c) * M ≤ (u - c) ^ 2 / (20 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ u - c)]
  have h4 : K₁ * u + K₀ < (u - c) * M := by
    have e : K₁ * u = K₁ * (u - c) + c * K₁ := by ring
    have h5 : K₁ * (u - c) ≤ |K₁| * (u - c) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h6 : (u - c) * M = |K₁| * (u - c) + |K₀| * (u - c) + |c * K₁| * (u - c) + (u - c) := by ring
    have h7 : |K₀| ≤ |K₀| * (u - c) := le_mul_of_one_le_right (abs_nonneg _) h1
    have h8 : |c * K₁| ≤ |c * K₁| * (u - c) := le_mul_of_one_le_right (abs_nonneg _) h1
    linarith [le_abs_self K₀, le_abs_self (c * K₁)]
  linarith

/-- `log Y ≤ T^{A+3}` for the averaging window. -/
lemma log_window_le {T Λ Z CE : ℝ} {A n : ℕ} (hT : 1 ≤ T) (hΛ : 1 ≤ Λ) (hZ : 0 ≤ Z) (hCE : 0 < CE)
    (hn : (n : ℝ) ≤ T ^ 2 * Z) (hTK : Λ + Z + 6 + 1 / CE + 1 ≤ T) :
    Real.log (Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1)) ≤ T ^ (A + 3) := by
  have hT0 : 0 < T := by linarith
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hTA : 1 ≤ T ^ A := one_le_pow₀ hT
  have hΛT : 0 < Λ * T ^ 2 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hΛT.ne' (by positivity), Real.log_pow, Real.log_exp]
  have l1 : Real.log (Λ * T ^ 2) ≤ Λ * T ^ 2 := by
    have := Real.log_le_sub_one_of_pos hΛT; linarith
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have l3 : Real.log (1 / CE + 1) ≤ 1 / CE + 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / CE + 1 by positivity); linarith
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hn4 : ((n + 4 : ℕ) : ℝ) * Real.log 2 ≤ T ^ 2 * Z + 4 := by
    push_cast; nlinarith
  have hK : Λ * T ^ 2 + (T ^ 2 * Z + 4) + T ^ A + (1 / CE + 1) ≤ (Λ + Z + 6 + 1 / CE + 1) * T ^ (A + 2) := by
    have hA2 : T ^ 2 ≤ T ^ (A + 2) := pow_le_pow_right₀ hT (by omega)
    have hA2' : T ^ A ≤ T ^ (A + 2) := pow_le_pow_right₀ hT (by omega)
    have h1 : (1 : ℝ) ≤ T ^ (A + 2) := one_le_pow₀ hT
    have hc : 0 ≤ 1 / CE := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hA2 (by linarith : (0:ℝ) ≤ Λ), mul_le_mul_of_nonneg_left hA2 hZ,
      mul_le_mul_of_nonneg_left h1 hc]
  have hK2 : (Λ + Z + 6 + 1 / CE + 1) * T ^ (A + 2) ≤ T ^ (A + 3) := by
    have e : T ^ (A + 3) = T * T ^ (A + 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hTK (by positivity)
  linarith

/-! ### The contradiction -/

set_option maxHeartbeats 8000000 in
/-- **The core, for a general rate `κ`.** Under RH and the `ELI2` property at exponent `A`, `π(n) ≤ Li(n) +
κ(n) √n/log n` for all large `n` is impossible, for every monotone `κ ≥ 0` that grows slowly at the averaging
height: `M + 6 e^{1/2} κ(exp(exp(T^{A+4}))) < (log T − log 4π)²/(20π)` for all large `T`, for every `M`. -/
theorem false_of_rate_gen (hRH : RiemannHypothesis) {A : ℕ} {CE : ℝ} (hCE : 0 < CE)
    (hfreq : ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) →
      ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) →
        CE * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|)
    {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n)
    (hsmall : ∀ M : ℝ, ∀ᶠ T : ℝ in atTop,
      M + 6 * Real.exp (1 / 2) * κ (Real.exp (Real.exp (T ^ (A + 4)))) < (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π)) :
    False := by
  obtain ⟨B, V₂, hB0, hV₂, hlow⟩ := exists_re_Zf_ge hRH hκ0 hκm hπ
  obtain ⟨C, hC0, hK⟩ := PiLiKernel.norm_Khat_mul_le
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  obtain ⟨e, he_def⟩ : ∃ z : ℝ, z = Real.exp (1 / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact Real.exp_pos _
  have hL₁ : 0 < L₁ := by unfold L₁; positivity
  have hZ₂ : 0 ≤ Z₂ := tsum_nonneg fun _ => by positivity
  obtain ⟨x₁, hx₁def⟩ : ∃ z : ℝ, z = 2 * C * Z₂ + 32 * Cd * L₁ * e + 64 * Cd * L₁ * C := ⟨_, rfl⟩
  have hx₁0 : 0 ≤ x₁ := by rw [hx₁def]; positivity
  obtain ⟨Λ, hΛdef⟩ : ∃ z : ℝ, z = 12 * x₁ + e * π * (32 * Cd + 40) + |V₂| + 5 := ⟨_, rfl⟩
  have hΛ5 : 5 ≤ Λ := by
    rw [hΛdef]
    have h1 := abs_nonneg V₂
    have h2 : 0 ≤ e * π * (32 * Cd + 40) := by positivity
    linarith
  obtain ⟨A₀, C₁, T₀, hrecip⟩ := LeanClassics.ZeroRecip.sum_mult_div_im_eq
  set f : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im with hfdef
  set W₁ := LeanClassics.RvM.W f 0 1
  -- the constants of the closing inequality
  set K₀ := 3 * B + 6 + (|A₀| + |C₁| + |W₁|) / 5
  have hfin := hsmall K₀
  obtain ⟨T, hTE, hT4, hTT₀, hTK, hTq⟩ := (hfreq.and_eventually ((eventually_ge_atTop (4 : ℝ)).and
    ((eventually_ge_atTop (2 * T₀)).and ((eventually_ge_atTop (Λ + Z₂ + 6 + 1 / CE + 1)).and hfin)))).exists
  have hT : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  set δ := 1 / (2 * T) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one (by positivity)]; linarith
  have hKδ := hK δ hδ hδ1
  have hCδ : C / δ = 2 * C * T := by rw [hδdef]; field_simp
  have hBδ : Bδ δ ≤ 2 * C * T * Z₂ := by have := PiLiKernel.Bδ_le hKδ hδ hδ1; rwa [hCδ] at this
  obtain ⟨F, hFdef⟩ : ∃ z : ℝ, z = 32 * Cd * L₁ * (e + 2 * C * T) := ⟨_, rfl⟩
  have hΦ : ∀ v : ℝ, ‖Φ δ v‖ ≤ F := fun v => by
    have h := PiLiKernel.integral_norm_fRL_le hC0 hCd hG hKδ hδ hδ1
    rw [hCδ] at h
    rw [hFdef, he_def]
    exact (norm_Φ_le v).trans h
  have hΦc : Continuous fun v : ℝ => Φ δ v :=
    continuous_const.mul (Zeta23.Taper.continuous_paperFT_ofReal (integrable_fRL hCd hG hδ hδ1))
  obtain ⟨Xs, hXsdef⟩ : ∃ z : ℝ, z = 2 * C * T * Z₂ + F := ⟨_, rfl⟩
  have hXle : Bδ δ + F ≤ Xs := by rw [hXsdef]; linarith
  have hXs0 : 0 ≤ Xs := by rw [hXsdef, hFdef]; positivity
  have hXx : Xs ≤ x₁ * T := by
    have h1 : 32 * Cd * L₁ * e ≤ 32 * Cd * L₁ * e * T := le_mul_of_one_le_right (by positivity) hT1
    rw [hXsdef, hFdef, hx₁def]; nlinarith
  -- the zeros with `|γ| < T` and their distinct `|γ|`
  obtain ⟨S, hS⟩ := exists_window_finset T
  set G : Finset ℝ := S.image fun ρ : 𝒵 => |(ρ : ℂ).im| with hGdef
  have hGord : ∀ g ∈ G, IsOrd T g := by
    intro g hg
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hg
    exact isOrd_abs ρ ((hS ρ).mp hρ)
  set μ := CE * Real.exp (-(T ^ A)) with hμdef
  have hμ : 0 < μ := by positivity
  have hsep : TrigWeight.Sep (fun i : G => (i : ℝ)) μ := hTE G hGord
  set n := Fintype.card G
  have hn : (n : ℝ) ≤ T ^ 2 * Z₂ := by
    have h1 : n ≤ S.card := by
      simp only [n, Fintype.card_coe]; exact Finset.card_image_le
    exact (Nat.cast_le.mpr h1).trans (card_le_sq S hS)
  -- the averaging window `[Y, 2Y]`
  set Y := Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) with hYdef
  have hT2' : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have hΛT : Λ * T ^ 2 ≤ Y := by
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 4) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp (T ^ A) := Real.one_le_exp (by positivity)
    have h3 : (1 : ℝ) ≤ 1 / CE + 1 := by linarith [show (0 : ℝ) ≤ 1 / CE by positivity]
    have h4 : (1 : ℝ) ≤ 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) := by
      have := mul_le_mul h1 h2 zero_le_one (by positivity)
      have := mul_le_mul this h3 zero_le_one (by positivity)
      linarith
    have hΛT0 : 0 ≤ Λ * T ^ 2 := by positivity
    calc Λ * T ^ 2 = Λ * T ^ 2 * 1 := (mul_one _).symm
      _ ≤ Λ * T ^ 2 * (2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1)) := mul_le_mul_of_nonneg_left h4 hΛT0
      _ = Y := by rw [hYdef]; ring
  have hY20 : 20 ≤ Y := by nlinarith
  have hYμ : 16 * 2 ^ n / μ ≤ Y := by
    rw [hμdef, div_le_iff₀ hμ]
    have e1 : Y * (CE * Real.exp (-(T ^ A))) =
        Λ * T ^ 2 * 16 * 2 ^ n * (1 + CE) := by
      rw [hYdef, pow_add]
      have : Real.exp (T ^ A) * Real.exp (-(T ^ A)) = 1 := by rw [← Real.exp_add]; simp
      have hc : (1 / CE + 1) * CE = 1 + CE := by field_simp
      linear_combination (Λ * T ^ 2 * 2 ^ n * 16 * (1 / CE + 1) * CE) * this + (Λ * T ^ 2 * 2 ^ n * 16) * hc
    rw [e1]
    have h1 : (1 : ℝ) ≤ Λ * T ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 16 * 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have hlogY : Real.log Y ≤ T ^ (A + 3) :=
    log_window_le hT1 (by linarith) hZ₂ hCE hn hTK
  -- `4Y + 1 ≤ exp(T^{A+4})`
  have h4Y : 4 * Y + 1 ≤ Real.exp (T ^ (A + 4)) := by
    have h1 : Real.log (4 * Y + 1) ≤ Real.log 5 + Real.log Y := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have h5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)
      have h' : Real.log 5 = 2 * Real.log (Real.sqrt 5) := by
        rw [← Real.log_rpow (by positivity), Real.rpow_two, Real.sq_sqrt (by norm_num)]
      have hs : Real.log (Real.sqrt 5) ≤ Real.sqrt 5 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hs5 : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hTA3 : (2 : ℝ) ≤ T ^ (A + 3) := by
      calc (2 : ℝ) ≤ T := hT2
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ (A + 3) := pow_le_pow_right₀ hT1 (by omega)
    have h2 : Real.log (4 * Y + 1) ≤ T ^ (A + 4) := by
      have e : T ^ (A + 4) = T * T ^ (A + 3) := by ring
      rw [e]; nlinarith
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 4 * Y + 1)]
    exact Real.exp_le_exp.mpr h2
  obtain ⟨D, hDdef⟩ : ∃ z : ℝ, z = 2 * e * κ (Real.exp (Real.exp (T ^ (A + 4)))) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; have := hκ0 (Real.exp (Real.exp (T ^ (A + 4)))); positivity
  have hκD : ∀ v w : ℝ, v ≤ 2 * Y → V₂ ≤ w → w ≤ 2 * v →
      2 * Real.exp (1 / 2) * κ (Real.exp (w + 1)) ≤ D := by
    intro v w hv _ hw
    have h1 : κ (Real.exp (w + 1)) ≤ κ (Real.exp (Real.exp (T ^ (A + 4)))) :=
      hκm (Real.exp_le_exp.mpr (by linarith))
    rw [hDdef, ← he_def]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the pointwise lower bound on `[Y, 2Y]`
  have hΛmul := lambda_mul hx₁0 (by positivity : (0:ℝ) ≤ e * π * (32 * Cd + 40)) hT2' hΛdef
  set r : G → ℝ := fun i =>
    (∑ ρ ∈ S.filter (fun ρ : 𝒵 => |(ρ : ℂ).im| = i), (zeroMult (ρ : ℂ) : ℝ)) * ‖aa T δ i‖ with hrdef
  set φ : G → ℝ := fun i => Complex.arg (aa T δ i)
  have hr : ∀ i, 0 ≤ r i := fun i =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (norm_nonneg _)
  have hpt : ∀ v ∈ Set.Icc Y (Y + Y), -(B + D + 2) ≤ ∑ i, r i * Real.cos ((i : ℝ) * v + φ i) := by
    intro v hv
    have hvY : Y ≤ v := hv.1
    have hv2Y : v ≤ 2 * Y := by linarith [hv.2]
    have hfar : 12 * x₁ * T ^ 2 + V₂ + 1 ≤ v := by
      have h2 : V₂ ≤ |V₂| * T ^ 2 :=
        (le_abs_self V₂).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      linarith [hΛmul.2]
    obtain ⟨hY1, hY2, ht1, ht2⟩ := tail_arith hx₁0 hXs0 hT2 hV₂ hXx hfar
    have htails := tails_le hT2 hXs0 hY1 hY2 ht1 ht2
    have hvπ : π ≤ v := by linarith [Real.pi_le_four]
    have hbig : e * π * (32 * Cd + 40) * T ^ 2 ≤ v := by linarith [hΛmul.1]
    have hΓ : ‖∫ y, (W T y : ℂ) * Φ δ (v + y)‖ ≤ 1 := by
      have h := norm_integral_W_Φ_le hCd hG hδ hδ1 hT1 hvπ
      rw [← he_def] at h
      exact h.trans (gamma_le hCd hT2 he hbig)
    have hlow' : ∀ w, V₂ ≤ w → w ≤ 2 * v → -(B + D) + (Φ δ w).re ≤ (Zf δ w).re := by
      intro w hw1 hw2
      have h := hlow δ w hδ hδ1 hw1
      have := hκD v w hv2Y hw1 hw2
      linarith
    have hav := re_integral_ge_rate hT hδ hδ1 (by linarith) hΦ hΦc hXle hlow' (v₁ := v)
    have hΓre : -1 ≤ (∫ y, (W T y : ℂ) * Φ δ (v + y)).re := by
      have := Complex.abs_re_le_norm (∫ y, (W T y : ℂ) * Φ δ (v + y))
      have := neg_abs_le (∫ y, (W T y : ℂ) * Φ δ (v + y)).re
      linarith
    -- the average is the finite sum, regrouped by `|γ|`
    have hsum : (∫ y, (W T y : ℂ) * Zf δ (v + y)).re = ∑ i, r i * Real.cos ((i : ℝ) * v + φ i) := by
      rw [integral_W_Z hT hδ hδ1, tsum_eq_sum (s := S) (fun ρ hρ => by
        rw [tri_eq_zero hT (not_lt.mp ((hS ρ).not.mp hρ))]; simp), Complex.re_sum]
      have e1 : ∀ ρ ∈ S, ((zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) * zterm δ v (ρ : ℂ).im).re =
          (zeroMult (ρ : ℂ) : ℝ) * (fun g : ℝ => ‖aa T δ g‖ * Real.cos (g * v + Complex.arg (aa T δ g)))
            |(ρ : ℂ).im| := by
        intro ρ _
        rw [mul_assoc, show (zeroMult (ρ : ℂ) : ℂ) = ((zeroMult (ρ : ℂ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, re_tri_zterm]
      rw [Finset.sum_congr rfl e1]
      refine (sum_fiber hGdef (fun g : ℝ => ‖aa T δ g‖ * Real.cos (g * v + Complex.arg (aa T δ g)))).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [r, φ]; ring
    rw [← hsum]
    linarith
  -- the weight bound
  have hupper := TrigWeight.sum_le_of_forall_ge (φ := φ) hμ hsep hr (by linarith) hYμ hpt
  -- the main term
  have hlower : (1 / 5) * LeanClassics.RvM.W f 1 (T / 2) ≤ ∑ i, r i := by
    have e1 : ∑ i, r i = ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) * (fun g : ℝ => ‖aa T δ g‖) |(ρ : ℂ).im| := by
      exact (sum_fiber hGdef (fun g : ℝ => ‖aa T δ g‖)).symm
    rw [e1, W_eq_sum_filter f S hS, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2) S)
      fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hρ
    have hγ0 : 0 < (ρ : ℂ).im := by linarith
    simp only
    rw [abs_of_pos hγ0]
    have ha := norm_aa_ge hT h1.le h2
    have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
    have hfρ : f ρ = (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im := rfl
    rw [hfρ]
    calc 1 / 5 * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im) = (zeroMult (ρ : ℂ) : ℝ) * (1 / (5 * (ρ : ℂ).im)) := by
          field_simp
      _ ≤ (zeroMult (ρ : ℂ) : ℝ) * ‖aa T δ (ρ : ℂ).im‖ := mul_le_mul_of_nonneg_left ha hm
  -- `W(1, T/2) ≥ log²(T/(4π))/(4π) + A₀ − |C₁| − W₁`
  have hW : Real.log (T / 2 / (2 * π)) ^ 2 / (4 * π) + A₀ - |C₁| - W₁ ≤ LeanClassics.RvM.W f 1 (T / 2) := by
    have hadd := LeanClassics.RvM.W_add f (zero_le_one) (show (1 : ℝ) ≤ T / 2 by linarith)
    have hr := hrecip (T / 2) (by linarith)
    rw [LeanClassics.ZeroRecip.finsum_eq_W] at hr
    have hlog : C₁ * Real.log (T / 2) / (T / 2) ≤ |C₁| := by
      have hT2p : 0 < T / 2 := by linarith
      have hl0 : 0 ≤ Real.log (T / 2) := Real.log_nonneg (by linarith)
      have hl : Real.log (T / 2) ≤ T / 2 := by
        have := Real.log_le_sub_one_of_pos hT2p; linarith
      have : Real.log (T / 2) / (T / 2) ≤ 1 := by rw [div_le_one hT2p]; exact hl
      calc C₁ * Real.log (T / 2) / (T / 2) = C₁ * (Real.log (T / 2) / (T / 2)) := by ring
        _ ≤ |C₁| * (Real.log (T / 2) / (T / 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |C₁| := mul_one _
    have hfeq : (fun ρ : ℂ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) = f := rfl
    rw [hfeq] at hr
    have := (abs_le.mp hr).1
    linarith
  -- (log T − log 4π)² / (20π) ≤ K₀ + 3D contradicts the choice of `T`
  have hlogsplit : Real.log (T / 2 / (2 * π)) = Real.log T - Real.log (4 * π) := by
    rw [show T / 2 / (2 * π) = T / (4 * π) by ring, Real.log_div (by linarith) (by positivity)]
  rw [hlogsplit] at hW
  have hfinal : (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π) ≤ K₀ + 3 * D := by
    have h1 : (1 / 5) * ((Real.log T - Real.log (4 * π)) ^ 2 / (4 * π) + A₀ - |C₁| - W₁) ≤
        3 * (B + D + 2) := by
      have := mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 1 / 5)
      linarith
    have e2 : (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π) =
        (1 / 5) * ((Real.log T - Real.log (4 * π)) ^ 2 / (4 * π)) := by field_simp; ring
    simp only [K₀]
    rw [e2]
    nlinarith [le_abs_self A₀, neg_abs_le A₀, le_abs_self W₁, neg_abs_le W₁, abs_nonneg C₁]
  have h3D : 3 * D = 6 * Real.exp (1 / 2) * κ (Real.exp (Real.exp (T ^ (A + 4)))) := by
    rw [hDdef, he_def]; ring
  linarith [hTq]

/-- **Under RH and `ELI2`, `π(n) ≤ Li(n) + (a κc(n) + b) √n/log n` for all large `n` is impossible**, for every
`a, b ≥ 0`. -/
theorem false_of_rate_ELI2 (hRH : RiemannHypothesis) (hE : ELI2) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤
      Li n + (a₀ * κc n + b₀) * √(n : ℝ) / Real.log n) : False := by
  obtain ⟨A, CE, hCE, hfreq⟩ := hE
  refine false_of_rate_gen hRH hCE hfreq (κ := fun x => a₀ * κc x + b₀)
    (fun x => by have := κc_nonneg x; positivity)
    (fun x y h => by simp only; linarith [mul_le_mul_of_nonneg_left (κc_mono h) ha₀]) hπ fun M => ?_
  -- `κc(exp(exp u)) = c₀ log u`, and `u = T^{A+4}` has `log u = (A + 4) log T`
  have hq := (Real.tendsto_log_atTop).eventually
    (eventually_quad (Real.log (4 * π)) (6 * Real.exp (1 / 2) * a₀ * c₀ * ((A : ℝ) + 4))
      (M + 6 * Real.exp (1 / 2) * b₀))
  filter_upwards [hq, eventually_ge_atTop (100 : ℝ)] with T hT h100
  have hT1 : 1 ≤ T := by linarith
  have hu : Real.log 100 ≤ Real.exp (T ^ (A + 4)) := by
    have h1 : Real.log 100 ≤ 100 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : (100 : ℝ) ≤ T ^ (A + 4) := by
      calc (100 : ℝ) ≤ T := h100
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ (A + 4) := pow_le_pow_right₀ hT1 (by omega)
    have h3 := Real.add_one_le_exp (T ^ (A + 4))
    linarith
  rw [κc_exp hu, Real.log_exp, Real.log_pow]
  push_cast
  nlinarith [hT]

/-! ### Glue: `ψ`, `θ` and `π − Li` -/

lemma κc_eq_lll {t : ℝ} (ht : 100 ≤ t) : κc t = c₀ * LittlewoodBigO.lll t := by
  unfold κc LittlewoodBigO.lll; rw [max_eq_left ht]

/-- Under RH and `ELI2`, `θ(t) − t ≤ a √t log log log t` for all large `t` is impossible. -/
theorem false_of_theta_le (hRH : RiemannHypothesis) (hE : ELI2) {a : ℝ} (ha : 0 ≤ a)
    (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ a * √t * LittlewoodBigO.lll t) : False := by
  have hθ' : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ (a / c₀ * κc t + 0) * √t := by
    filter_upwards [hθ, eventually_ge_atTop (100 : ℝ)] with t h ht
    rw [κc_eq_lll ht]
    have e : (a / c₀ * (c₀ * LittlewoodBigO.lll t) + 0) * √t = a * √t * LittlewoodBigO.lll t := by
      simp only [add_zero]; field_simp [c₀_pos.ne']
    rw [e]; exact h
  have hπ := PiLiPsiRate.theta_le_rate_transfer (div_nonneg ha c₀_pos.le) le_rfl hθ'
  refine false_of_rate_ELI2 hRH hE (a₀ := 5 * (a / c₀)) (b₀ := 1) (mul_nonneg (by norm_num) (div_nonneg ha c₀_pos.le)) zero_le_one ?_
  filter_upwards [hπ] with n h
  have e : 5 * (a / c₀) * κc n + 1 = 5 * (a / c₀ * κc n + 0) + 1 := by ring
  rw [e]; exact h

/-- **`ELI2 ⇒ θ(x) − x ≠ O(√x log log log x)`** (unconditionally: the RH-false case is `LittlewoodBigO`). -/
theorem not_theta_isBigO_rate_of_ELI2 (hE : ELI2) :
    ¬(fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => √x * LittlewoodBigO.lll x := by
  intro h
  by_cases hRH : RiemannHypothesis
  · obtain ⟨C, hC0, hC⟩ := h.exists_pos
    refine false_of_theta_le hRH hE hC0.le ?_
    filter_upwards [hC.bound, LittlewoodBigO.tendsto_lll.eventually_ge_atTop 0] with t h1 hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl)] at h1
    rw [mul_assoc]
    exact (le_abs_self _).trans h1
  · exact LittlewoodBigO.not_theta_isBigO_rate_of_not_RH hRH h

/-- **`ELI2 ⇒ ψ(x) − x ≠ O(√x log log log x)`.** -/
theorem not_psi_isBigO_rate_of_ELI2 (hE : ELI2) :
    ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * LittlewoodBigO.lll x := by
  intro h
  by_cases hRH : RiemannHypothesis
  · obtain ⟨C, hC0, hC⟩ := h.exists_pos
    refine false_of_theta_le hRH hE hC0.le ?_
    filter_upwards [hC.bound, LittlewoodBigO.tendsto_lll.eventually_ge_atTop 0] with t h1 hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl)] at h1
    rw [mul_assoc]
    have := Chebyshev.theta_le_psi t
    linarith [le_abs_self (Chebyshev.psi t - t)]
  · exact LittlewoodBigO.not_psi_isBigO_rate_of_not_RH hRH h

/-- **Under RH, `ELI2 ⇒ π(n) − Li(n) ≠ O(√n log log log n / log n)`** (Littlewood's rate for `π − Li`). -/
theorem not_primeCounting_isBigO_rate_of_ELI2 (hRH : RiemannHypothesis) (hE : ELI2) :
    ¬(fun n : ℕ => (Nat.primeCounting n : ℝ) - Li n) =O[atTop]
      fun n : ℕ => √(n : ℝ) * LittlewoodBigO.lll n / Real.log n := by
  intro h
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  refine false_of_rate_ELI2 hRH hE (a₀ := C / c₀) (b₀ := 0) (div_nonneg hC0.le c₀_pos.le) le_rfl ?_
  have hl : ∀ᶠ n : ℕ in atTop, 0 ≤ LittlewoodBigO.lll n :=
    tendsto_natCast_atTop_atTop.eventually (LittlewoodBigO.tendsto_lll.eventually_ge_atTop 0)
  filter_upwards [hC.bound, hl, eventually_ge_atTop 100] with n h1 hl hn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl) hlog.le)] at h1
  rw [κc_eq_lll hn']
  have e : (C / c₀ * (c₀ * LittlewoodBigO.lll n) + 0) * √(n : ℝ) / Real.log n =
      C * (√(n : ℝ) * LittlewoodBigO.lll n / Real.log n) := by
    simp only [add_zero]; field_simp [c₀_pos.ne']
  rw [e]
  linarith [le_abs_self ((Nat.primeCounting n : ℝ) - Li n)]

/-- Lamzouri's `ELI` form: `ELI ⇒ ψ(x) − x ≠ O(√x log log log x)`. -/
theorem not_psi_isBigO_rate_of_ELI (hE : ELI) :
    ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * LittlewoodBigO.lll x :=
  not_psi_isBigO_rate_of_ELI2 (eli2_of_eli hE)

end LeanClassics.LittlewoodELI
