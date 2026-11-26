/-
**ψ(x, χ) on every zero-free half-plane (rung 1, effective Siegel–Walfisz from Liu).**

For a primitive character χ mod q > 1 with L(s, χ) ≠ 0 on Re s > b (1/2 ≤ b ≤ 1),

    ‖ψ(x, χ)‖ ≤ C · x^b (log x)²   for every x ≥ 16,     ψ(x, χ) := ∑_{n ≤ x} Λ(n) χ(n).

Classically this is the explicit-formula argument of Davenport, *Multiplicative Number Theory*, ch. 19–20,
with b in place of 1/2 (the chapter numbers are recalled, not re-read). Here it is `PsiSharpB` (Ingham's sharp
ψ at b) run on zeta23's explicit formula for L(s, χ) (`Zeta23.ThmE.EF_lit_chi_L`), with three changes:

* the prime side. The test function k(u) = e^{u/2} s(2u) (1 − s((u − a)/η)) vanishes for u ≤ 0, so the
  conj χ leg k(−log n) of the χ explicit formula is 0, and the χ leg is ∑ Λ(n) χ(n) Q(log n): the prime sum
  is ψ(x, χ) up to the n in (x, x e^η], which are counted crudely (Λ(n) ≤ log n). No main term, no pole.
* the zero side. Zeros of L(s, χ) are not symmetric under γ ↦ −γ and may lie near the real axis, so each zero
  gets the weight 4 W (‖k‖₁ + ‖k′‖₁^{1−θ}‖k″‖₁^θ)/(1 + |Im ρ|)^{1+θ} (zeroth-order decay for |Im ρ| < 1,
  interpolated decay above), and ∑ m_ρ/(1 + |Im ρ|)^{1+θ} ≤ 112 A₀/θ² is summed over unit windows of Im ρ with
  zeta23's two-sided local count for L(s, χ) (`localCountChi`). W = e^{(b − 1/2)(a + η)} comes from
  1 − b ≤ Re ρ ≤ b: the upper bound is the hypothesis, the lower one the reflection ρ ↦ 1 − ρ̄ that zeta23's
  zero configuration of L(s, χ) carries (functional equation χ ↔ χ̄).
* the Γ-term is the κ-shifted digamma bracket plus log(q/π), bounded by (C_d + 2|log(q/π)|) log(2 + |r|).

The constant is still an `∃` (it depends on χ through zeta23's local-count constant and log q); rung 2 makes it
uniform in q and names it. The Liu instance (`psiChi_le_of_liu`) takes `SiegelExplicit.LiuDirichletHalfPlane`,
the statement replayed from Liu's Lean files.
-/
import LeanClassics.PsiSharpB
import LeanClassics.SiegelExplicit
import Zeta23.ThmE.MainChi

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.VonKochSharp

noncomputable section

namespace LeanClassics.SiegelWalfiszB

/-- ψ(x, χ) = ∑_{0 < n ≤ x} Λ(n) χ(n). -/
def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)

/-! ### Pointwise decay of h = paperFT k off the real line -/

section decay

variable {a η : ℝ} (hη : 0 < η)
include hη

lemma integrable_k : Integrable (k a η) :=
  (contDiff_k (a := a) (η := η)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_k hη)

/-- Zeroth order: ‖h(z)‖ ≤ e^{|Im z|(a + η)} ‖k‖₁. -/
lemma norm_h_le_zero (z : ℂ) :
    ‖Zeta23.paperFT (k a η) z‖ ≤ Real.exp (|z.im| * (a + η)) * ∫ u, ‖k a η u‖ :=
  Zeta23.norm_paperFT_le (integrable_k hη) (k_supp hη) z

omit hη in
lemma one_add_rpow_le_four {t θ : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 + t) ^ (1 + θ) ≤ 4 := by
  calc (1 + t) ^ (1 + θ) ≤ 2 ^ (1 + θ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 4 := by norm_num

/-- The per-zero bound: if |Im γ_ρ| ≤ b − 1/2 then
‖h(γ_ρ)‖ ≤ 4 W (‖k‖₁ + ‖k′‖₁^{1−θ} ‖k″‖₁^θ)/(1 + |Im ρ|)^{1+θ}, W = e^{(b − 1/2)(a + η)}. -/
lemma norm_h_gamma_le {b θ : ℝ} (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ρ : ℂ)
    (hρ : |(Zeta23.gammaOf ρ).im| ≤ b - 1 / 2) :
    ‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ ≤
      4 * Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
        + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ)
        / (1 + |ρ.im|) ^ (1 + θ) := by
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  set W := Real.exp ((b - 1 / 2) * (a + η))
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hW0 : 0 < W := Real.exp_pos _
  have hWle : Real.exp (|(Zeta23.gammaOf ρ).im| * (a + η)) ≤ W :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (by linarith))
  have hpos : 0 < (1 + |ρ.im|) ^ (1 + θ) := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hpos]
  rcases lt_or_ge |ρ.im| 1 with hr | hr
  · have h1 := (norm_h_le_zero (a := a) hη (Zeta23.gammaOf ρ)).trans
      (mul_le_mul_of_nonneg_right hWle hA)
    have h2 := one_add_rpow_le_four (abs_nonneg ρ.im) hr.le hθ0.le hθ1
    have h0 := norm_nonneg (Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ))
    calc ‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ * (1 + |ρ.im|) ^ (1 + θ)
        ≤ (W * A) * 4 := mul_le_mul h1 h2 hpos.le (by positivity)
      _ ≤ 4 * W * (A + B) := by nlinarith
  · have hr0 : 0 < |ρ.im| := by linarith
    have h1 := LeanClassics.PsiSharpB.norm_h_le_interp_c (a := a) hη hθ0.le hθ1 (Zeta23.gammaOf ρ) hr0
      (Zeta23.WeilEF.abs_im_le_norm_gammaOf ρ)
    have h1' : ‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ * |ρ.im| ^ (1 + θ) ≤ W * B := by
      rw [← le_div_iff₀ (Real.rpow_pos_of_pos hr0 _)]
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWle hB)
        (by positivity))
    have h2 : (1 + |ρ.im|) ^ (1 + θ) ≤ 4 * |ρ.im| ^ (1 + θ) := by
      calc (1 + |ρ.im|) ^ (1 + θ) ≤ (2 * |ρ.im|) ^ (1 + θ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = 2 ^ (1 + θ) * |ρ.im| ^ (1 + θ) := Real.mul_rpow (by norm_num) hr0.le
        _ ≤ 4 * |ρ.im| ^ (1 + θ) := by
            gcongr
            calc (2 : ℝ) ^ (1 + θ) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 4 := by norm_num
    have h0 := norm_nonneg (Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ))
    calc ‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ * (1 + |ρ.im|) ^ (1 + θ)
        ≤ ‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ * (4 * |ρ.im| ^ (1 + θ)) :=
          mul_le_mul_of_nonneg_left h2 h0
      _ = 4 * (‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ * |ρ.im| ^ (1 + θ)) := by ring
      _ ≤ 4 * (W * B) := by linarith
      _ ≤ 4 * W * (A + B) := by nlinarith

end decay

/-! ### ∑ m_ρ/(1 + |Im ρ|)^{1+θ} ≤ 112 A₀/θ² from a two-sided local count -/

section count

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith

/-- φ_θ(m) = log(m + 3)/(1 + m)^{1+θ}. -/
def phi (θ : ℝ) (m : ℕ) : ℝ := Real.log ((m : ℝ) + 3) / (1 + (m : ℝ)) ^ (1 + θ)

lemma phi_nonneg (θ : ℝ) (m : ℕ) : 0 ≤ phi θ m :=
  div_nonneg (Real.log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])) (by positivity)

lemma phi_le (θ : ℝ) (hθ0 : 0 < θ) (m : ℕ) :
    phi θ m ≤ (if m = 0 then Real.log 3 else 0) + 1 * Real.log ((m : ℝ) + 3) / (m : ℝ) ^ (1 + θ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [phi, if_pos, Nat.cast_zero]
    simp
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.rpow_nonneg le_rfl _)
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hl : 0 ≤ Real.log ((m : ℝ) + 3) := Real.log_nonneg (by linarith)
    rw [if_neg (by omega), zero_add, one_mul, phi]
    exact div_le_div_of_nonneg_left hl (Real.rpow_pos_of_pos hm0 _)
      (Real.rpow_le_rpow hm0.le (by linarith) (by linarith))

lemma summable_phi {θ : ℝ} (hθ0 : 0 < θ) : Summable (phi θ) := by
  have hs1 := LeanClassics.RvM.summable_log_div_rpow (a := 1 + θ) (by linarith) 1 zero_le_one
  have hs0 : Summable (fun m : ℕ => if m = 0 then Real.log 3 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by
      rw [Finset.mem_singleton] at hm; rw [if_neg hm])
  exact Summable.of_nonneg_of_le (phi_nonneg θ) (phi_le θ hθ0) (hs0.add hs1)

lemma tsum_phi_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : ∑' m, phi θ m ≤ 14 / θ ^ 2 := by
  have hs1 := LeanClassics.RvM.summable_log_div_rpow (a := 1 + θ) (by linarith) 1 zero_le_one
  have hs0 : Summable (fun m : ℕ => if m = 0 then Real.log 3 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by
      rw [Finset.mem_singleton] at hm; rw [if_neg hm])
  have h := (summable_phi hθ0).tsum_le_tsum (phi_le θ hθ0) (hs0.add hs1)
  rw [Summable.tsum_add hs0 hs1, tsum_ite_eq] at h
  have hg := tsum_g_le zero_le_one hθ0 hθ1
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ21 : θ ^ 2 ≤ 1 := by nlinarith
  have h3 : Real.log 3 ≤ 2 / θ ^ 2 := by
    have : 2 ≤ 2 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; nlinarith
    linarith [log_three_le_two]
  have e : (14 : ℝ) / θ ^ 2 = 2 / θ ^ 2 + 12 * 1 / θ ^ 2 := by ring
  linarith

/-- A finite sum over ℤ of φ(|n|) is at most twice the sum over ℕ (each |n| has ≤ 2 preimages). -/
lemma sum_int_natAbs_le (T : Finset ℤ) {φ : ℕ → ℝ} (hφ : ∀ m, 0 ≤ φ m) (hs : Summable φ) :
    ∑ n ∈ T, φ n.natAbs ≤ 2 * ∑' m, φ m := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) (t := T.image Int.natAbs)
    (fun n hn => Finset.mem_image_of_mem _ hn)]
  have hfib : ∀ m ∈ T.image Int.natAbs, ∑ n ∈ T with n.natAbs = m, φ n.natAbs ≤ 2 * φ m := by
    intro m _
    have hc : (T.filter fun n => n.natAbs = m).card ≤ 2 := by
      have hsub : T.filter (fun n => n.natAbs = m) ⊆ {(m : ℤ), -(m : ℤ)} := by
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases Int.natAbs_eq n with h | h
        · left; rw [h, hn.2]
        · right; rw [h, hn.2]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ n ∈ T with n.natAbs = m, φ n.natAbs = ∑ n ∈ T with n.natAbs = m, φ m :=
          Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
      _ = (T.filter fun n => n.natAbs = m).card * φ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * φ m := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hφ m)
  calc ∑ m ∈ T.image Int.natAbs, ∑ n ∈ T with n.natAbs = m, φ n.natAbs
      ≤ ∑ m ∈ T.image Int.natAbs, 2 * φ m := Finset.sum_le_sum hfib
    _ = 2 * ∑ m ∈ T.image Int.natAbs, φ m := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' m, φ m := by
        gcongr; exact hs.sum_le_tsum _ fun m _ => hφ m

/-- If n < y ≤ n + 1 (n ∈ ℤ) then 1/(1 + |y|)^{1+θ} ≤ 4/(1 + |n|)^{1+θ}. -/
lemma inv_one_add_abs_le {y : ℝ} {n : ℤ} (h1 : (n : ℝ) < y) (h2 : y ≤ (n : ℝ) + 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / (1 + |y|) ^ (1 + θ) ≤ 4 / (1 + |(n : ℝ)|) ^ (1 + θ) := by
  have hy0 : 0 < 1 + |y| := by positivity
  have hn0 : 0 < 1 + |(n : ℝ)| := by positivity
  have hge : 1 + |(n : ℝ)| ≤ 2 * (1 + |y|) := by
    rcases le_or_gt 0 (n : ℝ) with hn | hn
    · rw [abs_of_nonneg hn, abs_of_pos (by linarith)]; linarith
    · have hn' : (n : ℝ) ≤ -1 := by
        have h0 : n < 0 := by exact_mod_cast hn
        have : n ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_neg hn]
      have : -y ≤ |y| := neg_le_abs y
      linarith
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hy0 _) (Real.rpow_pos_of_pos hn0 _), one_mul]
  calc (1 + |(n : ℝ)|) ^ (1 + θ) ≤ (2 * (1 + |y|)) ^ (1 + θ) :=
        Real.rpow_le_rpow hn0.le hge (by linarith)
    _ = 2 ^ (1 + θ) * (1 + |y|) ^ (1 + θ) := Real.mul_rpow (by norm_num) hy0.le
    _ ≤ 4 * (1 + |y|) ^ (1 + θ) := by
        gcongr
        calc (2 : ℝ) ^ (1 + θ) ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num

/-- **Finite sums of m_ρ/(1 + |Im ρ|)^{1+θ} over any zero configuration with a two-sided local count are
≤ 112 A₀/θ².** (Template: `Zeta23.WeilEF.zero_sum_inv_sq_gen`.) -/
theorem sum_mult_div_le (Z : Zeta23.ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (s : Finset Z.carrier) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ) ≤ 112 * A₀ / θ ^ 2 := by
  classical
  have hLC := Zeta23.Tail.LocalCount.ofWindowCount Z hA₀ hloc
  set κ : Z.carrier → ℤ := fun ρ => Zeta23.WeilEF.key (ρ : ℂ).im with hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hfiber : ∀ n ∈ s.image κ,
      ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
        ≤ 4 * A₀ * phi θ n.natAbs := by
    intro n _
    have hwin := hLC.window n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
      simp only [Finset.mem_filter] at hρ
      rw [← hρ.2]; exact ⟨Zeta23.WeilEF.key_lt _, Zeta23.WeilEF.le_key_add_one _⟩)
    have hpt : ∀ ρ ∈ s.filter (fun ρ => κ ρ = n),
        (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
          ≤ (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * (Z.mult ρ : ℝ) := by
      intro ρ hρ
      simp only [Finset.mem_filter] at hρ
      have h1 : (n : ℝ) < (ρ : ℂ).im := by rw [← hρ.2]; exact Zeta23.WeilEF.key_lt _
      have h2 : (ρ : ℂ).im ≤ (n : ℝ) + 1 := by rw [← hρ.2]; exact Zeta23.WeilEF.le_key_add_one _
      have hinv := inv_one_add_abs_le h1 h2 hθ0.le hθ1
      have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
      calc (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
          = (Z.mult (ρ : ℂ) : ℝ) * (1 / (1 + |(ρ : ℂ).im|) ^ (1 + θ)) := by ring
        _ ≤ (Z.mult (ρ : ℂ) : ℝ) * (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) :=
            mul_le_mul_of_nonneg_left hinv hm
        _ = (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * (Z.mult ρ : ℝ) := by ring
    have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    calc ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
        ≤ ∑ ρ ∈ s with κ ρ = n, (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * (Z.mult ρ : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * ∑ ρ ∈ s with κ ρ = n, (Z.mult ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * (A₀ * Real.log (|(n : ℝ)| + 3)) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = 4 * A₀ * phi θ n.natAbs := by rw [phi, habs]; ring
  have hA0 : 0 ≤ A₀ := by linarith
  calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n,
        (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
      ≤ ∑ n ∈ s.image κ, 4 * A₀ * phi θ n.natAbs := Finset.sum_le_sum hfiber
    _ = 4 * A₀ * ∑ n ∈ s.image κ, phi θ n.natAbs := by rw [Finset.mul_sum]
    _ ≤ 4 * A₀ * (2 * (14 / θ ^ 2)) := by
        gcongr
        exact (sum_int_natAbs_le _ (phi_nonneg θ) (summable_phi hθ0)).trans
          (by gcongr; exact tsum_phi_le hθ0 hθ1)
    _ = 112 * A₀ / θ ^ 2 := by ring

end count

/-! ### The zero sum on a zero configuration inside 1 − b ≤ Re ρ ≤ b -/

lemma abs_im_gammaOf_le_of_mem (Z : Zeta23.ZeroConfig) {b : ℝ}
    (hre : ∀ ρ ∈ Z.carrier, ρ.re ≤ b) {ρ : ℂ} (hρ : ρ ∈ Z.carrier) :
    |(Zeta23.gammaOf ρ).im| ≤ b - 1 / 2 := by
  have hup := hre ρ hρ
  have hlo := hre _ (Z.reflect_mem ρ hρ)
  have e : (Zeta23.reflect ρ).re = 1 - ρ.re := by simp [Zeta23.reflect]
  rw [e] at hlo
  rw [Zeta23.WeilEF.gammaOf_im, abs_le]
  constructor <;> linarith

theorem zero_sum_bound (Z : Zeta23.ZeroConfig) {b A₀ : ℝ} (hre : ∀ ρ ∈ Z.carrier, ρ.re ≤ b)
    (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    {θ a η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ ≤
      (4 * Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
        + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ))
        * (112 * A₀ / θ ^ 2) := by
  set V := 4 * Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
        + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) with hV
  have hV0 : 0 ≤ V := by
    have hA : 0 ≤ ∫ u, ‖k a η u‖ := integral_nonneg fun _ => norm_nonneg _
    have hB : 0 ≤ (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ :=
      mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
        (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    positivity
  set f : Z.carrier → ℝ := fun ρ =>
    ‖(Z.mult ρ : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ with hf
  have hpt : ∀ ρ : Z.carrier, f ρ ≤ V * ((Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)) := by
    intro ρ
    simp only [hf, norm_mul, Complex.norm_natCast]
    have h := norm_h_gamma_le (a := a) (b := b) hη ha hθ0 hθ1 (ρ : ℂ)
      (abs_im_gammaOf_le_of_mem Z hre ρ.2)
    have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
    calc (Z.mult (ρ : ℂ) : ℝ) * ‖Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖
        ≤ (Z.mult (ρ : ℂ) : ℝ) * (V / (1 + |(ρ : ℂ).im|) ^ (1 + θ)) :=
          mul_le_mul_of_nonneg_left h hm
      _ = V * ((Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)) := by ring
  have hfin : ∀ s : Finset Z.carrier, ∑ ρ ∈ s, f ρ ≤ V * (112 * A₀ / θ ^ 2) := by
    intro s
    calc ∑ ρ ∈ s, f ρ ≤ ∑ ρ ∈ s, V * ((Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)) :=
          Finset.sum_le_sum fun ρ _ => hpt ρ
      _ = V * ∑ ρ ∈ s, (Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ) := by rw [Finset.mul_sum]
      _ ≤ V * (112 * A₀ / θ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_mult_div_le Z hA₀ hloc hθ0 hθ1 s) hV0
  have hf0 : ∀ ρ, 0 ≤ f ρ := fun _ => norm_nonneg _
  have hsum : Summable f := summable_of_sum_le hf0 hfin
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le hfin)

/-! ### The Γ-term -/

/-- Any bracket g with |g(r)| ≤ C_d log(2 + |r|) gives the Γ-integral bound of `gamma_term_bound'`. -/
lemma gamma_term_bound_gen {g : ℝ → ℝ} {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hG : ∀ r, |g r| ≤ Cd * Real.log (2 + |r|)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {a η : ℝ}
    (hη : 0 < η) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (g r : ℂ)‖ ≤
      64 * Cd / θ ^ 2 * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  set δ := θ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + δ))) :=
    integrable_one_add_norm (by simp; linarith)
  have hI : ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + δ)) = 2 / δ := integral_one_add_abs_rpow hδ0
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hpt : ∀ r : ℝ, ‖Zeta23.paperFT (k a η) r * (g r : ℂ)‖ ≤
      (4 * Cd * (2 / δ) * (A + B)) * (1 + ‖r‖) ^ (-(1 + δ)) := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := norm_h_le_decay (a := a) hη hθ0.le hθ1 r
    have h2 := (hG r).trans (mul_le_mul_of_nonneg_left (log_le_rpow_one_add hδ0 hδ1 r) hCd)
    have hp : 0 < 1 + |r| := by positivity
    have e : (1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ) = (1 + |r|) ^ (-(1 + δ)) := by
      rw [← Real.rpow_sub hp]; congr 1; rw [hδ]; ring
    calc ‖Zeta23.paperFT (k a η) r‖ * |g r|
        ≤ (4 * (A + B) / (1 + |r|) ^ (1 + θ)) * (Cd * (2 / δ * (1 + |r|) ^ δ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * Cd * (2 / δ) * (A + B)) * ((1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ)) := by ring
      _ = _ := by rw [e]
  have hnorm := norm_integral_le_of_norm_le (hint.const_mul (4 * Cd * (2 / δ) * (A + B)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, hI] at hnorm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [norm_mul]
  have e : 4 * Cd * (2 / δ) * (A + B) * (2 / δ) = 64 * Cd / θ ^ 2 * (A + B) := by
    rw [hδ]; field_simp; ring
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ r : ℝ, Zeta23.paperFT (k a η) r * (g r : ℂ)‖
      ≤ 1 * (4 * Cd * (2 / δ) * (A + B) * (2 / δ)) :=
        mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
    _ = 64 * Cd / θ ^ 2 * (A + B) := by rw [one_mul, e]

/-- The χ bracket Re ψ(1/4 + κ/2 + ir/2) + log(q/π), κ ∈ {0, 1}, grows like log(2 + |r|). -/
lemma chiBracket_bound (q κ : ℕ) (hκ : κ ≤ 1) : ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ r : ℝ,
    |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / Real.pi)|
      ≤ Cd * Real.log (2 + |r|) := by
  obtain ⟨Cd, hC, h⟩ := Zeta23.WeilEF.digamma_growth_strip
  set L := |Real.log (q / Real.pi)|
  refine ⟨Cd + 2 * L, by positivity, fun r => ?_⟩
  have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hre : (1 / 4 + (κ : ℂ) / 2 + I * r / 2).re = 1 / 4 + (κ : ℝ) / 2 := by simp
  have him : (1 / 4 + (κ : ℂ) / 2 + I * r / 2).im = r / 2 := by simp
  have hs := h (1 / 4 + (κ : ℂ) / 2 + I * r / 2)
    (by rw [hre]; linarith [(κ.cast_nonneg : (0 : ℝ) ≤ κ)]) (by rw [hre]; linarith)
  rw [him] at hs
  have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hl1 : Real.log (2 + |r / 2|) ≤ Real.log (2 + |r|) :=
    Real.log_le_log (by positivity) (by rw [abs_div, abs_two]; linarith [abs_nonneg r])
  have hl2 : 1 / 2 ≤ Real.log (2 + |r|) := by
    have h2 : Real.log 2 ≤ Real.log (2 + |r|) := Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg r])
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 ≤ L := abs_nonneg _
  have hre' := Complex.abs_re_le_norm (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2))
  calc |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / Real.pi)|
      ≤ |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re| + L := abs_add_le _ _
    _ ≤ Cd * Real.log (2 + |r|) + 2 * L * Real.log (2 + |r|) := by
        have : Cd * Real.log (2 + |r / 2|) ≤ Cd * Real.log (2 + |r|) :=
          mul_le_mul_of_nonneg_left hl1 hC.le
        nlinarith
    _ = (Cd + 2 * L) * Real.log (2 + |r|) := by ring

/-! ### The χ prime sum -/

section prime

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- S_χ(a, η) = ∑ Λ(n) Q(log n) χ(n). -/
def primeSumChi (a η : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * Q a η (Real.log n) : ℝ) : ℂ) * χ (n : ZMod q)

lemma prime_term_chi (a η : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    (((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ)) : ℂ)
        * (c n * k a η (Real.log n) + (starRingEnd ℂ) (c n) * k a η (-Real.log n))
      = ((ArithmeticFunction.vonMangoldt n * Q a η (Real.log n) : ℝ) : ℂ) * c n := by
  by_cases h : ArithmeticFunction.vonMangoldt n = 0
  · simp [h]
  have hn := two_le_of_vonMangoldt_ne_zero h
  have hlog := half_le_log hn
  have hk1 : k a η (Real.log n) = ((Real.sqrt n * Q a η (Real.log n) : ℝ) : ℂ) := by
    simp only [k, F, E_log (by omega : 1 ≤ n), P_eq_one hlog, mul_one]
  have hk2 : k a η (-Real.log n) = 0 := by
    simp only [k, F, P_eq_zero (by linarith : -Real.log n ≤ 0), mul_zero, zero_mul,
      Complex.ofReal_zero]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rw [hk1, hk2, mul_zero, add_zero]
  have e : ArithmeticFunction.vonMangoldt n / Real.sqrt n * (Real.sqrt n * Q a η (Real.log n))
      = ArithmeticFunction.vonMangoldt n * Q a η (Real.log n) := by field_simp
  rw [← e]
  push_cast
  ring

/-- The χ explicit formula with this test function: ∑_ρ m_ρ h(γ_ρ) = −S_χ + Γ_χ. -/
lemma ef_identity_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {a η : ℝ} (hη : 0 < η) :
    ∑' ρ : (Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim)).carrier,
        ((Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim)).mult ρ : ℂ)
          * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)
      = - primeSumChi χ a η
        + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r
          * (((Complex.digamma (1 / 4 + ((Zeta23.ThmE.parity χ : ℕ) : ℂ) / 2 + I * r / 2)).re
            + Real.log (q / Real.pi) : ℝ) : ℂ) := by
  have h := (Zeta23.ThmE.EF_lit_chi_L hq hprim (k a η) (contDiff_k (a := a) (η := η))
    (hasCompactSupport_k hη)).2
  rw [h, Zeta23.ThmE.literatureRHSchi]
  congr 2
  unfold primeSumChi
  congr 1
  funext n
  exact prime_term_chi a η (Zeta23.ThmE.coeff χ) n

end prime

/-! ### ψ(x, χ) against the prime sum -/

section compare

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- ‖S_χ(log x, η) − ψ(x, χ)‖ ≤ (y − x + 1) log y with y = e^{log x + η}: only n ∈ (x, y] differ. -/
lemma primeSumChi_sub_psiChi {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    ‖primeSumChi χ (Real.log x) η - psiChi χ x‖
      ≤ (Real.exp (Real.log x + η) - x + 1) * (Real.log x + η) := by
  set y := Real.exp (Real.log x + η) with hy
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ y := by
    rw [hy, Real.exp_add, Real.exp_log hx0]
    nlinarith [Real.one_le_exp hη.le]
  have hy0 : 0 < y := Real.exp_pos _
  set N := ⌊y⌋₊ with hN
  set f : ℕ → ℂ := fun n =>
    ((ArithmeticFunction.vonMangoldt n * Q (Real.log x) η (Real.log n) : ℝ) : ℂ) * χ (n : ZMod q)
    with hf
  have hfin : ∀ n ∉ Finset.Ioc 0 N, f n = 0 := by
    intro n hn
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      simp [hf, this]
    · have hlt : y < n := by
        have := Nat.lt_floor_add_one y
        have h' : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
        linarith
      simp [hf, Q_eq_zero_of_large hη hlt.le]
  have hS : primeSumChi χ (Real.log x) η = ∑ n ∈ Finset.Ioc 0 N, f n := tsum_eq_sum hfin
  have hfl : ⌊x⌋₊ ≤ N := Nat.floor_le_floor hxy
  rw [hS, ← Finset.sum_Ioc_consecutive f (Nat.zero_le ⌊x⌋₊) hfl]
  have hlow : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n = psiChi χ x := by
    unfold psiChi
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hx0.le)
    have hQ : Q (Real.log x) η (Real.log n) = 1 :=
      Q_eq_one hη (Real.log_le_log (by linarith) hnx)
    simp [hf, hQ]
  rw [hlow, add_sub_cancel_left]
  have hpt : ∀ n ∈ Finset.Ioc ⌊x⌋₊ N, ‖f n‖ ≤ Real.log x + η := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : 1 ≤ n := by omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hy0.le)
    have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hlog : Real.log n ≤ Real.log x + η := by
      rw [← Real.log_exp (Real.log x + η)]; exact Real.log_le_log (by linarith) hny
    have hQ0 := Q_nonneg (a := Real.log x) (η := η) (Real.log n)
    have hQ1 := Q_le_one (a := Real.log x) (η := η) (Real.log n)
    have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hΛ0, abs_of_nonneg hQ0]
    calc ArithmeticFunction.vonMangoldt n * Q (Real.log x) η (Real.log n) * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 * 1 := by gcongr
      _ ≤ Real.log x + η := by linarith
  have hcard : ((Finset.Ioc ⌊x⌋₊ N).card : ℝ) ≤ y - x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfl]
    have h1 := Nat.floor_le hy0.le
    have h2 := Nat.lt_floor_add_one x
    rw [← hN] at h1
    linarith
  have hl0 : 0 ≤ Real.log x + η := by linarith [Real.log_nonneg hx]
  calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ N, f n‖ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ N, (Real.log x + η) := Finset.sum_le_sum hpt
    _ = ((Finset.Ioc ⌊x⌋₊ N).card : ℝ) * (Real.log x + η) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (y - x + 1) * (Real.log x + η) := mul_le_mul_of_nonneg_right hcard hl0

end compare

/-! ### Assembly -/

lemma parity_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) : Zeta23.ThmE.parity χ ≤ 1 := by
  unfold Zeta23.ThmE.parity; split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
/-- **ψ(x, χ) on every zero-free half-plane.** If χ is primitive mod q > 1 and L(s, χ) ≠ 0 on Re s > b,
1/2 ≤ b ≤ 1, then ‖ψ(x, χ)‖ ≤ C x^b (log x)² for every x ≥ 16. -/
theorem psiChi_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1)
    (hz : ∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) :
    ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ b * Real.log x ^ 2) := by
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.ThmE.localCountChi hq hprim
  set Z := Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim) with hZ
  have hloc' : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
    intro t; rw [hZ, Zeta23.ThmE.LZeros_N]; exact hloc t
  have hre : ∀ ρ ∈ Z.carrier, ρ.re ≤ b := fun ρ hρ =>
    not_lt.mp fun h => hz ρ h hρ.1
  obtain ⟨Cd, hCd, hG⟩ := chiBracket_bound q (Zeta23.ThmE.parity χ) (parity_le_one χ)
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  set D := 64 * Cd + 448 * A₀ with hD
  have hD0 : 0 ≤ D := by positivity
  set K := 168 * D * c ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + 6, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set s := x ^ ((1 : ℝ) / 2) with hs
  set η := x ^ (-(1 : ℝ) / 2) with hηd
  set ℓ := Real.log x with hℓ
  set t := x ^ (b - 1 / 2) with ht
  have hst : s * t = x ^ b := by rw [hs, ht, ← Real.rpow_add hx0]; congr 1; ring
  rw [← hst]
  have hss : s * s = x := by rw [hs, ← Real.rpow_add hx0]; norm_num
  have hsη : s * η = 1 := by rw [hs, hηd, ← Real.rpow_add hx0]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow hx1 (by norm_num)
  have ht1 : 1 ≤ t := Real.one_le_rpow hx1 (by linarith)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hx0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hℓ32 := three_halves_le_log hx
  rw [← hℓ] at hℓ32
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  set θ := 1 / ℓ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hℓpos]; linarith
  have hDθ : D / θ ^ 2 = D * ℓ ^ 2 := by rw [hθ]; field_simp
  have hηθ : η ^ (-θ) ≤ 2 := by
    have e : η ^ (-θ) = Real.exp (1 / 2) := by
      rw [hηd, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, ← hℓ, hθ]
      congr 1; field_simp
    rw [e]; exact exp_half_le_two
  have hsexp : Real.exp (ℓ / 2) = s := by rw [hs, Real.rpow_def_of_pos hx0]; congr 1; ring
  have htexp : Real.exp ((b - 1 / 2) * ℓ) = t := by
    rw [ht, Real.rpow_def_of_pos hx0, ← hℓ]; congr 1; ring
  have hxη : x * η = s := by rw [← hss]; linear_combination s * hsη
  have hE := exp_half_le_two
  have hℓ2 : 0 ≤ ℓ ^ 2 := by positivity
  have hWup : Real.exp ((b - 1 / 2) * (ℓ + η)) ≤ 2 * t := by
    rw [mul_add, Real.exp_add, htexp]
    have : Real.exp ((b - 1 / 2) * η) ≤ 2 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans hE
    nlinarith [Real.exp_pos ((b - 1 / 2) * η)]
  have hW1 : 1 ≤ Real.exp ((b - 1 / 2) * (ℓ + η)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  -- the norms of k
  set A := ∫ u, ‖k ℓ η u‖ with hAd
  set B := (∫ u, ‖deriv (k ℓ η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k ℓ η)) u‖) ^ θ with hBd
  set W := Real.exp ((b - 1 / 2) * (ℓ + η)) with hWd
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hAB : A + B ≤ 84 * c ^ 2 * s := by
    have hIA := I0_le (a := ℓ) hη0 hℓ0
    have hIB := B_le hθ0 hθ1 hc1 hc hη0 hη1 hℓ0
    have hM : M ℓ η ≤ 2 * s := by
      rw [M, show (ℓ + η) / 2 = ℓ / 2 + η / 2 by ring, Real.exp_add, hsexp]
      have : Real.exp (η / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hE
      nlinarith [Real.exp_pos (η / 2)]
    have hM0 : 0 ≤ M ℓ η := (Real.exp_pos _).le
    have hB' : B ≤ 40 * c ^ 2 * M ℓ η := by
      have : 20 * c ^ 2 * M ℓ η * η ^ (-θ) ≤ 20 * c ^ 2 * M ℓ η * 2 :=
        mul_le_mul_of_nonneg_left hηθ (by positivity)
      linarith
    have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    have h5 : 1 * M ℓ η ≤ c ^ 2 * M ℓ η := mul_le_mul_of_nonneg_right hc2 hM0
    have h4 : c ^ 2 * M ℓ η ≤ c ^ 2 * (2 * s) := mul_le_mul_of_nonneg_left hM (by positivity)
    have e1 : 40 * c ^ 2 * M ℓ η = 40 * (c ^ 2 * M ℓ η) := by ring
    have e2 : 84 * c ^ 2 * s = 42 * (c ^ 2 * (2 * s)) := by ring
    linarith
  -- the explicit formula
  have hid := ef_identity_chi χ hq hprim (a := ℓ) hη0
  have hZs := zero_sum_bound Z hre hA₀ hloc' hθ0 hθ1 hη0 hℓ0
  have hΓ := gamma_term_bound_gen (a := ℓ) hCd hG hθ0 hθ1 hη0
  set G := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k ℓ η) r
          * (((Complex.digamma (1 / 4 + ((Zeta23.ThmE.parity χ : ℕ) : ℂ) / 2 + I * r / 2)).re
            + Real.log (q / Real.pi) : ℝ) : ℂ) with hGd
  set ZS := ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * Zeta23.paperFT (k ℓ η) (Zeta23.gammaOf ρ) with hZSd
  have hSeq : primeSumChi χ ℓ η = G - ZS := by rw [hid]; ring
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hSle : ‖primeSumChi χ ℓ η‖ ≤ D / θ ^ 2 * (W * (A + B)) := by
    rw [hSeq]
    have h1 := norm_sub_le G ZS
    have hG' : ‖G‖ ≤ 64 * Cd / θ ^ 2 * (W * (A + B)) :=
      hΓ.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hW1)
        (by positivity))
    have hZ' : ‖ZS‖ ≤ 448 * A₀ / θ ^ 2 * (W * (A + B)) := by
      refine hZs.trans (le_of_eq ?_)
      ring
    have e : D / θ ^ 2 * (W * (A + B))
        = 64 * Cd / θ ^ 2 * (W * (A + B)) + 448 * A₀ / θ ^ 2 * (W * (A + B)) := by
      rw [hD]; ring
    linarith
  have hWAB : W * (A + B) ≤ 2 * t * (84 * c ^ 2 * s) :=
    mul_le_mul hWup hAB (by linarith) (by positivity)
  have hS' : ‖primeSumChi χ ℓ η‖ ≤ K * (s * t) * ℓ ^ 2 := by
    rw [hDθ] at hSle
    have := mul_le_mul_of_nonneg_left hWAB (by positivity : 0 ≤ D * ℓ ^ 2)
    have e : D * ℓ ^ 2 * (2 * t * (84 * c ^ 2 * s)) = K * (s * t) * ℓ ^ 2 := by rw [hK]; ring
    linarith
  -- ψ(x, χ) against the prime sum
  have hdiff := primeSumChi_sub_psiChi χ hx1 hη0
  rw [← hℓ] at hdiff
  have hexp : Real.exp (ℓ + η) ≤ x + 2 * s := by
    rw [Real.exp_add, hℓ, Real.exp_log hx0]
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη0]; exact hη1)
    rw [abs_of_pos hη0] at this
    have h := mul_le_mul_of_nonneg_left (abs_le.mp this).2 hx0.le
    linarith
  have hd' : ‖primeSumChi χ ℓ η - psiChi χ x‖ ≤ 6 * s * ℓ := by
    have h1 : Real.exp (ℓ + η) - x + 1 ≤ 3 * s := by linarith
    have h2 : ℓ + η ≤ 2 * ℓ := by linarith
    have h3 : 0 ≤ Real.exp (ℓ + η) - x + 1 := by
      have : x ≤ Real.exp (ℓ + η) := by
        rw [Real.exp_add, hℓ, Real.exp_log hx0]
        nlinarith [Real.one_le_exp hη0.le]
      linarith
    calc ‖primeSumChi χ ℓ η - psiChi χ x‖ ≤ (Real.exp (ℓ + η) - x + 1) * (ℓ + η) := hdiff
      _ ≤ (3 * s) * (2 * ℓ) := mul_le_mul h1 h2 (by linarith) (by linarith)
      _ = 6 * s * ℓ := by ring
  -- combine
  set u := s * t with hu
  have hsu : s ≤ u := le_mul_of_one_le_right (by linarith) ht1
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hll : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ1 two_ne_zero
  have hsl : s * ℓ ≤ u * ℓ ^ 2 := mul_le_mul hsu hll hℓ0 (by linarith)
  have htri : ‖psiChi χ x‖ ≤ ‖primeSumChi χ ℓ η‖ + ‖primeSumChi χ ℓ η - psiChi χ x‖ := by
    have := norm_sub_le (primeSumChi χ ℓ η) (primeSumChi χ ℓ η - psiChi χ x)
    rwa [sub_sub_cancel] at this
  have e : (K + 6) * (u * ℓ ^ 2) = K * u * ℓ ^ 2 + 6 * (u * ℓ ^ 2) := by ring
  rw [e]
  linarith

/-- **Instance at Liu's exponent** (`SiegelExplicit.LiuDirichletHalfPlane`, bLiuD = 874957019420098947/10^18):
‖ψ(x, χ)‖ ≤ C x^{bLiuD} (log x)² for every primitive χ mod q > 1. -/
theorem psiChi_le_of_liu (H : LeanClassics.SiegelExplicit.LiuDirichletHalfPlane) {q : ℕ} [NeZero q]
    (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) :
    ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x →
      ‖psiChi χ x‖ ≤ C * (x ^ LeanClassics.SiegelExplicit.bLiuD * Real.log x ^ 2) := by
  have hχ1 := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine psiChi_le hq χ hprim (by norm_num [LeanClassics.SiegelExplicit.bLiuD])
    (by norm_num [LeanClassics.SiegelExplicit.bLiuD]) fun s hs => ?_
  exact LeanClassics.SiegelExplicit.halfPlane_of_liu H q χ s hs fun h => hχ1 h.1

/-- **Instance at 7/8** (openai/math's Dirichlet quasi-RH, `SiegelExplicit.OAIDirichletSevenEighths`). -/
theorem psiChi_le_of_oai (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) {q : ℕ} [NeZero q]
    (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) :
    ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) := by
  have hχ1 := Zeta23.ThmE.ne_one_of_primitive hq hprim
  refine psiChi_le hq χ hprim (by norm_num) (by norm_num) fun s hs => ?_
  exact LeanClassics.SiegelExplicit.halfPlane_of_oai H q χ s hs fun h => hχ1 h.1

end LeanClassics.SiegelWalfiszB
