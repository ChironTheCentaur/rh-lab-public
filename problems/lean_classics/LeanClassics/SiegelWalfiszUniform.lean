/-
**ψ(x, χ) uniformly in the modulus (rung 2, effective Siegel–Walfisz from Liu).**

One absolute constant C₀ such that for EVERY primitive χ mod q > 1 and every b ∈ [1/2, 1] with L(s, χ) ≠ 0 on
Re s > b,

    ‖ψ(x, χ)‖ ≤ C₀ · x^b · (log(q x))²   for every x ≥ 16.

Same argument as `SiegelWalfiszB.psiChi_le`, with the q-dependence kept apart instead of absorbed:
* zero count: zeta23's q-uniform local count N_χ(t, t+1] ≤ A₀ log(q(|t| + 3)) (`localCountChi_uniform_proof`, one
  absolute A₀), so ∑ m_ρ/(1 + |Im ρ|)^{1+θ} ≤ 16 A₀ log q/θ + 112 A₀/θ²;
* Γ-term: the digamma part has an absolute constant, and the constant log(q/π) only costs ∫ |h| ≪ (A + B)/θ;
so with θ = 1/log x everything is ≪ x^b (log² x + log q log x) ≤ x^b (log q + log x)². C₀ is still an `∃`
(it is built from zeta23's local-count constant, the digamma constant and the ramp constant, each an `∃` in its
source), but it no longer depends on q, χ or b: this is the effective-in-principle Siegel–Walfisz shape.
-/
import LeanClassics.SiegelWalfiszB

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.VonKochSharp LeanClassics.SiegelWalfiszB

noncomputable section

namespace LeanClassics.SiegelWalfiszUniform

/-! ### Window counts with a q-dependent local count -/

lemma sum_mult_le_N (Z : Zeta23.ZeroConfig) (t : ℝ) (s : Finset Z.carrier)
    (hs : ∀ ρ ∈ s, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + 1) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) ≤ Z.N t (t + 1) := by
  classical
  have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
  unfold Zeta23.ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨ρ, hρ, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2, hs ρ hρ⟩
  have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
  rw [Finset.sum_map] at h
  exact_mod_cast h

/-- ψ₀_θ(m) = 1/(1 + m)^{1+θ}. -/
def psi0 (θ : ℝ) (m : ℕ) : ℝ := 1 / (1 + (m : ℝ)) ^ (1 + θ)

lemma psi0_nonneg (θ : ℝ) (m : ℕ) : 0 ≤ psi0 θ m := by unfold psi0; positivity

lemma psi0_eq {θ : ℝ} (hθ0 : 0 < θ) (m : ℕ) :
    psi0 θ m = (((m + 1 : ℕ) : ℝ)) ^ (-(1 + θ)) := by
  unfold psi0
  rw [Real.rpow_neg (by positivity), one_div]; push_cast; ring_nf

lemma summable_psi0 {θ : ℝ} (hθ0 : 0 < θ) : Summable (psi0 θ) := by
  have hs : Summable fun k : ℕ => (k : ℝ) ^ (-(1 + θ)) := Real.summable_nat_rpow.2 (by linarith)
  have h1 := (summable_nat_add_iff 1).mpr hs
  refine h1.congr fun m => ?_
  rw [psi0_eq hθ0]

lemma tsum_psi0_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : ∑' m, psi0 θ m ≤ 2 / θ := by
  have hs : Summable fun k : ℕ => (k : ℝ) ^ (-(1 + θ)) := Real.summable_nat_rpow.2 (by linarith)
  have h0 := hs.tsum_eq_zero_add
  have hz : ((0 : ℕ) : ℝ) ^ (-(1 + θ)) = 0 := by rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [hz, zero_add] at h0
  have e : ∑' m, psi0 θ m = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(1 + θ)) :=
    tsum_congr fun m => psi0_eq hθ0 m
  rw [e, ← h0]
  have := tsum_rpow_le hθ0
  have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  have e2 : (2 : ℝ) / θ = 1 / θ + 1 / θ := by ring
  linarith

/-- **∑ m_ρ/(1 + |Im ρ|)^{1+θ} ≤ 16 A₀ log Q/θ + 112 A₀/θ²** from N(t, t+1] ≤ A₀ log(Q(|t| + 3)). -/
theorem sum_mult_div_le_q (Z : Zeta23.ZeroConfig) {A₀ Q : ℝ} (hA₀ : 1 ≤ A₀) (hQ : 1 ≤ Q)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (Q * (|t| + 3)))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (s : Finset Z.carrier) :
    ∑ ρ ∈ s, (Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
      ≤ 16 * A₀ * Real.log Q / θ + 112 * A₀ / θ ^ 2 := by
  classical
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hA0 : 0 ≤ A₀ := by linarith
  set κ : Z.carrier → ℤ := fun ρ => Zeta23.WeilEF.key (ρ : ℂ).im with hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hfiber : ∀ n ∈ s.image κ,
      ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
        ≤ 4 * A₀ * Real.log Q * psi0 θ n.natAbs + 4 * A₀ * phi θ n.natAbs := by
    intro n _
    have hwin := (sum_mult_le_N Z n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
      simp only [Finset.mem_filter] at hρ
      rw [← hρ.2]; exact ⟨Zeta23.WeilEF.key_lt _, Zeta23.WeilEF.le_key_add_one _⟩)).trans (hloc n)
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
    have hlog : Real.log (Q * (|(n : ℝ)| + 3)) = Real.log Q + Real.log (|(n : ℝ)| + 3) :=
      Real.log_mul (by linarith) (by positivity)
    calc ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
        ≤ ∑ ρ ∈ s with κ ρ = n, (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * (Z.mult ρ : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * ∑ ρ ∈ s with κ ρ = n, (Z.mult ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (4 / (1 + |(n : ℝ)|) ^ (1 + θ)) * (A₀ * Real.log (Q * (|(n : ℝ)| + 3))) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = 4 * A₀ * Real.log Q * psi0 θ n.natAbs + 4 * A₀ * phi θ n.natAbs := by
          rw [hlog, psi0, phi, habs]; ring
  have h1 := sum_int_natAbs_le (s.image κ) (psi0_nonneg θ) (summable_psi0 hθ0)
  have h2 := sum_int_natAbs_le (s.image κ) (phi_nonneg θ) (summable_phi hθ0)
  have h3 := tsum_psi0_le hθ0 hθ1
  have h4 := tsum_phi_le hθ0 hθ1
  calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n,
        (Z.mult (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)
      ≤ ∑ n ∈ s.image κ, (4 * A₀ * Real.log Q * psi0 θ n.natAbs + 4 * A₀ * phi θ n.natAbs) :=
        Finset.sum_le_sum hfiber
    _ = 4 * A₀ * Real.log Q * ∑ n ∈ s.image κ, psi0 θ n.natAbs
          + 4 * A₀ * ∑ n ∈ s.image κ, phi θ n.natAbs := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * A₀ * Real.log Q * (2 * (2 / θ)) + 4 * A₀ * (2 * (14 / θ ^ 2)) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = 16 * A₀ * Real.log Q / θ + 112 * A₀ / θ ^ 2 := by ring

theorem zero_sum_bound_q (Z : Zeta23.ZeroConfig) {b A₀ Q : ℝ} (hre : ∀ ρ ∈ Z.carrier, ρ.re ≤ b)
    (hA₀ : 1 ≤ A₀) (hQ : 1 ≤ Q) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (Q * (|t| + 3)))
    {θ a η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)‖ ≤
      (4 * Real.exp ((b - 1 / 2) * (a + η)) * ((∫ u, ‖k a η u‖)
        + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ))
        * (16 * A₀ * Real.log Q / θ + 112 * A₀ / θ ^ 2) := by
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
  have hfin : ∀ s : Finset Z.carrier, ∑ ρ ∈ s, f ρ
      ≤ V * (16 * A₀ * Real.log Q / θ + 112 * A₀ / θ ^ 2) := by
    intro s
    calc ∑ ρ ∈ s, f ρ ≤ ∑ ρ ∈ s, V * ((Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ)) :=
          Finset.sum_le_sum fun ρ _ => hpt ρ
      _ = V * ∑ ρ ∈ s, (Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ) := by rw [Finset.mul_sum]
      _ ≤ V * (16 * A₀ * Real.log Q / θ + 112 * A₀ / θ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_mult_div_le_q Z hA₀ hQ hloc hθ0 hθ1 s) hV0
  have hf0 : ∀ ρ, 0 ≤ f ρ := fun _ => norm_nonneg _
  have hsum : Summable f := summable_of_sum_le hf0 hfin
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le hfin)

/-! ### The Γ-term with the constant log(q/π) kept apart -/

/-- The digamma part of the χ bracket, with one constant for κ ∈ {0, 1}. -/
lemma digammaBracket_bound : ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ κ : ℕ, κ ≤ 1 → ∀ r : ℝ,
    |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re| ≤ Cd * Real.log (2 + |r|) := by
  obtain ⟨Cd, hC, h⟩ := Zeta23.WeilEF.digamma_growth_strip
  refine ⟨Cd, hC.le, fun κ hκ r => ?_⟩
  have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hre : (1 / 4 + (κ : ℂ) / 2 + I * r / 2).re = 1 / 4 + (κ : ℝ) / 2 := by simp
  have him : (1 / 4 + (κ : ℂ) / 2 + I * r / 2).im = r / 2 := by simp
  have hs := h (1 / 4 + (κ : ℂ) / 2 + I * r / 2)
    (by rw [hre]; linarith [(κ.cast_nonneg : (0 : ℝ) ≤ κ)]) (by rw [hre]; linarith)
  rw [him] at hs
  have hl1 : Real.log (2 + |r / 2|) ≤ Real.log (2 + |r|) :=
    Real.log_le_log (by positivity) (by rw [abs_div, abs_two]; linarith [abs_nonneg r])
  calc |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re|
      ≤ ‖Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)‖ := Complex.abs_re_le_norm _
    _ ≤ Cd * Real.log (2 + |r / 2|) := hs
    _ ≤ Cd * Real.log (2 + |r|) := mul_le_mul_of_nonneg_left hl1 hC.le

lemma gamma_term_bound_q {g : ℝ → ℝ} {Cd L : ℝ} (hCd : 0 ≤ Cd)
    (hG : ∀ r, |g r| ≤ Cd * Real.log (2 + |r|)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {a η : ℝ}
    (hη : 0 < η) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * ((g r + L : ℝ) : ℂ)‖ ≤
      (64 * Cd / θ ^ 2 + 8 * |L| / θ) * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  set δ := θ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + δ))) :=
    integrable_one_add_norm (by simp; linarith)
  have hint2 : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + θ))) :=
    integrable_one_add_norm (by simp; linarith)
  have hI : ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + δ)) = 2 / δ := integral_one_add_abs_rpow hδ0
  have hI2 : ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + θ)) = 2 / θ := integral_one_add_abs_rpow hθ0
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hpt : ∀ r : ℝ, ‖Zeta23.paperFT (k a η) r * ((g r + L : ℝ) : ℂ)‖ ≤
      (4 * Cd * (2 / δ) * (A + B)) * (1 + ‖r‖) ^ (-(1 + δ))
        + (4 * |L| * (A + B)) * (1 + ‖r‖) ^ (-(1 + θ)) := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := norm_h_le_decay (a := a) hη hθ0.le hθ1 r
    have h2 := (hG r).trans (mul_le_mul_of_nonneg_left (log_le_rpow_one_add hδ0 hδ1 r) hCd)
    have h3 : |g r + L| ≤ Cd * (2 / δ * (1 + |r|) ^ δ) + |L| := (abs_add_le _ _).trans (by linarith)
    have hp : 0 < 1 + |r| := by positivity
    have e : (1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ) = (1 + |r|) ^ (-(1 + δ)) := by
      rw [← Real.rpow_sub hp]; congr 1; rw [hδ]; ring
    have e2 : 1 / (1 + |r|) ^ (1 + θ) = (1 + |r|) ^ (-(1 + θ)) := by
      rw [Real.rpow_neg hp.le, one_div]
    calc ‖Zeta23.paperFT (k a η) r‖ * |g r + L|
        ≤ (4 * (A + B) / (1 + |r|) ^ (1 + θ)) * (Cd * (2 / δ * (1 + |r|) ^ δ) + |L|) :=
          mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = (4 * Cd * (2 / δ) * (A + B)) * ((1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ))
          + (4 * |L| * (A + B)) * (1 / (1 + |r|) ^ (1 + θ)) := by ring
      _ = _ := by rw [e, e2]
  have hnorm := norm_integral_le_of_norm_le ((hint.const_mul (4 * Cd * (2 / δ) * (A + B))).add
    (hint2.const_mul (4 * |L| * (A + B)))) (Eventually.of_forall hpt)
  simp only [Pi.add_apply] at hnorm
  rw [integral_add (hint.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
    hI, hI2] at hnorm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [norm_mul]
  have e : 4 * Cd * (2 / δ) * (A + B) * (2 / δ) + 4 * |L| * (A + B) * (2 / θ)
      = (64 * Cd / θ ^ 2 + 8 * |L| / θ) * (A + B) := by
    rw [hδ]; field_simp; ring
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ r : ℝ, Zeta23.paperFT (k a η) r * ((g r + L : ℝ) : ℂ)‖
      ≤ 1 * (4 * Cd * (2 / δ) * (A + B) * (2 / δ) + 4 * |L| * (A + B) * (2 / θ)) :=
        mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
    _ = (64 * Cd / θ ^ 2 + 8 * |L| / θ) * (A + B) := by rw [one_mul, e]

/-! ### Assembly -/

set_option maxHeartbeats 2000000 in
/-- **ψ(x, χ) uniformly in q, constant in terms of its inputs**: any local-count constant A₀, digamma constant
Cd and ramp constant c give ‖ψ(x, χ)‖ ≤ (168 c² (64 Cd + 448 A₀ + 16 + 72 A₀) + 6) x^b (log(q x))². -/
theorem psiChi_le_uniform_of {A₀ Cd c : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ t : ℝ, (Zeta23.ThmE.NcountL χ t (t + 1) : ℝ) ≤ A₀ * Real.log (q * (|t| + 3)))
    (hCd : 0 ≤ Cd) (hG0 : ∀ κ : ℕ, κ ≤ 1 → ∀ r : ℝ,
      |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re| ≤ Cd * Real.log (2 + |r|))
    (hc1 : 1 ≤ c) (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
    χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 →
    (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ (168 * c ^ 2 * (64 * Cd + 448 * A₀ + 16 + 72 * A₀) + 6) *
      (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := by
  set D := 64 * Cd + 448 * A₀ + 16 + 72 * A₀ with hD
  have hD0 : 0 ≤ D := by positivity
  set K := 168 * c ^ 2 * D with hK
  have hK0 : 0 ≤ K := by positivity
  intro q _ χ hq hprim b hb2 hb1 hz x hx
  set Z := Zeta23.ThmE.LZeros (Zeta23.ThmE.LSeam_of hq hprim) with hZ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hloc' : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log ((q : ℝ) * (|t| + 3)) := by
    intro t; rw [hZ, Zeta23.ThmE.LZeros_N]; exact hloc q χ hq hprim t
  have hre : ∀ ρ ∈ Z.carrier, ρ.re ≤ b := fun ρ hρ =>
    not_lt.mp fun h => hz ρ h hρ.1
  have hG := hG0 (Zeta23.ThmE.parity χ) (parity_le_one χ)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set s := x ^ ((1 : ℝ) / 2) with hs
  set η := x ^ (-(1 : ℝ) / 2) with hηd
  set ℓ := Real.log x with hℓ
  set t := x ^ (b - 1 / 2) with ht
  have hst : s * t = x ^ b := by rw [hs, ht, ← Real.rpow_add hx0]; congr 1; ring
  have hlqx : Real.log ((q : ℝ) * x) = Real.log q + Real.log x :=
    Real.log_mul (by positivity) hx0.ne'
  rw [← hst, hlqx]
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
  have hZs := zero_sum_bound_q Z hre hA₀ hq1 hloc' hθ0 hθ1 hη0 hℓ0
  have hΓ := gamma_term_bound_q (a := ℓ) (L := Real.log (q / Real.pi)) hCd hG hθ0 hθ1 hη0
  set Λq := Real.log q with hΛq
  have hΛq0 : 0 ≤ Λq := Real.log_nonneg hq1
  set L := Real.log (q / Real.pi) with hLd
  have hL : |L| ≤ Λq + 2 := by
    have hpi : Real.log Real.pi ≤ 2 := by
      have h4 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
      have h4' : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [hLd, Real.log_div (by positivity) Real.pi_pos.ne', abs_le]
    constructor <;> linarith
  set G := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k ℓ η) r
          * (((Complex.digamma (1 / 4 + ((Zeta23.ThmE.parity χ : ℕ) : ℂ) / 2 + I * r / 2)).re
            + Real.log (q / Real.pi) : ℝ) : ℂ) with hGd
  set ZS := ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * Zeta23.paperFT (k ℓ η) (Zeta23.gammaOf ρ) with hZSd
  have hSeq : primeSumChi χ ℓ η = G - ZS := by rw [hid]; ring
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hiθ : 1 / θ = ℓ := by rw [hθ]; field_simp
  have hiθ2 : 1 / θ ^ 2 = ℓ ^ 2 := by rw [hθ]; field_simp
  set V := W * (A + B) with hV
  have hV0 : 0 ≤ V := by positivity
  have hABV : A + B ≤ V := le_mul_of_one_le_left (by linarith) hW1
  have hSle : ‖primeSumChi χ ℓ η‖ ≤ V * (D * (ℓ + Λq) ^ 2) := by
    rw [hSeq]
    have h1 := norm_sub_le G ZS
    have hG' : ‖G‖ ≤ (64 * Cd * ℓ ^ 2 + 8 * (Λq + 2) * ℓ) * V := by
      refine hΓ.trans ?_
      have e1 : 64 * Cd / θ ^ 2 = 64 * Cd * ℓ ^ 2 := by rw [div_eq_mul_one_div, hiθ2]
      have e2 : 8 * |L| / θ = 8 * |L| * ℓ := by rw [div_eq_mul_one_div, hiθ]
      rw [e1, e2]
      have : 64 * Cd * ℓ ^ 2 + 8 * |L| * ℓ ≤ 64 * Cd * ℓ ^ 2 + 8 * (Λq + 2) * ℓ := by
        nlinarith
      calc (64 * Cd * ℓ ^ 2 + 8 * |L| * ℓ) * (A + B)
          ≤ (64 * Cd * ℓ ^ 2 + 8 * (Λq + 2) * ℓ) * (A + B) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (64 * Cd * ℓ ^ 2 + 8 * (Λq + 2) * ℓ) * V :=
            mul_le_mul_of_nonneg_left hABV (by positivity)
    have hZ' : ‖ZS‖ ≤ (64 * A₀ * Λq * ℓ + 448 * A₀ * ℓ ^ 2) * V := by
      refine hZs.trans (le_of_eq ?_)
      have e1 : 16 * A₀ * Λq / θ = 16 * A₀ * Λq * ℓ := by rw [div_eq_mul_one_div, hiθ]
      have e2 : 112 * A₀ / θ ^ 2 = 112 * A₀ * ℓ ^ 2 := by rw [div_eq_mul_one_div, hiθ2]
      rw [e1, e2, hV]; ring
    have hbr : 64 * Cd * ℓ ^ 2 + 8 * (Λq + 2) * ℓ + (64 * A₀ * Λq * ℓ + 448 * A₀ * ℓ ^ 2)
        ≤ D * (ℓ + Λq) ^ 2 := by
      rw [hD]
      have hℓ1 : 1 ≤ ℓ := by linarith
      have hA0 : (0:ℝ) ≤ A₀ := by linarith
      nlinarith [mul_nonneg hΛq0 hℓ0, mul_nonneg (mul_nonneg hA0 hΛq0) hℓ0,
        mul_nonneg hCd (sq_nonneg Λq), mul_nonneg hΛq0 hΛq0, mul_nonneg hA0 (sq_nonneg Λq),
        mul_nonneg (mul_nonneg hΛq0 hℓ0) hCd, mul_nonneg hℓ0 (by linarith : (0:ℝ) ≤ ℓ - 1),
        mul_nonneg (mul_nonneg hA0 hΛq0) hΛq0]
    have := mul_le_mul_of_nonneg_left hbr hV0
    nlinarith
  have hWAB : V ≤ 2 * t * (84 * c ^ 2 * s) :=
    mul_le_mul hWup hAB (by linarith) (by positivity)
  have hS' : ‖primeSumChi χ ℓ η‖ ≤ K * (s * t) * (ℓ + Λq) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hWAB (by positivity : 0 ≤ D * (ℓ + Λq) ^ 2)
    have e : 2 * t * (84 * c ^ 2 * s) * (D * (ℓ + Λq) ^ 2) = K * (s * t) * (ℓ + Λq) ^ 2 := by
      rw [hK]; ring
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
    calc ‖primeSumChi χ ℓ η - psiChi χ x‖ ≤ (Real.exp (ℓ + η) - x + 1) * (ℓ + η) := hdiff
      _ ≤ (3 * s) * (2 * ℓ) := mul_le_mul h1 h2 (by linarith) (by linarith)
      _ = 6 * s * ℓ := by ring
  -- combine
  set u := s * t with hu
  have hsu : s ≤ u := le_mul_of_one_le_right (by linarith) ht1
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hll : ℓ ≤ (ℓ + Λq) ^ 2 := by nlinarith
  have hsl : s * ℓ ≤ u * (ℓ + Λq) ^ 2 := mul_le_mul hsu hll hℓ0 (by linarith)
  have htri : ‖psiChi χ x‖ ≤ ‖primeSumChi χ ℓ η‖ + ‖primeSumChi χ ℓ η - psiChi χ x‖ := by
    have := norm_sub_le (primeSumChi χ ℓ η) (primeSumChi χ ℓ η - psiChi χ x)
    rwa [sub_sub_cancel] at this
  have e : (K + 6) * (u * (Λq + ℓ) ^ 2) = K * u * (ℓ + Λq) ^ 2 + 6 * (u * (ℓ + Λq) ^ 2) := by ring
  rw [e]
  linarith

/-- **ψ(x, χ) uniformly in q.** One absolute C₀: for every primitive χ mod q > 1 and every b ∈ [1/2, 1] with
L(s, χ) ≠ 0 on Re s > b, ‖ψ(x, χ)‖ ≤ C₀ x^b (log(q x))² for every x ≥ 16. -/
theorem psiChi_le_uniform : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
    χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 →
    (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := by
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.ThmE.localCountChi_uniform_proof
  obtain ⟨Cd, hCd, hG0⟩ := digammaBracket_bound
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  exact ⟨_, psiChi_le_uniform_of hA₀ hloc hCd hG0 hc1 hc⟩

/-- **Instance at Liu's exponent**: one absolute C₀ with ‖ψ(x, χ)‖ ≤ C₀ x^{bLiuD} (log(q x))² for every primitive χ
mod every q > 1 and every x ≥ 16, given `SiegelExplicit.LiuDirichletHalfPlane`. -/
theorem psiChi_le_uniform_of_liu (H : LeanClassics.SiegelExplicit.LiuDirichletHalfPlane) :
    ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ x : ℝ, 16 ≤ x →
        ‖psiChi χ x‖ ≤ C₀ * (x ^ LeanClassics.SiegelExplicit.bLiuD * Real.log ((q : ℝ) * x) ^ 2) := by
  obtain ⟨C₀, hC⟩ := psiChi_le_uniform
  refine ⟨C₀, fun q _ χ hq hprim x hx => hC q χ hq hprim _
    (by norm_num [LeanClassics.SiegelExplicit.bLiuD]) (by norm_num [LeanClassics.SiegelExplicit.bLiuD])
    (fun s hs => ?_) x hx⟩
  exact LeanClassics.SiegelExplicit.halfPlane_of_liu H q χ s hs
    fun h => Zeta23.ThmE.ne_one_of_primitive hq hprim h.1

/-- **Instance at 7/8** (openai/math's Dirichlet quasi-RH). -/
theorem psiChi_le_uniform_of_oai (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := by
  obtain ⟨C₀, hC⟩ := psiChi_le_uniform
  refine ⟨C₀, fun q _ χ hq hprim x hx => hC q χ hq hprim _ (by norm_num) (by norm_num)
    (fun s hs => ?_) x hx⟩
  exact LeanClassics.SiegelExplicit.halfPlane_of_oai H q χ s hs
    fun h => Zeta23.ThmE.ne_one_of_primitive hq hprim h.1

end LeanClassics.SiegelWalfiszUniform
