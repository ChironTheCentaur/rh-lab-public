import ConnesCvS.Transform
import Zeta23.WeilEF.Main

/-!
# Chain step L1b, part 2b: the explicit formula for the Weil test function, over ALL zeta zeros

zeta23's `EF_lit_zetaZeroConfig` (hypothesis-free: Mathlib's `riemannZeta`, its nontrivial zeros with analytic
multiplicities) applied to `k = conv L h g` (`TestFn.testFn_contDiff`: `C²` with compact support). With
`Transform.ft_testFn`, every zero-side term is `m_ρ ĥ(γ_ρ) ĝ(γ_ρ)` with `(γ_ρ² − t²) ĝ(γ_ρ) = ĥ(γ_ρ)`, so

    Σ_ρ m_ρ ĥ(γ_ρ)² / (γ_ρ² − t²) = literatureRHS k      (absolutely summable),

when no `γ_ρ² = t²`. No hypothesis on the zeros (RH is not assumed; `γ_ρ` may be complex).
-/

open Real MeasureTheory Set Finset Complex

namespace ConnesCvS.EFHook

open SineForm TestFn Transform

/-- The test function as a complex-valued function, the shape `EF_lit` takes. -/
noncomputable def kC (L t : ℝ) (N : ℕ) (a : ℕ → ℝ) : ℝ → ℂ :=
  fun u => (conv L (cosPoly L N a) (cosPoly L N (bco L t a)) u : ℂ)

lemma paperFT_kC (L t : ℝ) (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    Zeta23.paperFT (kC L t N a) z = ft (conv L (cosPoly L N a) (cosPoly L N (bco L t a))) z := rfl

lemma kC_contDiff {L t : ℝ} (hL : 0 < L) {N : ℕ} {a : ℕ → ℝ}
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0) :
    ContDiff ℝ 2 (kC L t N a) ∧ HasCompactSupport (kC L t N a) := by
  obtain ⟨h1, h2⟩ := testFn_contDiff hL N a (bco L t a) hS
  exact ⟨ofRealCLM.contDiff.comp h1, h2.comp_left Complex.ofReal_zero⟩

/-- **Explicit formula for the Weil test function, all zeros, no hypothesis.** -/
theorem zeroSum_testFn {L t : ℝ} (hL : 0 < L) {N : ℕ} {a : ℕ → ℝ}
    (hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0)
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zetaZeroConfig.mult ρ : ℂ) * Zeta23.paperFT (kC L t N a) (Zeta23.gammaOf ρ)) ∧
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zetaZeroConfig.mult ρ : ℂ) * Zeta23.paperFT (kC L t N a) (Zeta23.gammaOf ρ) =
        Zeta23.EF.literatureRHS (kC L t N a) ∧
      ∀ z : ℂ, (z ^ 2 - (t : ℂ) ^ 2) * Zeta23.paperFT (kC L t N a) z = ft (cut L (cosPoly L N a)) z ^ 2 := by
  obtain ⟨hk, hkc⟩ := kC_contDiff hL hS
  obtain ⟨hsum, heq⟩ := Zeta23.WeilEF.EF_lit_zetaZeroConfig (kC L t N a) hk hkc
  exact ⟨hsum, heq, fun z => by rw [paperFT_kC]; exact ft_testFn hL hoff hS z⟩

/-- **Zero-sum form.** If no zero has `γ_ρ² = t²`, then
`Σ_ρ m_ρ ĥ(γ_ρ)²/(γ_ρ² − t²) = literatureRHS k`. -/
theorem zeroSum_div {L t : ℝ} (hL : 0 < L) {N : ℕ} {a : ℕ → ℝ}
    (hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0)
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0)
    (hγ : ∀ ρ ∈ Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2 ≠ 0) :
    ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
        (ft (cut L (cosPoly L N a)) (Zeta23.gammaOf ρ) ^ 2 / (Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2)) =
      Zeta23.EF.literatureRHS (kC L t N a) := by
  obtain ⟨-, heq, hft⟩ := zeroSum_testFn hL hoff hS
  rw [← heq]
  congr 1; funext ρ
  rw [← hft, mul_div_cancel_left₀ _ (hγ ρ ρ.2)]

end ConnesCvS.EFHook
