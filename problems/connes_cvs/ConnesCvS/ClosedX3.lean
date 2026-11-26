import ConnesCvS.ClosedX3Box
import ConnesCvS.WeilX3N20

/-!
# Connes x = 3, rung X3-3: the ground-state cell at x = 3, N = 20, with no hypothesis

`ClosingX2.zero_sum_neg_of_box` at `L = log 3`: `WeilX3N20.ground_x3N20` (the certificate on rung X3-2's box) applied to
`Bre (log 3)`, with the box itself discharged by `EntryBoxX3.hbox_x3`. The ground state `a` of the x = 3, N = 20 Weil
matrix gives a symmetric decreasing test function `h` with `h(0) > 0`, and at every `t > 0` off the lattice with
`F(t) = 0` (`F(t) = ∫ h(y) cos(ty) dy`) and no zero ordinate at `±t`, the real part of
`Σ_ρ m_ρ ĥ(γ_ρ)² / (γ_ρ² − t²)` over ALL nontrivial zeros of ζ is negative. RH is not assumed. The proof is
`ClosingX2.zero_sum_neg_of_box` line for line with `log 2` replaced by `log 3`; every lemma it uses is generic in `L`.
-/

open Real Finset Matrix

namespace ConnesCvS.ClosedX3

open PsdCert SineForm Autocorr EFHook WeilBilinear EvenGround ClosingX2 EntryBoxX3 WeilX3N20

/-- **x = 3, N = 20, no hypothesis.** The ground state of the x = 3, N = 20 Weil matrix gives a symmetric decreasing
test function whose zero sum over all nontrivial zeros of ζ has negative real part at every zero `t` of `F` off the
lattice. -/
theorem zero_sum_neg_x3 :
    ∃ a : ℕ → ℝ, SymmDecreasing (cut (Real.log 3) (cosPoly (Real.log 3) 20 a)) ∧
      0 < cosPoly (Real.log 3) 20 a 0 ∧
      ∀ t : ℝ, 0 < t → sin (t * (Real.log 3 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 3 / 2))..(Real.log 3 / 2), cosPoly (Real.log 3) 20 a y * cos (t * y) = 0 →
        (∀ ρ ∈ Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2 ≠ 0) →
        (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
          (Transform.ft (cut (Real.log 3) (cosPoly (Real.log 3) 20 a)) (Zeta23.gammaOf ρ) ^ 2 /
            (Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2))).re < 0 := by
  set L := Real.log 3 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  obtain ⟨l, a, hev, -, hl, -, hH, h0⟩ := ground_x3N20 (Bre L) (Bre_symm L) hbox_x3 hL
  refine ⟨extV 21 a, hH, h0, fun t ht hlat hF hγ => ?_⟩
  have hoff : ∀ n ∈ range (20 + 1), cc L n ^ 2 - t ^ 2 ≠ 0 := fun n _ => off_of_sin_ne hL ht hlat n
  have hS : ∑ n ∈ range (20 + 1), (-1 : ℝ) ^ n * bco L t (extV 21 a) n = 0 := by
    rw [integral_cosPoly_mul_cos hL ht hoff] at hF
    have : 2 * t * sin (t * (L / 2)) ≠ 0 := mul_ne_zero (by positivity) hlat
    exact (mul_eq_zero.1 hF).resolve_left (neg_ne_zero.2 this)
  rw [zeroSum_div hL hoff hS hγ, re_literatureRHS hL hev]
  have hneg := weighted_sum_neg hL ht hlat hF hH h0.ne'
  exact mul_neg_of_pos_of_neg hl hneg

end ConnesCvS.ClosedX3
