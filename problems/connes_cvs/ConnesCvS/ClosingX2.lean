import ConnesCvS.WeilBilinear
import ConnesCvS.WeilX2N20

/-!
# Chain step L3b: closing the chain at x = 2, N = 20, given the entry box

`Bre L` is the 21×21 matrix `(4/L) Re Bent L n m` (cosine coordinates, the scale of `WeilX2N20.M0 / 2^40`; the factor
`4/L` makes the Gram matrix `W = diag(4, 2, …, 2) = (4/L) wt`). If `Bre (log 2)` lies in the box of `ground_x2N20`, the
ground state `a` gives a symmetric decreasing test function `h`, and at every `t > 0` off the lattice with `F(t) = 0`
(`F(t) = ∫ h(y) cos(ty) dy`) and no zero ordinate at `±t`, the real part of
`Σ_ρ m_ρ ĥ(γ_ρ)² / (γ_ρ² − t²)` over ALL nontrivial zeros of ζ is negative. No hypothesis on the zeros (RH is not
assumed). The box itself is chain step L3c.
-/

open Real Finset Matrix

namespace ConnesCvS.ClosingX2

open PsdCert SineForm Autocorr EFHook WeilBilinear EvenGround WeilX2N20

/-- `(4/L) Re Bent` as a 21×21 real matrix. -/
noncomputable def Bre (L : ℝ) : Matrix (Fin 21) (Fin 21) ℝ := Matrix.of fun i j => 4 / L * (Bent L i j).re

lemma Bre_symm (L : ℝ) : (Bre L).IsSymm := by
  ext i j; simp only [Bre, transpose_apply, of_apply]; rw [Bent_symm]

lemma extV_fin (a : Fin 21 → ℝ) (i : Fin 21) : extV 21 a i = a i := by
  simp [extV, i.2]

/-- The real part of the explicit-formula side, through the eigen relation. -/
lemma re_literatureRHS {L t l : ℝ} (hL : 0 < L) {a : Fin 21 → ℝ}
    (hev : ∀ k : Fin 21, (Bre L *ᵥ a) k = l * (w k : ℝ) * a k) :
    (Zeta23.EF.literatureRHS (kC L t 20 (extV 21 a))).re =
      l * ∑ n ∈ range (20 + 1), wt L n * (extV 21 a n ^ 2 / (cc L n ^ 2 - t ^ 2)) := by
  rw [literatureRHS_kC hL, Complex.re_sum]
  simp_rw [Complex.re_sum, Complex.re_ofReal_mul]
  rw [Finset.sum_range (fun n => ∑ m ∈ range (20 + 1), extV 21 a n * bco L t (extV 21 a) m * (Bent L n m).re)]
  simp_rw [Finset.sum_range (fun m => extV 21 _ _ * bco L t (extV 21 a) m * (Bent L _ m).re)]
  rw [Finset.sum_range (fun n => wt L n * (extV 21 a n ^ 2 / (cc L n ^ 2 - t ^ 2)))]
  have hB : ∀ i j : Fin 21, (Bent L i j).re = L / 4 * Bre L j i := by
    intro i j; simp only [Bre, of_apply]; rw [Bent_symm]; field_simp
  have hw : ∀ j : Fin 21, ((w j : ℤ) : ℝ) = 4 / L * wt L j := by
    intro j; unfold wt; simp only [w]
    by_cases h : (j : ℕ) = 0 <;> simp [h] <;> field_simp <;> norm_num
  simp_rw [extV_fin, hB]
  rw [Finset.sum_comm]
  have e : ∀ j : Fin 21, ∑ i : Fin 21, a i * bco L t (extV 21 a) j * (L / 4 * Bre L j i) =
      bco L t (extV 21 a) j * (L / 4) * (Bre L *ᵥ a) j := by
    intro j; simp only [mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e, hev, hw, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold bco; rw [extV_fin]; field_simp

/-- **L3b, x = 2, N = 20.** Given the entry box for `Bre (log 2)`, the ground state gives a symmetric decreasing test
function whose zero sum over all nontrivial zeros of ζ has negative real part at every zero `t` of `F` off the
lattice. -/
theorem zero_sum_neg_of_box
    (hbox : ∀ i j : Fin 21, |Bre (Real.log 2) i j - ent M0 i j / (1099511627776 : ℕ)| ≤
      (1048576 : ℕ) / (1099511627776 : ℕ)) :
    ∃ a : ℕ → ℝ, SymmDecreasing (cut (Real.log 2) (cosPoly (Real.log 2) 20 a)) ∧
      0 < cosPoly (Real.log 2) 20 a 0 ∧
      ∀ t : ℝ, 0 < t → sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2), cosPoly (Real.log 2) 20 a y * cos (t * y) = 0 →
        (∀ ρ ∈ Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2 ≠ 0) →
        (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
          (Transform.ft (cut (Real.log 2) (cosPoly (Real.log 2) 20 a)) (Zeta23.gammaOf ρ) ^ 2 /
            (Zeta23.gammaOf ρ ^ 2 - (t : ℂ) ^ 2))).re < 0 := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  obtain ⟨l, a, hev, -, hl, -, hH, h0⟩ := ground_x2N20 (Bre L) (Bre_symm L) hbox hL
  refine ⟨extV 21 a, hH, h0, fun t ht hlat hF hγ => ?_⟩
  have hoff : ∀ n ∈ range (20 + 1), cc L n ^ 2 - t ^ 2 ≠ 0 := fun n _ => off_of_sin_ne hL ht hlat n
  have hS : ∑ n ∈ range (20 + 1), (-1 : ℝ) ^ n * bco L t (extV 21 a) n = 0 := by
    rw [integral_cosPoly_mul_cos hL ht hoff] at hF
    have : 2 * t * sin (t * (L / 2)) ≠ 0 := mul_ne_zero (by positivity) hlat
    exact (mul_eq_zero.1 hF).resolve_left (neg_ne_zero.2 this)
  rw [zeroSum_div hL hoff hS hγ, re_literatureRHS hL hev]
  have hneg := weighted_sum_neg hL ht hlat hF hH h0.ne'
  exact mul_neg_of_pos_of_neg hl hneg

end ConnesCvS.ClosingX2
