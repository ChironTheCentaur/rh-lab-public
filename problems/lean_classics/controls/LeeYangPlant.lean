import LeanClassics.LeeYang
-- Control for LeeYang: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_lee_yang.sh); the positive controls after it MUST NOT.
open Complex Finset LeanClassics.LeeYang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- 1. Lee–Yang on the closed polydisc
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) : lyPoly a z ≠ 0 := lee_yang a hsym hle z hz
-- 2. Lee–Yang without the Hermitian symmetry
example (a : ι → ι → ℂ) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) : lyPoly a z ≠ 0 := lee_yang a hle z hz
-- 3. couplings of modulus up to 2
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 2)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) : lyPoly a z ≠ 0 := lee_yang a hsym hle z hz
-- 4. outside version on the closed exterior
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, 1 ≤ ‖z i‖) : lyPoly a z ≠ 0 := lee_yang_outside a hsym hle z hz
-- 5. circle theorem with the zeros strictly inside
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (x : ℂ) (hx : lyPoly a (fun _ => x) = 0) : ‖x‖ < 1 := lee_yang_circle a hsym hle x hx
-- 6. contraction to the closed disc
example {A B C D : ℂ} (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → A + D * z ≠ 0 := asano_contract h
-- 7. contraction keeping the cross coefficients
example {A B C D : ℂ} (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → B + C * z ≠ 0 := asano_contract h
-- 8. edge polynomial with a in place of conj a
example {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → 1 + a * s + a * t + s * t ≠ 0 := edge_ne_zero ha
-- 9. Ising form for an antiferromagnetic coupling
example (J : ι → ι → ℝ) (hJs : ∀ i j, J j i = J i j) (hJ : ∀ i j, J i j ≤ 0) {β : ℝ} (hβ : 0 ≤ β)
    (x : ℂ) (hx : ∑ S : Finset ι, (∏ i ∈ S, ∏ j ∈ Sᶜ, ((Real.exp (-2 * β * J i j) : ℝ) : ℂ)) *
      x ^ S.card = 0) : ‖x‖ = 1 := lee_yang_ising J hJs hJ hβ x hx
-- 10. reflection without the conjugation
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (z : ι → ℂ)
    (hz : ∀ i, z i ≠ 0) : lyPoly a z = (∏ i, z i) * lyPoly a (fun i => (z i)⁻¹) := lyPoly_reflect a hsym z hz

-- Positive controls
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) : lyPoly a z ≠ 0 := lee_yang a hsym hle z hz
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (z : ι → ℂ) (hz : ∀ i, 1 < ‖z i‖) : lyPoly a z ≠ 0 := lee_yang_outside a hsym hle z hz
example (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j)) (hle : ∀ i j, ‖a i j‖ ≤ 1)
    (x : ℂ) (hx : lyPoly a (fun _ => x) = 0) : ‖x‖ = 1 := lee_yang_circle a hsym hle x hx
example {A B C D : ℂ} (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0 := asano_contract h
example {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → 1 + a * s + (starRingEnd ℂ) a * t + s * t ≠ 0 := edge_ne_zero ha
-- near-miss 6 is false: `1 + x y` has no zero on the open bidisc, `1 + z` vanishes at `z = −1`
example : ¬ ∀ A B C D : ℂ, (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) →
    ∀ z : ℂ, ‖z‖ ≤ 1 → A + D * z ≠ 0 := by
  intro h
  refine h 1 0 0 1 (fun x y hx hy => ?_) (-1) (by simp) (by ring)
  have hxy : ‖x * y‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]
  intro h0
  have h1 : x * y = -1 := by linear_combination h0
  rw [h1, norm_neg, norm_one] at hxy
  exact lt_irrefl _ hxy
-- near-miss 3's edge case is false: the edge polynomial at `a = 5/4` vanishes in the bidisc
example : ∃ s t : ℂ, ‖s‖ < 1 ∧ ‖t‖ < 1 ∧
    1 + (5 / 4 : ℂ) * s + (starRingEnd ℂ) (5 / 4 : ℂ) * t + s * t = 0 := edge_sharp_norm
