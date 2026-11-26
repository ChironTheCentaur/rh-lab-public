import LeanClassics.Hecke.InfTypeEuler
-- Control for HeckeInfTypeEuler: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_hecke_inftype_euler.sh); the positive controls after it MUST NOT.
open HeckeInfType OAI.SevenEighths.HeckeFamily UniqueFactorizationMonoid

-- 1. non-vanishing claimed on Re s > 1/2 (inside the strip)
example (χ : AngChar) {s : ℂ} (hs : 1 / 2 < s.re) : series χ s ≠ 0 := series_ne_zero χ hs
-- 2. the class baseline claimed at 11/12 (that is GapPartI, not this rung)
example (ℓ : ℤ) : ClassZeroFree ℓ (11 / 12) := classZeroFree_one ℓ
-- 3. Möbius divisor sum claimed to be 1 for every nonzero ideal
example (I : Ideal O) (hI : I ≠ ⊥) : (∑ J ∈ idealDivisors I, (moebius J : ℂ)) = 1 := sum_moebius_idealDivisors I hI
-- 4. the weight claimed to vanish at units
example (χ : AngChar) (s : ℂ) (u : Oˣ) : wt χ s (u : O) = 0 := wt_unit χ s u
-- 5. monotonicity used backwards
example {b b' : ℝ} (h : b ≤ b') (χ : AngChar) (hχ : ZeroFreeAbove b' χ) : ZeroFreeAbove b χ := ZeroFreeAbove.mono h hχ
-- 6. weight claimed additive
example (χ : AngChar) (s : ℂ) (z w : O) : wt χ s (z * w) = wt χ s z + wt χ s w := wt_mul χ s z w

-- Positive controls (retyped true statements; MUST be accepted)
example (χ : AngChar) {s : ℂ} (hs : 1 < s.re) : series χ s ≠ 0 := series_ne_zero χ hs
example (ℓ : ℤ) : ClassZeroFree ℓ 1 := classZeroFree_one ℓ
example (χ : AngChar) (s : ℂ) (u : Oˣ) : wt χ s (u : O) = 1 := wt_unit χ s u
example (χ : AngChar) (s : ℂ) (z w : O) : wt χ s (z * w) = wt χ s z * wt χ s w := wt_mul χ s z w
