import PartitionsJensen

/-! PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement (144 of them: 10 for R1, 12 for R2, 9 for R3, 10 for R4, 10 for R5a, 11 for R5b-1, 11 for R5b-2, 11 for R5b-3, 11 for R6, 10 for R7-1, 9 for R7-2, 8 for R7-3, 8 for R7-4, 8 for R7-5, 6 for R7-6) and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them. -/

open Polynomial Finset Filter Topology Asymptotics JensenPolya XiJensenLarge PartitionsJensen

namespace StatementPlant

/-- The smooth-model lemma with `β ≤ 2` (β = 2 admitted): `β < 2` must be used. -/
theorem smoothBetaTwo {α : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hα : ∀ᶠ n in atTop, 0 < α n) {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ d Λ)
    {β c C : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) (hc : 0 < c)
    (hupper : ∀ k ∈ Icc 2 d, ∀ᶠ x in atTop, |iteratedDeriv k Λ x| ≤ C * x ^ (β - k))
    (hlower : ∀ᶠ x in atTop, iteratedDeriv 2 Λ x ≤ -c * x ^ (β - 2))
    (hε : (fun n : ℕ => Real.log (α n) - Λ n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((β - 2) * d / 2))) :
    HasGORZExpansion α d :=
  hasGORZExpansion_of_smooth_model hd hα hΛ hβ0 hβ2 hc hupper hlower hε

/-- The smooth-model lemma with `0 ≤ β`: `0 < β` must be used. -/
theorem smoothBetaZero {α : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hα : ∀ᶠ n in atTop, 0 < α n) {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ d Λ)
    {β c C : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) (hc : 0 < c)
    (hupper : ∀ k ∈ Icc 2 d, ∀ᶠ x in atTop, |iteratedDeriv k Λ x| ≤ C * x ^ (β - k))
    (hlower : ∀ᶠ x in atTop, iteratedDeriv 2 Λ x ≤ -c * x ^ (β - 2))
    (hε : (fun n : ℕ => Real.log (α n) - Λ n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((β - 2) * d / 2))) :
    HasGORZExpansion α d :=
  hasGORZExpansion_of_smooth_model hd hα hΛ hβ0 hβ2 hc hupper hlower hε

/-- The smooth-model lemma with `0 ≤ c` (no strict concavity). -/
theorem smoothNoConcavity {α : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hα : ∀ᶠ n in atTop, 0 < α n) {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ d Λ)
    {β c C : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hc : 0 ≤ c)
    (hupper : ∀ k ∈ Icc 2 d, ∀ᶠ x in atTop, |iteratedDeriv k Λ x| ≤ C * x ^ (β - k))
    (hlower : ∀ᶠ x in atTop, iteratedDeriv 2 Λ x ≤ -c * x ^ (β - 2))
    (hε : (fun n : ℕ => Real.log (α n) - Λ n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((β - 2) * d / 2))) :
    HasGORZExpansion α d :=
  hasGORZExpansion_of_smooth_model hd hα hΛ hβ0 hβ2 hc hupper hlower hε

/-- The smooth-model lemma with the error only `o(n^((β−2)(d−1)/2))`. -/
theorem smoothWeakError {α : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hα : ∀ᶠ n in atTop, 0 < α n) {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ d Λ)
    {β c C : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hc : 0 < c)
    (hupper : ∀ k ∈ Icc 2 d, ∀ᶠ x in atTop, |iteratedDeriv k Λ x| ≤ C * x ^ (β - k))
    (hlower : ∀ᶠ x in atTop, iteratedDeriv 2 Λ x ≤ -c * x ^ (β - 2))
    (hε : (fun n : ℕ => Real.log (α n) - Λ n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((β - 2) * (d - 1) / 2))) :
    HasGORZExpansion α d :=
  hasGORZExpansion_of_smooth_model hd hα hΛ hβ0 hβ2 hc hupper hlower hε

/-- The interpolation step with `Δ²L + 2δ² = O(δ²)` only. -/
theorem fwdDiffBigO {α : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hα : ∀ᶠ n in atTop, 0 < α n) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (h2 : (fun n => (fwdDiff 1)^[2] (fun m => Real.log (α m)) n + 2 * δ n ^ 2) =O[atTop]
      (fun n => δ n ^ 2))
    (hk : ∀ k ∈ Icc 3 d, (fun n => (fwdDiff 1)^[k] (fun m => Real.log (α m)) n) =o[atTop]
      (fun n => δ n ^ k)) :
    HasGORZExpansion α d :=
  hasGORZExpansion_of_fwdDiff hd hα hδ hδpos h2 hk

/-- The interpolation step with the higher differences controlled only from `k = 4`. -/
theorem fwdDiffFromFour {α : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hα : ∀ᶠ n in atTop, 0 < α n) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (h2 : (fun n => (fwdDiff 1)^[2] (fun m => Real.log (α m)) n + 2 * δ n ^ 2) =o[atTop]
      (fun n => δ n ^ 2))
    (hk : ∀ k ∈ Icc 4 d, (fun n => (fwdDiff 1)^[k] (fun m => Real.log (α m)) n) =o[atTop]
      (fun n => δ n ^ k)) :
    HasGORZExpansion α d :=
  hasGORZExpansion_of_fwdDiff hd hα hδ hδpos h2 hk

/-- The mean value point in `[x, x + k/2]`. -/
theorem mvtHalfInterval (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (x : ℝ) :
    ∃ ξ ∈ Set.Icc x (x + k / 2), (fwdDiff (1 : ℝ))^[k] f x = iteratedDeriv k f ξ :=
  exists_fwdDiff_iter_eq_iteratedDeriv k hf x

/-- The bridge without `p ≠ 0` (`p = 0` is a counterexample). -/
theorem bridgeNoNonzero {p : ℝ[X]} :
    IsHyperbolic p ↔ p.roots.card = p.natDegree := isHyperbolic_iff_card_roots ‹_›

/-- Degree `d ≤ 2` is not free. -/
theorem leOneTwo (α : ℕ → ℝ) {d : ℕ} (hd : d ≤ 2) : HasGORZExpansion α d :=
  hasGORZExpansion_of_le_one α hd

/-- Eventual nonnegativity in place of positivity. -/
theorem assembledNonneg {α : ℕ → ℝ} {d : ℕ} (hα : ∀ᶠ n in atTop, 0 ≤ α n)
    (h : HasGORZExpansion α d) :
    ∀ᶠ n in atTop, (jensenPoly α d n).roots.card = (jensenPoly α d n).natDegree :=
  eventually_card_roots_of_hasGORZ hα h

/-- R2: Leibniz with `β * γ` in place of `β + γ`. -/
theorem r2MulExponent {β γ : ℝ} {d : ℕ} {f g : ℝ → ℝ} (hf : InS β d f) (hg : InS γ d g) :
    InS (β * γ) d (fun x => f x * g x) :=
  hf.mul hg

/-- R2: `x^γ ∈ S_β` with the order of `γ, β` reversed. -/
theorem r2RpowAbove {γ β : ℝ} (hγ : β ≤ γ) (d : ℕ) : InS β d (fun x => x ^ γ) :=
  inS_rpow hγ d

/-- R2: `log ∈ S_ε` with `ε = 0` admitted. -/
theorem r2LogEpsNonneg {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) : InS ε d Real.log :=
  inS_log hε d

/-- R2: `1/g` with `c ≥ 0` (no lower bound away from 0). -/
theorem r2InvNonneg {d : ℕ} {g : ℝ → ℝ} (hg : InS 0 d g) {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ᶠ x in atTop, c ≤ g x) : InS 0 d (fun x => (g x)⁻¹) :=
  InS.inv hg hc hev

/-- R2: `log (1 + h)` with `η = 0` admitted. -/
theorem r2LogOneAddEtaZero {η : ℝ} (hη : 0 ≤ η) {d : ℕ} {h : ℝ → ℝ} (hh : InS (-η) d h) :
    InS (-η) d (fun x => Real.log (1 + h x)) :=
  InS.log_one_add hη hh

/-- R2: the derivative keeps the order `d + 1` (one is lost). -/
theorem r2DerivKeepsOrder {β : ℝ} {d : ℕ} {f : ℝ → ℝ} (hf : InS β (d + 1) f) :
    InS (β - 1) (d + 1) (deriv f) :=
  hf.deriv_mem

/-- R2: the antiderivative gains two orders (one is gained). -/
theorem r2OfDerivTwoOrders {β : ℝ} {d : ℕ} {f : ℝ → ℝ} {a C₀ : ℝ}
    (hdf : DifferentiableOn ℝ f (Set.Ioi a)) (h0 : ∀ x, a < x → |f x| ≤ C₀ * x ^ β)
    (hf' : InS (β - 1) d (deriv f)) : InS β (d + 2) f :=
  InS.of_deriv hdf h0 hf'

/-- R2: the cutoff glue agreeing already from `x₀` (it agrees from `x₁ > x₀`). -/
theorem r2GlueAtEdge {f : ℝ → ℝ} {x₀ x₁ : ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f (Set.Ioi x₀))
    (h01 : x₀ < x₁) : ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ Set.EqOn g f (Set.Ici x₀) :=
  exists_contDiff_eqOn hf h01

/-- R2: the half-line mean value form at `x = x₀` (needs `x₀ < x`). -/
theorem r2MvtAtEdge {k : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffOn ℝ k f (Set.Ioi x₀)) {x : ℝ} (hx : x₀ ≤ x) :
    ∃ ξ ∈ Set.Icc x (x + k), (fwdDiff (1 : ℝ))^[k] f x = iteratedDeriv k f ξ :=
  exists_fwdDiff_iter_eq_iteratedDeriv_of_contDiffOn hf hx

/-- R2: the Hardy–Ramanujan shape in `S_{1/4}` (it is `S_{1/2}`). -/
theorem r2HrQuarter (d : ℕ) : InS (1 / 4) d hrModel :=
  inS_hrModel d

/-- R2: `hrModel'' ≤ −(π√(2/3)/2) x^{−3/2}` (false: the true coefficient is `/4`). -/
theorem r2HrConcaveHalf : ∀ᶠ x in atTop, iteratedDeriv 2 hrModel x ≤ -(hrCoeff / 2) * x ^ ((1 / 2 : ℝ) - 2) :=
  hrModel_concave

/-- R2: the `S_β` route with `β = 2` admitted. -/
theorem r2InSBetaTwo {α : ℕ → ℝ} {d : ℕ} (hα : ∀ᶠ n in atTop, 0 < α n)
    {Λ : ℝ → ℝ} {β c : ℝ} (hΛ : InS β d Λ) (hβ0 : 0 < β) (hβ2 : β ≤ 2) (hc : 0 < c)
    (hlower : ∀ᶠ x in atTop, iteratedDeriv 2 Λ x ≤ -c * x ^ (β - 2))
    (hε : (fun n : ℕ => Real.log (α n) - Λ n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((β - 2) * d / 2))) :
    ∀ᶠ n in atTop, (jensenPoly α d n).roots.card = (jensenPoly α d n).natDegree :=
  eventually_card_roots_of_InS hα hΛ hβ0 hβ2 hc hlower hε

/-- R3: composition with `κ √x` admitting `κ = 0` (needs `0 < κ`). -/
theorem r3SqrtKappaZero {κ : ℝ} (hκ : 0 ≤ κ) {d : ℕ} {γ : ℝ} {h : ℝ → ℝ} (hh : InS γ d h) :
    InS (γ / 2) d (fun x => h (κ * Real.sqrt x)) :=
  hh.comp_sqrt hκ

/-- R3: composition with `κ √x` landing in `S_{γ/4}` (it is `S_{γ/2}`). -/
theorem r3SqrtQuarter {κ : ℝ} (hκ : 0 < κ) {d : ℕ} {γ : ℝ} {h : ℝ → ℝ} (hh : InS γ d h) :
    InS (γ / 4) d (fun x => h (κ * Real.sqrt x)) :=
  hh.comp_sqrt hκ

/-- R3: the `√x` concavity criterion with `γ = 1/2` admitted. -/
theorem r3ConcaveGammaHalf {a γ C x₀ : ℝ} (ha : 0 < a) (hγ : γ ≤ 1 / 2) {Λ R : ℝ → ℝ}
    (hR : ContDiffOn ℝ 2 R (Set.Ioi x₀))
    (hRb : ∀ x, x₀ < x → |iteratedDeriv 2 R x| ≤ C * x ^ (γ - 2))
    (heq : Set.EqOn Λ (fun x => a * x ^ (1 / 2 : ℝ) + R x) (Set.Ioi x₀)) :
    ∀ᶠ x in atTop, iteratedDeriv 2 Λ x ≤ -(a / 8) * x ^ ((1 / 2 : ℝ) - 2) :=
  concave_of_sqrt_main ha hγ hR hRb heq

/-- R3: the moment bound at `z = 0` admitted (needs `0 < z`). -/
theorem r3MomentZeroZ {a : ℝ} (ha : 0 ≤ a) (j : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    bM a j z ≤ bK a j * z ^ (-(j : ℝ)) :=
  bM_le ha j hz

/-- R3: the moment bound one power stronger, `z^{−j−1}` (false: `M_j ≍ z^{−j}`). -/
theorem r3MomentOneMore {a : ℝ} (ha : 0 ≤ a) (j : ℕ) {z : ℝ} (hz : 0 < z) :
    bM a j z ≤ bK a j * z ^ (-(j : ℝ) - 1) :=
  bM_le ha j hz

/-- R3: `M_j ∈ S_{−j−1}` (it is `S_{−j}`). -/
theorem r3MomentClass {a : ℝ} (ha : 0 ≤ a) (d j : ℕ) : InS (-(j : ℝ) - 1) d (bM a j) :=
  inS_bM ha d j

/-- R3: the Bessel model in `S_{1/4}` (it is `S_{1/2}`). -/
theorem r3ModelQuarter {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (d : ℕ) :
    InS (1 / 4) d (besselModel a κ) :=
  inS_besselModel ha hκ d

/-- R3: Bessel-model concavity with `κ = 0` admitted. -/
theorem r3ConcaveKappaZero {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    ∀ᶠ x in atTop, iteratedDeriv 2 (besselModel a κ) x ≤ -(κ / 8) * x ^ ((1 / 2 : ℝ) - 2) :=
  besselModel_concave ha hκ

/-- R3: the colored-model route with error only `o(n^{−3(d−1)/4})`. -/
theorem r3ColoredWeakError {r : ℕ} (hr : 1 ≤ r) {α : ℕ → ℝ} {d : ℕ} {c : ℝ}
    (hα : ∀ᶠ n in atTop, 0 < α n)
    (hε : (fun n : ℕ => Real.log (α n) - (c + coloredModel r n)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 / 2 - 2 : ℝ) * (d - 1) / 2))) :
    ∀ᶠ n in atTop, (jensenPoly α d n).roots.card = (jensenPoly α d n).natDegree :=
  eventually_card_roots_of_coloredModel hr hα hε

section R4
open Complex
open scoped Real

/-- R4: the transformation with `0 ≤ Re τ` admitted (needs `0 < Re τ`). -/
theorem r4TransformRe {τ : ℂ} (hτ : 0 ≤ τ.re) :
    partGen (cexp (-τ)) =
      (τ / (2 * π)) ^ (2⁻¹ : ℂ) * cexp (π ^ 2 / (6 * τ) - τ / 24) * partGen (cexp (-(4 * π ^ 2 / τ))) :=
  partGen_transform hτ

/-- R4: the transformation with `e^{−π²/(6τ)}` (false: at `τ = 2π` it would force `e^{−π/6} = 1`). -/
theorem r4TransformSign {τ : ℂ} (hτ : 0 < τ.re) :
    partGen (cexp (-τ)) =
      (τ / (2 * π)) ^ (2⁻¹ : ℂ) * cexp (-(π ^ 2 / (6 * τ)) - τ / 24) * partGen (cexp (-(4 * π ^ 2 / τ))) :=
  partGen_transform hτ

/-- R4: the transformation without the factor `(τ/2π)^{1/2}` (false). -/
theorem r4TransformNoSqrt {τ : ℂ} (hτ : 0 < τ.re) :
    partGen (cexp (-τ)) =
      cexp (π ^ 2 / (6 * τ) - τ / 24) * partGen (cexp (-(4 * π ^ 2 / τ))) :=
  partGen_transform hτ

/-- R4: tail bound `‖F(q) − 1‖ ≤ ‖q‖/2` (false: `F(q) − 1 = q + O(q²)`). -/
theorem r4TailHalf {q : ℂ} (hq : ‖q‖ ≤ 1 / 8) : ‖partGen q - 1‖ ≤ 1 / 2 * ‖q‖ :=
  norm_partGen_sub_one_le hq

/-- R4: main term with error `4 e^{−2 Re(4π²/τ)}` (false: the error is `≍ e^{−Re(4π²/τ)}`). -/
theorem r4MainDouble {τ : ℂ} (hτ : 0 < τ.re) (hd : 3 ≤ (4 * π ^ 2 / τ).re) :
    ∃ E : ℂ, ‖E‖ ≤ 4 * Real.exp (-(2 * (4 * π ^ 2 / τ).re)) ∧
      partGen (cexp (-τ)) = (τ / (2 * π)) ^ (2⁻¹ : ℂ) * cexp (π ^ 2 / (6 * τ) - τ / 24) * (1 + E) :=
  partGen_main hτ hd

/-- R4: cone bound with `e^{−4π²/Re τ}` (the `1 + M²` dropped; false off the real axis). -/
theorem r4ConeNoM {M : ℝ} {τ : ℂ} (hτ : 0 < τ.re) (hcone : |τ.im| ≤ M * τ.re)
    (hsmall : τ.re ≤ 4 * π ^ 2 / (3 * (1 + M ^ 2))) :
    ∃ E : ℂ, ‖E‖ ≤ 4 * Real.exp (-(4 * π ^ 2 / τ.re)) ∧
      partGen (cexp (-τ)) = (τ / (2 * π)) ^ (2⁻¹ : ℂ) * cexp (π ^ 2 / (6 * τ) - τ / 24) * (1 + E) :=
  partGen_cone hτ hcone hsmall

/-- R4: the `r`-th power with `(τ/2π)^r` in place of `(τ/2π)^{r/2}` (false). -/
theorem r4PowFull (r : ℕ) {τ E : ℂ}
    (hF : partGen (cexp (-τ)) = (τ / (2 * π)) ^ (2⁻¹ : ℂ) * cexp (π ^ 2 / (6 * τ) - τ / 24) * (1 + E)) :
    partGen (cexp (-τ)) ^ r =
      (τ / (2 * π)) ^ (r : ℂ) * cexp (r * (π ^ 2 / (6 * τ) - τ / 24)) * (1 + E) ^ r :=
  partGen_pow_eq r hF

/-- R4: `F` positive real on `[0, 1]` (false at `1`, where the product is `0`). -/
theorem r4OfRealOne {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ p : ℝ, 0 < p ∧ partGen (x : ℂ) = p :=
  partGen_ofReal h0 h1

/-- R4: real bound with `|e| ≤ 8 e^{−8π²/y}` (false: `e ≍ e^{−4π²/y}`). -/
theorem r4RealDouble {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ∃ e : ℝ, |e| ≤ 8 * Real.exp (-(8 * π ^ 2 / y)) ∧
      partGen (cexp (-(y : ℂ))) =
        (Real.exp (π ^ 2 / (6 * y) + 1 / 2 * Real.log (y / (2 * π)) - y / 24 + e) : ℝ) :=
  partGen_real hy hy1

/-- R4: real bound with `log(y/2π)` in place of `½ log(y/2π)` (false). -/
theorem r4RealFullLog {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ∃ e : ℝ, |e| ≤ 8 * Real.exp (-(4 * π ^ 2 / y)) ∧
      partGen (cexp (-(y : ℂ))) =
        (Real.exp (π ^ 2 / (6 * y) + Real.log (y / (2 * π)) - y / 24 + e) : ℝ) :=
  partGen_real hy hy1

end R4

section R5a
open Complex
open scoped Real

/-- R5a: power series summing to `F(q)^r · q` (false at `q = 0`: the sum is `C_r(0) = F(0)^r = 1`). -/
theorem r5aSumTimesQ (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n ↦ coef r n * q ^ n) (partGen q ^ r * q) :=
  hasSum_coef r hq

/-- R5a: power series on `‖q‖ ≤ 1` (false: diverges at `q = 1`). -/
theorem r5aSumClosed (r : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    HasSum (fun n ↦ coef r n * q ^ n) (partGen q ^ r) :=
  hasSum_coef r hq

/-- R5a: Cauchy formula without `(2π)⁻¹` (false: `r = n = 0` gives `1 = 2π`). -/
theorem r5aCauchyNoNorm (r n : ℕ) {y : ℝ} (hy : 0 < y) :
    coef r n = ∫ θ in (-π)..π, partGen (cexp (-(y + θ * I))) ^ r * cexp (n * (y + θ * I)) :=
  coef_eq_integral r n hy

/-- R5a: Cauchy formula with `e^{−n(y+iθ)}` (false: it picks the coefficient of `q^{−n}`, `0` for `n ≥ 1`). -/
theorem r5aCauchySign (r n : ℕ) {y : ℝ} (hy : 0 < y) :
    coef r n = (2 * π)⁻¹ * ∫ θ in (-π)..π, partGen (cexp (-(y + θ * I))) ^ r * cexp (-(n * (y + θ * I))) :=
  coef_eq_integral r n hy

/-- R5a: Cauchy formula at `y = 0` admitted (false: the circle `|q| = 1` is the natural boundary, `F` is `0⁻¹ = 0` at `q = 1`). -/
theorem r5aCauchyYZero (r n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    coef r n = (2 * π)⁻¹ * ∫ θ in (-π)..π, partGen (cexp (-(y + θ * I))) ^ r * cexp (n * (y + θ * I)) :=
  coef_eq_integral r n hy

/-- R5a: per-factor bound with saving `2(‖x‖ − Re x)` (false at `x = iε`: the true log-saving is `ε + ε² + O(ε³)`). -/
theorem r5aFactorDouble {x : ℂ} (hx : ‖x‖ < 1) :
    1 - ‖x‖ ≤ ‖1 - x‖ * Real.exp (-(2 * (‖x‖ - x.re))) :=
  one_sub_norm_le hx

/-- R5a: Lambert saving without the `Re(q/(1−q))` term (false at real `q = ρ > 0`). -/
theorem r5aLambertNoRe {q : ℂ} (hq : ‖q‖ < 1) :
    ‖partGen q‖ ≤ ‖partGen (‖q‖ : ℂ)‖ * Real.exp (-(‖q‖ / (1 - ‖q‖))) :=
  norm_partGen_le hq

/-- R5a: minor-arc saving `≥ 2/y` (false at `|θ| = y`: the saving is `≈ 1/(2y)`). -/
theorem r5aSavingTwo {y θ : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hθ1 : y ≤ |θ|) (hθ2 : |θ| ≤ π) :
    2 / y ≤ Real.exp (-y) / (1 - Real.exp (-y)) - (cexp (-(y + θ * I)) / (1 - cexp (-(y + θ * I)))).re :=
  minorArc_saving hy hy2 hθ1 hθ2

/-- R5a: minor arc without `y ≤ |θ|` (false at `θ = 0`). -/
theorem r5aMinorAtZero {y θ : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hθ1 : 0 ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖partGen (cexp (-(y + θ * I)))‖ ≤ ‖partGen (cexp (-(y : ℂ)))‖ * Real.exp (-(1 / (8 * y))) :=
  minorArc hy hy2 hθ1 hθ2

/-- R5a: `r`-th power with saving `(r+1)/(8y)` (false at `r = 0`: `1 ≤ e^{−1/(8y)}`). -/
theorem r5aMinorPowSucc (r : ℕ) {y θ : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hθ1 : y ≤ |θ|)
    (hθ2 : |θ| ≤ π) :
    ‖partGen (cexp (-(y + θ * I))) ^ r‖ ≤
      ‖partGen (cexp (-(y : ℂ)))‖ ^ r * Real.exp (-((r + 1) / (8 * y))) :=
  minorArc_pow r hy hy2 hθ1 hθ2

end R5a

section R5b
open scoped Nat

/-- R5b: recurrence with `− w·bT(s+2)` (false at `s = 0`, `w = 1`: `bT 0 1 = bT 2 1 > 0`). -/
theorem r5bRecSign (s w : ℝ) :
    bT s w = s * bT (s + 1) w - w * bT (s + 2) w :=
  bT_rec s w

/-- R5b: defect recurrence with `+ν bH ν` (false at `ν = 1/2`: it would give `bH (3/2) = bH(1/2)/2 − √w bH(1/2)` with the wrong sign). -/
theorem r5bHRecSign {w : ℝ} (hw : 0 < w) (ν : ℝ) :
    bH (ν + 1) w = ν * bH ν w + w * bH (ν - 1) w :=
  bH_rec hw ν

/-- R5b: `bH (1/2) w = e^{+2√w}/√π` (false: `cosh − sinh = e^{−x}`). -/
theorem r5bHalfPlus {w : ℝ} (hw : 0 ≤ w) : bH (1 / 2) w = Real.exp (2 * √w) / √Real.pi :=
  bH_half hw

/-- R5b: `bH (1/2) w = e^{−2√w}` without `1/√π` (false at `w = 0`: `bH (1/2) 0 = 1/√π`). -/
theorem r5bHalfNoPi {w : ℝ} (hw : 0 ≤ w) : bH (1 / 2) w = Real.exp (-(2 * √w)) :=
  bH_half hw

/-- R5b: moment recurrence with `2a + 2k + 1` (false at `a = k = 0`: `M₁(0) = 2/3`, `M₀(0) = 2`). -/
theorem r5bMomSucc {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    bMom a (k + 1) * (2 * a + 2 * k + 1) = (2 * k + 1) * bMom a k :=
  bMom_succ ha k

/-- R5b: `M₀(a) > 0` for `a ≥ −1` (false at `a = −1`: `(1−t²)⁻¹` is not integrable, the integral is `0`). -/
theorem r5bMomNeg {a : ℝ} (ha : -1 ≤ a) : 0 < bMom a 0 :=
  bMom_zero_pos ha

/-- R5b: positive representation without `Γ(a+3/2)` (false at `a = 0`, `z = 0`: it says `Γ(3/2) = 1`). -/
theorem r5bPosRepNoGamma {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    besselInt a z = bMom a 0 * bT (a + 3 / 2) (z ^ 2 / 4) :=
  besselInt_eq_bT ha z

/-- R5b: positive representation at `z²/2` (false: the `k = 1` coefficients differ by 2). -/
theorem r5bPosRepHalf {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    besselInt a z = bMom a 0 * Real.Gamma (a + 3 / 2) * bT (a + 3 / 2) (z ^ 2 / 2) :=
  besselInt_eq_bT ha z

/-- R5b: the major-arc series at `+r/2` (false for `r ≥ 1`: `bT (1/2)` and `bT (−1/2)` differ). -/
theorem r5bNegHalfOrder (r : ℕ) {w : ℝ} (hw : 0 < w) :
    bT ((r : ℝ) / 2) w = w ^ ((r : ℝ) / 2 + 1) * besselInt (((r : ℝ) + 1) / 2) (2 * √w) /
      (bMom (((r : ℝ) + 1) / 2) 0 * Real.Gamma ((r : ℝ) / 2 + 2)) + bH ((r : ℝ) / 2 + 1) w :=
  bT_neg_half_eq r hw

/-- R5b: reflection bound with `e^{−4√w}` (false for `r = 1`: `|bH (3/2) w| ≍ √w e^{−2√w}`). -/
theorem r5bDefectFour (r : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    |bH ((r : ℝ) / 2 + 1) w| ≤ (r + 2)! * (w + 1) ^ (r + 1) * Real.exp (-(4 * √w)) :=
  abs_bH_le r hw

/-- R5b: lower bound `e^{z+1}` (false at `a = 0`, `z = 1`: `e² > 2 sinh 1`). -/
theorem r5bLowerPlus {a z : ℝ} (ha : 0 ≤ a) (hz : 1 ≤ z) :
    Real.exp (z + 1) * (z⁻¹ ^ (a + 1) / (a + 1)) ≤ besselInt a z :=
  le_besselInt ha hz

end R5b

section R5b2
open MeasureTheory Set Complex

/-- R5b-2: Laplace transform with `τ^{+a}` (false at `a = 1`, `τ = 2`: `1/2 ≠ 2`). -/
theorem r5b2LaplaceSign {a : ℂ} (ha : 0 < a.re) {τ : ℂ} (hτ : 0 < τ.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) * cexp (-(τ * u)) = Complex.Gamma a * τ ^ a :=
  laplace_cpow ha hτ

/-- R5b-2: Laplace transform for `Re τ ≥ 0` (false at `τ = 0`: the integral diverges, Lean's value is `0`). -/
theorem r5b2LaplaceRe {a : ℂ} (ha : 0 < a.re) {τ : ℂ} (hτ : 0 ≤ τ.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) * cexp (-(τ * u)) = Complex.Gamma a * τ ^ (-a) :=
  laplace_cpow ha hτ

/-- R5b-2: Hankel with `Γ(s)` in place of `1/Γ(s)` (false at `s = 3`, `m = 1`: `1/2 ≠ 2`). -/
theorem r5b2HankelGamma {s y m : ℝ} (hs : 1 < s) (hy : 0 < y) (hm : 0 < m) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ, tauL y θ ^ (-(s : ℂ)) * cexp (m * tauL y θ) =
      ((m ^ (s - 1) * Real.Gamma s : ℝ) : ℂ) :=
  integral_line_cpow_exp hs hy hm

/-- R5b-2: Hankel at `s ≥ 1` (false at `s = 1`: `|τ|^{−1}` is not integrable, Lean's integral is `0`, the right side `1`). -/
theorem r5b2HankelOne {s y m : ℝ} (hs : 1 ≤ s) (hy : 0 < y) (hm : 0 < m) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ, tauL y θ ^ (-(s : ℂ)) * cexp (m * tauL y θ) =
      ((m ^ (s - 1) * (Real.Gamma s)⁻¹ : ℝ) : ℂ) :=
  integral_line_cpow_exp hs hy hm

/-- R5b-2: full-line integral `= bT(s, Am)` without `m^{s−1}` (false at `A = 0`, `s = 3`, `m = 2`). -/
theorem r5b2SeriesNoPow (A : ℝ) {m y s : ℝ} (hs : 1 < s) (hy : 0 < y) (hm : 0 < m) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ, vInt A m y s θ = (bT s (A * m) : ℂ) :=
  integral_vInt_line A hs hy hm

/-- R5b-2: tail bound with `e^{A/(4y)}` (false for large `A`: the tail near `|θ| = y` carries `e^{A/(2y)}`). -/
theorem r5b2TailQuarter {A m y s : ℝ} (hA : 0 ≤ A) (hs : 1 < s) (hy : 0 < y) (hm : 0 < m) :
    ‖(sSer A m s : ℂ) - iArc A m y s‖ ≤
      Real.exp (A / (4 * y) + m * y) * y ^ (1 - s) / (Real.pi * (s - 1)) :=
  norm_sSer_sub_iArc_le hA hs hy hm

/-- R5b-2: finite-arc recurrence with `− A I_y(s+2)` (false: `d/dθ e^{A/τ}` contributes `−A τ^{−2}`, i.e. `+A I_y(s+2)` on the right). -/
theorem r5b2RecSign (A m : ℝ) {y : ℝ} (hy : 0 < y) (s : ℝ) :
    (m : ℂ) * iArc A m y s = s * iArc A m y (s + 1) - A * iArc A m y (s + 2) + bArc A m y s :=
  iArc_rec A m hy s

/-- R5b-2: finite-arc recurrence without the boundary term (false: `B_y(s) ≠ 0` in general). -/
theorem r5b2RecNoBoundary (A m : ℝ) {y : ℝ} (hy : 0 < y) (s : ℝ) :
    (m : ℂ) * iArc A m y s = s * iArc A m y (s + 1) + A * iArc A m y (s + 2) :=
  iArc_rec A m hy s

/-- R5b-2: boundary bound with `y^{−s}` (false for `s < 0`: `|τ_±| = √2 y`). -/
theorem r5b2BoundaryNoSqrt {A y : ℝ} (m : ℝ) (hA : 0 ≤ A) (hy : 0 < y) (s : ℝ) :
    ‖bArc A m y s‖ ≤ y ^ (-s) * Real.exp (A / (2 * y) + m * y) / Real.pi :=
  norm_bArc_le m hA hy s

/-- R5b-2: descent bound `δ + β` without the step count `k` (false: errors add up over the steps). -/
theorem r5b2DescentNoK {D B : ℝ → ℂ} {m A s₀ δ β : ℝ} (hm : 1 ≤ m) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hrec : ∀ t, (m : ℂ) * D t = t * D (t + 1) + A * D (t + 2) + B t)
    (h0 : ‖D s₀‖ ≤ δ) (h1 : ‖D (s₀ + 1)‖ ≤ δ) (k : ℕ)
    (hsize : ∀ j : ℕ, j < k → |s₀ - (j + 1)| + A ≤ m)
    (hB : ∀ j : ℕ, j < k → ‖B (s₀ - (j + 1))‖ ≤ β) :
    ‖D (s₀ - k)‖ ≤ δ + β ∧ ‖D (s₀ - k + 1)‖ ≤ δ + β :=
  descent_bound hm hA hβ hrec h0 h1 k hsize hB

/-- R5b-2: saddle exponent `2√(Am)` (false at `A = m = 1`: `3/2 ≠ 2`). -/
theorem r5b2SaddleTwo {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    A / (2 * √(A / m)) + m * √(A / m) = 2 * √(A * m) :=
  saddle_exp hA hm

end R5b2

section R5b3
open Complex

/-- R5b-3: `c'_r > 0` for `r ≥ 0` (false at `r = 0`: `A = 0`, so `c'_0 = 0`). -/
theorem r5b3CPrimeZero {r : ℕ} (hr : 0 ≤ r) : 0 < cPrime r :=
  cPrime_pos hr

/-- R5b-3: `(τ/2π)^{r/2} = (2π)^{+r/2} τ^{r/2}` (false at `r = 2`, `τ = 1`: `1/(2π) ≠ 2π`). -/
theorem r5b3TauPowSign {τ : ℂ} (hτ : τ ≠ 0) (r : ℕ) :
    (τ / (2 * Real.pi)) ^ ((r : ℂ) / 2) =
      (((2 * Real.pi) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * τ ^ (-(((-((r : ℝ) / 2)) : ℝ) : ℂ)) :=
  tau_div_cpow hτ r

/-- R5b-3: major-arc error `4e^{−4π²/y}` (false at `θ = y`: there `Re(4π²/τ) = 2π²/y`, and `E ≈ −e^{−4π²/τ}`). -/
theorem r5b3MajorRate (r n : ℕ) {y θ : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hθ : |θ| ≤ y) :
    ∃ E : ℂ, ‖E‖ ≤ 4 * Real.exp (-(4 * Real.pi ^ 2 / y)) ∧
      partGen (cexp (-tauL y θ)) ^ r * cexp (n * tauL y θ) =
        (((2 * Real.pi) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) *
          vInt (cA r) ((n : ℝ) - r / 24) y (-((r : ℝ) / 2)) θ * (1 + E) ^ r :=
  major_pt r n hy hy1 hθ

/-- R5b-3: `‖(1+E)^r − 1‖ ≤ r‖E‖` (false at `E = 1`, `r = 2`: `3 > 2`). -/
theorem r5b3PowSubOne {E : ℂ} (hE : ‖E‖ ≤ 1) (r : ℕ) :
    ‖(1 + E) ^ r - 1‖ ≤ r * ‖E‖ :=
  norm_one_add_pow_sub_one_le hE r

/-- R5b-3: `4e^{−x} ≤ 1` for `x ≥ 1` (false at `x = 1`: `4/e > 1`). -/
theorem r5b3ExpQuarter {x : ℝ} (hx : 1 ≤ x) : 4 * Real.exp (-x) ≤ 1 :=
  exp_neg_le_quarter hx

/-- R5b-3: `P_r(y) ≤ (2r+12) y^{−2}` for `y ≤ 1` (false at `r = 40`, `y = 1`: `(√2)^{20} = 1024`). -/
theorem r5b3PrLeOne (r : ℕ) {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 1) : Pr r y ≤ (2 * r + 12) * y ^ (-(2 : ℝ)) :=
  Pr_le r hy hy2

/-- R5b-3: `A/y + my = 3√(Am)` at the saddle (false at `A = m = 1`: `2 ≠ 3`). -/
theorem r5b3SaddleThree {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    A / √(A / m) + m * √(A / m) = 3 * √(A * m) :=
  saddle_exp_two hA hm

/-- R5b-3: `κ_r √m = √(Am)` (false at `r = m = 1`: the factor 2 is needed). -/
theorem r5b3KappaNoTwo (r : ℕ) {m : ℝ} (hm : 0 ≤ m) : coloredKappa r * √m = √(cA r * m) :=
  coloredKappa_mul_sqrt r hm

/-- R5b-3: `(2π)^{−r/2} S(−r/2, m) = c'_r besselInt(…)` with no reflection defect (false at `r = 1`: `bH(3/2, Am) ≠ 0`). -/
theorem r5b3SerNoDefect (r : ℕ) (hr : 1 ≤ r) {m : ℝ} (hm : 0 < m) :
    (2 * Real.pi) ^ (-((r : ℝ) / 2)) * sSer (cA r) m (-((r : ℝ) / 2)) =
      cPrime r * besselInt (((r : ℝ) + 1) / 2) (2 * √(cA r * m)) :=
  sSer_neg_half_eq r hr hm

/-- R5b-3: the rate for EVERY `c > 0` (false at `r = 1`: `ρ(n) ≈ e^{−1.30√n}`, `s8/assembly_check.out`, so `c = 2` fails). -/
theorem r5b3AsympAnyRate (r : ℕ) (hr : 1 ≤ r) : ∀ c > 0, ∀ᶠ n : ℕ in atTop, ∃ ρ : ℂ,
    ‖ρ‖ ≤ Real.exp (-(c * √n)) ∧
      coef r n = ((cPrime r * besselInt (((r : ℝ) + 1) / 2) (coloredKappa r * √((n : ℝ) - r / 24)) : ℝ) : ℂ) * (1 + ρ) :=
  coef_asymp r hr

/-- R5b-3: the expansion at `√n` instead of `√(n − r/24)` (false: the ratio of the two main terms is `1 + κ_r r/(48√n) + …`, not `1 + O(e^{−c√n})`). -/
theorem r5b3AsympNoShift (r : ℕ) (hr : 1 ≤ r) : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∃ ρ : ℂ,
    ‖ρ‖ ≤ Real.exp (-(c * √n)) ∧
      coef r n = ((cPrime r * besselInt (((r : ℝ) + 1) / 2) (coloredKappa r * √((n : ℝ))) : ℝ) : ℂ) * (1 + ρ) :=
  coef_asymp r hr

end R5b3

section R6

/-- R6: `coef r n` is the count at `n + 1` (false at `r = 1`, `n = 1`: `p(1) = 1`, `p(2) = 2`). -/
theorem r6CntShift (r n : ℕ) : coef r n = (cnt r (n + 1) : ℂ) :=
  coef_eq_cnt r n

/-- R6: `coef r n` is the `(r+1)`-colored count (false at `r = n = 1`: `1 ≠ 2`). -/
theorem r6CntColors (r n : ℕ) : coef r n = (cnt (r + 1) n : ℂ) :=
  coef_eq_cnt r n

/-- R6: `∑ p(n) qⁿ = F(q)²` (false at `q = 1/2`: `F(1/2) > 1`). -/
theorem r6PartGenSquare {q : ℂ} (hq : ‖q‖ < 1) :
    PSum (fun n => (Fintype.card (Nat.Partition n) : ℝ)) q (partGen q ^ 2) :=
  hasSum_card_partition hq

/-- R6: the restricted generating function on the closed disc `‖q‖ ≤ 1` (false at `q = 1`, `P = True`: `∑ p(n)` diverges). -/
theorem r6RestrictedClosedDisc (P : ℕ → Prop) [DecidablePred P] {q : ℂ} (hq : ‖q‖ ≤ 1) {G : ℂ}
    (hG : Tendsto (fun N => ∏ i ∈ range N, facVal P i q) atTop (𝓝 G)) :
    HasSum (fun n => (#(Nat.Partition.restricted n P) : ℂ) * q ^ n) G ∧
      Summable fun n => ‖(#(Nat.Partition.restricted n P) : ℂ) * q ^ n‖ :=
  hasSum_card_restricted P hq hG

/-- R6: split off the first coordinate but cons the second part (false at `k = 0`, `n = 1`, `f x = x 0`: `1 ≠ 0`). -/
theorem r6TupleSwap {M : Type*} [AddCommMonoid M] (k n : ℕ) (f : (Fin (k + 1) → ℕ) → M) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple (k + 1) n, f x =
      ∑ p ∈ antidiagonal n, ∑ y ∈ Finset.Nat.antidiagonalTuple k p.2, f (Fin.cons p.2 y) :=
  sum_antidiagonalTuple_succ k n f

/-- R6: the recurrence with `cnt k p.1` (false at `k = 1`, `n = 1`: `C_2(1) = 2`, the wrong sum is `1`). -/
theorem r6CntSuccSameIndex (k n : ℕ) :
    cnt (k + 1) n = ∑ p ∈ antidiagonal n, cnt k p.1 * Fintype.card (Nat.Partition p.1) :=
  cnt_succ k n

/-- R6: `log C_r(n) = coloredModel r n + O(e^{−c√n})` without `log c'_r` (false: `log c'_r ≠ 0` for `r = 1..4`, `s9/cprime.out`). -/
theorem r6LogNoConst {r : ℕ} (hr : 1 ≤ r) : ∃ c > 0, ∀ᶠ n : ℕ in atTop, 0 < (cnt r n : ℝ) ∧
    |Real.log (cnt r n : ℝ) - coloredModel r n| ≤ 2 * Real.exp (-(c * √n)) :=
  log_cnt_bound hr

/-- R6: `e^{−c√n} = o(n^e)` with `c = 0` admitted (false at `c = 0`, `e = 0`: `1 ≠ o(1)`). -/
theorem r6LittleOZeroRate {c : ℝ} (hc : 0 ≤ c) (e : ℝ) :
    (fun n : ℕ => Real.exp (-(c * √(n : ℝ)))) =o[atTop] fun n : ℕ => (n : ℝ) ^ e :=
  exp_neg_sqrt_isLittleO hc e

/-- R6: the error `e^{−cn}` instead of `e^{−c√n}` (false at `r = 1`: `ρ(n) ≈ e^{−1.30√n}`, `s8/assembly_check.out`). -/
theorem r6AsympLinearRate (r : ℕ) (hr : 1 ≤ r) : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ,
    |ρ| ≤ Real.exp (-(c * n)) ∧
      (cnt r n : ℝ) = cPrime r * besselInt (((r : ℝ) + 1) / 2)
        (coloredKappa r * √((n : ℝ) - r / 24)) * (1 + ρ) :=
  cnt_asymp r hr

/-- R6: the target with `r = 0` admitted. Checks that `1 ≤ r` is used; the statement itself is TRUE at `r = 0` (zero polynomial), so this plant tests the proof, not the mathematics. -/
theorem r6TargetRZero {r : ℕ} (hr : 0 ≤ r)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((∑ x ∈ Finset.Nat.antidiagonalTuple r (n + j),
            ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((∑ x ∈ Finset.Nat.antidiagonalTuple r (n + j),
            ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).natDegree :=
  eventually_jensen_hyperbolic_coloredPartitions hr hd

/-- R6: the target with `natDegree + 1` (false: `roots.card ≤ natDegree` always). -/
theorem r6TargetDegPlusOne {r : ℕ} (hr : 1 ≤ r)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((∑ x ∈ Finset.Nat.antidiagonalTuple r (n + j),
            ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((∑ x ∈ Finset.Nat.antidiagonalTuple r (n + j),
            ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).natDegree + 1 :=
  eventually_jensen_hyperbolic_coloredPartitions hr hd

end R6

section R71

/-- R7-1: `∂_w bT s w = bT s w` (false at `s = 2`, `w = 0`: `bT 3 0 = 1/2 ≠ 1 = bT 2 0`). -/
theorem r71BTDerivSelf (s w : ℝ) : HasDerivAt (fun w => bT s w) (bT s w) w :=
  hasDerivAt_bT s w

/-- R7-1: the base identity with `1 + bM` (false at `z = 0`: LHS `0`, RHS `bT(a+3/2, 0)(1 + bM a 1 0) > 0`). -/
theorem r71BaseSign {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    z / 2 * bT (a + 3 / 2 + 1) (z ^ 2 / 4) = bT (a + 3 / 2) (z ^ 2 / 4) * (1 + bM a 1 z) :=
  bT_base_identity ha z

/-- R7-1: the base identity with `-1/2 ≤ a` admitted. Checks that `0 ≤ a` is used (tests the proof, not the mathematics). -/
theorem r71BaseNegA {a : ℝ} (ha : -(1 / 2) ≤ a) (z : ℝ) :
    z / 2 * bT (a + 3 / 2 + 1) (z ^ 2 / 4) = bT (a + 3 / 2) (z ^ 2 / 4) * (1 - bM a 1 z) :=
  bT_base_identity ha z

/-- R7-1: `E_s ∈ S_{−2}` (false: `E_s(z) z` tends to a nonzero constant, e.g. `ρ_s/√w − 1 ≈ −0.0017` at `w = 10⁴`, `s = 1/6`, `r7s0/maintern_check.out`). -/
theorem r71RatioRateTwo (s : ℝ) (d : ℕ) : InS (-2) d (eT s) :=
  (ratioGood s).2 d

/-- R7-1: `bT(s, Ax) = √A√x(1 + E_s) bT(s+2, Ax)` (false at `A = x = 1`, `s = 1/2`: with the true identity it forces `bT(3/2,1) = bT(5/2,1)`, but `bT(3/2,1) = sinh 2/√π ≈ 2.05` and `bT(5/2,1) ≈ 1.10`). -/
theorem r71RatioIndex {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (s : ℝ) (hT : bT (s + 1) (A * x) ≠ 0) :
    bT s (A * x) = Real.sqrt A * Real.sqrt x * (1 + eT s (2 * Real.sqrt A * Real.sqrt x)) *
      bT (s + 2) (A * x) :=
  bT_eq_ratio hA hx s hT

/-- R7-1: `Q_j ∈ S_{−j}` (false at `j = 1`: `Q_1(x) ≈ √A x^{−1/2}`). -/
theorem r71QRatioRate {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (j d : ℕ) : InS (-(j : ℝ)) d (qRatio A s₀ j) :=
  inS_qRatio hA s₀ j d

/-- R7-1: the model with `q₀ = 0` admitted (false at `q = 0`: `M = 0` is not eventually positive). -/
theorem r71ModelQZero {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (q : ℕ → ℝ) (hq : 0 ≤ q 0) (J : ℕ) :
    ∀ᶠ x in atTop, 0 < partsMain A s₀ q J x :=
  (partsMain_model hA s₀ q hq J).1

/-- R7-1: `log M ∈ S_{1/4}` (false: `log M ≥ √A √x` far out, not `O(x^{1/4})`). -/
theorem r71ModelQuarter {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (q : ℕ → ℝ) (hq : 0 < q 0) (J d : ℕ) :
    InS (1 / 4) d (fun x => Real.log (partsMain A s₀ q J x)) :=
  (partsMain_model hA s₀ q hq J).2.1 d

/-- R7-1: `(log M)'' ≥ c x^{−3/2}` (false: it is `≤ −c' x^{−3/2}`). -/
theorem r71ModelConvex {A : ℝ} (hA : 0 < A) (s₀ : ℝ) (q : ℕ → ℝ) (hq : 0 < q 0) (J : ℕ) :
    ∃ c > 0, ∀ᶠ x in atTop,
      c * x ^ ((1 / 2 : ℝ) - 2) ≤ iteratedDeriv 2 (fun x => Real.log (partsMain A s₀ q J x)) x :=
  (partsMain_model hA s₀ q hq J).2.2

/-- R7-1: concavity with `A = 0` admitted (false at `A = 0`, `J = 0`, `q₀ = 1`, `s₀ = 1/2`: `log M = −(1/2) log x − log Γ(1/2)`, `(log M)'' = x^{−2}/2 > 0`). -/
theorem r71ModelAZero {A : ℝ} (hA : 0 ≤ A) (s₀ : ℝ) (q : ℕ → ℝ) (hq : 0 < q 0) (J : ℕ) :
    ∃ c > 0, ∀ᶠ x in atTop,
      iteratedDeriv 2 (fun x => Real.log (partsMain A s₀ q J x)) x ≤ -c * x ^ ((1 / 2 : ℝ) - 2) :=
  (partsMain_model hA s₀ q hq J).2.2

end R71

section R72

open MeasureTheory

/-- R7-2: end terms with `+` (false at N = 1, `F k = (−1)^k e^{−x}`: `∑ e^{−n} = e/(e−1) ≈ 1.582`, the plant moves the limit by `2 B'_1 F 0 0 = 1`). -/
theorem r72EndSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 +
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: `N = 0` admitted (false at N = 0, `F 0 = e^{−x}`: the formula reads `∑ F 0 n = F 0 0 + ∫F0 − ∫P_0 F0 = 1`, but the sum is `e/(e−1)`). -/
theorem r72NZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : 0 ≤ N) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: remainder without `1/N!` (false at N = 2, `F k = (−1)^k e^{−x}`: the true remainder is `e/(e−1) − 19/12 ≈ −0.00135 ≠ 0`, so doubling it changes the limit). -/
theorem r72NoFactorial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) ) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: `F N` integrability replaced by `F 0` integrability twice. Checks that `hFN` is used (tests the proof, not the mathematics). -/
theorem r72NoFNInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F 0) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: `F k → 0` only for `k = 0`. Checks that `hlim` is used for every `k < N` (tests the proof, not the mathematics). -/
theorem r72LimZeroOnly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, k = 0 → Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: the sum from `n = 1` with the same limit (false at N = 1, `F k = (−1)^k e^{−x}`: the two sums differ by `F 0 0 = 1`). -/
theorem r72SumFromOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 ((n : ℝ) + 1)) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli' (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: `bernoulli` (`B_1 = −1/2`) in place of `bernoulli'` (false at N = 1, `F k = (−1)^k e^{−x}`: the limit moves by `F 0 0 = 1`). -/
theorem r72Bernoulli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} (hN : N ≠ 0) {F : ℕ → ℝ → E}
    (hF : ∀ k < N, ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (F k) (F (k + 1) x) (Set.Ici 0) x)
    (hlim : ∀ k < N, Tendsto (F k) atTop (𝓝 0))
    (hF0 : IntegrableOn (F 0) (Set.Ioi 0)) (hFN : IntegrableOn (F N) (Set.Ioi 0)) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, F 0 n) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), F 0 t) + F 0 0 -
        ∑ k ∈ Finset.range N, ((bernoulli (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) • F k 0 +
        ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ)) • ∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • F N t)) :=
  EMPort.tendsto_sum_range hN hF hlim hF0 hFN

/-- R7-2: `|P_N| ≤ 1` for every `N` (false at N = 20, x = 0: `|B_20| = 174611/330 ≈ 529`). -/
theorem r72BoundOne (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1 ∧ ∀ x : ℝ, |periodizedBernoulli N x| ≤ C :=
  EMPort.exists_abs_periodizedBernoulli_le N

/-- R7-2: remainder bounded by `C ‖∫ g‖` instead of `C ∫ ‖g‖` (false at N = 1, E = ℝ, `g = (t − 1/2) 1_{(0,1]}`: `∫ g = 0` but `∫ P_1 g = ∫_0^1 (t − 1/2)² = 1/12 ≠ 0`). -/
theorem r72BoundNoNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → E, IntegrableOn g (Set.Ioi 0) →
      ‖∫ t in Set.Ioi (0 : ℝ), periodizedBernoulli N t • g t‖ ≤ C * ‖∫ t in Set.Ioi (0 : ℝ), g t‖ :=
  EMPort.exists_norm_integral_Ioi_periodizedBernoulli_smul_le N

end R72

section R73

open MeasureTheory

/-- R7-3: `(a/p + 1/2) log τ` (false: the difference would make `log τ` a polynomial + `O(‖τ‖^J)` near `0`, but `log τ → −∞`). -/
theorem r73LogSign {p a : ℕ} (hp : 0 < p) (ha : 0 < a) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ c : ℕ → ℂ, ∃ C : ℝ, ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 →
      ‖(∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * τ)) - (Real.pi : ℂ) ^ 2 / (6 * p * τ) -
        ((a : ℂ) / p + 1 / 2) * Complex.log τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C * ‖τ‖ ^ J :=
  PartsModCone.cone_expansion hp ha hJ

/-- R7-3: main term `π²/(6τ)` without `p` (false for `p = 2`: the difference `π²/(12τ)` is not a polynomial + `O(‖τ‖^J)` near `0`). -/
theorem r73NoP {p a : ℕ} (hp : 0 < p) (ha : 0 < a) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ c : ℕ → ℂ, ∃ C : ℝ, ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 →
      ‖(∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * τ)) - (Real.pi : ℂ) ^ 2 / (6 * τ) -
        ((a : ℂ) / p - 1 / 2) * Complex.log τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C * ‖τ‖ ^ J :=
  PartsModCone.cone_expansion hp ha hJ

/-- R7-3: `J = 0` admitted (false for `(p, a) = (3, 1)`: real `τ → ∞` makes the sum and `π²/(6pτ)` tend to `0` while `(1/3 − 1/2) log τ` is unbounded, against the bound `C ‖τ‖^0`). -/
theorem r73JZero {p a : ℕ} (hp : 0 < p) (ha : 0 < a) {J : ℕ} (hJ : 0 ≤ J) :
    ∃ c : ℕ → ℂ, ∃ C : ℝ, ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 →
      ‖(∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * τ)) - (Real.pi : ℂ) ^ 2 / (6 * p * τ) -
        ((a : ℂ) / p - 1 / 2) * Complex.log τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C * ‖τ‖ ^ J :=
  PartsModCone.cone_expansion hp ha hJ

/-- R7-3: `a = 0` admitted (false at `a = 0`: the `k = 0` term is `lf 0 = 0` and the rest is `−log ∏_{k≥1}(1 − e^{−pkτ}) = π²/(6pτ) + (1/2) log τ + O(1)` (Dedekind η), so the `log τ` coefficient is `+1/2`, not `−1/2`). -/
theorem r73AZero {p a : ℕ} (hp : 0 < p) (ha : 0 ≤ a) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ c : ℕ → ℂ, ∃ C : ℝ, ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 →
      ‖(∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * τ)) - (Real.pi : ℂ) ^ 2 / (6 * p * τ) -
        ((a : ℂ) / p - 1 / 2) * Complex.log τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C * ‖τ‖ ^ J :=
  PartsModCone.cone_expansion hp ha hJ

/-- R7-3: generating function `exp(−∑ lf)` (false at real `τ = 1`: the left side is `≥ 1` (the `n = 0` term), the right side `< 1` since every `lf((pk+a)) > 0`). -/
theorem r73GenInv {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun n => (#(Nat.Partition.restricted n (fun i => i % p = a)) : ℂ) * Complex.exp (-τ) ^ n)
      (Complex.exp (-∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * τ))) :=
  PartsModCone.hasSum_partsMod hp ha hap hτ

/-- R7-3: generating function with `a ≤ p` (false at `a = p`: no part has `i % p = p`, so the left side is `1`; the right side is `exp` of a positive real `> 1` at real `τ`). -/
theorem r73GenAEqP {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a ≤ p) {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun n => (#(Nat.Partition.restricted n (fun i => i % p = a)) : ℂ) * Complex.exp (-τ) ^ n)
      (Complex.exp (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * τ))) :=
  PartsModCone.hasSum_partsMod hp ha hap hτ

/-- R7-3: `∫_0^∞ lf(s w) ds = π² w/6` (false at `w = 2`: the true value `π²/12 ≠ π²/3`). -/
theorem r73ZetaMul {w : ℂ} (hw : 0 < w.re) :
    ∫ s in Set.Ioi (0 : ℝ), PartsModCone.lf ((s : ℂ) * w) = (Real.pi : ℂ) ^ 2 / 6 * w :=
  PartsModCone.integral_lf_Ioi_zero hw

/-- R7-3: main term `π²/(3w)` in the `w`-expansion (false: the difference `π²/(6w)` is unbounded near `0`, so it is not a polynomial + `O(‖w‖^J)`). -/
theorem r73LsumThree {α : ℝ} (hα : 0 < α) {J : ℕ} (hJ : 1 ≤ J) :
    PartsModCone.ConeExp J (fun w => PartsModCone.Lsum α w - (Real.pi : ℂ) ^ 2 / 3 / w -
      ((α : ℂ) - 1 / 2) * Complex.log w) :=
  PartsModCone.coneExp_Lsum hα hJ

end R73



section R74

open Complex
open scoped Real

/-- R7-4: per-factor saving doubled (false at `z = 10 + iπ`: the true saving `∑_m e^{−10m}(1 − (−1)^m)/m = 2e^{−10} + O(e^{−30})` is below `4e^{−10}`). -/
theorem r74SavingTwice {z : ℂ} (hz : 0 < z.re) :
    (PartsModCone.lf z).re ≤ (PartsModCone.lf (z.re : ℂ)).re - 2 * (Real.exp (-z.re) - (Complex.exp (-z)).re) :=
  PartsModMinor.re_lf_le hz

/-- R7-4: arithmetic geometric sum over `1 − q` (false at `p = 2, a = 1, q = 1/2`: `2/3 ≠ 1`). -/
theorem r74ArithOneSubQ {p a : ℕ} (hp : 0 < p) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ (p * k + a)) (q ^ a / (1 - q)) :=
  PartsModMinor.hasSum_arith_pow hp hq

/-- R7-4: phase constant for every `m`, `p ∣ m` included (false at `m = 0`: `1 ≤ 1 − γ`). -/
theorem r74GammaAllM {p : ℕ} (hp : 2 ≤ p) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ m : ℤ, Real.cos (2 * π * m / p) ≤ 1 - γ :=
  PartsModMinor.exists_gamma hp

/-- R7-4: saving `c/y²` (false: the saving is `≤ 2/(1 − e^{−py}) = O(1/y)`). -/
theorem r74SavingYSq {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      c / y ^ 2 ≤ Real.exp (-y) ^ a / (1 - Real.exp (-y) ^ p) -
        (Complex.exp (-((y : ℂ) + θ * I)) ^ a / (1 - Complex.exp (-((y : ℂ) + θ * I)) ^ p)).re :=
  PartsModMinor.saving_ge hp ha hap hcop

/-- R7-4: `θ = 0` admitted (false at `θ = 0`: both sums are equal, so the saving is `0 < c/y`). -/
theorem r74ThetaZero {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → 0 ≤ |θ| → |θ| ≤ π →
      (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I))).re ≤
        (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * (y : ℂ))).re - c / y :=
  PartsModMinor.minorArc_partsMod hp ha hap hcop

/-- R7-4: coprimality dropped (false at `p = 4, a = 2, θ = π`: every `n ≡ 2 (mod 4)` has `e^{−inπ} = 1`, saving `0`). -/
theorem r74NoCoprime {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : True) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I))).re ≤
        (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * (y : ℂ))).re - c / y :=
  PartsModMinor.minorArc_partsMod hp ha hap hcop

/-- R7-4: norm saving `e^{−c/y²}` (false: `|Re L(y) − Re L(τ)| ≤ 2 L(y) = O(1/y)`). -/
theorem r74NormYSq {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p) (hcop : Nat.Coprime a p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖Complex.exp (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I)))‖ ≤
        ‖Complex.exp (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * (y : ℂ)))‖ * Real.exp (-(c / y ^ 2)) :=
  PartsModMinor.minorArc_partsMod_norm hp ha hap hcop

/-- R7-4: prime form with `a ≤ p` (false at `a = p`, `θ = 2π/p`: every `n = p(k+1)` has `e^{−inθ} = 1`, saving `0`). -/
theorem r74PrimeALeP {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y θ : ℝ, 0 < y → y ≤ 1 / (2 * p) → y ≤ |θ| → |θ| ≤ π →
      ‖Complex.exp (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * ((y : ℂ) + θ * I)))‖ ≤
        ‖Complex.exp (∑' k : ℕ, PartsModCone.lf (((p * k + a : ℕ) : ℂ) * (y : ℂ)))‖ * Real.exp (-(c / y)) :=
  PartsModMinor.minorArc_partsMod_prime hp ha hap

end R74

section R75

open Complex
open scoped Real

/-- R7-5: Cauchy formula without `(2π)⁻¹` (false at `a = [1, 0, 0, …]`, `n = 0`: `1 ≠ 2π`). -/
theorem r75CauchyNoInv {a : ℕ → ℂ} {y : ℝ} (hs : Summable fun m => ‖a m‖ * Real.exp (-y) ^ m) (n : ℕ) :
    a n = ∫ θ in (-π)..π,
      ∑' m, a m * Complex.exp (-PartitionsJensen.tauL y θ) ^ m * Complex.exp (n * PartitionsJensen.tauL y θ) :=
  PartitionsJensen.coeff_eq_integral_tsum hs n

/-- R7-5: `∫ e^{ikθ} = 2π` for every `k` (false at `k = 1`: the integral is `0`). -/
theorem r75IntExpAll (k : ℤ) :
    ∫ θ in (-π)..π, Complex.exp ((k : ℂ) * I * θ) = (2 * π : ℂ) :=
  PartitionsJensen.integral_exp_int_mul_I k

/-- R7-5: Taylor polynomial with `e₀ = 0` (false for `g = 1`, `N = 1`, `w = 0`: `1 ≤ 0`). -/
theorem r75TaylorE0Zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (N : ℕ) :
    ∃ e : ℕ → ℂ, e 0 = 0 ∧ ∃ K δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w‖ ≤ δ →
      ‖g w - ∑ j ∈ Finset.range N, e j * w ^ j‖ ≤ K * ‖w‖ ^ N :=
  PartitionsJensen.analytic_taylor hg N

/-- R7-5: `Re exp L(y) < 0` (false: `exp L(y) = ∑ b(n) e^{−ny} ≥ b(0) = 1`). -/
theorem r75ExpLNeg {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) {y : ℝ} (hy : 0 < y) :
    (Complex.exp (PartitionsJensen.Lp p a y)).im = 0 ∧ (Complex.exp (PartitionsJensen.Lp p a y)).re < 0 :=
  PartitionsJensen.exp_Lp_real hp ha hap hy

/-- R7-5: major expansion with `e^{−A/τ}` (false on the real axis `τ = y → 0⁺`: `exp L(y) ≥ 1` while the bound is `O(e^{−A/y} y^{−s₀})`). -/
theorem r75SignA {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (J : ℕ) :
    ∃ e : ℕ → ℂ, e 0 ≠ 0 ∧ ∃ K δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ τ : ℂ, |τ.im| ≤ τ.re → τ ≠ 0 → ‖τ‖ ≤ δ →
      ‖Complex.exp (PartitionsJensen.Lp p a τ) - Complex.exp (-(PartitionsJensen.pA p : ℂ) / τ) *
          τ ^ (-(PartitionsJensen.pS p a : ℂ)) * ∑ j ∈ Finset.range (J + 1), e j * τ ^ j‖ ≤
        K * (‖Complex.exp (-(PartitionsJensen.pA p : ℂ) / τ)‖ * ‖τ ^ (-(PartitionsJensen.pS p a : ℂ))‖) *
          ‖τ‖ ^ (J + 1) :=
  PartitionsJensen.major_expansion hp ha J

/-- R7-5: `Re ∑_{j ≤ J} e_j S_j` matched with `partsMain … (J+1)` (false at `J = 0`, `e = [0, 1, 0, …]`, `x = 1`: `0 ≠ bT(s₀−1, A)` for `A = 1`, `s₀ = 0`, where `bT(−1, 1) = ∑ 1/(k! (k−2)!) > 0`). -/
theorem r75SSerShift (A s₀ : ℝ) (e : ℕ → ℂ) (J : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (J + 1), e j * (PartitionsJensen.sSer A x (s₀ - j) : ℂ)).re =
      PartitionsJensen.partsMain A s₀ (fun j => (e j).re) (J + 1) x :=
  PartitionsJensen.re_sum_sSer A s₀ e J x

/-- R7-5: the rung with `a ≤ p` (false at `a = p`: no part has `i % p = p`, so `b(n) = 0` for `n ≥ 1` while `M_J > 0` eventually, forcing `ρ = −1` against `C n^{c₀−J/2} → 0` for `J > 2c₀`). -/
theorem r75AsympALeP {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    ∃ c₀ : ℝ, ∀ J : ℕ, ∃ q : ℕ → ℝ, 0 < q 0 ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∃ ρ : ℝ,
      |ρ| ≤ C * (n : ℝ) ^ (c₀ - J / 2) ∧
        (PartitionsJensen.bPM p a n : ℝ) = PartitionsJensen.partsMain (PartitionsJensen.pA p) (PartitionsJensen.pS p a) q J n * (1 + ρ) :=
  PartitionsJensen.partsMod_asymp hp ha hap

/-- R7-5: the rung for `p ≥ 2` not prime (false at `p = 4, a = 2`: `b(n) = 0` for odd `n`, so `ρ(n) = −1` infinitely often). -/
theorem r75AsympNotPrime {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hap : a < p) :
    ∃ c₀ : ℝ, ∀ J : ℕ, ∃ q : ℕ → ℝ, 0 < q 0 ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∃ ρ : ℝ,
      |ρ| ≤ C * (n : ℝ) ^ (c₀ - J / 2) ∧
        (PartitionsJensen.bPM p a n : ℝ) = PartitionsJensen.partsMain (PartitionsJensen.pA p) (PartitionsJensen.pS p a) q J n * (1 + ρ) :=
  PartitionsJensen.partsMod_asymp hp ha hap

end R75

section R76

/-- R7-6: the atlas count is `bPM` at `m + 1` (false at `p = 2`, `a = 0`, `m = 0`: `1 ≠ 0`). -/
theorem r76CardShift (p a m : ℕ) :
    (Finset.univ.filter fun π : Nat.Partition m => ∀ i ∈ π.parts, i % p = a).card = PartitionsJensen.bPM p a (m + 1) :=
  PartitionsJensen.card_filter_eq_bPM p a m

/-- R7-6: the atlas count is `bPM` with residue `a + 1` (false at `p = 2`, `a = 0`, `m = 1`: `0 ≠ 1`). -/
theorem r76CardResidue (p a m : ℕ) :
    (Finset.univ.filter fun π : Nat.Partition m => ∀ i ∈ π.parts, i % p = a).card = PartitionsJensen.bPM p (a + 1) m :=
  PartitionsJensen.card_filter_eq_bPM p a m

/-- R7-6: `n^e → 0` with `e ≤ 0` admitted (false at `e = 0`: `n^0 = 1`). -/
theorem r76RpowNonpos {e : ℝ} (he : e ≤ 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop (𝓝 0) :=
  PartitionsJensen.tendsto_natCast_rpow_neg he

/-- R7-6: the log bound with `e ≤ 0` admitted (false at `e = 0`, `C = 1`, `p = a = 2`, any model eventually positive, e.g.
`partsMain 1 0 (fun _ => 1) 0`: `b(n) = 0` for `n ≥ 1` so `ρ = −1` meets `|ρ| ≤ 1`, and `0 < b(n)` fails). -/
theorem r76LogBoundNonpos {p a : ℕ} {A s₀ e C : ℝ} {q : ℕ → ℝ} {J : ℕ} (he : e ≤ 0)
    (hM : ∀ᶠ x : ℝ in atTop, 0 < PartitionsJensen.partsMain A s₀ q J x)
    (h : ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ, |ρ| ≤ C * (n : ℝ) ^ e ∧
      (PartitionsJensen.bPM p a n : ℝ) = PartitionsJensen.partsMain A s₀ q J n * (1 + ρ)) :
    ∀ᶠ n : ℕ in atTop, 0 < (PartitionsJensen.bPM p a n : ℝ) ∧
      |Real.log (PartitionsJensen.bPM p a n : ℝ) - Real.log (PartitionsJensen.partsMain A s₀ q J n)| ≤
        2 * (C * (n : ℝ) ^ e) :=
  PartitionsJensen.log_bPM_bound he hM h

/-- R7-6: the target with `a ≤ p` admitted. Checks that `a < p` is used; the statement itself is TRUE at `a = p` (no part has
`i % p = p`, so the count vanishes for `n ≥ 1` and the polynomial is zero), so this plant tests the proof, not the mathematics. -/
theorem r76TargetALeP {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).natDegree :=
  PartitionsJensen.eventually_jensen_hyperbolic_partitions_parts_mod hp ha hap hd

/-- R7-6: the target with `natDegree + 1` (false: `roots.card ≤ natDegree` always). -/
theorem r76TargetDegSucc {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hap : a < p) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).natDegree + 1 :=
  PartitionsJensen.eventually_jensen_hyperbolic_partitions_parts_mod hp ha hap hd

end R76

end StatementPlant
