/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream ERH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75d`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import HeckeOnERH
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional `d ∣ 6` Kummer Hecke `LFunction` Nonvanishing on `Re s > 1/2` via `openai/math` ERH

Discharges `ERH.ExtendedRiemannHypothesis` in every theorem of `HeckeOnERH` by applying
`OAI.NumberTheory.ERH.extended_riemann_hypothesis` from `openai/math` (pinned via
`ChironTheCentaur/oai-erh-lean` at `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`).

**Status notice:** All conditional reductions in `HeckeOnERH` are self-contained and unchanged.
The unconditional corollaries below inherit the trust status of OpenAI's Dec 11–12, 2026
`openai/math` ERH formalization (Apache 2.0; independently Lean-checked, not yet peer reviewed).
-/

namespace HeckeOnERH.ViaOAI

open Complex NumberField OAI.SevenEighths.HeckeFamily
open HeckeOnERH.CubicSupplements HeckeOnERH.CubicKummerERH HeckeOnERH.CubicUnramifiedERH
open HeckeOnERH.QuadraticReciprocity HeckeOnERH.QuadraticKummerERH HeckeOnERH.SexticKummerERH

noncomputable section

/-- Bridge from `openai/math`'s `OAI.NumberTheory.ERH.extended_riemann_hypothesis` to
`HeckeOnERH`'s verbatim `ERH.ExtendedRiemannHypothesis`. -/
theorem oai_erh (L : Type*) [Field L] [NumberField L] :
    ERH.ExtendedRiemannHypothesis L := fun Z hZ s h0 h1 hs =>
  OAI.NumberTheory.ERH.extended_riemann_hypothesis L Z ⟨hZ.1, hZ.2⟩ s h0 h1 hs

/-- General Layer A discharge: any Hecke character sitting in a `HasDedekindFactorization χ L`
has `LFunction χ s ≠ 0` for all `s : ℂ` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem LFunction_ne_zero_of_factorization {χ : Character}
    {L : Type*} [Field L] [NumberField L]
    (hfac : HasDedekindFactorization χ L)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization hfac (oai_erh L) hs hs1

/-- Principal Hecke characters (`d = 1`, arbitrary nonzero modulus): zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_principal
    (χ : Character) (hχ : χ.residue = 1) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_principal (oai_erh K) χ hχ hs hs1

/-- Cyclotomic order `d = 2` Hecke characters: zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_order2
    {χ : Character} (hind : IsInducedBy χ chi2)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_order2 (oai_erh (CyclotomicField 12 ℚ)) hind hs hs1

/-- Cyclotomic order `d = 3` Hecke characters: zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_order3
    {χ : Character} (hind : IsInducedBy χ chi3 ∨ IsInducedBy χ chi3Sq)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_order3 (oai_erh (CyclotomicField 9 ℚ)) hind hs hs1

/-- Cyclotomic order `d = 6` Hecke characters: zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_order6
    {χ : Character} (hind : IsInducedBy χ chi6 ∨ IsInducedBy χ chi6Pow5)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_order6 (oai_erh (CyclotomicField 36 ℚ)) hind hs hs1

/-- All four cyclotomic primitive representatives (`d ∈ {1, 2, 3, 6}`): zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_all_divisors_of_six
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction trivCharacter s ≠ 0 ∧ LFunction chi2 s ≠ 0 ∧
      LFunction chi3 s ≠ 0 ∧ LFunction chi6 s ≠ 0 :=
  LFunction_ne_zero_of_ERH_all_divisors_of_six (oai_erh (CyclotomicField 36 ℚ)) hs hs1

/-- Complete all-squarefree cubic Kummer Hecke family (zero congruence restriction at `3`). -/
theorem LFunction_ne_zero_all_squarefree_cubic
    (c : O) (hc : IsSquarefreeNonCube c)
    {χ : Character} (hind : IsInducedBy χ (cubicHeckeChar c hc.1))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_all_squarefree_cubic c hc (fun L _ _ => oai_erh L) hind hs hs1

/-- Complete all-squarefree quadratic Kummer Hecke family (zero congruence restriction at `2`). -/
theorem LFunction_ne_zero_quadHeckeChar
    (c : O) (hc : IsSquarefreeNonSquare c)
    {χ : Character} (hind : IsInducedBy χ (primQuadChar c hc))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_quadHeckeChar c hc hind (oai_erh (QuadKummerField c hc)) hs hs1

/-- Master `d ∣ 6` Kummer Hecke theorem for all squarefree non-square `c₂` and non-cube `c₃`. -/
theorem LFunction_ne_zero_sextic_all
    (c₂ : O) (hc₂ : IsSquarefreeNonSquare c₂)
    (c₃ : O) (hc₃ : IsSquarefreeNonCube c₃)
    {χ : Character}
    (hind : ∃ i : Fin 6, IsInducedBy χ
      (![trivCharacter, quadHeckeChar c₂ hc₂.1, cubicHeckeChar c₃ hc₃.1,
        cubicHeckeCharSq c₃ hc₃.1,
        charMul (quadHeckeChar c₂ hc₂.1) (cubicHeckeChar c₃ hc₃.1),
        charMul (quadHeckeChar c₂ hc₂.1) (cubicHeckeCharSq c₃ hc₃.1)] i))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_sextic_all c₂ hc₂ c₃ hc₃ (fun L _ _ => oai_erh L) hind hs hs1

/-- Pure sextic `K(c^{1/6})` Hecke characters: zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_pure_sextic
    (c : O) (hc2 : IsSquarefreeNonSquare c) (hc3 : IsSquarefreeNonCube c)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (charMul (quadHeckeChar c hc2.1) (cubicHeckeChar c hc3.1)) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_pure_sextic c hc2 hc3 (fun L _ _ => oai_erh L) hs hs1

/-- Infinite prime-conductor pure sextic family `K(π^{1/6})`: zero-free on `Re s > 1/2, s ≠ 1`. -/
theorem LFunction_ne_zero_pure_sextic_prime
    {π : O} (hπ : Prime π)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction (charMul (quadHeckeChar π hπ.ne_zero) (cubicHeckeChar π hπ.ne_zero)) s ≠ 0 :=
  LFunction_ne_zero_of_ERH_pure_sextic_prime hπ (fun L _ _ => oai_erh L) hs hs1

end

end HeckeOnERH.ViaOAI
