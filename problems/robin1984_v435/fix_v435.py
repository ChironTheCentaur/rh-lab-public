#!/usr/bin/env python3
"""Step 2 of the robin1984_v435 copy: proof-only fixes for Lean v4.35.0 / Mathlib 56a00585, by counted rules.

Step 1 (make_copy.py) copies the Robin1984 closure and a PNT+ closure rebased onto upstream PNT+ 127b50e3 (which is
already on Mathlib 56a00585). Seven of those files still fail on 56a00585; these rules fix them. No statement changes (except the one declaration rename in RE_RULES below):
every rule replaces text inside a proof or an import line.

  * Robin1984/Mathlib/MeasureTheory/Integral/IntervalIntegral/TailReweight.lean: `integrableOn_indicator_iff` now
    takes a `NullMeasurableSet` (same change as zeta23_v435's indicator rules).
  * Robin1984/Mathlib/Probability/Moments/MGFAnalyticContinuation.lean: `HasFPowerSeriesOnBall.exchange_radius` is
    in `Mathlib.Analysis.Analytic.Uniqueness`, no longer reached through `MGFAnalytic`; and `convert ... using 1`
    now closes the enorm goal itself, so the trailing `simp` has no goal.
  * Robin1984/Mathlib/NumberTheory/LSeries/RiemannZetaReal.lean: `AnalyticAt.re_ofReal` is in
    `Mathlib.Analysis.SpecialFunctions.Complex.Analytic`, no longer reached through its imports (without it,
    `.re_ofReal` falls through to the `Exists` under `AnalyticAt`).
  * PrimeNumberTheoremAnd/Wiener.lean (fork file): the `haux` lambda binder needs its type `ℝ`, or `x ^ (1 - σ')`
    looks for `HPow ℝ ℂ`.
  * PrimeNumberTheoremAnd/MediumPNT.lean (fork file): upstream ZetaBounds replaced `LogDerivZetaBndUnif` and
    `LogDerivZetaHolcLargeT` by the `...GenProp 9 9` / `...GenProp 9` forms with a real exponent. The fork's statements
    are restated at the use site and obtained from `LogDerivZetaBndUnif99` / `LogDerivZetaHolcLargeT9` via
    `Real.rpow_ofNat`.
  * PrimeNumberTheoremAnd/IEANTN/HadamardLogDerivative.lean (upstream file that upstream's root never builds): the two
    `logDeriv_prod` / `logDeriv_mul` edits, copied from problems/speiser/port_v435/fix_v435.py.
  * PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean (upstream file that upstream's root never builds):
    `linear_combination'` no longer exists in Mathlib (two sites), and one `simp [Complex.ofReal_tsum]` makes no
    progress after `convert`.

    python3 -I fix_v435.py DIR      (DIR = the copy written by make_copy.py; edited in place)

Every rule must hit exactly its stated count, or nothing is written.
"""
import os
import re
import sys

TR = "Robin1984/Mathlib/MeasureTheory/Integral/IntervalIntegral/TailReweight.lean"
MGF = "Robin1984/Mathlib/Probability/Moments/MGFAnalyticContinuation.lean"
WI = "pnt/PrimeNumberTheoremAnd/Wiener.lean"
MP = "pnt/PrimeNumberTheoremAnd/MediumPNT.lean"
HLD = "pnt/PrimeNumberTheoremAnd/IEANTN/HadamardLogDerivative.lean"
ZA = "pnt/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean"
RZ = "Robin1984/Mathlib/NumberTheory/LSeries/RiemannZetaReal.lean"

RULES = [
    # (file relative to DIR, old, new, count)
    (TR, "    rw [hFunction, integrableOn_indicator_iff measurableSet_Iic]\n",
     "    rw [hFunction, integrableOn_indicator_iff nullMeasurableSet_Iic]\n", 1),
    (MGF, "public import Mathlib.Probability.Moments.MGFAnalytic\n",
     "public import Mathlib.Probability.Moments.MGFAnalytic\npublic import Mathlib.Analysis.Analytic.Uniqueness\n", 1),
    (MGF, "    . ring\n    . simp [enorm_eq_nnnorm]\n  exact And.intro hCross",
     "    . ring\n  exact And.intro hCross", 1),
    (RZ, "public import Mathlib.NumberTheory.Harmonic.ZetaAsymp\n",
     "public import Mathlib.NumberTheory.Harmonic.ZetaAsymp\npublic import Mathlib.Analysis.SpecialFunctions.Complex.Analytic\n", 1),
    (WI, "  have haux :\n    (fun σ' ↦\n", "  have haux :\n    (fun (σ' : ℝ) ↦\n", 1),
    (MP, "  obtain ⟨A₁, A₁_in, C, C_pos, zeta_bnd⟩ := LogDerivZetaBndUnif\n",
     "  obtain ⟨A₁, A₁_in, C, C_pos, zeta_bnd⟩ : ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C),\n"
     "      ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|) (_ : σ ∈ Ici (1 - A / Real.log |t| ^ 9)),\n"
     "      ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ ≤ C * Real.log |t| ^ 9 := by\n"
     "    simpa only [LogDerivZetaBndUnifGenProp, Real.rpow_ofNat] using LogDerivZetaBndUnif99\n", 1),
    (MP, "  obtain ⟨A₂, A₂_in, holo⟩ := LogDerivZetaHolcLargeT\n",
     "  obtain ⟨A₂, A₂_in, holo⟩ : ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)), ∀ (T : ℝ) (_ : 3 ≤ T),\n"
     "      HolomorphicOn (fun (s : ℂ) ↦ ζ' s / (ζ s))\n"
     "        (( (Icc ((1 : ℝ) - A / Real.log T ^ 9) 2)  ×ℂ (Icc (-T) T) ) \\ {1}) := by\n"
     "    simpa only [LogDerivZetaHolcLargeTGenProp, Real.rpow_ofNat] using LogDerivZetaHolcLargeT9\n", 1),
    (HLD, "  rw [logDeriv_prod]\n",
     "  rw [show (fun z : ℂ => ∏ α ∈ A, centeredHadamardOrbitBlock w₀ α z) =\n"
     "      ∏ α ∈ A, centeredHadamardOrbitBlock w₀ α from funext fun z => (Finset.prod_apply z A _).symm,\n"
     "    logDeriv_prod]\n", 1),
    (HLD, "  unfold completedZetaFactor\n  rw [logDeriv_mul]\n",
     "  rw [show completedZetaFactor = zetaPoleFactor * zetaPiFactor * zetaGammaFactor * riemannZeta from rfl]\n"
     "  rw [logDeriv_mul]\n", 1),
    (ZA, "    constructor <;> exact fun h ↦ h_denom <| by linear_combination' h * h\n",
     "    constructor <;> exact fun h ↦ h_denom <| by\n"
     "      have h2 := congrArg (fun x => x ^ 2) h\n"
     "      norm_num only [neg_sq] at h2\n"
     "      linear_combination h2\n", 1),
    (ZA, "    linear_combination' hmac\n", "    linear_combination hmac\n", 1),
    (ZA, "        · convert ofReal_re _; simp [Complex.ofReal_tsum]\n",
     "        · convert ofReal_re _\n"
     "          rw [← ofReal_re (∑' (n : ℕ), (((n : ℝ) + 1) ^ 3)⁻¹), Complex.ofReal_tsum]; push_cast; rfl\n", 1),
]


# The no-sorry guard (labkit/guards/nosorry.py) refuses new `sorry` lines unless marked. These 13 are PNT+'s own
# placeholders (ZetaSummary, Wiener, RosserSchoenfeld), present in the fork and in upstream alike; the marker is a comment
# appended to the line, nothing else changes. Lines generated from the guard's report, not typed.
ALLOW_SORRY_TAG = '  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it'
RULES += [
    ('pnt/PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldPrime.lean',
     'theorem theorem_12 {x : ℝ} (hx : 0 < x) : ψ x < c₀ * x := by sorry\n',
     'theorem theorem_12 {x : ℝ} (hx : 0 < x) : ψ x < c₀ * x := by sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldZeta.lean',
     '  sorry\n',
     '  sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem HSW.main_theorem : riemannZeta.Riemann_vonMangoldt_bound 0.1038 0.2573 8.3675 := sorry\n',
     'theorem HSW.main_theorem : riemannZeta.Riemann_vonMangoldt_bound 0.1038 0.2573 8.3675 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     '  sorry\n',
     '  sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem MT_theorem_1 : riemannZeta.classicalZeroFree 5.573412 := sorry\n',
     'theorem MT_theorem_1 : riemannZeta.classicalZeroFree 5.573412 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem MT_R0_55666305 : riemannZeta.classicalZeroFree 5.5666305 := sorry\n',
     'theorem MT_R0_55666305 : riemannZeta.classicalZeroFree 5.5666305 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem MTY_theorem : riemannZeta.classicalZeroFree 5.558691 := sorry\n',
     'theorem MTY_theorem : riemannZeta.classicalZeroFree 5.558691 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem BTY_theorem : riemannZeta.classicalZeroFree 4.896 := sorry\n',
     'theorem BTY_theorem : riemannZeta.classicalZeroFree 4.896 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem Platt_theorem : riemannZeta.RH_up_to 30610046000 := sorry\n',
     'theorem Platt_theorem : riemannZeta.RH_up_to 30610046000 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem GW_theorem : riemannZeta.RH_up_to 2445999556030 := sorry\n',
     'theorem GW_theorem : riemannZeta.RH_up_to 2445999556030 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean',
     'theorem PT_theorem_1 : riemannZeta.RH_up_to 3e12 := sorry\n',
     'theorem PT_theorem_1 : riemannZeta.RH_up_to 3e12 := sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/Wiener.lean',
     '    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (eVariationOn ψ Set.univ).toReal / (2 * π * ‖u‖) := by sorry\n',
     '    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (eVariationOn ψ Set.univ).toReal / (2 * π * ‖u‖) := by sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
    ('pnt/PrimeNumberTheoremAnd/Wiener.lean',
     '    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (eVariationOn (deriv ψ) Set.univ).toReal / (2 * π * ‖u‖) ^ 2 := by sorry\n',
     '    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (eVariationOn (deriv ψ) Set.univ).toReal / (2 * π * ‖u‖) ^ 2 := by sorry  -- labkit:allow-sorry upstream PNT+ placeholder, same in fork f8f58c74 and upstream 127b50e3; no audited name uses it\n', 1),
]

# Regex rules (file, pattern, replacement, count), applied after RULES. Unlike the rules above these RENAME a
# declaration: the fork's Wiener.lean declares a root-level `nabla` (forward difference, `section nabla`), and
# lsernau/grh-lean @ 72fead10 (grh-compact, Lib/General/Algebra/ZerosCostDegree.lean, in `Main`'s import closure)
# declares a different root-level `nabla`, so no module can import both Robin1984 and grh-lean's `Main`
# ("environment already contains 'nabla'"). The fork's `nabla` is used only inside Wiener.lean (whole-word count 26,
# including the section name and docstrings); it becomes `wienerNabla`. Names that merely contain it
# (`nnabla`, `nabla_mul`, `neg_nabla`, ...) do not clash and are unchanged (`\b` does not split at `_`).
# Added 2026-11-26 for Washington–Yang W4 / G3b (RESTS_ON_GRH wiring of Robin1984).
RE_RULES = [
    (WI, r"\bnabla\b", "wienerNabla", 26),
]


# Apache-2.0 4(b) notice: every .lean file whose bytes differ from both upstream sources gets a comment block saying
# so (labkit/public_export/provenance.py's MODIFIED set, 2026-11-27). A listed file that is missing or already marked
# stops the script.
MARK = 'rh-lab modification notice'
SRC = {'RB': 'kimihiro64/Robin1984 (https://github.com/kimihiro64/Robin1984), commit acab1a31f31e0499518a4416b63281e0b4838f9c', 'FK': 'kimihiro64/PrimeNumberTheoremAnd (https://github.com/kimihiro64/PrimeNumberTheoremAnd, a fork of AlexKontorovich/PrimeNumberTheoremAnd), commit f8f58c749d6cde8a641348fcd5e4702993651cd6', 'UP': 'AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit 127b50e33f6033e2147921167a117af96d9ba4ea', 'FK+UP': 'kimihiro64/PrimeNumberTheoremAnd (https://github.com/kimihiro64/PrimeNumberTheoremAnd, a fork of AlexKontorovich/PrimeNumberTheoremAnd), commit f8f58c749d6cde8a641348fcd5e4702993651cd6; and AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit 127b50e33f6033e2147921167a117af96d9ba4ea'}
ATTRIB = [
    ('Robin1984/Mathlib/Probability/Moments/MGFAnalyticContinuation.lean', 'RB', 'ported to Lean v4.35.0 / Mathlib 56a00585 by the proof and import edits in `fix_v435.py`'),
    ('Robin1984/Mathlib/NumberTheory/LSeries/RiemannZetaReal.lean', 'RB', 'ported to Lean v4.35.0 / Mathlib 56a00585 by the import edit in `fix_v435.py`'),
    ('Robin1984/Mathlib/MeasureTheory/Integral/IntervalIntegral/TailReweight.lean', 'RB', 'ported to Lean v4.35.0 / Mathlib 56a00585 by the proof edit in `fix_v435.py`'),
    ('pnt/PrimeNumberTheoremAnd/MediumPNT.lean', 'FK', 'fork file kept where it conflicts with upstream 127b50e3 (`make_copy.py`), then ported by `fix_v435.py`'),
    ('pnt/PrimeNumberTheoremAnd/Wiener.lean', 'FK', 'fork file kept where it conflicts with upstream 127b50e3 (`make_copy.py`), then ported by `fix_v435.py`'),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/HadamardLogDerivative.lean', 'UP', 'proof edits in `fix_v435.py`'),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/Mertens.lean', 'FK+UP', 'the fork and upstream versions merged with `git merge-file` (`make_copy.py`)'),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean', 'UP', 'proof edits in `fix_v435.py`'),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/ZetaSummary.lean', 'UP', '`import Architect` dropped and `-- labkit:allow-sorry` comments added at the upstream `sorry` placeholders (`make_copy.py`); no statement or proof changed'),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldPrime.lean', 'FK', 'fork file kept where it conflicts with upstream 127b50e3 (`make_copy.py`), edited for this port'),
    ('pnt/PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldZeta.lean', 'UP', '`import Architect` dropped and `-- labkit:allow-sorry` comments added at the upstream `sorry` placeholders (`make_copy.py`); no statement or proof changed'),
]


def notice(f, key, change):
    up = f[len('pnt/'):] if f.startswith('pnt/') else f
    return ('/- ' + MARK + ' (Apache License 2.0, section 4(b)).\n'
            'Source: file `' + up + '` of ' + SRC[key] + '.\n'
            'Copyright: its authors; the upstream copyright and author lines, where the file has them, are kept below.\n'
            'Licensed under the Apache License, Version 2.0 (' + ('`problems/robin1984_v435/pnt/LICENSE.PrimeNumberTheoremAnd`' if f.startswith('pnt/') else '`problems/robin1984_v435/LICENSE.Robin1984`') + ').\n'
            'Changed by rh-lab in 2026: ' + change + '. -/\n')

def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    root = sys.argv[1]
    texts = {}
    for f, old, new, n in RULES:
        p = os.path.join(root, f)
        if f not in texts:
            texts[f] = open(p, encoding="utf-8", newline="").read()
            if "\r" in texts[f]:
                sys.exit(f"REFUSED: {f} has CR bytes")
        got = texts[f].count(old)
        if got != n:
            sys.exit(f"REFUSED: rule in {f} hits {got}, want {n}: {old[:60]!r}")
        texts[f] = texts[f].replace(old, new)
    for f, pat, new, n in RE_RULES:
        p = os.path.join(root, f)
        if f not in texts:
            texts[f] = open(p, encoding="utf-8", newline="").read()
        got = len(re.findall(pat, texts[f]))
        if got != n:
            sys.exit(f"REFUSED: regex rule in {f} hits {got}, want {n}: {pat!r}")
        texts[f] = re.sub(pat, new, texts[f])
    for f, key, change in ATTRIB:
        if f not in texts:
            texts[f] = open(os.path.join(root, f), encoding="utf-8", newline="").read()
        if MARK in texts[f]:
            sys.exit(f"REFUSED: {f} already carries the modification notice")
        texts[f] = notice(f, key, change) + texts[f]
    for f, t in texts.items():
        with open(os.path.join(root, f), "w", encoding="utf-8", newline="") as fh:
            fh.write(t)
    print(f"fix_v435: {len(RULES)} rules + {len(RE_RULES)} regex rules applied to {len(texts)} files")


if __name__ == "__main__":
    main()
