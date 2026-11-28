/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `riemannZeta_ne_zero_of_classical_zero_free_region`, verbatim: from facebookresearch/atlas-lean (https://github.com/facebookresearch/atlas-lean), commit 50dd620b1ba52356e7fd879ce9dde94ecc4e6df0,
  file `WantedExt/NumberTheory/ZetaClassicalZeroFreeRegionWanted.lean`.
  Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under atlas-lean's LICENSE, the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.DVPExplicit
import Zeta23.FromPNTPlus.ZetaBounds

/-!
# The atlas-lean statement of the classical zero-free region

`facebookresearch/atlas-lean` (commit `50dd620b1ba5`) states de la Vallée Poussin's zero-free region as the
`theorem_wanted MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted.riemannZeta_ne_zero_of_classical_zero_free_region`
(`WantedExt/NumberTheory/ZetaClassicalZeroFreeRegionWanted.lean`): there is `c > 0` with `ζ(s) ≠ 0` for every
`s ≠ 1` with `Re s > 1 − c / log (2 + |Im s|)`. It uses only Mathlib definitions (`riemannZeta`, `Real.log`).

`LeanClassics.DVPExplicit.riemannZeta_ne_zero_of_explicit_region` covers `|Im s| ≥ 1` with `c = 1/150`. The strip
`|Im s| < 1` comes from `ZetaNoZerosInBox 1` (zeta23's copy of PNT+'s lemma: some `σ₀ < 1` with no zero in
`[σ₀, ∞) × [−1, 1]`), with `c ≤ (1 − σ₀) log 2`. The statement below is atlas' word for word
(`audit/atlas_defs.py` checks it against the atlas source). This is a private comparator adapter: nothing is
submitted anywhere.

Incumbents (the region itself is not new in Lean): math-inc/strongpnt `StrongPNT/PNT4_ZeroFreeRegion.lean`
`ZetaZeroFree_p` (`σ ≥ 1 − A / log |t|` for `|t| > 3`, with `ZetaNoZerosInBox'` for the rest), and
mizar/PseudoPrimeLean `ZeroFreeAllHeights.lean` (all heights, but with `log (|t| + 2) ^ 2`), found 2026-11-26.
Ours closes atlas' exact wording.
-/

open Complex

namespace LeanClassics.AtlasZeroFree

/-- **Classical zero-free region for the Riemann zeta function**, in atlas-lean's wording. -/
theorem riemannZeta_ne_zero_of_classical_zero_free_region :
    ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (2 + |s.im|) < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨σ₀, hσ₀, hbox⟩ := ZetaNoZerosInBox 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (1 / 150) ((1 - σ₀) * Real.log 2), lt_min (by norm_num) (by nlinarith), ?_⟩
  intro s _ hre
  set c := min (1 / 150) ((1 - σ₀) * Real.log 2) with hc
  have hL2 : Real.log 2 ≤ Real.log (2 + |s.im|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hLpos : 0 < Real.log (2 + |s.im|) := lt_of_lt_of_le hlog2 hL2
  rcases le_or_gt 1 |s.im| with hγ | hγ
  · apply LeanClassics.DVPExplicit.riemannZeta_ne_zero_of_explicit_region s hγ
    have h1 : c / Real.log (2 + |s.im|) ≤ 1 / (150 * Real.log (|s.im| + 2)) := by
      rw [add_comm (|s.im|) 2, div_le_div_iff₀ hLpos (by positivity)]
      have : c ≤ 1 / 150 := min_le_left _ _
      nlinarith
    linarith
  · have h1 : c / Real.log (2 + |s.im|) ≤ 1 - σ₀ := by
      rw [div_le_iff₀ hLpos]
      have : c ≤ (1 - σ₀) * Real.log 2 := min_le_right _ _
      nlinarith
    have hs : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
    rw [hs]
    exact hbox s.im hγ.le s.re (by linarith)

end LeanClassics.AtlasZeroFree
