# speiser_iff: RH ⇔ Speiser's condition, one theorem on one Mathlib

**Pin (2026-11-05): Lean v4.35.0, Mathlib 56a00585**, with `../speiser` on PNT+ 127b50e3 and zeta23 taken from the v4.35.0 port in `problems/zeta23_v435`. `setup_zeta23.sh` now copies that tree (instead of cloning e1a4e650) and allows exactly one proof-only difference from PNT+ in `Fourier.lean` (`simp [Circle.norm_coe]` vs `simp`); a changed statement or a changed proof text is refused (both tested). No source change was needed. lean-batch PASS at 229a92ba (`verdicts/VERDICT_lean-batch_229a92ba.txt`, setup run first from a clean vendor, exact replay of the 9-module census in `ReplayCensus.lean`). The text below records the original 0df444a3 build.

Status (2026-10-24): **proved** in Lean v4.33.1, Mathlib 0df444a3 (PNT+ 3853b4ba's pin):

```lean
theorem SpeiserIff.riemannHypothesis_iff_deriv_riemannZeta_ne_zero :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0
```

`RiemannHypothesis` is Mathlib's. The proof is a four-line glue of two existing results, now compiled together:

* `Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'` (`problems/speiser`:
  RH ⇔ SpeiserCondition ∧ ∀ M, ∃ T ≥ M, ClearHeight T.
* `SpeiserLM.speiser_imp_clear` (`problems/speiser_lm`, the Levinson–Montgomery count):
  SpeiserCondition → ∀ M, ∃ T ≥ M, ClearHeight T.

Before this package the two lived on different Mathlib pins (speiser_lm on zeta23's 51e6992e). The `lakefile.toml`
requires Mathlib 0df444a3 first, then `vendor/zeta23` (see below), `../speiser` and `../speiser_lm`, so both halves
are rebuilt in one environment; speiser_lm and zeta23 needed **no source change** for the newer Mathlib. The
`SpeiserCondition` and `ClearHeight` the two theorems use must be the same constants for the glue to typecheck: they
are `Speiser.Converse.SpeiserCondition` / `ClearHeight` on one side and `SpeiserLM.*` copies on the other, which Lean
unfolds to definitionally equal propositions (checked by the elaborator, not by us).

**The zeta23 patch.** zeta23 carries verbatim copies of three PNT+ files (`Sobolev`, `Fourier`, `ZetaConj` under
`Zeta23/FromPNTPlus/`), which redeclare 191 names PNT+ also declares, so the two cannot be imported together.
`setup_zeta23.sh` clones zeta23 at e1a4e650 into `vendor/` (git-ignored) and replaces those three files by
`import PrimeNumberTheoremAnd.<File>`, after checking each copy equals PNT+'s file modulo imports, comments and
whitespace (it refuses otherwise; a one-line mutation of `Fourier.lean` was refused when tested). Soundness does not
rest on that check: everything is re-elaborated against PNT+'s files and the axiom audit runs on the result.

## Checks

```
bash setup_zeta23.sh && lake build
lake env lean AxiomAudit.lean      # 4 names: propext, Classical.choice, Quot.sound only; 2 plants must be flagged
lake env lean PlantedSorry.lean    # must fail the audit
bash controls/plants.sh            # the same proof on the strip 0 < Re s < 1 must go red; the true form must compile
```

The scripted lean-batch verdict is in `verdicts/`.
