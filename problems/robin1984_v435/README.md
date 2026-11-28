# robin1984_v435: kimihiro64/Robin1984 on Lean v4.35.0 / Mathlib 56a00585

STATUS (2026-11-05): builds on Lean v4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (all 4570 jobs).
`problems/nicolas_rh` and `problems/robin_finite` require it by path (`../robin1984_v435`) instead of the git package
kimihiro64/Robin1984 `acab1a3` on Lean v4.33.1. Verdicts are in `verdicts/` and in the two consumers' `verdicts/`.

Why: to move every package to the newest stable Mathlib. nicolas_rh and robin_finite were the last packages of
our own still on 4.33.1, and they were there only because Robin1984 was.

## What the copy is

1. `make_copy.py ROBIN_GIT PNT_GIT OUT` copies the import closure of what nicolas_rh and robin_finite import (roots in
   `ROOTS.txt`, read from their import lines) out of Robin1984 `acab1a31` and its PrimeNumberTheoremAnd fork
   kimihiro64 `f8f58c74`. Module names are unchanged. The PrimeNumberTheoremAnd files are rebased onto upstream PNT+
   `127b50e3` (already on Mathlib 56a00585; the same PNT+ as `problems/pntplus_upstream`) and written to `pnt/`, a lake package of its own
   (`PrimeNumberTheoremAndV435`) that this one requires by path, as acab1a3 required the fork. The source of each file is
   in `PNT_SOURCES.txt`: 90 upstream, 1 merged with `git merge-file`, 5 fork files where the merge conflicts, 2 files
   the fork added. Both LICENSE files are kept.
2. `python3 -I fix_v435.py DIR`: 12 counted rules in 7 files, all inside proofs or import lines, plus 13 comment-only
   rules that mark PNT+'s own placeholder `sorry` lines for the no-sorry guard (see the build-log note below). Each rule must hit
   exactly its count, or nothing is written. One regex rule (`RE_RULES`, 2026-11-26) renames the fork's root-level
   `nabla` in `Wiener.lean` to `wienerNabla` (26 whole-word hits, all in that file): grh-lean (`Main`'s closure) declares
   a different root-level `nabla`, so without the rename no module can import both Robin1984 and grh-lean. The docstring lists them; in short: two missing Mathlib imports
   (`exchange_radius`, `AnalyticAt.re_ofReal`), a trailing `simp` with no goal left, a `simp` that no longer closes a
   `tsum` real-part goal, the
   `NullMeasurableSet` indicator lemma, one lambda binder type, `linear_combination'` (gone from Mathlib) at two sites,
   the speiser port's two `logDeriv_prod`/`logDeriv_mul` edits in `IEANTN/HadamardLogDerivative`, and in the fork's
   `MediumPNT` the old `LogDerivZetaBndUnif` / `LogDerivZetaHolcLargeT` statements restated at their single use and
   obtained from upstream's `...GenProp` versions via `Real.rpow_ofNat`.

No theorem statement was changed.

The lakefiles and manifests are written by hand: `pnt/lakefile.toml` has leancert, LeanArchitect and Mathlib at the
revisions in `problems/pntplus_upstream/lake-manifest.json` and the fork's own `leanOptions`; `lakefile.toml` requires
`pnt` by path.

## Checks

| check | command | result |
|---|---|---|
| copy = make_copy + fix_v435 | `ROBIN_GIT=<clone> PNT_GIT=<clone with f8f58c74 and 127b50e3> bash verify_port.sh` | PASS, 265 files compared |
| that check can fail | `... verify_port.sh --plant` (one byte appended to `MediumPNT.lean`) | PLANT CAUGHT |
| build + axioms of every edited proof + replay | labkit lean-batch `--replay-exact --parallel 1`, `verdicts/VERDICT_lean-batch_49e685ac.txt` | PASS at 49e685ac: 13 checks, 163 of 163 Robin1984 modules replayed + kernel plant, 11 audited names on the three standard axioms, 15 dependency sorries counted exactly, 4 planted controls red, 21 self-plants caught. At `--parallel 2` five certificate modules ran out of memory (rc=137), kept as `..._parallel2_FAIL.txt` |
| consumers | nicolas_rh and robin_finite lean-batch at 49e685ac | both PASS (their `verdicts/`) |

* `AxiomAudit.lean` (from `controls/gen_audit.py`) imports all 261 modules and prints the axioms of the 11 declarations
  whose proofs `fix_v435.py` edits, found from the rules themselves. The replay census is `Census.lean`, the 163
  Robin1984 modules. The PrimeNumberTheoremAnd files (`pnt/`) are a dependency package (`--allow-dep-sorry`), as the PNT+
  fork was before the port, so they are not replayed one by one and their sorry count is pinned instead. The source scan
  leaves out the 4 PNT+ files with placeholder `sorry`s (none of them contains `debug.skipKernelTC`, checked by grep).
  Everything nicolas_rh and robin_finite use from this copy is covered by their own audits, transitively.
* The build log has 15 `declaration uses sorry` warnings. 13 are in PNT+ files whose fork and upstream versions have
  the same number of `sorry`s: `IEANTN/ZetaSummary` (9), `Wiener` (2), `IEANTN/RosserSchoenfeld/RosserSchoenfeldPrime`
  and `...Zeta` (1 each). 2 are in LeanCert `CertifiedBounds/Li2` at d3e7f686 (the LeanCert PNT+ upstream pins). No
  audited name here or in the two consumers depends on any of them.
* Building the shared Mathlib checkout from here makes lake rewrite its `origin` URL to the `.git` form this manifest
  uses; lean_classics' lake switches it back. No source changes either way.
