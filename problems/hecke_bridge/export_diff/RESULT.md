# Hecke bridge: #196 (OpenAI's Mathlib d13f23b7) vs #197 (lean_classics' Mathlib 51e6992e), compared by elaborated declarations

STATUS: **PASS** (`bash verdict.sh`; scripted job PASS at b35eb952, `verdicts/VERDICT_export_diff_b35eb952.txt`, 2026-10-28).

## Question

#197 runs OpenAI's Hecke definitions and our bridge on lean_classics' Mathlib. `hecke_shim_check.py` already binds
the SOURCE bytes (Defs = OpenAI's file minus the sorry stanza, Bridge = #196's text + 3 `any_goals` lines). It did
not show that the same text means the same thing on an older Mathlib. This compares the ELABORATED declarations.

## Method

`Dump.lean.in` runs inside each package (`lake env lean`), takes every constant declared in the Defs and Bridge
modules (179 roots: OpenAI's definitions + lemmas, our bridge theorems) and walks their dependency closure:
types of everything; values of definitions and opaques; constructors of inductives; theorem statements but not
theorem proofs. Each constant gets two independently seeded 64-bit structural hashes (own hash, not `Expr.hash`;
binder names and mdata ignored, universe parameters by position). Mode `erase-inst` (the one the verdict uses)
replaces every proof subterm by `_PROOF` and every instance subterm by `_INST C`, where `C` is its class type
(e.g. `_INST (NormedSpace ℂ ℂ)`): which class on which type is kept, the path that built the instance is not.
`compare.py` pairs the two dumps on the constant NAME carried in the data and asserts the key sets.

## Result

| | count |
|---|---|
| constants in closure, OpenAI's pin / ours | 1473 / 1477 |
| roots (OpenAI definitions + bridge theorems), same name set | 179 = 179 |
| OpenAI definitions that differ | **0** (`LFunction`, `continuedLattice`, `xShift`, `yShift`, `parityPair`, ... all equal) |
| bridge statements that differ | **0** (only two auxiliary `rescale._proof_N` obligations, see below) |
| Mathlib-side differences | 36, every one listed and classified in `expected_diffs.tsv`; the verdict requires the observed set to EQUAL it |

Without instance erasure (mode `erase`, `out/cmp_erase.txt`) 11 root statements differ; `out/stmt_hb.txt` /
`out/stmt_lc.txt` (`pp.explicit`) show the differences are instance paths only, e.g.
`CommSemiring.toSemiring (Semifield.toCommSemiring ℝ)` vs `DivisionSemiring.toSemiring (Semifield.toDivisionSemiring ℝ)`.

The 36 Mathlib-side differences (side-by-side text in `out/show_hb.txt` / `out/show_lc.txt`):

| class | n | what changed between the pins |
|---|---|---|
| lp-refactor | 4 | `eLpNorm`, `MemLp`, `Lp`, `L1.integralCLM'`: OpenAI's `eLpNorm` is ⊤ on non-AE-strongly-measurable `f` and `MemLp := eLpNorm < ⊤`; ours has `MemLp := AEStronglyMeasurable ∧ eLpNorm < ⊤`. `MemLp` is the same predicate, so `Lp`, `Integrable` and the Bochner integral agree; `eLpNorm` itself differs only on non-measurable `f` |
| coeff-finsupp | 4 | `Polynomial.coeff : R[X] → ℕ →₀ R` in OpenAI's (coerced at use) vs `R[X] → ℕ → R`; `leadingCoeff`, `Polynomial.sum`, `AdjoinRoot.powerBasisAux'` differ only through it |
| hierarchy-layout | 6 | `Monoid.mk`, `AddMonoid.mk`, `AddZeroClass.mk`, `MulOneClass.mk`, `AddSemigroup(.mk)`: same axioms, fields grouped differently |
| file-move | 10 | `Mathlib/Data/Real/Basic` moved to `Mathlib/Basic/Real/Basic`; the private `Real.lt` and its `irreducible_def` wrappers carry the path. Includes OpenAI's `rescale._proof_1/2`, whose statements mention `Real.lt` |
| hygiene | 5 | `tsum`'s `irreducible_def` wrapper got another hygiene counter; body prints identically |
| same-function | 3 | `List.countP.go`: `bif p x` vs `if p x = true` |
| universe-order | 3 | `Finsupp`, `Finsupp.domLCongr`, `linearEquivFunOnFinite`: `Type (max u v)` vs `Type (max v u)` |
| arg-order | 1 | `ContinuousLinearMap.extend`: implicit arguments `{F} {Eₗ}` swapped |

None of them changes the value of a term the bridge's definitions or statements use. The classification is by
reading the printed bodies, not by a machine proof of equivalence (that would need both Mathlibs in one kernel).

## Controls (`plant.sh`, RED AS PLANTED; `out/plant.log`)

* C0: lean_classics' Defs recompiled as a fresh module dumps IDENTICALLY to the shipped one (recompile path and
  package-name normalisation change nothing).
* M1/M2/M3: Defs with `parityPair`'s `3 * L ^ 2 → 4 * L ^ 2`, `LFunction`'s `/ 6 → / 5`, `xShift`'s `2 * a → a`.
  Each time the diff set grows by exactly the mutated definition plus auxiliary `._proof_N` obligations whose
  statements mention the mutated value; nothing vanishes.
* K: `compare.py` on OpenAI's dump with `Complex.exp`'s hash flipped reports exactly `Complex.exp`.
* Attacked: with definition values left out of the hash, `plant.sh` reports CONTROL BROKEN (M1-M3 not flagged).
* Dependency-level changes are detected on real data: the 36 Mathlib diffs above.

## Not covered (BLIND)

* Two DIFFERENT instances of the same class on the same type (say a second topology on ℂ) hash equal in
  `erase-inst` mode. Mode `erase` keeps instance terms; its 11 root differences were read by hand (instance paths).
* Theorem proofs are not compared (proof irrelevance); both packages' proofs are kernel-checked by their own
  lean-batch verdicts (7b764112, 5e70823c).
* The Mathlib-side classification above is by reading, not by a certificate.

## Verify

```
cd problems/hecke_bridge && lake exe cache get && lake build HeckeBridge
cd ../lean_classics && lake exe cache get && lake build LeanClassics.Hecke.Bridge
bash ../hecke_bridge/export_diff/verdict.sh        # PASS; writes out/VERDICT.txt (input hashes inside)
```
