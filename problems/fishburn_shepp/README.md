# fishburn_shepp: the Fishburn–Shepp (XYZ) inequality in Lean

Status: **proved**, no `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). lean-batch **PASS**
at `0b8725b6` (`verdicts/VERDICT_lean-batch_0b8725b6.txt`: build, 21 audited names, planted sorry/axiom and kernel
plant red, replay 4 of 4). The next commit adds only these verdict files and README text. Lean v4.35.0,
Mathlib `56a00585` (lean_classics' pin). Mathlib only, no rh-lab dependency, so it can be upstreamed.

Closes the TODO "Prove the Fishburn-Shepp inequality." in Mathlib's
`Mathlib/Combinatorics/SetFamily/FourFunctions.lean` (still listed on `master`, 2026-11-26). Any Mathlib PR is
outreach and waits for the maintainer.

```lean
/-- The linear extensions of a finite poset `α`, as order-preserving bijections `α ≃ Fin (card α)`. -/
noncomputable def FishburnShepp.linearExtensions (α) [PartialOrder α] [Fintype α] [DecidableEq α] :
    Finset (α ≃ Fin (Fintype.card α)) := {σ | StrictMono σ}

theorem FishburnShepp.fishburn_shepp (x y z : α) :
    #{σ ∈ linearExtensions α | σ x < σ y} * #{σ ∈ linearExtensions α | σ x < σ z} ≤
      #(linearExtensions α) * #{σ ∈ linearExtensions α | σ x < σ y ∧ σ x < σ z}
```

That is, for a uniformly random linear extension, `P(x < y ∧ x < z) ≥ P(x < y) · P(x < z)` (Shepp, Ann. Probab. 10
(1982) 824–827; Fishburn, Order 1 (1984) 127–137, who also proved strictness under conditions, NOT formalised here).
Wikipedia's "Fishburn–Shepp inequality" redirects to "XYZ inequality", which states this form.

## Proof (Shepp's FKG argument, finite version)

| file | content |
|---|---|
| `FishburnShepp/Lattice.lean` | `strictMaps α m` = maps `ω : α → Fin m` with `a < b → ω a < ω b`. Encode `ω ↦ (−ω x, i ↦ ω i − ω x)` in `ℤ × (α → ℤ)`; the image is closed under `⊓`/`⊔` and `{ω x < ω y}`, `{ω x < ω z}` are up-sets, so Mathlib's `four_functions_theorem` gives `card_mul_card_le_strictMaps` |
| `FishburnShepp/Count.lean` | injective members ↔ (linear extension, `n`-subset of `Fin m`) for any order-invariant event (`card_inj_strictMaps`); non-injective maps `≤ n² m^(n−1)` (`card_not_injective_le`); together `card_strictMaps_bounds` |
| `FishburnShepp/Main.lean` | `linearExtensions`, the bridge to injective `strictMaps α n`, and the limit `m → ∞` done with one explicit `m` (`exists_choose_large`, via `Nat.pow_sub_le_descFactorial`) and integer arithmetic (`limit_arith`) |

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | 21 real names on `propext, Classical.choice, Quot.sound` (or fewer); both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` (reversed inequality) |
| statement brute force | `python3 -I controls/xyz_bruteforce.py 4` | `PASS`: 14554 (poset, x, y, z) cases on ≤ 4 labelled points, 0 violations; the reversed inequality fails in 2042 cases (not vacuous); planted flipped event caught (2042 violations) |

## Incumbents (searched 2026-11-26)

| where | query | result |
|---|---|---|
| GitHub code, Lean | `Fishburn`, `Shepp`, `"Fishburn-Shepp"`, `fishburn_shepp`, `xyz inequality` | only copies of Mathlib's TODO line; no proof |
| mathlib4 PRs and issues | `Shepp`, `Fishburn` | none |
| LeanCamCombi | `Shepp`, `LinearExtension` | none |
| atlas-lean | `MathlibExt/Combinatorics/Poset/LinearExtension.lean` | definitions and nonemptiness only |

No Lean proof of the Fishburn–Shepp / XYZ inequality was found. Yaël Dillies called it low-hanging fruit on Zulip (2023).

## Not done (later rungs)

* Mathlib-style polish for upstreaming: drop `open scoped Classical` from statements (decidable instances), a
  probability form, placement next to `fkg` in `FourFunctions.lean`, linter warnings.
* Fishburn's strict form.
