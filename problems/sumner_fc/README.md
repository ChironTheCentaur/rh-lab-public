# sumner_fc: El Sahili's 3n−3 bound for Sumner's conjecture, in formal-conjectures' wording

Target: `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.el_sahili` in
google-deepmind/formal-conjectures (`FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`, category
research solved, proof `sorry` at `ea8e3e19`): every tournament on `3n − 3` vertices contains every oriented tree on
`n ≥ 2` vertices. Route (El Sahili's own proof, JCTB 92 (2004) 183–187) and rungs: `PLAN.md`.

Lean v4.35.0, Mathlib `56a00585` (lean_classics' pin; Mathlib only, so the build cache applies).

## Built so far (rungs R1, E2, E3, E4)

| file | content |
|---|---|
| `SumnerFC/Defs.lean` | FC's `Digraph.IsTournament`, `IsOrientation`, `Hom`, `→g`, `CoeFun`, verbatim |
| `SumnerFC/Statement.lean` | FC's `IsOrientedTree`, `Embeds`, same `open` line and namespace, verbatim |
| `SumnerFC/Branching.lean` | El Sahili's Prop. 1 (`IsMSet.leaf_step`: an M-set of `[0, m)` gains a fresh out-neighbour of any of its points in `[0, m + 2)` and stays an M-set; `leaves_step` repeats it) and Cor. 1: out-branchings on `n ≥ 2` nodes have an M-embedding in every window of length `2n − 2` (`OutTree.exists_mEmbedding`); in-branchings embed in every vertex set of size `≥ 2n − 2` on which the digraph is a tournament (`OutTree.exists_inEmbedding_of_finset`) |
| `SumnerFC/Oriented.lean` | El Sahili's Theorem 1 (`OutTree.exists_mEmbedding_oriented`): a well-rooted oriented tree (`OutTree` + `fwd : α → Bool`, every child of the root forward) on `n` nodes with `b` backward arcs (`bwd`) and `c` backward components (`tops`: forward nodes with a backward child) has an M-embedding, arcs in their direction, in every window of length `w = 2n + 2(b − c)` (stated as `w + 2c = 2n + 2b`) of an injective position map with the first half of (M2), in a tournament; `exists_embedding_oriented` is the vertex form (any tournament with `≥ w` vertices). Gap 1 closed: the component peeled is the one whose top has maximal rank (`below_bwd`), so its subtree is the whole component and `cut` leaves a tree |
| `SumnerFC/Corollary2.lean` | El Sahili's Corollary 2 on rooted trees (`OutTree.exists_realizes`): an `OutTree` (any root) on `n ≥ 2` nodes with an arc relation `adj` orienting each tree edge `{x, par x}` one way (`IsOrient`) embeds injectively, every arc in its direction (`Realizes`), into every tournament with `≥ 3n − 3` vertices. Gap 2 closed by minimising `b` instead of `d`: `reroot` at a backward child of the root keeps the node and edge sets (`Realizes.of_reroot`) and removes exactly that child from the backward set (`bwd_reroot`); `b + b′ = n − 1` (`card_bwd_add_card_bwd_flip`); at a source with `2b ≤ n − 1`, `b = 0` uses Cor. 1 (`2n − 2`, needed at `n = 2`) and `b ≥ 1` uses Theorem 1 with `c ≥ 1` |
| `SumnerFC/MedianOrder.lean` | `exists_localMedian`: every finite tournament has an ordering `σ` of all its vertices (injective on `[0, card V)`) with Havet–Thomassé's property (M2) on every window: `vᵢ` beats at least half of `vᵢ₊₁..vⱼ`, and `vⱼ` is beaten by at least half of `vᵢ..vⱼ₋₁` (`IsLocalMedian`, closed under sub-windows by `IsLocalMedian.mono`) |

Nothing here proves the FC theorem yet; no claim about Sumner's conjecture is made by this package.

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| definition fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/sumner_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 8 planted edits |
| scripted | lean-batch (labkit/jobs/mkjob.py): **PASS** at `684e9396` (E4; `verdicts/VERDICT_lean-batch_684e9396.txt`: build, 48 names on the standard axioms, planted sorry/axiom and kernel plant red, replay 6 of 6 + kernel plant). Earlier: **PASS** at `9ecc4a4e` (E3; `verdicts/VERDICT_lean-batch_9ecc4a4e.txt`: build, 36 names on the standard axioms, planted sorry/axiom and kernel plant red, replay 5 of 5 + kernel plant). Earlier: **PASS** at `59d4e414` (E2; `verdicts/VERDICT_lean-batch_59d4e414.txt`: build, 19 names on the standard axioms, planted sorry/axiom and kernel plant red, replay 4 of 4 + kernel plant). Earlier: **PASS** at `d9530d91` (`verdicts/VERDICT_lean-batch_d9530d91.txt`: build, 8 names on the standard axioms, planted sorry/axiom and kernel plant red, replay 3 of 3 + kernel plant); fidelity PASS 8 of 8, self-test 8 of 8 (`verdicts/fidelity_d9530d91.txt`) | `PASS` |

## Incumbents

| who | object | status (2026-11-26 23:45Z) |
|---|---|---|
| El Sahili 2004 | the theorem, on paper | proved; the route used (two small gaps, PLAN.md) |
| Dross–Havet 2021 | `3n/2 + 3k/2 − 2` (implies it), on paper | earlier plan (PLAN.md at d9530d91) |
| formal-conjectures ea8e3e19 | statement | `sorry`; is the `sharp` variant only |
| GuillaumeBAUD-coder/open-math-agents | `sharp` variant proved | no `el_sahili` proof or PR |
| GitHub code search | `el_sahili` in Lean | FC file only (a miss is not proof of absence) |
| this repo | `GraphClassics.SecondNeighbourhood` median-order lemmas (list form) | reused in `MedianOrder.lean` |
