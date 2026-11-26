# Small cubic cages n(3,g): certified values

VERDICT CLASS: COMPLETE for g = 5, 6, 7, 8 (values and uniqueness); PARTIAL for g = 9, 10 (lower bounds only, see
section 4). 2026-10-23.

## 1. What is certified

| g | n(3,g) | upper bound (the cage, Lean) | lower bound | uniqueness |
|---|---|---|---|---|
| 5 | 10 | Petersen: `petersen_egirth`, `petersen_isRegularOfDegree` | Lean `cage_five` (Moore bound) | SAT, LRAT + DRAT |
| 6 | 14 | Heawood: `heawood_egirth`, ... | Lean `cage_six` (even Moore bound) | SAT, LRAT + DRAT |
| 7 | 24 | McGee: `mcgee_egirth`, ... | Lean, no hypothesis: `cage_seven` (2026-11-26, section 4: BFS-tree relabelling + kernel search, no SAT); also 22 excluded by SAT (LRAT + DRAT) | SAT, LRAT + DRAT |
| 8 | 30 | Tutte–Coxeter: `tutte8_egirth`, ... | Lean `cage_eight` (even Moore bound) | SAT, LRAT + DRAT |
| 9 | (58, not certified here) | — | Lean >= 46 (`card_ge_of_cubic`); SAT excludes 46 and 48, so >= 50 | — |
| 10 | (70, not certified here) | — | Lean >= 62 (`card_ge_of_cubic`); SAT excludes 62, so >= 64 | — |

Lean names are in namespace `GraphClassics.CubicCages` (files `problems/graph_classics/lean/GraphClassics/CageCheck.lean`,
`CubicCageGraphs.lean`, `CubicCages.lean`). `cubicGirth g` = the set of n such that some 3-regular graph on `Fin n` has
`egirth = g` (Mathlib's `SimpleGraph.egirth`); `IsLeast (cubicGirth g) n` is the statement n(3,g) = n.
Axioms: every one of the 25 new names uses exactly propext, Classical.choice, Quot.sound (full graph_classics audit,
`problems/graph_classics/audit/audit.out`: AUDIT OK, 1657 theorems, plus a new planted `native_decide` theorem that the
audit flags). No `native_decide`: the girth and regularity facts are evaluated by the kernel through `decide` on a
Boolean test whose soundness is a Lean theorem (`cycle_length_ge_of_noShortB`).

### How the girth test works (CageCheck.lean)
A graph is an adjacency table; `tableGraph t n` joins u != v when each row lists the other. `noShortB t n m` explores,
from every s, every non-backtracking walk s, w, x, ... of length <= m + 2 and checks none returns to s.
Soundness: a cycle s -> w -> x -> ... -> s of length L splits as sw, wx (x != s) and a path from x to s avoiding w; a
path never steps back, so the walk enumeration meets it. If the test returns true, every cycle has length >= m + 3.
An explicit g-cycle then gives egirth <= g.

### SAT certificates
| level | claim | search | CNF clauses | CNF sha256 | LRAT (lrat_check.py) | DRAT (drat-trim) | models |
|---|---|---|---|---|---|---|---|
| none_n22_g7 | no cubic graph on 22 vertices has girth >= 7 | cegar UNSAT, 66 solves, 3590 blocked cycles | 163619 | `7927fa94e93ddb03…` | s VERIFIED | s VERIFIED | - |
| none_n46_g9 | no cubic graph on 46 vertices has girth >= 9 | cegar UNSAT, 7129 solves, 311780 blocked cycles | 392502 | `01ddfd42ad5c161d…` | s VERIFIED | s VERIFIED | - |
| none_n48_g9 | no cubic graph on 48 vertices has girth >= 9 | cegar UNSAT, 10659 solves, 583254 blocked cycles | 679809 | `c05ad77df8f37575…` | s VERIFIED | s VERIFIED | - |
| none_n62_g10 | no cubic graph on 62 vertices has girth >= 10 | cegar UNSAT, 11331 solves, 1005778 blocked cycles | 1218098 | `813873c61a43de35…` | s VERIFIED | s VERIFIED | - |
| unique_n10_g5 | every cubic graph on 10 vertices of girth >= 5 is the cage | enum UNSAT, 4 solves, 0 blocked cycles | 2430 | `63edfc916d5212fd…` | s VERIFIED | s VERIFIED | 4 |
| unique_n14_g6 | every cubic graph on 14 vertices of girth >= 6 is the cage | enum UNSAT, 12 solves, 320 blocked cycles | 14903 | `16f59cd444601b27…` | s VERIFIED | s VERIFIED | 8 |
| unique_n24_g7 | every cubic graph on 24 vertices of girth >= 7 is the cage | enum UNSAT, 2978 solves, 17524 blocked cycles | 272623 | `da08345a4f08e0e0…` | s VERIFIED | s VERIFIED | 2304 |
| unique_n30_g8 | every cubic graph on 30 vertices of girth >= 8 is the cage | enum UNSAT, 1293 solves, 19664 blocked cycles | 832139 | `68e5bf9b1ebbf026…` | s VERIFIED | s VERIFIED | 1024 |

n = 62, g = 10: the LRAT half ran in certify.sh, which was then stopped (its run timeout); the DRAT half and cert.json
came from `drat_stage.sh` on the same p.cnf (written once at 19:42 UTC, not rewritten; the sha256 in cert.json is the
bytes drat-trim read). The 7.6 GB LRAT proof was deleted after `s VERIFIED` to free disk, so its hash is not recorded.

Encoding (`cagesat.py`, edge variables only): degree exactly 3, all cycles of length < g forbidden (triangles and
4-cycles statically, longer ones as met by models: CEGAR), BFS-labelling symmetry breaking exactly as in the f(4) runs
(`problems/erdos64_f4_n30`). For n > 32 the degree <= 3 clauses and 4-cycles are also added lazily. Each final CNF is
checked clause by clause by `validate_cnf.py` (shares no code with the encoder), then refuted twice: CaDiCaL 2.1.3
LRAT checked by `lrat_check.py`, CaDiCaL DRAT checked by drat-trim. Uniqueness: every model of girth >= g is written
out, blocked by the negation of its edge set and the search goes on to UNSAT; `check_models.py` checks every blocked
model is cubic, has girth >= g and maps onto the cage by an explicit bijection checked edge by edge.

Why the CNF claim covers all graphs, not only connected ones: by Lean's `card_ge_of_cubic` each component of a
cubic graph of girth >= g has at least the Moore number of vertices (22 for g = 7, 46 for g = 9, 62 for g = 10, 10,
14, 30 for g = 5, 6, 8). Every level here is below twice that, so such a graph is connected, and BFS labelling applies.

## 2. Controls (all shown to fail on a planted defect)

| check | planted defect | result | file |
|---|---|---|---|
| Lean girth test | tutte8 girth >= 9, mcgee >= 8, petersen >= 6, Tutte–Coxeter with two edges rewired (still cubic) | all 4 rejected by the kernel; the true claims compile | `controls/lean_controls.out` |
| Lean regularity test | Petersen table with one edge removed | rejected | same |
| Axiom audit | sorry, bad axiom, indirect sorry, native_decide | all FAIL | `graph_classics/audit/audit.out` |
| validate_cnf.py | g-cycle clause, open path, AL3 minus a literal, AM3 across 2 vertices, altered BFS clause, fake BLK, header | 7/7 INVALID | `controls/attack_validate.out` |
| lrat_check.py | 19 proof / input mutants | 19/19 caught | `controls/attack_lrat.out` |
| drat-trim | cut proof, false unit, CNF without its C6 clauses | 3/3 not verified | `controls/attack_dratrim.out` |
| check_models.py | rewired edge, duplicate, vertex out of range, wrong cage | 4/4 caught | `controls/attack_models.out` |
| encoding (positive) | every BFS labelling (each root, 4 sibling orders) of each cage satisfies every non-BLK clause and is one of the blocked models; one unsound 7-cycle clause planted | 5 PLANT PASS, planted run PLANT FAIL | `controls/plant_bfs.out` |
| search (positive) | n = 24, g = 7 without blocks | finds a graph, isomorphic to McGee | `runs/` notes in VERIFY.md |
| lazy encoding (n > 32) | validator mutants on the n = 48 CNF; search at n = 40, g = 8 must find a graph, and all 160 BFS labellings of it must satisfy the CNF made from that run | 7/7 INVALID; SAT, cubic, girth 8; PLANT PASS | `controls/attack_validate_n48.out`, `controls/plant_bfs_lazy40.out` |

## 3. Prior art (incumbents), and what is claimed

| quantity | incumbent | this work |
|---|---|---|
| n(3,5..8) = 10, 14, 24, 30 and uniqueness | classical; the cage table at aeb.win.tue.nl/graphs/cages/cages.html (fetched 2026-10-23) lists all four as unique and cites McGee 1960 (girth 7) and Tutte 1947; uniqueness proofs not traced here | same values; machine-checked |
| n(3,9) = 58 | Brinkmann, McKay, Saager 1995 (computer search, no proof certificate) | only n >= 50 certified |
| n(3,10) = 70 | O'Keefe, Wong 1980 (computer search) | only n >= 64 certified |
| Lean / Mathlib | Mathlib 49fd9dee: `SimpleGraph.girth`/`egirth` exist; grep for petersen, heawood, mcgee, tutte.?coxeter, cage over Mathlib, Archive, Counterexamples: only `Counterexamples/HeawoodUnitDistance.lean` (a unit-distance embedding of the Heawood graph, no girth) | girth of the four cages, and n(3,5), n(3,6), n(3,8) as IsLeast theorems |
| DRAT/LRAT-certified cage values | none found: web searches for formalized or SAT-certified cages (Lean, Isabelle, Coq; "SAT modulo symmetries"; arXiv 2306.10427 and 2609.21555 read: neither certifies cages) | n(3,7) >= 24 and four uniqueness results |

So the claim is "machine-checked", and "first DRAT/LRAT-certified / first Lean-formalized that we could find", never a
new value. The search was not exhaustive (no Isabelle AFP full-text grep, no House of Graphs check: its cage entries
carry no certificates).

## 4. g = 9 and g = 10 beyond the Moore level

| level | search (CEGAR, one core) | certificate |
|---|---|---|
| g = 9, n = 46 (Moore level) | 22 s | LRAT + DRAT, section 1 |
| g = 9, n = 48 | 855 s | LRAT + DRAT, section 1 (certify.sh took 105 min) |
| g = 10, n = 62 (Moore level) | 4082 s | LRAT + DRAT, section 1 (lrat_check.py: 17812066 lemmas; drat-trim 4255 s) |

Stopped there. Search time rose about 40-fold from n = 46 to n = 48, so n = 50..56 (g = 9) and 64..68 (g = 10)
would each take many hours to days with this encoding, and the values are known (58, 70). Per the maintainer's 10-23 rule for
heavy runs (proceed only if novel or a stepping stone) they are not attempted.

## 5. Not done
- 22 \notin cubicGirth 7 is not proved in Lean (only by SAT); `cage_seven_of_not_mem` keeps it as a hypothesis.
- Uniqueness is not in Lean.

## 4. n(3,7) >= 24 in Lean with no SAT step (added 2026-11-26)

`GraphClassics.CubicCages.cage_seven : IsLeast (cubicGirth 7) 24`, axioms `propext, Classical.choice, Quot.sound`
(`problems/graph_classics/audit/McGeeAudit.lean`). Files in `problems/graph_classics/lean/GraphClassics/`:

| file | content |
|---|---|
| `MooreTree22.lean` | rung 1, `exists_relabel`: a cubic graph on `Fin 22` with every cycle longer than 6 has a relabelling containing the depth-3 cubic tree (the 22 BFS names are distinct because two distinct short paths would close a cycle of length <= 6) |
| `MooreSearch.lean` | the bit-table search and `search_sound` (only the soundness of its Boolean tests is used) |
| `MooreSearch22.lean` | `search22`, the girth-7 run from the tree, 13,737 nodes split into 32 `decide +kernel` pieces (generated by `moore/gen_search_lean.py`; the kernel re-runs every branch, and `search_succ_of` checks the split is complete) |
| `MooreSearchControls.lean` | planted controls, both must return `false` (a completion found): Petersen (girth >= 5, n = 10) and girth >= 6 on 22 vertices from six edges of a known completion |
| `McGeeCage.lean` | the join: `no_cubic_girth_ge_seven_22`, `not_mem_cubicGirth_seven_22`, `cage_seven` |

Node counts are machine-written: `moore/gen_search_lean.py` mirrors the Lean search and its count equals the
sizing script `moore_search.py` (13,737 nodes, 0 completions; Petersen 77 nodes, 16 completions).

Incumbents for "22 is not the order of a cubic graph of girth 7" (equivalently, no cubic Moore graph of diameter 3):

| source | kind | what it gives |
|---|---|---|
| Hoffman–Singleton 1960, "On Moore graphs with diameters 2 and 3" | paper proof | no Moore graph of diameter 3 and degree >= 3, so n(3,7) > 22 |
| this repo, section 2 (2026-10) | SAT, LRAT + DRAT checked | 22 excluded, and uniqueness of the four cages |
| this work | Lean 4 + Mathlib, kernel only (`decide +kernel`, no `native_decide`) | `cage_seven`, n(3,7) = 24 with no hypothesis |
| GitHub code search 2026-11-26 (`McGee language:Lean`, `mcgee girth`, `cage girth cubic`, `egirth 24 cubic`) | formal | no Lean proof of n(3,7) = 24 found; hits were unrelated, plus MoonshotAI/TCSExam `cage-girth`, an upper-bound construction task for n(3,13), not a lower bound |
