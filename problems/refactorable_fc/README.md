# refactorable_fc: three formal-conjectures statements on refactorable numbers, in their exact wording

Status: built on Lean v4.35.0 / Mathlib 56a00585 (lean_classics' pins), standard axioms only. lean-batch **PASS** at `7715d632`
(`verdicts/VERDICT_lean-batch_7715d632.txt`: build, 37 audited names on the standard axioms, planted sorry/axiom and
kernel plant red, replay 10 of 10; adds Ljunggren's theorem and the unconditional no-three to the `ae79295a` PASS);
fidelity (9/9 self-test) and plant-control outputs at the same commit in `verdicts/`. The next commit adds only these
verdict files and README text. **All three unconditional**: no RH, no GRH, no grh-lean. Uses Mathlib and
`LeanClassics.OmegaNormalOrder.card_omega_far_le` (Turán's variance bound for `ω`).

| FC name (`FormalConjectures/Wikipedia/RefactorableNumber.lean`, `ea8e3e19`) | FC category | here |
|---|---|---|
| `RefactorableNumber.zelinsky_refactorable_progression_conjecture` | **research open** | `RefactorableFC.zelinsky_refactorable_progression_conjecture`, proved |
| `RefactorableNumber.refactorable_hasDensity_zero` (Kennedy–Cooper 1990) | research solved | `RefactorableFC.refactorable_hasDensity_zero`, proved |
| `RefactorableNumber.no_three_consecutive_refactorable` (Zelinsky 2002) | research solved | `RefactorableFC.no_three_consecutive_refactorable`, proved (Ljunggren's theorem proved too, `RefactorableFC.LjunggrenProof.ljunggren`) |

```lean
theorem RefactorableFC.zelinsky_refactorable_progression_conjecture :
    ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable →
      ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m]

theorem RefactorableFC.refactorable_hasDensity_zero :
    {n : ℕ | n.IsRefactorable}.HasDensity 0

theorem RefactorableFC.no_three_consecutive_refactorable (n : ℕ) :
    ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 2).IsRefactorable)

-- RefactorableFC.Ljunggren : Prop := ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239
theorem RefactorableFC.LjunggrenProof.ljunggren : RefactorableFC.Ljunggren
```

Token for token FC's statements. formal-conjectures is on another Lean toolchain and cannot be imported, so
`Nat.IsRefactorable`, `Set.partialDensity` and `Set.HasDensity` are copied verbatim, in the same namespaces, into
`RefactorableFC/Defs.lean` (Apache-2.0, The Formal Conjectures Authors). Do not import this package together with FC.

## Zelinsky's Conjecture 32 (`RefactorableFC/Zelinsky.lean`, about 20 lines of proof)

Zelinsky, *Tau numbers: a partial proof of a conjecture and other results*, J. Integer Seq. 5 (2002), Art. 02.2.8,
p. 9: "**Conjecture 32.** Any arithmetic progression of positive integers which contains a tau number contains
infinitely many tau numbers." FC's wording ("for every modulus `m ≥ 1` and refactorable `n₀`, some refactorable
`n > n₀` has `n ≡ n₀ (mod m)`") is equivalent to it: re-read against the paper 2026-11-26, no condition dropped.
Wikipedia also lists it as unsolved.

Proof: take a prime `q ≡ 1 (mod m)` with `q > n₀` (Mathlib `Nat.exists_prime_gt_modEq_one`) and `n = n₀ q^(q−1)`.
As `q ∤ n₀`, `d(n) = d(n₀) · q`, which divides `n₀ · q^(q−1)`; and `q^(q−1) ≡ 1 (mod m)`.

## Kennedy–Cooper density 0 (`RefactorableFC/Density.lean`, about 200 lines)

1. `n = b² a`, `a` squarefree: every `p ∣ a` has odd exponent in `n`, so `2^ω(a) ∣ d(n)`; if `n` is refactorable,
   `2^ω(a) ∣ n` (`two_pow_omega_dvd`).
2. `#{a ≤ y : ω(a) < K} ≤ ε y + Y(K, ε)` (`card_omega_lt_le`, from Turán's bound).
3. A refactorable `n ≤ N` has `2^K ∣ n`, or `b² ∣ n` with `b > B`, or `n = b² a` with `b ≤ B` and `ω(a) < K`
   (`refactorable_subset`); the three counts are `≤ N/2^K`, `≤ 2N/(B+1)`, `≤ B(εN + Y)` (`card_refactorable_le`).

## No three consecutive: the reduction (`RefactorableFC/NoThree.lean`)

Zelinsky's proof (pp. 15–16) reduces three consecutive tau numbers to `x² + 1 = 2w⁴` and then uses Ljunggren's theorem
that its only positive solutions are `(1, 1)` and `(239, 13)` (Steiner–Tzanakis 1991, linear forms in logarithms).
Zelinsky himself calls the known proofs "quite lengthy and involved". No Lean proof of Ljunggren's `x² + 1 = 2y⁴` was
found (GitHub code search `Ljunggren language:Lean`, 2026-11-26: only Rob1Ham/odd_perfect_number, which treats other
Nagell–Ljunggren equations). It was decided (2026-11-26) to land the reduction now with Ljunggren as the named hypothesis
`RefactorableFC.Ljunggren`, and to price Ljunggren separately (`LJUNGGREN_PRICE.md`).

The reduction, all proved: an odd refactorable number is a square (`isSquare_of_odd`); for odd `m`, `2m` refactorable
⇒ `m` refactorable (`of_two_mul`). If `n` is odd, `n` and `n + 2` are squares two apart: impossible. If `n` is even,
`n + 1 = x²` with `x` odd and `n + 2 = x² + 1 = 2m` with `m` odd and refactorable; every odd divisor of `x² + 1` is
`≡ 1 (mod 4)` (`mod_four_of_dvd_sq_add_one`), so each factor `e_p + 1` of `d(m)` is `≡ 1 (mod 4)` and `m = w⁴`
(`pow_four_of_sq_add_one`). Ljunggren gives `x ∈ {1, 239}`: `x = 1` makes `n = 0`, not refactorable, and
`d(239²) = 3 ∤ 239²` (`not_isRefactorable_239_sq`).

## Ljunggren's theorem (`RefactorableFC/Ljunggren/`, Luo–Lin's elementary proof)

M. Luo and L. Lin, *An elementary solution of x² − 2y⁴ = −1*, Proc. Amer. Math. Soc. 154 (2026) 989–996,
doi:10.1090/proc/17533 (PDF read 2026-11-27; survey and price in the project file `LJUNGGREN_PRICE_v2.md`). Writing
`Q n + P n √2 = (1 + √2) ^ n` for `n : ℤ`, the proof follows the paper section by section:

| paper | file | Lean |
|---|---|---|
| §2, (2.1)–(2.5); solutions of `a² − 2b² = −1` are `(Q n, P n)`, `n` odd | `Pell.lean` | `Q_add`, `P_add`, `Q_sq_sub`, `P_neg`, `Q_dvd_P_add`, `neg_pell_classify` (via Mathlib's `Pell.IsFundamental.eq_pow_of_nonneg` for `3 + 2√2`) |
| Lemma 3.1 (eleven covering moduli) | `Sieve.lean` | `sieve`; the residue table is `sieveOK_eq`/`periodOK_eq`, `decide +kernel` (no `native_decide`), no axioms |
| Lemma 4.1, Theorem 1.1 (Jacobi symbols) | `Jacobi.lean` | `theorem_1_1`, `theorem_1_1_core` (Mathlib `jacobiSym`, quadratic reciprocity) |
| Lemmas 5.1, 5.2 (the sextic) | `Seven.lean` | `sextic`, `seven` |
| Lemma 4.2, Corollary 4.3, conclusion | `Main.lean` | `split`, `cor_4_3`, `P_sq` (odd `n`, `P n = □` ⇒ `n = ±1, ±7`), `ljunggren` |

`NoThreeFC.lean` then states FC's theorem under FC's name (statement copied from `ea8e3e19` by script) and proves it
with `no_three_consecutive_refactorable_of_ljunggren ljunggren`.

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_refactorable_fc.sh` | `RED AS PLANTED` (line 6: density 1; line 10: `n < n₀`; line 13: `10` refactorable; line 30: FC's unconditional no-three with Ljunggren faked by `rfl`; line 35: gap 3; line 46: the sieve table with survivor `833` dropped, `decide +kernel` refuses it; line 50: Ljunggren without `239`; the true restatements and FC's two `test` lemmas compile) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/refactorable_fc_fidelity.py FC --self-test` | `PASS`, self-test catches all 9 planted edits (no-three: the full unconditional statement, and the conditional one's conclusion after `(n : ℕ) :`) |

## Incumbents

| who | object | status |
|---|---|---|
| Kennedy–Cooper 1990 | density 0, on paper | proved |
| Zelinsky 2002 | no three consecutive, on paper (via Ljunggren) | proved; Conjecture 32 stated as open |
| Wikipedia "Refactorable number" (read 2026-11-26) | Conjecture 32 | listed as unsolved |
| formal-conjectures `ea8e3e19` | all three statements | `sorry`, no `formal_proof` link; FC PRs #6644, #7725 touch other refactorable statements |
| GitHub code search 2026-11-26 (`IsRefactorable`, `refactorable`, `tau_number`, all `language:Lean`) | a Lean proof | only FC's own files (default branches only: misses open PRs, see next row) |
| GuillaumeBAUD-coder/open-math-agents (opened 2026-11-26 23:03 UTC, open; not re-read here) | Lean proof of Conj. 32 in FC's wording, same `n₀ q^(q−1)` construction | **earlier than this package** (ours: proof commit 23:1x UTC); our code search missed it because it searches default branches only |
| re-check 2026-11-27 | FC `main`, all 973 open-math-agents PR heads, GitHub code search (`Ljunggren`, `"2 * y ^ 4"`, `IsRefactorable`, all `language:Lean`) | `no_three_consecutive_refactorable` still `sorry` in FC; no PR head has a `.lean` file naming it or Ljunggren; no Lean proof of `x² + 1 = 2y⁴` found |
| Luo–Lin 2026 | elementary proof of Ljunggren's theorem, on paper | formalised here |
| this package | Lean proofs of FC's exact statements, Ljunggren's theorem in Lean | standard axioms only; Conj. 32 is **second**; density 0, no-three and Ljunggren have no incumbent found |
