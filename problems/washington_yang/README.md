# washington_yang: Washington–Yang's odd Robin criterion (arXiv:2008.04787, Theorem 1.2), in Lean

STATUS (2026-11-26):
* rung W1 — **odd inequality ⇒ RH, PROVED unconditionally** (lean-batch PASS `7fec97ae`, `verdicts/`).
* rung W2 — **RH ⇒ odd inequality for odd n with log n ≥ 100000, PROVED** (hypothesis: Mathlib's
  `RiemannHypothesis`, nothing else; standard axioms only; lean-batch PASS `2bde2942`, `verdicts/`).
* rung W3 — **odd inequality for odd c₀ ≤ n with log n < 100000, PROVED unconditionally** (no RH; standard
  axioms only; lean-batch PASS `47431dac`, `verdicts/`, 4 W3 plant steps added to the inherited ones).
* rung W4 — **the join, `riemannHypothesis_iff_statement : RiemannHypothesis ↔ Statement`** (and the `≤` form
  `riemannHypothesis_iff_statementWeak`), `WashingtonYang/Join.lean`: RH ⇒ statement splits at log n = 100000 (W2
  above, W3 below); statement ⇒ RH is W1. This is an RH-EQUIVALENCE: neither side is proved. lean-batch PASS
  `3e033b65`, `verdicts/`.
* Not here: the grh-lean application (`washingtonYang_onGRH`, label RESTS_ON_GRH) needs its own package, because
  `problems/rests_on_grh` (LeanClassics) cannot import the Robin1984 closure. Plan in.

The whole statement is equivalent to RH, so it can never be proved unconditionally; joined with grh-lean it would
rest on grh-lean (RESTS_ON_GRH), never "unconditional".

## W3: the finite range, unconditionally

```
theorem WashingtonYang.oddIneq_of_finite {n : ℕ} (hodd : Odd n) (hc : c0 ≤ n)
    (hH : Real.log (n : ℝ) < 100000) : OddIneq n
theorem WashingtonYang.oddIneq_of_finite_rows ... (hH : Real.log n < oddRowsHi) : OddIneq n   -- oddRowsHi ≈ 105729.93
```

Method (`WashingtonYang/Finite/`): an `OddRow` is Robin1984's `RobinFiniteRow` — the colossally-abundant box
**including** the prime 2, checked by Robin1984's own `RobinLayerChecks` / `RobinFiniteProductChecks` — plus `k`, the
exponent of 2 removed. For odd n, m = 2^k n has log(σ(m)/m) − λ log m ≤ U (Robin1984's box bound,
`robin_objective_le_finite_box`) and σ(m)/m = σ(n)/n · (2^{k+1}−1)/2^k (`abundancy_two_pow_mul`), so
log(σ(n)/n) ≤ U + λk log 2 + log(2^{k+1}/(2^{k+1}−1)) − log 2 + λ log n. `oddUpper` bounds the first three terms
rationally and the endpoint checks are Robin1984's `RobinFiniteEndpointCheck` with it (`OddRowChecks.sound`). k is the
number of 2-layers of the box, so nothing is lost against an odd box.

* 30 rows (`scripts/w3_gen.py`: float search proposes, an exact `Fraction` mirror accepts, Lean decides) chain log n
  from `65.091090931` (a certified lower bound of log c₀ = 65.0910909…, `oddRowsLo_le_log_c0`) to `105729.927366`.
* First-layer prime products: a prefix of Robin1984's 105 trial-division blocks, then row-specific patch blocks
  (Robin1984-style trial division below 1009, robin_finite's gcd-with-1008! test above; `Products.lean`).
  Higher layers by robin_finite's `wilsonBox`. Adds `RobinFinite` (path `../robin_finite`) as a dependency; only
  `RobinFinite.FastCore`, `.BigG`, `.Fast` are imported.
* Tight at the bottom as expected: row 0's lower endpoint passes with 2e-7 of slack (the generator's slack), and
  mpmath (not a certificate) puts σ(c₀)/c₀ at 0.999908 · (e^γ/2) log log c₀.

### Incumbents (comparative table)

| source | odd n where σ(n) < (e^γ/2) n log log n is certified, without RH | kind |
|---|---|---|
| Washington–Yang arXiv:2008.04787, §3 | c₀ ≤ n below x₁ (computer check of odd colossally abundant numbers) | computation, not formal |
| GitHub code search 2026-11-26 (see PLAN.md) | nothing | — |
| **this package** | **odd c₀ ≤ n, log n < 105729.93** | **Lean, kernel-checked** |

So this formalises the paper's finite check; it is not a new range for the inequality (the paper's own verification
plus RH covers everything) and settles nothing open.

### W3 planted controls

| control | what is planted | must |
|---|---|---|
| `controls/plant_w3.sh` (`controls/W3Plant.lean`, from `scripts/w3_plants.py`) | p1 row 0 with lo at log N (N the paper's last violator, inside the row); p2 row 0 with k := 0 (prime 2 not removed); p3 last row hi +5%; p4 row 0 λ +1%; p5 row 0 gainUpper −1e-9; p6 the cover with the middle row dropped; p7a a gcd patch block, p7b a trial patch block with numerator + 1; p8 the best honest row through log N, where the inequality fails (best miss 1.22e-3, matching N's violation 1.00121); p9 the first lo 1e-9 above the certified bound of log c₀ | each `¬ check(plant)` proved by `decide +kernel`; file compiles with no error and the plant name set is exactly the ten; the Python mirror rejects all ten too |
| `controls/plant_plantsh_w3.sh` | p4's slope replaced by row 0's real slope | `plant_w3.sh` must report CONTROL BROKEN |
| `scripts/w3_regen_check.sh` | none: regenerates rows and plants from scratch | byte-identical |
| `controls/plant_regen_w3.sh` | one digit of row 10's slope changed | regen check must fail naming `Row10.lean` |
| `AxiomAudit.lean` | as before | every W3 name on `propext`, `Classical.choice`, `Quot.sound` only |

Independent sanity check (mpmath, not a certificate): for c₀ and 226 random odd smooth n with log n ∈ [log c₀, 300],
log(σ(n)/n) stayed below each covering row's bound oddUpper − log 2 + λ log n (closest: c₀, 8.6e-5 below).

Reproduce: `python3 scripts/w3_gen.py 100000 /tmp/w3 && python3 scripts/w3_emit.py /tmp/w3/plan.pkl . &&
python3 scripts/w3_plants.py /tmp/w3/plan.pkl .` (or `bash scripts/w3_regen_check.sh`).

## W2: RH ⇒ odd inequality at large height

```
theorem WashingtonYang.oddIneq_of_RH_large_log (hRH : RiemannHypothesis) {n : ℕ} (hodd : Odd n)
    (hH : 100000 ≤ Real.log (n : ℝ)) : OddIneq n      -- σ(n) < (e^γ/2) n log log n
```

Robin1984's `robin_log_margin_lt_zero_of_RH` with the prime 2 removed (`WashingtonYang/LargeHeight.lean`): for odd n
the Mertens sum lower bound runs over S ∪ {2} (gain log 2 − 1/2) and the slot p = 2 of the complete exponent budget
leaves 1/2 − 2 log 2/(H log H) unused (H = log n), so the margin drops by log 2 − 2 log 2/(H log H).

Cutoff, as a table (relative to H^{-1/2}/log H; prime-cost lower bound Robin1984's 113/50 = 2.26; numbers from `scripts/w2_margin.py` → `scripts/w2_margin.out`):

| H = log n | true Mertens poly + slot cost (mpmath, not a certificate) | bound provable with Robin1984's constants | room under 2.26 |
|---|---|---|---|
| 74500 | 2.2521 + 0.0051 = 2.2572 | 2.2587 + 0.0051 = 2.2638 | none (−0.0038) |
| 100000 | 2.2376 + 0.0044 = 2.2420 | 2.2439 + 0.0044 = 2.2483 (proved, `mertensScalar_add_two_slot_lt`) | 0.0117 |

So the cutoff is 100000, not Robin's 74500: reaching 74500 needs tighter γ, log 4π and log H · H^{-1/6} bounds
and a prime-cost coefficient above 113/50 (true value 2.2657 at 74500). W3 must cover log n < 100000;
robin_finite already certifies Robin's inequality to log n < 10^6, so its row pattern reaches that range.

Planted control: `controls/LargeHeightPlant.lean` (main theorem at 74500, for even n, flipped sign of m(2),
coefficient lemma at 74500, slot p = 2 without its loss) must fail at exactly lines {6, 9, 11, 14, 21}
(`controls/plant_largeheight.sh`), and `controls/plant_plantsh_lh.sh` shows that set comparison can fail.

## Statement

Source, Theorem 1.2 (= Thm 3.6): "The Riemann hypothesis is equivalent to the statement that
σ(n)/(n log log n) < e^γ/2 for all odd n ≥ c_0 = 18565284664427130919514350125 = 3^4 · 5^3 · 7^2 · 11 · 13 ⋯ 67."

```
def WashingtonYang.c0 : ℕ := 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * ∏ p ∈ (Finset.Icc 11 67).filter Nat.Prime, p
theorem WashingtonYang.c0_eq : c0 = 18565284664427130919514350125          -- decide +kernel
def WashingtonYang.StatementWeak : Prop := ∀ n : ℕ, Odd n → c0 ≤ n →
  (σ 1 n : ℝ) ≤ exp γ / 2 * n * log (log n)
theorem WashingtonYang.riemannHypothesis_of_statementWeak (h : StatementWeak) : RiemannHypothesis
theorem WashingtonYang.riemannHypothesis_of_statement (h : Statement) : RiemannHypothesis   -- strict form
```

Mathlib's `RiemannHypothesis`, `ArithmeticFunction.sigma 1`, `Real.eulerMascheroniConstant`, `Real.log`. The
hypothesis form with `≤` is stronger than the paper's `<` (the paper's proof also assumes `≤`).

## Proof

Robin1984 (problems/robin1984_v435) gives, from ¬RH, Robin counterexamples at `L = lcm(1..P)` for arbitrarily large `P`
(`arbitrarilyLarge_lcmUpto_robinCounterexample_of_nicolasOmegaMinus`, after
`exists_nicolasJ_omegaMinus_of_not_riemannHypothesis`). Take `P ≥ 125`, write `L = 2^k m` with `m` odd. `c₀ ∣ lcm(1..125)`
(`decide +kernel`) and `c₀` is odd, so `c₀ ∣ m`, `m ≥ c₀`. Then `σ(L) = σ(2^k) σ(m) < 2^{k+1} σ(m) ≤ e^γ 2^k m log log m
≤ e^γ L log log L`: Robin holds at `L`, contradiction. (The paper's proof uses even colossally abundant violators; the
lcm form needs no CA theory.)

## Incumbents

| source | what | kind |
|---|---|---|
| Washington–Yang, arXiv:2008.04787, Thm 1.2 | both directions | paper (+ computer check for RH ⇒) |
| kimihiro64/Robin1984 (our port robin1984_v435) | RH ⇔ Robin's inequality for n > 5040 | Lean; used here |
| GitHub code search 2026-11-26 (title, c₀ digits, "Eum Koo", odd Robin + eulerMascheroniConstant) | no Lean formalisation found | — |

Credit: the theorem is Washington–Yang's; this package is its Lean form (converse half).

## Checks

| check | command | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names on propext, Classical.choice, Quot.sound; `Plants.plant_sorry`, `Plants.plant_axiom` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | fail the audit |
| mutated claims | `bash controls/plant_converse.sh` | errors at exactly lines {5, 8, 14, 16} of `controls/ConversePlant.lean`: c₀ ∣ lcm(1..124); c₀ without 67; transfer from (2/3)e^γ; negated conclusion |
