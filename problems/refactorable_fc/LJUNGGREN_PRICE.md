# Ljunggren's theorem: what it would take (first pricing, 2026-11-26)

Status: SUPERSEDED 2026-11-27. Ljunggren is proved in `RefactorableFC/Ljunggren/` by Luo–Lin's elementary method (in about one session, not the 30+ priced here or the 6–10 of the re-price). Kept as the record of the first pricing.

**Statement needed** (`RefactorableFC.Ljunggren`): every natural solution of `x² + 1 = 2y⁴` has `x = 1` or `x = 239`.
Discharging it turns `no_three_consecutive_refactorable_of_ljunggren` into FC's unconditional
`no_three_consecutive_refactorable`.

## Known proofs (as cited, not re-read yet)

| proof | method | what Lean would need | Lean status |
|---|---|---|---|
| Ljunggren 1942 (Avh. Norske Vid. Akad. Oslo) | units of a quartic field + Skolem's p-adic method | explicit ring of integers and unit group of a quartic field, p-adic analytic power series argument | nothing of this in Mathlib or lean-pool (2026-11-26 search) |
| Steiner–Tzanakis 1991 (J. Number Theory 37), Zelinsky's citation | Baker-type lower bound for linear forms in logarithms + lattice reduction | an explicit Baker/Matveev bound (huge formalisation; none in Lean that we know of) + certified LLL computation | none found |
| later "simplified" proofs (Thue-equation / Padé routes) | reported in the literature; NOT yet located or read | — | — |

## First estimate

Order of magnitude **30+ sessions** for either classical route; neither is a quick win. The cheapest credible next step
is a ~1-session literature read to find the shortest known proof (a Thue-equation or hypergeometric/Padé route would
avoid Baker), then price that one rung by rung. No elementary local argument can replace it: refactorability of the
third number `x² − 1` was checked by hand for an escape and none is visible (any proof must exclude solutions that
satisfy every congruence condition).

## Incumbents

| who | Ljunggren `x²+1=2y⁴` in Lean |
|---|---|
| Mathlib, lean-pool `4d9a1461`, GitHub code search `Ljunggren language:Lean` (2026-11-26) | none (Rob1Ham/odd_perfect_number has other Nagell–Ljunggren equations, not this one) |
