# R5g verification (one command each, from problems/erdos50_fc)

R5G.md §1–§2 are paper: prose proofs (Lemma Dev, Lemma B, Proposition V, Theorem G), §3 is HEURISTIC, all labelled. A
fresh review reads them. The scripts re-derive every number the document quotes, check Theorem G's exponent
inequalities in exact rational arithmetic, and run an exhaustive float census (EVIDENCE) with four planted bugs.

```
python3 -I r5g/constants_r5g.py r5d/constants_r5d.out r5e/constants_r5e.out | cmp - r5g/constants_r5g.out   # needs mpmath
python3 -I r5g/level_census.py | cmp - r5g/level_census.out                                                  # LEVCHECK PASS, ~20 s, < 2 GB, numpy + sympy
(for P in P1 P2 P3 P4; do python3 -I r5g/level_census.py --plant $P | tail -1; done) | cmp - r5g/level_plants.out
python3 -I r5g/build_doc.py r5g r5d/constants_r5d.out r5e/constants_r5e.out | cmp - r5g/R5G.md             # numbers pasted, none typed
```
θ and the T′-lo exponent are read from R5d's `constants_r5d.out`, the BHP exponent from R5e's `constants_r5e.out`;
`constants_r5g.py` stops (assertion) if any exponent inequality of Theorem G or any rounded constant bound fails.
