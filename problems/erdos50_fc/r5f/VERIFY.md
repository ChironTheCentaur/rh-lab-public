# R5f verification (one command each, from problems/erdos50_fc)

R5F.md §1–§3 are paper: prose proofs (Fact 0, Lemma R′, Lemma R, Lemma Ω, Proposition R, Proposition U, Lemma S,
Corollaries U1 and U2), the OPEN hypothesis BG⁰ and a HEURISTIC section, all labelled. A fresh review reads them. The
scripts re-derive every number the document quotes and run an exhaustive float census (EVIDENCE, with exact structural
checks of Lemma R, Lemma R′ and Proposition R(i)) with three planted bugs.

```
python3 -I r5f/constants_r5f.py r5d/constants_r5d.out r5e/constants_r5e.out | cmp - r5f/constants_r5f.out   # needs mpmath
python3 -I r5f/pair_census.py | cmp - r5f/pair_census.out                                                  # RF5CHECK PASS, ~10 s, < 1 GB
(for P in P1 P2 P3 P4; do python3 -I r5f/pair_census.py --plant $P | tail -1; done) | cmp - r5f/pair_plants.out
python3 -I r5f/build_doc.py r5f r5d/constants_r5d.out r5e/constants_r5e.out | cmp - r5f/R5F.md             # numbers pasted, none typed
```
θ and cK are read from R5d's `constants_r5d.out`; c_top and 1 − log 2 are recomputed and asserted equal to R5e's
`constants_r5e.out`, so a change there makes `constants_r5f.py` stop.
