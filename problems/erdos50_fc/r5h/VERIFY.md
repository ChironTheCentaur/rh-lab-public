# R5h verification (one command each, from problems/erdos50_fc)

R5H.md §1–§3 are paper: prose proofs (coupling (C), Lemma T″ with Lemma X, Lemma F, Proposition and Corollary C1♭,
Corollary X, Proposition P, Corollary P′); §4 is HEURISTIC, labelled. A fresh review reads them. The scripts re-derive
every number the document quotes, check the exponent inequalities in exact rational arithmetic, and check the two exact
identities behind Lemma X on a truncated law (EVIDENCE) with three planted errors.

```
python3 -I r5h/constants_r5h.py r5d/constants_r5d.out | cmp - r5h/constants_r5h.out          # needs mpmath
python3 -I r5h/split_check.py | cmp - r5h/split_check.out                                     # SPLITCHECK PASS, < 1 s, numpy
(for P in P1 P2 P3; do python3 -I r5h/split_check.py --plant $P | tail -1; done) | cmp - r5h/split_plants.out
python3 -I r5h/build_doc.py r5h | cmp - r5h/R5H.md                                            # numbers pasted, none typed
```
The T′-lo exponent, C_up, the coefficient 12.5506 and the printed Huxley exponent are read from R5d's
`constants_r5d.out`; `constants_r5h.py` stops (assertion) if an exponent inequality fails or if R5d's Huxley exponent
disagrees with 7/12.
