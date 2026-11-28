# R5e verification (one command each, from problems/erdos50_fc)

R5E.md §1–§4 are paper: prose proofs (Lemma E, Lemma Σ0, Propositions Σ(a), Σ(b), Lemma Φ, Corollary Σ(c)), OPEN
statements and HEURISTIC parts, all labelled. A fresh review reads them. The scripts re-derive every number the
document quotes, and run a float check (EVIDENCE) of Proposition Σ(a) with three planted bugs.

```
python3 -I r5e/constants_r5e.py r5d/constants_r5d.out | cmp - r5e/constants_r5e.out      # needs mpmath
python3 -I r5e/sibling_check.py | cmp - r5e/sibling_check.out                            # SIBCHECK PASS, ~15 s, ~2 GB
(for P in P1 P2 P3; do python3 -I r5e/sibling_check.py --plant $P | tail -1; done) | cmp - r5e/sibling_plants.out
python3 -I r5e/build_doc.py r5e | cmp - r5e/R5E.md                                       # numbers pasted, none typed
```
θ and c_Λ are read from R5d's `constants_r5d.out`, so a change there changes `constants_r5e.out`.
