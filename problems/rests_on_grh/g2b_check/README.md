# G2b check: the retired `exists_siegel_constant_onGRH` is proved without grh-lean

`RestsOnGRH.exists_siegel_constant_onGRH` (GRHSide.lean, deleted by this change) and `RhSiegel.exists_siegel_constant`
(`problems/siegel_zeros` live in different workspaces: rests_on_grh builds on lean_classics (Lean v4.35.0,
Mathlib 56a00585) plus grh-lean; siegel_zeros builds in openai/math fd4aeeb2 (Lean v4.34.1, Mathlib d13f23b7). One file
cannot import both, so `gen_check.py` does two things:

1. TEXT: cuts each statement (binders through type, up to `:=`) from its source and compares them after whitespace
   normalisation, also against `LeanClassics.SiegelUncond.exists_siegel_constant` (qrh1_uncond). Its own control: the
   `≤`→`≥` flipped statement must compare different (asserted in the script). Output `text.out`: both EQUAL.
2. ELABORATION: `G2bCheck.lean` restates the `_onGRH` statement, cut verbatim with its `open Complex`, inside the
   openai/math workspace and proves it by `RhSiegel.exists_siegel_constant hε`. `G2bPlant.lean` flips `≤` to `≥`.

```
git show 25eae764:problems/rests_on_grh/RestsOnGRH/GRHSide.lean > /tmp/GRHSide_old.lean   # sha256 5967971fecbca8b8...
python3 -I g2b_check/gen_check.py REPO --ongrh /tmp/GRHSide_old.lean          > WS/G2bCheck.lean   # stderr: text.out
python3 -I g2b_check/gen_check.py REPO --ongrh /tmp/GRHSide_old.lean --plant  > WS/G2bPlant.lean
cd WS && lake env lean G2bCheck.lean   # [propext, Classical.choice, Quot.sound], rc=0
cd WS && lake env lean G2bPlant.lean   # Type mismatch at line 10, rc=1 (planted control: RED as planted)
```

WS = openai/math fd4aeeb2 `lean/` with `problems/siegel_zeros/install.sh` applied (REPO at's commit 976eed28 for
AllCharacters.lean). Saved outputs `G2bCheck.out`, `G2bPlant.out` (lake's "local changes" warnings about the patched
dependencies dropped), run 2026-11-26. The elaboration is in Mathlib d13f23b7; the identical text in
Mathlib 56a00585 names the same Mathlib definitions (`DirichletCharacter.LFunction`, `NeZero`), but a definition change
between the two pins would not be caught by this check.
