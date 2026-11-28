# G1 check: the 9 retired `_onGRH` statements are proved without grh-lean

`gen_check.py` cuts the 9 statements verbatim (with their section `open` lines) from `RestsOnGRH/SectionA.lean` as it
stood on main b054368e (sha256 `0edc8de968fef50fad263adac8f4c79e20481869343f00bbefe3269d99c26fa5`, before this PR
deleted them) and re-proves each by its RH-free LeanClassics term. `G1Check.lean` imports `LeanClassics` only, whose
lakefile does not require grh-lean.

```
git show b054368e:problems/rests_on_grh/RestsOnGRH/SectionA.lean > /tmp/SectionA_old.lean
python3 -I g1_check/gen_check.py /tmp/SectionA_old.lean          > G1Check.lean
python3 -I g1_check/gen_check.py /tmp/SectionA_old.lean --plant  > G1Plant.lean   # `<` flipped to `>` in frequently_rate
lake env lean G1Check.lean   # 9 x "depends on axioms: [propext, Classical.choice, Quot.sound]", rc=0
lake env lean G1Plant.lean   # Type mismatch at frequently_rate_free, rc=1 (planted control: RED as planted)
```

Saved outputs: `G1Check.out`, `G1Plant.out` (run 2026-11-26, Lean v4.35.0).
