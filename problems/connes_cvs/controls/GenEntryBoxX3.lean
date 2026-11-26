import ConnesCvS.EntryBoxX3

/-! Generator for `ConnesCvS/EntryBoxX3Data.lean` (run by controls/gen_entry_box_x3.py, never imported). Evaluates,
with the same definitions the kernel then checks, the side conditions `sideOK3 n m` and the interval `BreI3 n m` of
`4/log 3 · Bclosed3 n m` for `n, m = 0..20`, and prints `B n m ok lo hi` per entry, each rational as `num/den`. -/

open LeanCert.Core LeanCert.Core.IntervalRat ConnesCvS.EntryFreq ConnesCvS.EntryBoxX3

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"

#eval show IO Unit from do
  for n in [0:21] do
    for m in [0:21] do
      let I := BreI3 n m
      IO.println s!"B {n} {m} {sideOK3 n m} {showQ I.lo} {showQ I.hi}"
