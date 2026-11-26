import ConnesCvS.EntryFreqX3BigTab
import ConnesCvS.EntryBoxX3BigDefs

/-! Generator for `ConnesCvS/EntryBoxX3BigData.lean` (rung XL-3; run by controls/gen_entry_box_x3_big.py, never imported).
Evaluates, with the same definitions the kernel then checks, the side conditions `sideOK3 0 n`, `sideOK3 n n` and the
intervals `bIB n ∋ b_n`, `aIB n ∋ a_n` (merged tables `FR1 FR2 FR3 FS FC`) for `n = 1..100`, and prints
`V n ok0 okd blo bhi alo ahi` per `n`, each rational as `num/den`. -/

open LeanCert.Core LeanCert.Core.IntervalRat ConnesCvS.EntryFreq ConnesCvS.EntryBoxX3 ConnesCvS.EntryFreqX3Big
open ConnesCvS.EntryBoxX3Big

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"

#eval show IO Unit from do
  for n in [1:101] do
    let b := bIB FR1 FR2 FR3 FS FC n
    let a := aIB FR1 FR2 FR3 FS FC n
    IO.println s!"V {n} {sideOK3 0 n} {sideOK3 n n} {showQ b.lo} {showQ b.hi} {showQ a.lo} {showQ a.hi}"
