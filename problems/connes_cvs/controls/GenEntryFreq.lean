import ConnesCvS.EntryFreq

/-! Generator for `ConnesCvS/EntryFreqVals{1,2,3}.lean` (run by controls/gen_entry_freq.py, never imported).
Evaluates, with the same definitions the kernel then checks, the enclosures `R_s(c_n)`, `s = 1, 2, 3`,
`n = 0..NMAX`, and prints `E s n lo hi` per line, each rational as `num/den`. -/

open LeanCert.Core LeanCert.Core.IntervalRat ConnesCvS.EntryFreq

def KR : ℕ := 40
def J : ℕ := 1000
def KA : ℕ := 6
def KL : ℕ := 12
def K1 : ℕ := 21
def K2 : ℕ := 10
def NMAX : ℕ := 20

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"
def showI (I : IntervalRat) : String := s!"{showQ I.lo} {showQ I.hi}"

#eval show IO Unit from do
  IO.println s!"PARAMS {KR} {J} {KA} {KL} {K1} {K2} {NMAX}"
  for n in [0:NMAX + 1] do
    let C := Cn KR n
    IO.println s!"E 1 {n} {showI (roundT KR (R1I J KL K1 K2 C (sumI KR (r1I C) J)))}"
    IO.println s!"E 2 {n} {showI (roundT KR (R2I J KA C (sumI KR (r2I C) J)))}"
    IO.println s!"E 3 {n} {showI (roundT KR (R3I J C (sumI KR (r3I C) J)))}"
