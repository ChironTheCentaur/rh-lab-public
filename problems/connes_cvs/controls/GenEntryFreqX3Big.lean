import ConnesCvS.EntryFreqX3
import ConnesCvS.EntryGammaX3

/-! Generator for `ConnesCvS/EntryFreqX3W*.lean` and `EntryFreqX3BigTab.lean` (rung XL-3; run by
controls/gen_entry_freq_x3_big.py, never imported). The same evaluation as `GenEntryFreqX3.lean`, for `n, k = NLO..NMAX`. Evaluates, with the same definitions the kernel then checks:
* the block enclosures of the partial sums: `A s n 0 = {0}`, `A s n (i+1) = sumFrom KR (r_sI (C3 n)) (A s n i) (i B) B`,
  printed as `A s n i lo hi` for `i = 1..M` (`J = M_s B` terms: `M1 = M3 = 2`, `M2 = 6`; the R2 tail error `c/(3(b_J − 1)³)` is the widest);
* the enclosures `R_s(c_n)` at `c_n = 2πn/log 3` from `A s n M`, printed as `E s n lo hi`;
* the prime angles' `sin`, `cos` (`SnI k`, `CsI k`), printed as `S k lo hi`, `C k lo hi`;
for `s = 1, 2, 3`, `n, k = 0..NMAX`, each rational as `num/den`. -/

open LeanCert.Core LeanCert.Core.IntervalRat ConnesCvS.EntryFreq ConnesCvS.EntryFreqX3

def KR : ℕ := 40
def B : ℕ := 1000
def M1 : ℕ := 2
def M2 : ℕ := 6
def M3 : ℕ := 2
def KA : ℕ := 6
def KL : ℕ := 16
def K1 : ℕ := 23
def K2 : ℕ := 11
def NLO : ℕ := 21
def NMAX : ℕ := 100

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"
def showI (I : IntervalRat) : String := s!"{showQ I.lo} {showQ I.hi}"

def blocks (M : ℕ) (f : ℕ → IntervalRat) : List IntervalRat := Id.run do
  let mut A : IntervalRat := IntervalRat.singleton 0
  let mut out : List IntervalRat := []
  for i in [0:M] do
    A := sumFrom KR f A (i * B) B
    out := out ++ [A]
  return out

#eval show IO Unit from do
  IO.println s!"PARAMS {KR} {B} {M1} {M2} {M3} {KA} {KL} {K1} {K2} {NLO} {NMAX}"
  for n in [NLO:NMAX + 1] do
    let C := C3 n
    let fs : List (ℕ × ℕ × (ℕ → IntervalRat)) := [(1, M1, r1I C), (2, M2, r2I C), (3, M3, r3I C)]
    for (s, M, f) in fs do
      let As := blocks M f
      for (A, i) in As.zip (List.range M) do
        IO.println s!"A {s} {n} {i + 1} {showI A}"
      let S := As.getLast!
      let E := if s = 1 then R1I (M * B) KL K1 K2 C S else if s = 2 then R2I (M * B) KA C S else R3I (M * B) C S
      IO.println s!"E {s} {n} {showI (roundT KR E)}"
  for k in [NLO:NMAX + 1] do
    IO.println s!"S {k} {showI (roundT KR (SnI k))}"
    IO.println s!"C {k} {showI (roundT KR (CsI k))}"
