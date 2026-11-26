import XiTuran.Cells
/-! Untrusted cell search (compiled `#eval`): bisects until every cell passes `cellOK`.
Its output is pasted into `XiTuran/Cert*.lean` by `controls/gen_cert.py`; the kernel re-checks every
cell there, so nothing here is trusted. -/
open XiTuran LeanCert.Core
partial def search (FI dFI : IntervalRat → IntervalRat) (a b : ℚ) (d : ℕ) : List ℚ :=
  if cellOK FI dFI a b then [b]
  else if d > 12 then [-1]
  else let m := (a + b) / 2; search FI dFI a m (d + 1) ++ search FI dFI m b (d + 1)
#eval IO.println ("A " ++ toString ((0 : ℚ) :: search dN3I ddN3I 0 (1/32) 0))
#eval IO.println ("B " ++ toString ((1/32 : ℚ) :: search N3I dN3I (1/32) (3/10) 0))
