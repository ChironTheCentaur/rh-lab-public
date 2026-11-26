import ConnesCvS.EntryBox

/-! Rows 0..6 of the x = 2, N = 20 entry check: every `entOK n m`, `m ≤ 20`, by one kernel `decide` per row. -/

open LeanCert.Core

namespace ConnesCvS.EntryBox

set_option maxRecDepth 100000

theorem row_0 : (List.range 21).all (entOK 0) = true := by decide +kernel

theorem row_1 : (List.range 21).all (entOK 1) = true := by decide +kernel

theorem row_2 : (List.range 21).all (entOK 2) = true := by decide +kernel

theorem row_3 : (List.range 21).all (entOK 3) = true := by decide +kernel

theorem row_4 : (List.range 21).all (entOK 4) = true := by decide +kernel

theorem row_5 : (List.range 21).all (entOK 5) = true := by decide +kernel

theorem row_6 : (List.range 21).all (entOK 6) = true := by decide +kernel

end ConnesCvS.EntryBox
