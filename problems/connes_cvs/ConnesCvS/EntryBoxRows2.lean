import ConnesCvS.EntryBox

/-! Rows 7..13 of the x = 2, N = 20 entry check: every `entOK n m`, `m ≤ 20`, by one kernel `decide` per row. -/

open LeanCert.Core

namespace ConnesCvS.EntryBox

set_option maxRecDepth 100000

theorem row_7 : (List.range 21).all (entOK 7) = true := by decide +kernel

theorem row_8 : (List.range 21).all (entOK 8) = true := by decide +kernel

theorem row_9 : (List.range 21).all (entOK 9) = true := by decide +kernel

theorem row_10 : (List.range 21).all (entOK 10) = true := by decide +kernel

theorem row_11 : (List.range 21).all (entOK 11) = true := by decide +kernel

theorem row_12 : (List.range 21).all (entOK 12) = true := by decide +kernel

theorem row_13 : (List.range 21).all (entOK 13) = true := by decide +kernel

end ConnesCvS.EntryBox
