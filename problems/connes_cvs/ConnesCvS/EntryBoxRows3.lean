import ConnesCvS.EntryBox

/-! Rows 14..20 of the x = 2, N = 20 entry check: every `entOK n m`, `m ≤ 20`, by one kernel `decide` per row. -/

open LeanCert.Core

namespace ConnesCvS.EntryBox

set_option maxRecDepth 100000

theorem row_14 : (List.range 21).all (entOK 14) = true := by decide +kernel

theorem row_15 : (List.range 21).all (entOK 15) = true := by decide +kernel

theorem row_16 : (List.range 21).all (entOK 16) = true := by decide +kernel

theorem row_17 : (List.range 21).all (entOK 17) = true := by decide +kernel

theorem row_18 : (List.range 21).all (entOK 18) = true := by decide +kernel

theorem row_19 : (List.range 21).all (entOK 19) = true := by decide +kernel

theorem row_20 : (List.range 21).all (entOK 20) = true := by decide +kernel

end ConnesCvS.EntryBox
