import XiTuran.Cells
/-! Companion to the two cell plants in StatementPlant.lean: compiled evaluation shows they are false
(`cellOK` returns `false`) while the true forms return `true`, so the kernel's refusal there is the
certificate's verdict, not a failure to compute. -/
open XiTuran
#eval (cellOK N3I dN3I 0 (1 / 32), cellOK dN3I ddN3I (1 / 16) (1 / 8),
  cellOK N3I dN3I (1 / 32) (363 / 10240), cellOK dN3I ddN3I 0 (1 / 256))
