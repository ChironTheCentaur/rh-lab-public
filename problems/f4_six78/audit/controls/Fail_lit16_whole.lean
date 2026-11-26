import Six78
set_option maxRecDepth 100000
theorem x : Six78.noCyc 78 Six78.Tlit 16 = true := by decide +kernel
