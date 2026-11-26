import Six78
set_option maxRecDepth 100000
theorem x : Six78.noCyc 8 Six78.Tq3 4 = true := by decide +kernel
