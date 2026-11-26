import Six78
set_option maxRecDepth 100000
theorem x : (List.finRange 82).IsChain (Six78.graph 82 Six78.TH82p).Adj := by decide +kernel
