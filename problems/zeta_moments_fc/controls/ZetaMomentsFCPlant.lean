import ZetaMomentsFC
/-! PLANTED CONTROL: each of these must fail to compile (lines 7, 10 and 13); the true restatement must pass. -/
open RiemannZetaMoments Filter
open scoped Asymptotics

-- the first moment is not ~ 2 log T
theorem plant1 : moment 1 ~[atTop] fun T ↦ 2 * T.log := moment_isEquiv₁

-- the second moment is not ~ log T (the proof of k = 1 must not transfer to k = 2)
theorem plant2 : moment 2 ~[atTop] fun T ↦ T.log := moment_isEquiv₁

-- the first moment is not ~ (log T)² (c₁ (log T)^(k²) with k = 1 is log T, not its square)
theorem plant3 : moment 1 ~[atTop] fun T ↦ T.log ^ 2 := moment_isEquiv₁

theorem true_restated : moment 1 ~[atTop] fun T ↦ T.log := moment_isEquiv₁
