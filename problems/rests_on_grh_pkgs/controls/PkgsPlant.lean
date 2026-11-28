import RestsOnGRHPkgs
-- Control: the lines marked FAIL must each fail to elaborate; nothing else may. Near misses of the shipped statements.
open Complex
example : DeBruijnNewman.deBruijnNewmanConstant < 0 := RestsOnGRH.deBruijnNewmanConstant_le_zero_onGRH -- FAIL
example : ∀ s : ℂ, 0 < s.re → s.re < 1 → deriv riemannZeta s ≠ 0 := RestsOnGRH.deriv_riemannZeta_ne_zero_onGRH -- FAIL
example (n : ℕ) (hn : 0 < n) : ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 := RestsOnGRH.exists_prime_pow_between_onGRH n hn -- FAIL
-- positive controls: the true statements, retyped
example : DeBruijnNewman.deBruijnNewmanConstant = 0 := RestsOnGRH.deBruijnNewmanConstant_eq_zero_onGRH
example (n : ℕ) (hn : 0 < n) : ∃ p : ℕ, p.Prime ∧ n ^ 29 < p ^ 10 ∧ p ^ 10 < (n + 1) ^ 29 := RestsOnGRH.exists_prime_pow_between_onGRH n hn
