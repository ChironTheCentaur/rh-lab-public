import CARatiosFC.Ratio
open CARatiosFC
-- R4 planted control: lines 5, 7, 9 are false/overstrong and MUST fail; lines 11, 13, 15 are true and MUST compile.
-- wrong: the ratio is always a single prime
example (m n : ℕ) (h : AreConsecutiveAlaogluErdosColossallyAbundant m n) : ∃ p : ℕ, p.Prime ∧ n = p * m := alaoglu_erdos_prime_or_semiprime_ratio m n h
-- wrong: crit increasing in the exponent
example {p : ℕ} (hp : p.Prime) : StrictMono (crit p) := crit_strictAnti hp
-- wrong: non-strict threshold
example {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) : a < topExp ε p ↔ ε ≤ crit p a := lt_topExp_iff hε hp a
-- true: the FC theorem
example (m n : ℕ) (h : AreConsecutiveAlaogluErdosColossallyAbundant m n) : (∃ p : ℕ, p.Prime ∧ n = p * m) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q * m := alaoglu_erdos_prime_or_semiprime_ratio m n h
-- true: crit decreasing
example {p : ℕ} (hp : p.Prime) : crit p 1 < crit p 0 := crit_strictAnti hp Nat.zero_lt_one
-- true: exponents antitone in ε
example {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) {p : ℕ} (hp : p.Prime) : topExp 1 p ≤ topExp ε p := topExp_anti hε h1 hp
