import LeanClassics.PrimeChainC1Data
open LeanClassics.PrimeChainC1 LeanCert.Core.IntervalRat
-- Planted control for the C1 prime chain: errors expected at exactly lines 5, 6, 7; ok1..ok3 accepted.
-- p1 a double step 138547349 -> 144098221 (skipping 141298393); p2 isPC accepts 22548521 = 4507 * 5003; p3 coverage to 15307 (prime > 15300).
theorem p1 : decide ((((144098221 - 138547349 : Nat) : ℚ)) * (logPointComputable ((144098221 : Nat) : ℚ) 12).hi ^ 2 ≤ 7 * ((138547349 : Nat) : ℚ)) = true := by decide +kernel
theorem p2 : isPC 22548521 = true := by decide +kernel
theorem p3 : (List.range' 2 15306).all (fun d => !Nat.beq (Nat.gcd d PC) 1) = true := by decide +kernel
-- Controls (must be accepted): the shipped single step, a chain prime, the shipped coverage.
theorem ok1 : decide ((((141298393 - 138547349 : Nat) : ℚ)) * (logPointComputable ((141298393 : Nat) : ℚ) 12).hi ^ 2 ≤ 7 * ((138547349 : Nat) : ℚ)) = true := by decide +kernel
theorem ok2 : isPC 141298393 = true := by decide +kernel
theorem ok3 : (List.range' 2 15299).all (fun d => !Nat.beq (Nat.gcd d PC) 1) = true := by decide +kernel
