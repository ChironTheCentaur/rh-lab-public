import LeanClassics.PiWalkSGrid
open LeanClassics.PiWalkS LeanCert.Core.IntervalRat
-- Planted control for the prime-count walk: errors expected at exactly lines 5, 6, 7, 8 (p1..p4); ok1..ok4 accepted.
-- p1 chunk 1000 with end count +1; p2 isP accepts 4087 = 61*67; p3 coverage to 4507 (prime > 4500); p4 C3 grid with 1.
theorem p1 : Nat.beq (gw ((starts.getD 1001 0 - starts.getD 1000 0) / 2) (starts.getD 1000 0) (cs.getD 1000 0)) (cs.getD 1001 0 + 1) = true := by decide +kernel
theorem p2 : isP 4087 = true := by decide +kernel
theorem p3 : (List.range' 2 4506).all (fun d => !Nat.beq (Nat.gcd d PB) 1) = true := by decide +kernel
theorem p4 : decide ((cs.getD 1001 0 : ℚ) * (logPointComputable ((starts.getD 1000 0 : Nat) : ℚ) 12).hi < 1 * ((starts.getD 1000 0 : Nat) : ℚ)) = true := by decide +kernel
-- Controls (must be accepted): the same four statements as shipped.
theorem ok1 : Nat.beq (gw ((starts.getD 1001 0 - starts.getD 1000 0) / 2) (starts.getD 1000 0) (cs.getD 1000 0)) (cs.getD 1001 0) = true := by decide +kernel
theorem ok2 : isP 4091 = true := by decide +kernel
theorem ok3 : (List.range' 2 4499).all (fun d => !Nat.beq (Nat.gcd d PB) 1) = true := by decide +kernel
theorem ok4 : decide ((cs.getD 1001 0 : ℚ) * (logPointComputable ((starts.getD 1000 0 : Nat) : ℚ) 12).hi < 125506 / 100000 * ((starts.getD 1000 0 : Nat) : ℚ)) = true := by decide +kernel
