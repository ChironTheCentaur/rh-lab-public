/-!
# The f7 witness walk (7-free Robin rung S2; definitions only, no imports)

The 5-free walk `RobinWalk7Defs` with `n⁴` → `n⁶`: `wwalk f n R X` runs over `n, …, n+f−1` carrying a numerator `R`
(over `2^40`) and a base-4096 witness stream `X`. A number is skipped only when shown composite (a `d ∈ small`, `d < n`,
divides it, or the next stream entry `w` has `2 ≤ w < n`, `w ∣ n`); every other number is multiplied in:
`R := ⌈R · (n⁶ + … + n + 1) / n⁶⌉`. Soundness (`RobinSF7.wwalk_sound`) needs nothing about the stream.
-/

namespace LeanClassics.RobinSF7

/-- The small trial divisors. -/
def small : List Nat := [2, 3, 5, 7, 11, 13]

/-- Some `d ∈ small` with `d < n` divides `n`. -/
def hasSmall (n : Nat) : Bool := small.any (fun d => Nat.beq (n % d) 0 && Nat.blt d n)

/-- `w` is a proper divisor witness for `n`. -/
def valid (n w : Nat) : Bool := Nat.ble 2 w && Nat.blt w n && Nat.beq (n % w) 0

/-- One multiplied-in factor: `⌈R · (n⁶ + n⁵ + n⁴ + n³ + n² + n + 1) / n⁶⌉`. -/
def incl (n R : Nat) : Nat :=
  (R * (n ^ 6 + n ^ 5 + n ^ 4 + n ^ 3 + n ^ 2 + n + 1) + (n ^ 6 - 1)) / n ^ 6

/-- The walk: `f` steps from `n` with numerator `R` and witness stream `X`. -/
def wwalk : Nat → Nat → Nat → Nat → Nat
  | 0, _, R, _ => R
  | f + 1, n, R, X => cond (hasSmall n) (wwalk f (n + 1) R X)
      (wwalk f (n + 1) (cond (valid n (X % 4096)) R (incl n R)) (X / 4096))

end LeanClassics.RobinSF7
