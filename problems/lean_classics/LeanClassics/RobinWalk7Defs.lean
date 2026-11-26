/-!
# The witness walk of explicit-PNT rung E2' (definitions only, no imports)

`wwalk f n R X` runs over `n, n+1, …, n+f−1` carrying a numerator `R` (over `2^40`) and a base-4096 witness stream
`X`. A number is skipped (left out of the product) only when it is shown composite: some `d ∈ small` with `d < n`
divides it, or, failing that, the next stream entry `w` has `2 ≤ w < n` and `w ∣ n`. Every other number is
multiplied in: `R := ⌈R · (n⁴ + n³ + n² + n + 1) / n⁴⌉`. Soundness (`RobinWalk7.wwalk_sound`) needs nothing about
the stream: a wrong or missing witness only multiplies in an extra factor `≥ 1`.

The module has no imports so that the chunk modules `RobinWalk7C*` (one `decide +kernel` per chunk) load fast and
build in parallel.
-/

namespace LeanClassics.RobinWalk7

/-- The small trial divisors. -/
def small : List Nat := [2, 3, 5, 7, 11, 13]

/-- Some `d ∈ small` with `d < n` divides `n`. -/
def hasSmall (n : Nat) : Bool := small.any (fun d => Nat.beq (n % d) 0 && Nat.blt d n)

/-- `w` is a proper divisor witness for `n`. -/
def valid (n w : Nat) : Bool := Nat.ble 2 w && Nat.blt w n && Nat.beq (n % w) 0

/-- One multiplied-in factor: `⌈R · (n⁴ + n³ + n² + n + 1) / n⁴⌉`. -/
def incl (n R : Nat) : Nat := (R * (n ^ 4 + n ^ 3 + n ^ 2 + n + 1) + (n ^ 4 - 1)) / n ^ 4

/-- The walk: `f` steps from `n` with numerator `R` and witness stream `X`. -/
def wwalk : Nat → Nat → Nat → Nat → Nat
  | 0, _, R, _ => R
  | f + 1, n, R, X => cond (hasSmall n) (wwalk f (n + 1) R X)
      (wwalk f (n + 1) (cond (valid n (X % 4096)) R (incl n R)) (X / 4096))

end LeanClassics.RobinWalk7
