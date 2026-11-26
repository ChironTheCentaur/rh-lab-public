module

/-!
# Certificates for a prime between `N ^ 2.9` and `(N + 1) ^ 2.9`: the checker

Executable definitions only (no theorems), so that certificate files can import this module without
loading Mathlib. Soundness is proved in `RhKPowers/Certs/Soundness.lean`. Adapted from
`GRHCorollaries/Cubes/Defs.lean` of ryankalfus/rh-mills-cubes-lean (Apache-2.0).

The interval is stated without real powers: `N ^ 29 < p ^ 10 < (N + 1) ^ 29`.

`primeOK N p a i j` checks Pocklington's criterion for the factor `F = 2 ^ i * 3 ^ j` of `p - 1`
(`i, j ≥ 1`, `(F + 1) ^ 2 > p`) with witness `a`: `a ^ (p - 1) ≡ 1` and `a ^ ((p - 1) / 2) - 1`,
`a ^ ((p - 1) / 3) - 1` coprime to `p`; and that `p` lies in the interval.

Two certificate formats:
* `fullOK N c`: `c = p + 2 ^ 68 * a + 2 ^ 76 * i + 2 ^ 83 * j` (89 bits).
* `compactOK i j N c`: `c = dk + 4096 * (a - 2)` (16 bits) and `p = (root10 N / F + dk) * F + 1`.
  `root10 N` is a fixed Newton iteration towards `⌊N ^ 2.9⌋`; nothing about it is proved or needed,
  since the checker tests the interval for the `p` it builds.
-/

@[expose] public section

namespace RhKPowers.Certs

/-- `a ^ e % m` for `e < 256 ^ n`, eight exponent bits at a time. -/
def pm256 (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | n + 1, e => (pm256 m a n (e / 256)) ^ 256 % m * (a ^ (e % 256) % m) % m

/-- `k` integer Newton steps for the 10th root of `A`. -/
def newton10 (A : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => newton10 A k ((9 * x + A / x ^ 9) / 10)

/-- An approximation of `⌊N ^ 2.9⌋` (24 Newton steps from `N ^ 3`); only used to locate `p`. -/
def root10 (N : Nat) : Nat := newton10 (N ^ 29) 24 (N ^ 3)

/-- The Pocklington check for `p` with factor `2 ^ i * 3 ^ j` and witness `a`, and the interval. -/
def primeOK (N p a i j : Nat) : Bool :=
  let F := 2 ^ i * 3 ^ j
  let y := pm256 p a 9 ((p - 1) / 6)
  let y2 := y * y % p
  let y3 := y2 * y % p
  Nat.blt (N ^ 29) (p ^ 10) && Nat.blt (p ^ 10) ((N + 1) ^ 29) && Nat.blt p 4722366482869645213696 &&
  Nat.beq ((p - 1) % F) 0 && Nat.blt p ((F + 1) ^ 2) &&
  Nat.blt 0 i && Nat.blt 0 j &&
  Nat.beq (y3 * y3 % p) 1 &&
  Nat.beq (Nat.gcd (y3 + (p - 1)) p) 1 &&
  Nat.beq (Nat.gcd (y2 + (p - 1)) p) 1

/-- One full certificate (89 bits). -/
def fullOK (N c : Nat) : Bool :=
  primeOK N (c % 295147905179352825856) ((c / 295147905179352825856) % 256)
    ((c / 75557863725914323419136) % 128) ((c / 9671406556917033397649408) % 64)

/-- One compact certificate (16 bits) under the block factor `2 ^ i * 3 ^ j`. -/
def compactOK (i j N c : Nat) : Bool :=
  let F := 2 ^ i * 3 ^ j
  primeOK N ((root10 N / F + c % 4096) * F + 1) (c / 4096 % 16 + 2) i j

/-- `cnt` consecutive full certificates packed in `data` (89 bits each, lowest first). -/
def fullBlockOK (data : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, N => fullOK N (data % 618970019642690137449562112) &&
      fullBlockOK (data / 618970019642690137449562112) cnt (N + 1)

/-- `cnt` consecutive compact certificates packed in `data` (16 bits each, lowest first). -/
def compactBlockOK (i j data : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, N => compactOK i j N (data % 65536) && compactBlockOK i j (data / 65536) cnt (N + 1)

end RhKPowers.Certs
