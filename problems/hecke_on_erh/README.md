# hecke_on_erh: Upgrading OpenAI's Hecke `LFunction` Zero-Free Strip to `Re s > 1/2` Under Verbatim ERH

Sibling package to `problems/hecke_bridge` (Lean `v4.34.1`, OpenAI's Mathlib pin `d13f23b723b8a846827a245b89c10fc7d3f11612`).

## What is proved (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`)

1. **Element-to-ideal bridge (`HeckeOnERH/EisensteinPID.lean`)** — closes the open gap noted in `problems/hecke_bridge/README.md`:
   - `isPrincipalIdealRing_O`: `O = 𝓞 (CyclotomicField 3 ℚ) = ℤ[ω]` is a PID (pure integer Euclidean division).
   - `card_units_O`: `Nat.card Oˣ = 6`.
   - `hasSum_LFunction_ideals` / `LFunction_eq_tsum_ideals`: for every `χ : OAI.SevenEighths.HeckeFamily.Character` and `1 < s.re`, `LFunction χ s = ∑' I : Ideal O, if I = ⊥ then 0 else idealChar χ I * (Ideal.absNorm I : ℂ) ^ (-s)`.
   - `LFunction_trivCharacter_eq_dedekindZeta`: `LFunction trivCharacter s = NumberField.dedekindZeta K s` on `1 < s.re`.

2. **General Dedekind-domain ideal Euler products & 3-4-1 boundary nonvanishing (`HeckeOnERH/EulerProduct.lean`)**:
   - `hasProd_ideal_eulerProduct` / `exp_tsum_ideal_eulerProduct`: general Euler product over `HeightOneSpectrum (𝓞 F)` for any number field `F` and any completely multiplicative norm-summable ideal function `f : Ideal (𝓞 F) →*₀ ℂ`.
   - `norm_dedekindZeta_product_ge_one` & `isDedekindZeta_ne_zero_of_one_le_re`: de la Vallée-Poussin 3-4-1 nonvanishing on `{s : ℂ | 1 ≤ s.re ∧ s ≠ 1}` for ANY number field `F` and ANY holomorphic continuation `Z` of `NumberField.dedekindZeta F` on `{1}ᶜ`.
   - `hasProd_LFunction` & `LFunction_ne_zero_of_one_lt_re`: Euler product and half-plane `Re s > 1` nonvanishing for `LFunction χ`.

3. **Continuation across `s = 0`, verbatim `ERH`, and Master Layer A Reduction (`HeckeOnERH/Continuation.lean`)**:
   - `ERH.IsDedekindZeta` and `ERH.ExtendedRiemannHypothesis` copied verbatim from `google-deepmind/formal-conjectures` (`FormalConjectures/Millennium/RiemannHypothesis.lean`).
   - `LFunctionCont χ` (closed-form via `(Complex.Gamma (s + 1))⁻¹`): `differentiableOn_LFunctionCont` proves holomorphy on ALL of `{1}ᶜ` **including `s = 0`**, yielding `isDedekindZeta_K : ERH.IsDedekindZeta K (LFunctionCont trivCharacter)`.
   - `isDedekindZeta_ne_zero_of_ERH`: upgrades `ERH.ExtendedRiemannHypothesis F` (which covers `0 < Re s < 1`) with 3-4-1 nonvanishing (`Re s ≥ 1, s ≠ 1`) to the full half-plane `{s | 1 / 2 < s.re ∧ s ≠ 1}`.
   - `LFunction_ne_zero_of_ERH_of_factorization`: master Layer A theorem — any character `χ` (primitive OR imprimitive via `IsInducedBy`) sitting in a `HasDedekindFactorization χ L` satisfies `ERH.ExtendedRiemannHypothesis L → ∀ s, 1/2 < s.re → s ≠ 1 → LFunction χ s ≠ 0`.
   - `LFunction_ne_zero_of_ERH_principal` (**unconditional `d = 1` discharge**): ALL principal Hecke characters (`χ.residue = 1`, arbitrary nonzero modulus) under `ERH.ExtendedRiemannHypothesis K`.

4. **Local Euler-Factor Engine & Cyclotomic Order `d ∈ {2, 3, 6}` Discharges (`HeckeOnERH/KummerFactorization.lean`)**:
   - `hasDedekindFactorization_of_local_euler` / `hasDedekindFactorization_of_local_euler_over_K`: reduces `HasDedekindFactorization χ L` to finite local Euler-factor identities over primes (zero logarithm branch-cut issues).
   - `cyclotomic_local_euler_factor`: exact `p`-local Euler factor of `NumberField.dedekindZeta (CyclotomicField n ℚ)`.
   - Explicit primitive cyclotomic Hecke characters of exact orders `2`, `3`, and `6` (`LFunction_ne_zero_of_ERH_order2`, `order3`, `order6`, `all_divisors_of_six`).

5. **Eisenstein Cubic Reciprocity, Supplements, and Complete Squarefree Cubic Kummer ERH (`HeckeOnERH/CubicReciprocity.lean`, `CubicSupplements.lean`, `CubicKummerERH.lean`, `CubicUnramifiedERH.lean`)**:
   - Full Eisenstein cubic reciprocity law (`cubicRes_reciprocity`), unit/ramified supplements, cubic Jacobi symbol, modulus `9 * c` periodicity, and `cubicHeckeChar c`.
   - Ramified-at-3 cubic Kummer ERH (`LFunction_ne_zero_of_ERH_cubicHeckeChar`) AND unramified-at-3 cubic Kummer ERH (`UnramCubicField`, cubic Artin–Schreier element `(c'^{1/3} - 1) / (1 - ω)`, `cubicHeckeCharPrim`, `local_euler_factor_cubicKummer_unramified`).
   - **Unified 100% squarefree cubic theorem** (`LFunction_ne_zero_of_ERH_all_squarefree_cubic`): ERH nonvanishing on `{s | 1/2 < s.re ∧ s ≠ 1}` for **every** squarefree non-cube `c ∈ ℤ[ω]` (no congruence restriction at `3`, including concrete unramified-at-3 witnesses `7 + 3ω` and `-8 - 9ω`).

6. **Elementary Eisenstein Quadratic Reciprocity and Complete Squarefree Quadratic Kummer ERH (`HeckeOnERH/QuadraticReciprocity.lean`, `QuadraticKummerERH.lean`)**:
   - Full Eisenstein quadratic reciprocity law (`quadRes_reciprocity`), 2-supplement (`quadRes_two`: `quadRes 2 π = ZMod.χ₈ (N π)`), quadratic Jacobi symbol (`quadJacobi_reciprocity_of_not_associated`), modulus `4 * c` stability (`quadJacobi_eq_of_modEq_four_mul`), `quadHeckeChar c`, and primitive `quadHeckeCharPrim c` (modulus `c` when `4 ∣ quadPrimPart c - 1`).
   - Unified `QuadKummerField c hc` covering **100% of all squarefree non-square `c ∈ ℤ[ω]`** (both ramified and unramified at `2`, via quadratic Artin–Schreier element `(√c' - 1) / 2` and `N c mod 8` splitting law).
   - `LFunction_ne_zero_of_ERH_quadHeckeChar` / `LFunction_ne_zero_of_ERH_quadHeckeChar_self` + infinite prime/even-prime families (`isSquarefreeNonSquare_of_prime`, `isSquarefreeNonSquare_two_mul_odd_prime`, and unramified-at-2 split/inert witnesses `-3 + 4ω`, `9 + 8ω`).

7. **Sextic Compositum & Full `d ∣ 6` Kummer ERH Package (`HeckeOnERH/SexticKummerERH.lean`)**:
   - Character multiplication `charMul χ₁ χ₂` (modulus `I₁ * I₂`), `idealChar_charMul`, and `isInducedBy_charMul`.
   - Degree-`2 × 3` compositum `CompositumQuad c₂ hc₂ L₃` with tower divisibility (`ramificationIdx` / `inertiaDeg`), `s = 2` strict-monotonicity splitting extraction, and exact 9-case local Euler factor (`local_euler_factor_compositum`: `ζ_{L₆} = ζ_K · L(χ₂) · L(χ₃) · L(χ₃²) · L(χ₂ χ₃) · L(χ₂ χ₃²)`).
   - **Master `d ∣ 6` ERH theorem** (`LFunction_ne_zero_of_ERH_sextic_all`): nonvanishing on `{s | 1/2 < s.re ∧ s ≠ 1}` for **all** squarefree non-square `c₂` and **all** squarefree non-cube `c₃` (zero congruence restrictions at `2` or `3`), across all 6 characters `{1, χ₂, χ₃, χ₃², χ₂ χ₃, χ₂ χ₃²}` and every imprimitive character induced by them.
   - **Pure sextic `K(c^{1/6})` specialization** (`LFunction_ne_zero_of_ERH_pure_sextic` and prime-conductor family `LFunction_ne_zero_of_ERH_pure_sextic_prime`).

## Verification

```bash
cd problems/hecke_on_erh
lake build
lake env lean AxiomAudit.lean
lake env lean PlantedSorry.lean   # control: MUST print sorryAx
```

## Unconditional Corollaries via `openai/math` ERH (`HeckeOnERHOAI.lean`)

On branch `feat/hecke-d6-unconditional-oai-erh`, `HeckeOnERHOAI.lean` discharges `ERH.ExtendedRiemannHypothesis`
across every theorem in `HeckeOnERH` by composing with `OAI.NumberTheory.ERH.extended_riemann_hypothesis`
from [`openai/math`](https://github.com/openai/math) @ `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache License 2.0), pinned via
[`ChironTheCentaur/oai-erh-lean`](https://github.com/ChironTheCentaur/oai-erh-lean) @ `3bc03393f7a3b12b6102ea2c1b7fb3ce3ac43204` on the exact
same toolchain (`v4.34.1`) and Mathlib commit (`d13f23b723b8a846827a245b89c10fc7d3f11612`).

> **Status notice:** OpenAI's Dec 11–12, 2026 ERH proof has not yet undergone peer review (independent Lean kernel
> verification was reported by Andrew Sutherland, MIT). All conditional theorems in `HeckeOnERH` remain unchanged.

```bash
cd problems/hecke_on_erh
lake build HeckeOnERHOAI
lake env lean AxiomAuditOAI.lean
```
