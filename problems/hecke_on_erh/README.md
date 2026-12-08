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

4. **Local Euler-Factor Engine & Unconditional Order `d ∈ {2, 3, 6}` Discharges (`HeckeOnERH/KummerFactorization.lean`)**:
   - `hasDedekindFactorization_of_local_euler`: reduces `HasDedekindFactorization χ L` to finite `p`-local Euler-factor polynomial identities over rational primes `p : Nat.Primes` (zero logarithm branch-cut issues).
   - `cyclotomic_local_euler_factor`: exact `p`-local Euler factor of `NumberField.dedekindZeta (CyclotomicField n ℚ)` at every rational prime `p` (ramified or unramified).
   - `normChar m ψ`: general norm-lift Hecke character on `O = ℤ[ω]` with `idealChar (normChar m ψ) I = ψ (Ideal.absNorm I)`.
   - Explicit primitive Hecke characters of exact orders `2`, `3`, and `6` (`chi2`, `chi3`, `chi3Sq`, `chi6`, `chi6Pow5`) with certified exact order witnesses (`chi2_eval_ramified_three`, `chi3_eval_two`, `chi6_eval_seven`, `neg_zeta3_order_six`), discharging:
     - `LFunction_ne_zero_of_ERH_order2` (via `CyclotomicField 12 ℚ`, all imprimitive characters induced by `chi2`),
     - `LFunction_ne_zero_of_ERH_order3` (via `CyclotomicField 9 ℚ`, all imprimitive characters induced by `chi3` / `chi3Sq`),
     - `LFunction_ne_zero_of_ERH_order6` (via `CyclotomicField 36 ℚ`, all imprimitive characters induced by `chi6` / `chi6Pow5`),
     - `LFunction_ne_zero_of_ERH_all_divisors_of_six` (simultaneous discharge for `d = 1, 2, 3, 6` from `ERH.ExtendedRiemannHypothesis (CyclotomicField 36 ℚ)`).

## Verification

```bash
cd problems/hecke_on_erh
lake build
lake env lean AxiomAudit.lean
lake env lean PlantedSorry.lean   # control: MUST print sorryAx
```

