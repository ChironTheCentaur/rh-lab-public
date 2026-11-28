# partitions_jensen: Jensen hyperbolicity for partition-type sequences (atlas-lean BHMT targets)

Status (2026-11-26): **both atlas-lean targets are PROVED**: the colored-partitions target `eventually_jensen_hyperbolic_coloredPartitions` (rung R6) and the parts-mod-p target `eventually_jensen_hyperbolic_partitions_parts_mod` (rung R7-6), both in
`PartitionsJensen/Target.lean`, statements verbatim, checked by `controls/fidelity.sh`. **Rungs R1, R2, R3, R4, R5a, R5b-1, R5b-2, R5b-3 and R6 DONE** (the finite-difference reduction; the smooth class `S_β`; the
Bessel-type main term of `C_r(n)` is in `S_{1/2}` and strictly concave; the transformation of the partition
generating function `F(q) = ∏(1 − q^n)^{−1}` under `τ ↦ 4π²/τ`, from Mathlib's η, with real and cone bounds; the
coefficients `C_r(n)` of `F^r`, their Cauchy integral on `|q| = e^{−y}`, and the minor-arc bound; the series side of the
major arc: the reciprocal-gamma series `bT`, its three-term recurrence, and its identification with the R3 model; the
integral side of the major arc: the complex Laplace transform, Hankel's formula on a vertical line by Fourier inversion,
the full-line integral equal to the series for `s > 1`, and the finite arc `|θ| ≤ y` at `s = −r/2` within
`e^{A/(2y)+my}·poly` of the series; and the assembly: `C_r(n) = c'_r · besselInt((r+1)/2, κ_r√(n − r/24)) · (1 + ρ(n))`,
`‖ρ(n)‖ ≤ e^{−c√n}` for all large `n`, `c'_r > 0` explicit). R6: `coef r n` equals the atlas count
`∑_{x ∈ antidiagonalTuple r n} ∏ p(x i)` (analytic generating function of restricted partitions from Mathlib's formal
`hasProd_powerSeriesMk_card_restricted`, Cauchy products, uniqueness of Taylor coefficients), and
`log C_r(n) = log c'_r + coloredModel r n + O(e^{−c√n})` feeds `eventually_card_roots_of_coloredModel`. The hypothesis
`hd : 1 ≤ d` of the atlas statement is not used (the result holds for every `d`). No
sorry, three standard axioms, planted controls. R1 is the general machine
that turns a smooth asymptotic model of `log α(n)` into eventual hyperbolicity in the atlas-lean wording, and R2
is the toolkit for showing a model is in that class (checked on the Hardy–Ramanujan shape `π√(2x/3) − log x`). Plan and price: (rungs R2-R7).

Targets: `MetaMathlibExt.eventually_jensen_hyperbolic_coloredPartitions` (PROVED, R6) and
`MetaMathlibExt.eventually_jensen_hyperbolic_partitions_parts_mod` (PROVED, R7-6; R7-1 main-term model, R7-2 Euler–Maclaurin, R7-3 cone expansion, R7-4 minor arc, R7-5 circle method, R7-6 assembly, plan `partitions-jensen-2026-11-26/R7_PLAN.md`) in facebookresearch/atlas-lean
(`theorem_wanted`, BHMT = Bal, Haraldson, Males, Thompson, INTEGERS 25 (2025) A36). A verbatim copy is vendored in `target/` (pinned in `target/SOURCE.txt`: atlas-lean fa0c8033, sha256 checked by
`controls/fidelity.sh`).

Depends on `problems/xi_jensen_large` (`HasGORZExpansion`, GORZ Theorem 3 / §5.1) by path; same pins
(Lean 4.35.0, Mathlib 56a00585 via PNT+ 127b50e3).

## Theorems (namespace `PartitionsJensen`)

| statement | Lean name | file |
|---|---|---|
| nonzero real `p`: all complex zeros real iff `p.roots.card = p.natDegree` | `isHyperbolic_iff_card_roots` | Bridge |
| the polynomial written out in the atlas statements is `jensenPoly a d n` (by `rfl`) | `sum_eq_jensenPoly` | Bridge |
| every sequence has (15) in degree `d ≤ 1` | `hasGORZExpansion_of_le_one` | Bridge |
| (15) survives `n ↦ n + N` | `hasGORZExpansion_shift` | Bridge |
| (15) + `α > 0` eventually ⇒ eventually `roots.card = natDegree` | `eventually_card_roots_of_hasGORZ` | Bridge |
| Gregory-Newton: `L(n+j) − L(n) = N_n(j)` for `j ≤ d`, `N_n = ∑_{k=1}^{d} Δ^k L(n)/k! · X^{(k)}` (falling factorial) | `newtonPoly`, `eval_newtonPoly` | Reduction |
| **interpolation step**: `δ → 0`, `δ > 0` eventually, `Δ²L + 2δ² = o(δ²)`, `Δ^k L = o(δ^k)` (`3 ≤ k ≤ d`), `L = log α`, `α > 0` eventually ⇒ `HasGORZExpansion α d` (`2 ≤ d`) | `hasGORZExpansion_of_fwdDiff` | Reduction |
| mean value form: `Δ^k f(x) = f^{(k)}(ξ)`, `ξ ∈ [x, x+k]`, `f ∈ C^k(ℝ)` | `exists_fwdDiff_iter_eq_iteratedDeriv` | Reduction |
| **smooth-model step**: `log α = Λ + ε`, `Λ ∈ C^d(ℝ)`, `|Λ^{(k)}(x)| ≤ C x^{β−k}` (`2 ≤ k ≤ d`), `Λ''(x) ≤ −c x^{β−2}`, `0 < β < 2`, `c > 0`, `ε(n) = o(n^{(β−2)d/2})` ⇒ `HasGORZExpansion α d` | `hasGORZExpansion_of_smooth_model` | Reduction |
| the same hypotheses (any `d`) ⇒ eventually `roots.card = natDegree` | `eventually_card_roots_of_smooth_model` | Reduction |
| a function `C^n` on `(x₀, ∞)` agrees on `[x₁, ∞)` (`x₁ > x₀`) with a `C^n` function on `ℝ` (smooth cutoff) | `exists_contDiff_eqOn` | SmoothClass |
| mean value form for `f` of class `C^k` on `(x₀, ∞)`, any `x > x₀` | `exists_fwdDiff_iter_eq_iteratedDeriv_of_contDiffOn` | SmoothClass |
| R1 smooth-model step and its roots form with `Λ` only `C^d` on `(x₀, ∞)` | `hasGORZExpansion_of_smooth_model'`, `eventually_card_roots_of_smooth_model'` | SmoothClass |
| `S_β` to order `d`: `C^d` on some `(x₀, ∞)`, `x₀ > 0`, and `|Λ^{(k)}(x)| ≤ C x^{β−k}` there, `k ≤ d` | `InS` | SmoothClass |
| closure: equal on a half-line, `β ≤ β'`, lower order, sum, constant multiple, difference, product (`S_β·S_γ ⊆ S_{β+γ}`), derivative (`S_β` order `d+1` → `S_{β−1}` order `d`) and back, shift `x ↦ x + a` | `InS.congr`, `InS.mono`, `InS.of_le`, `InS.add`, `InS.const_mul`, `InS.sub`, `InS.mul`, `InS.deriv_mem`, `InS.of_deriv`, `InS.comp_add` | SmoothClass |
| `1/g ∈ S_0` for `g ∈ S_0`, `g ≥ c > 0` far out; `log (1 + h) ∈ S_{−η}` for `h ∈ S_{−η}`, `η > 0` | `InS.inv`, `InS.log_one_add` | SmoothClass |
| members: `x^γ ∈ S_β` (`γ ≤ β`), `√x ∈ S_{1/2}`, `log x ∈ S_ε` (`ε > 0`), every order | `inS_rpow`, `inS_sqrt`, `inS_log` | SmoothClass |
| `Λ ∈ S_β`, `0 < β < 2`, `Λ'' ≤ −c x^{β−2}`, `log α − Λ = o(n^{(β−2)d/2})` ⇒ eventually `roots.card = natDegree` | `eventually_card_roots_of_InS` | SmoothClass |
| `hrModel x = π√(2x/3) − log x` is in `S_{1/2}` (every order), `hrModel'' ≤ −(π√(2/3)/8) x^{−3/2}` far out | `inS_hrModel`, `hrModel_concave` | SmoothClass |
| `log α(n) = hrModel n + o(n^{−3d/4})` ⇒ eventually real-rooted; instance `α(n) = exp(hrModel n)` | `eventually_card_roots_of_hrModel`, `eventually_card_roots_exp_hrModel` | SmoothClass |
| `x ↦ h (κ√x)`: `h ∈ S_γ` (order `d`, `κ > 0`) ⇒ `S_{γ/2}` (order `d`); chain rule | `InS.comp_sqrt`, `hasDerivAt_comp_sqrt` | BesselMain |
| `Λ = a x^{1/2} + R` on a half-line, `a > 0`, `\|R''\| ≤ C x^{γ−2}`, `γ < 1/2` ⇒ `Λ'' ≤ −(a/8) x^{−3/2}` far out; survives `x ↦ x − s`, `s ≥ 0` | `concave_of_sqrt_main`, `concave_comp_sub` | BesselMain |
| `besselInt a z = ∫_{−1}^{1} (1−t²)^a e^{zt} dt` `= e^z N_0(z)`, `N_j(z) = ∫_0^2 s^j (s(2−s))^a e^{−zs} ds`; `N_j' = −N_{j+1}` | `besselInt`, `bN`, `besselInt_eq`, `hasDerivAt_bN` | BesselMain |
| moments `M_j = N_j/N_0`: `M_j' = M_j M_1 − M_{j+1}`, `M_j(z) ≤ j! 2^j · 2·4^a · z^{−j}` (`z > 0`, `a ≥ 0`), hence `M_j ∈ S_{−j}` every order | `hasDerivAt_bM`, `bM_le`, `inS_bM` | BesselMain |
| `log besselInt a ∈ S_1` in `z`; `besselModel a κ x = log besselInt a (κ√x) ∈ S_{1/2}`, `besselModel'' ≤ −(κ/8) x^{−3/2}` far out | `inS_logBesselInt`, `inS_besselModel`, `besselModel_concave` | BesselMain |
| colored model `coloredModel r x = log ∫_{−1}^{1}(1−t²)^{(r+1)/2} e^{π√(2r/3)·√(x−r/24)·t} dt`: `S_{1/2}`, concave (`r ≥ 1`) | `coloredModel`, `inS_coloredModel`, `coloredModel_concave` | BesselMain |
| `log α(n) = c + coloredModel r n + o(n^{−3d/4})`, `α > 0` eventually ⇒ eventually `roots.card = natDegree`; instance `α(n) = besselInt …` | `eventually_card_roots_of_coloredModel`, `eventually_card_roots_besselInt` | BesselMain |
| `eulerP q = ∏_{n≥1}(1 − q^n)`, `partGen q = 1 / eulerP q`; nonzero for `‖q‖ < 1`; `η z = e^{2πiz/24} eulerP(e^{2πiz})` | `eulerP`, `partGen`, `eulerP_ne_zero`, `partGen_ne_zero`, `eta_eq_eulerP` | EtaTransform |
| **transformation**: `Re τ > 0` ⇒ `F(e^{−τ}) = (τ/2π)^{1/2} e^{π²/(6τ) − τ/24} F(e^{−4π²/τ})` (principal power; the constant is pinned by Mathlib's `eta_comp_eq_csqrt_I_inv`) | `partGen_transform` | EtaTransform |
| tail: `‖q‖ ≤ 1/8` ⇒ `‖F(q) − 1‖ ≤ 4‖q‖` | `norm_partGen_sub_one_le` | EtaTransform |
| main term: `Re τ > 0`, `Re(4π²/τ) ≥ 3` ⇒ `F(e^{−τ}) = (τ/2π)^{1/2} e^{π²/(6τ) − τ/24}(1 + E)`, `‖E‖ ≤ 4e^{−Re(4π²/τ)}` | `partGen_main` | EtaTransform |
| cone: `\|Im τ\| ≤ M Re τ`, `Re τ ≤ 4π²/(3(1+M²))` ⇒ the same with `‖E‖ ≤ 4e^{−4π²/((1+M²) Re τ)}`; `Re(4π²/τ) ≥ 4π²/((1+M²) Re τ)` | `partGen_cone`, `re_dual_ge` | EtaTransform |
| `r`-th power: `F(e^{−τ})^r = (τ/2π)^{r/2} e^{r(π²/(6τ) − τ/24)}(1 + E)^r` | `partGen_pow_eq` | EtaTransform |
| real: `0 ≤ x < 1` ⇒ `F(x)` is a positive real; `0 < y ≤ 1` ⇒ `F(e^{−y}) = exp(π²/(6y) + ½ log(y/2π) − y/24 + e)`, `\|e\| ≤ 8e^{−4π²/y}` | `partGen_ofReal`, `partGen_real` | EtaTransform |
| `C_r(n) = coef r n`: Taylor coefficients of `F(q)^r` at `0` (Cauchy power series of radius 1/2); `F(q)^r = ∑ C_r(n) qⁿ` on `‖q‖ < 1` | `coef`, `hasSum_coef` | CircleMethod |
| **Cauchy formula**: `y > 0` ⇒ `C_r(n) = (2π)⁻¹ ∫_{−π}^{π} F(e^{−(y+iθ)})^r e^{n(y+iθ)} dθ` | `coef_eq_integral` | CircleMethod |
| per factor `1 − ‖x‖ ≤ ‖1 − x‖ e^{−(‖x‖ − Re x)}` (`‖x‖ < 1`); Lambert saving `‖F(q)‖ ≤ ‖F(‖q‖)‖ e^{−(‖q‖/(1−‖q‖) − Re(q/(1−q)))}` | `one_sub_norm_le`, `norm_partGen_le` | CircleMethod |
| saving in closed form `ρ(1+ρ)(1−cos θ)/((1−ρ)((1−ρ)² + 2ρ(1−cos θ)))`, `ρ = e^{−y}`; `≥ 1/(8y)` for `0 < y ≤ 1/2`, `y ≤ \|θ\| ≤ π` | `saving_eq`, `minorArc_saving` | CircleMethod |
| **minor arc**: `0 < y ≤ 1/2`, `y ≤ \|θ\| ≤ π` ⇒ `‖F(e^{−(y+iθ)})^r‖ ≤ ‖F(e^{−y})‖^r e^{−r/(8y)}` | `minorArc`, `minorArc_pow` | CircleMethod |
| `bT s w = ∑_k w^k/(k! Γ(s+k))` (Mathlib `Γ` is `0` at the poles); summable for all real `s`, `w`; **recurrence** `bT s = s·bT(s+1) + w·bT(s+2)` for every real `s` | `bT`, `summable_bTt`, `bT_rec` | MajorArc |
| moments `M_k(a) = ∫_{−1}^{1}(1−t²)^a t^{2k}`: `M_{k+1}(a)(2a+2k+3) = (2k+1)M_k(a)`, `M₀(a) > 0`; **positive representation** `besselInt a z = M₀(a) Γ(a+3/2) bT(a+3/2, z²/4)` (`a ≥ 0`) | `bMom_succ`, `bMom_zero_pos`, `besselInt_eq_bT` | MajorArc |
| reflection defect `bH ν w = bT(1−ν) w − w^ν bT(1+ν) w`: `bH(ν+1) = −ν bH ν + w bH(ν−1)` (`w > 0`), `bH n = 0` for `n ∈ ℕ`, `bH(1/2) = e^{−2√w}/√π`; `\|bH(r/2+1) w\| ≤ (r+2)! (w+1)^{r+1} e^{−2√w}` (`w ≥ 1`) | `bH_rec`, `bH_nat`, `bH_half`, `abs_bH_le` | MajorArc |
| **major-arc series = R3 model + defect**: `bT(−r/2) w = w^{r/2+1} besselInt((r+1)/2, 2√w)/(M₀ Γ(r/2+2)) + bH(r/2+1) w` (`w > 0`); `besselInt a z ≥ e^{z−1} z^{−(a+1)}/(a+1)` (`z ≥ 1`) | `bT_neg_half_eq`, `le_besselInt` | MajorArc |
| **complex Laplace transform**: `∫_0^∞ u^{a−1} e^{−τu} du = Γ(a) τ^{−a}`, `Re a > 0`, `Re τ > 0` (identity theorem from Mathlib's real rate) | `laplace_cpow` | MajorArcIntegral |
| **Hankel on a vertical line**: `(2π)⁻¹ ∫_ℝ τ^{−s} e^{mτ} dθ = m^{s−1}/Γ(s)`, `τ = y + iθ`, `y, m > 0`, `s > 1` (Fourier inversion) | `integral_line_cpow_exp` | MajorArcIntegral |
| **full line = series**: `(2π)⁻¹ ∫_ℝ τ^{−s} e^{A/τ+mτ} dθ = S(s, m) = m^{s−1} bT(s, Am)`, `s > 1` | `vInt`, `sSer`, `integral_vInt_line` | MajorArcIntegral |
| tails: `‖S(s, m) − I_y(s)‖ ≤ e^{A/(2y)+my} y^{1−s}/(π(s−1))`, `I_y(s) = (2π)⁻¹ ∫_{−y}^{y} τ^{−s} e^{A/τ+mτ} dθ`, `s > 1`, `A ≥ 0` | `iArc`, `norm_sSer_sub_iArc_le` | MajorArcIntegral |
| finite-arc recurrence `m I_y(s) = s I_y(s+1) + A I_y(s+2) + B_y(s)` (all real `s`), `‖B_y(s)‖ ≤ (√2y)^{−s} e^{A/(2y)+my}/π`; series: `m S(s) = s S(s+1) + A S(s+2)` | `iArc_rec`, `bArc`, `norm_bArc_le`, `sSer_rec` | MajorArcIntegral |
| descent `‖D(s₀ − k)‖ ≤ δ + kβ` for `m D(t) = t D(t+1) + A D(t+2) + B(t)`, `\|t\| + A ≤ m`, `m ≥ 1` | `descent_bound` | MajorArcIntegral |
| **major arc at `s = −r/2`**: `m ≥ A + r/2 + 2` ⇒ `‖I_y(−r/2) − S(−r/2, m)‖ ≤ e^{A/(2y)+my} P_r(y)/π`, `P_r` explicit; at `y = √(A/m)` the exponential is `e^{(3/2)√(Am)}` | `norm_iArc_sub_sSer_neg_half`, `norm_iArc_sub_sSer_saddle`, `saddle_exp` | MajorArcIntegral |
| `A = rπ²/6`, `c'_r = (2π)^{−r/2} A^{r/2+1}/(M₀((r+1)/2) Γ(r/2+2)) > 0` (`r ≥ 1`); `(τ/2π)^{r/2} = (2π)^{−r/2} τ^{r/2}` (principal powers) | `cA`, `cPrime`, `cPrime_pos`, `tau_div_cpow` | Assembly |
| major arc pointwise (`0 < y ≤ 1`, `\|θ\| ≤ y`): `F(e^{−τ})^r e^{nτ} = (2π)^{−r/2} τ^{r/2} e^{A/τ+mτ}(1 + E)^r`, `‖E‖ ≤ 4e^{−2π²/y}`, `m = n − r/24`; error form | `major_pt`, `major_err_pt`, `norm_one_add_pow_sub_one_le` | Assembly |
| minor arcs pointwise (`0 < y ≤ 1/2`, `y ≤ \|θ\| ≤ π`): `‖F(e^{−τ})^r e^{nτ}‖ ≤ e^{A/y + my + r − r/(8y)}` | `minor_pt` | Assembly |
| `P_r(y) ≤ (2r+12) y^{−2}` (`y ≤ 1/2`); saddle `A/y + my = 2√(Am)`; `(2π)^{−r/2} S(−r/2, m) = c'_r besselInt((r+1)/2, 2√(Am)) + (2π)^{−r/2} m^{−r/2−1} bH(r/2+1, Am)` | `Pr_le`, `saddle_exp_two`, `sSer_neg_half_eq` | Assembly |
| **assembly, absolute**: `m = n − r/24 ≥ max(A + r/2 + 2, 4A)`, `Am ≥ 1` ⇒ `‖C_r(n) − c'_r besselInt((r+1)/2, 2√(Am))‖ ≤` four explicit terms (major-arc series error, reflection defect, cone error, minor arcs) | `coef_sub_main_le` | Assembly |
| **R5b-3**: `r ≥ 1` ⇒ `∃ c > 0`, eventually `C_r(n) = c'_r besselInt((r+1)/2, κ_r√(n − r/24))(1 + ρ)`, `‖ρ‖ ≤ e^{−c√n}`; absolute and real-part forms; `κ_r√m = 2√(Am)` | `coef_asymp`, `coef_asymp_abs`, `coef_re_asymp`, `coloredKappa_mul_sqrt` | Assembly |
| analytic generating function of restricted partitions: `‖q‖ < 1`, `∏_{i<N} f_i(q) → G` (`f_i = (1 − q^{i+1})⁻¹` if `P (i+1)`, else `1`) ⇒ `∑ #(restricted n P) qⁿ = G` absolutely | `hasSum_card_restricted` | Count |
| `∑ p(n) qⁿ = F(q)`; `∑ C_r(n) qⁿ = F(q)^r` (`‖q‖ < 1`, absolutely), `C_r(n) = ∑_{x ∈ antidiagonalTuple r n} ∏ p(x i)` | `hasSum_card_partition`, `cnt`, `psum_cnt` | Count |
| **count bridge**: `coef r n = C_r(n)` | `coef_eq_cnt` | Count |
| `log C_r(n) = log c'_r + coloredModel r n + O(e^{−c√n})`, `C_r(n) > 0`, eventually; `e^{−c√n} = o(n^e)` | `log_cnt_bound`, `exp_neg_sqrt_isLittleO` | Target |
| **R6, atlas target (verbatim)**: `r ≥ 1`, `d ≥ 1` ⇒ eventually the Jensen polynomial of `C_r` has `roots.card = natDegree` | `eventually_jensen_hyperbolic_coloredPartitions` | Target |
| **R7-1** `∂_w bT s w = bT (s+1) w`; `d/dz besselInt a = besselInt a · (1 − M_1)`; base `(z/2) bT(a+5/2, z²/4) = bT(a+3/2, z²/4)(1 − M_1(z))` (`a ≥ 0`) | `hasDerivAt_bT`, `hasDerivAt_besselInt`, `bT_base_identity` | PartsModModel |
| **R7-1** every real `s`: `bT(s, z²/4) > 0` far out and `R_s = bT s/bT(s+1) = (z/2)(1 + E_s(z))`, `E_s ∈ S_{−1}` (downward induction on `bT_rec`) | `rT`, `eT`, `RatioGood`, `ratioGood` | PartsModModel |
| **R7-1** every real `s`, `A > 0`: `log bT(s, Ax) = besselModel a (2√A) x + c log x + c' + R(x)`, `R ∈ S_{−1/2}`, far out | `LogModel`, `logModel` | PartsModModel |
| **R7-1 main-term model**: `M(x) = ∑_{j≤J} q_j x^{s₀−j−1} bT(s₀−j, Ax)`, any real `s₀`, `A > 0`, `q₀ > 0`: `M > 0` far out, `log M ∈ S_{1/2}` every order, `(log M)'' ≤ −c x^{−3/2}` far out; `Q_j = x^{−j} bT(s₀−j)/bT(s₀) ∈ S_{−j/2}` | `partsMain`, `partsMain_model`, `qRatio`, `inS_qRatio`, `log_partsMain`, `concave_add_inS` | PartsModModel |
| **R7-2 Euler–Maclaurin, finite interval** (ported from girving/interval 2c89204b, Apache 2.0, © 2026 P. Shiller): `∑_{a<i≤b} F 0 i = ∫_a^b F 0 + ∑_{k<p} (−1)^{k+1}/(k+1)! (P_{k+1}(b) F k b − P_{k+1}(a) F k a) + (−1)^{p+1}/p! ∫_a^b P_p F p` | `EMPort.EulerMaclaurin.sum_Ioc_eq_integral_add_of_hasDerivWithinAt`, `…sum_Ioc_int_eq_integral_add_of_hasDerivWithinAt`, `…sum_Ioc_eq_integral_add` | EulerMaclaurin |
| **R7-2 Euler–Maclaurin on `[0, ∞)`, every order `N ≥ 1`**, `E` any real Banach space: `F k` successive derivatives within `[0, ∞)`, `F k → 0` (`k < N`), `F 0`, `F N` integrable on `(0, ∞)` ⇒ `∑_{n<M} F 0 n → ∫_0^∞ F 0 + F 0 0 − ∑_{k<N} B'_{k+1}/(k+1)! F k 0 + (−1)^{N+1}/N! ∫_0^∞ P_N F N`; `HasSum` form if summable; `C^N`-on-`[0, ∞)` form; remainder `‖∫_0^∞ P_N g‖ ≤ C_N ∫_0^∞ ‖g‖` | `EMPort.tendsto_sum_range`, `EMPort.hasSum_of_summable`, `EMPort.tendsto_sum_range_of_contDiffOn`, `EMPort.exists_norm_integral_Ioi_periodizedBernoulli_smul_le` | EulerMaclaurin |
| **R7-3 cone expansion of `log F_{a,p}(e^{−τ})`, every order, uniform on the cone**: `p, a ≥ 1`, every `J ≥ 1`: `∃ c_j, C, ∀ τ ≠ 0` with `|Im τ| ≤ Re τ`, `‖∑_k lf((pk+a)τ) − π²/(6pτ) − (a/p − 1/2) log τ − ∑_{j<J} c_j τ^j‖ ≤ C ‖τ‖^J` (`lf z = −log(1 − e^{−z})`; one `C` for the whole cone, no `τ₀`) | `PartsModCone.cone_expansion` | PartsModCone |
| **R7-3 generating function**: `0 < a < p`, `Re τ > 0`: `∑_n #{π ⊢ n : parts ≡ a (mod p)} e^{−nτ} = exp ∑_k lf((pk+a)τ)` | `PartsModCone.hasSum_partsMod`, `PartsModCone.summable_lf_arith` | PartsModCone |
| **R7-3 pieces**: in `w = pτ`, `∑_n lf((n+α)w) − π²/(6w) − (α − 1/2) log w` is polynomial + `O(‖w‖^J)` on the punctured cone (`ConeExp`); EM remainder `∫ P_N w^N lf^{(N)}((t+α)w)` in `ConeExp J` for `N ≥ J + 2` (uniformity: `z^N lf^{(N)}(z)` analytic at 0 after removing `log`, Cauchy-bounded away from 0); `∫_0^∞ lf(sw) ds = π²/(6w)` termwise | `PartsModCone.coneExp_Lsum`, `PartsModCone.coneExp_remainder`, `PartsModCone.coneExp_gk`, `PartsModCone.coneExp_u0`, `PartsModCone.integral_lf_Ioi_zero`, `PartsModCone.hasSum_lf_EM` | PartsModCone |
| **R7-4 minor arc for `F_{a,p}`**: `p ≥ 2`, `0 < a < p`, `gcd(a,p) = 1`: `∃ c > 0` with `Re ∑_k lf((pk+a)(y+iθ)) ≤ Re ∑_k lf((pk+a)y) − c/y`, equivalently `‖F_{a,p}(e^{−(y+iθ)})‖ ≤ F_{a,p}(e^{−y}) e^{−c/y}`, for `0 < y ≤ 1/(2p)`, `y ≤ \|θ\| ≤ π`; prime form `p` prime, `1 ≤ a < p` | `PartsModMinor.minorArc_partsMod`, `PartsModMinor.minorArc_partsMod_norm`, `PartsModMinor.minorArc_partsMod_prime` | PartsModMinor |
| **R7-4 pieces**: Lambert saving `Re L(τ) ≤ Re L(y) − (e^{−ay}/(1−e^{−py}) − Re[q^a/(1−q^p)])`; saving `≥ c/y` (far from `θ ≈ 2πj/p`: `‖1−q^p‖ ≥ (1+δ)(1−e^{−py})`; near: `j ≠ 0` forced by `\|θ\| ≥ y`, `p ∤ ja` gives `cos(2πja/p) ≤ 1 − γ`) | `PartsModMinor.re_lf_le`, `PartsModMinor.re_L_le_sub_saving`, `PartsModMinor.hasSum_arith_pow`, `PartsModMinor.saving_ge`, `PartsModMinor.exists_kappa`, `PartsModMinor.near_bound`, `PartsModMinor.exists_gamma` | PartsModMinor |
| **R7-5 circle method for `b(n) = #{π ⊢ n : parts ≡ a (mod p)}`**: `p` prime, `1 ≤ a < p`, `A = π²/(6p)`, `s₀ = 1/2 − a/p`: `∃ c₀, ∀ J, ∃ q` real with `q₀ > 0`, `∃ C`, eventually `b(n) = partsMain A s₀ q J n · (1 + ρ)`, `\|ρ\| ≤ C n^{c₀ − J/2}` (`partsMain` = the R7-1 model `∑_{j ≤ J} q_j n^{s₀−j−1} bT(s₀−j, An)`; `c₀` fixed before `J`) | `partsMod_asymp` | PartsModCircle |
| **R7-5 pieces**: Cauchy formula term by term for any power series absolutely summable on `\|q\| = e^{−y}`; major-arc expansion `‖exp L(τ) − e^{A/τ} τ^{−s₀} ∑_{j ≤ J} e_j τ^j‖ ≤ K ‖e^{A/τ}‖ ‖τ^{−s₀}‖ ‖τ‖^{J+1}` on the cone near 0 (R7-3 + Taylor of `exp ∘ poly`), `Re e₀ > 0` (from `exp L(y) > 0`); arcs split at `\|θ\| = y`, minor arcs by R7-4, `I_y ≈ S` by R5b-2 descending from `s₀ + 2`; absolute bound, then `y = √A/t`, `n = t²`; `bT(s, Ax) ≥ L (√x)^ν e^{2√(Ax)}` | `coeff_eq_integral_tsum`, `analytic_taylor`, `major_expansion`, `major_expansion_pos`, `exp_Lp_real`, `pm_major_pt`, `pm_minor_pt`, `pm_abs_bound`, `pm_t_pt`, `bT_lower`, `partsMain_lower` | PartsModCircle |
| **R7-6, atlas target (verbatim)**: `p` prime, `1 ≤ a < p`, `d ≥ 1` ⇒ eventually the Jensen polynomial of `b(n) = #{π ⊢ n : ∀ i ∈ π.parts, i % p = a}` has `roots.card = natDegree` (atlas count `= bPM` by `rfl`; `J = ⌈2c₀ + 3d/2⌉₊ + 1` in R7-5 so `c₀ − J/2 < −3d/4`; `\|log(1+ρ)\| ≤ 2\|ρ\|`; R7-1 model into `eventually_card_roots_of_InS` with `β = 1/2`) | `eventually_jensen_hyperbolic_partitions_parts_mod`, `card_filter_eq_bPM`, `log_bPM_bound`, `tendsto_natCast_rpow_neg` | Target |

Normalisation of the R3 model: from the η S-transform the `k = 1` major arc is a Hankel integral equal to
`m^{−(r+2)/4} I_{−(r/2+1)}(π√(2rm/3))`, `m = n − r/24`; the power of `m` cancels the `z^ν` in the positive
representation of `I_ν`, and `I_{−ν} = I_ν (1 + O(e^{−2z}))`. A numerical check (`C_r(n) / besselInt(...)` constant
to 20 digits at `n = 1000, 2000` for `r = 1, 2, 3`) is in the project folder `partitions-jensen-2026-11-26/s3/`;
it is a sanity check, not a certificate. R5b-1 replaces the Hankel/`I_{−ν}` step by the series `bT` (the vertical-line
integral at `s > 1` is `m^{s−1} bT(s, Am)`); its numeric check is `partitions-jensen-2026-11-26/s6/series_check.py`.

Choices to know about: in R1 `Λ` is a function on all of `ℝ` with `ContDiff ℝ d` there; the primed R2 forms
need `C^d` only on a half-line (the cutoff glue does the extension). `InS` is eventual in smoothness too, because
`1/g` and `log(1+h)` are only smooth where `g ≠ 0`, `1 + h > 0`. `δ(n)² = −Δ²Λ(n)/2`
inside the proof, so `δ ≍ n^{(β−2)/2}`; for partitions `β = 1/2`. Forward differences are Mathlib's
`(fwdDiff 1)^[k]`. The error is identically zero in the interpolation step: no approximation of `log` by a
polynomial in `j` is made, because `j` ranges over `0..d` only.

## Checks

`lake build`; `lake env lean AxiomAudit.lean` (every theorem; planted `Plants.plant_sorry` and `Plants.plant_axiom`
must show `sorryAx` / `Plants.badAxiom`), `lake env lean PlantedSorry.lean` (must fail the axiom check),
`bash controls/fidelity.sh` (the target statement, cut from `target/` by the script, elaborated in atlas's own `open`
context and proved by ours; two mutated copies must go red; `Target.lean`'s text must equal it), `bash controls/statement_plant.sh` (144 real proofs (run with `-DmaxErrors=1000`: past 100 errors Lean stops reporting) on wrong statements must each go red; the R2 twelve include
`β ≤ γ` for `x^γ ∈ S_β`, `ε = 0` for `log`, `c ≥ 0` for `1/g`, `η = 0` for `log(1+h)`, glue from `x₀`, `hrModel ∈ S_{1/4}`;, among them `β = 2`
admitted, `0 ≤ β`, `0 ≤ c`, a weaker error exponent, `O` in place of `o`, `ξ ∈ [x, x+k/2]`, the bridge without
`p ≠ 0`, `d ≤ 2` free; the same 144 with the real hypotheses must be green; the R3 nine include `κ = 0`, `γ = 1/2`, `z = 0` in the moment bound, `M_j ∈ S_{−j−1}`, the model in `S_{1/4}`; the R4 ten include `Re τ ≥ 0`, the sign of `π²/(6τ)`, the factor `(τ/2π)^{1/2}` dropped,
`‖F(q) − 1‖ ≤ ‖q‖/2`, error `e^{−2Re(4π²/τ)}`, the cone without `1 + M²`, `(τ/2π)^r`, `F(1) > 0`, `log(y/2π)` unhalved; the R5a ten include the sum `F^r·q`, `‖q‖ ≤ 1`, no `(2π)⁻¹`, `e^{−n(y+iθ)}`, `y ≥ 0`,
per-factor saving doubled, the Lambert saving without `Re(q/(1−q))`, saving `2/y`, `θ = 0` admitted, saving `(r+1)/(8y)`; the R5b eleven include the recurrence sign, the defect recurrence sign,
`e^{+2√w}`, `1/√π` dropped, `2a+2k+1`, `a ≥ −1`, `Γ(a+3/2)` dropped, `z²/2`, order `+r/2`, `e^{−4√w}`, `e^{z+1}`; the R5b-3 eleven include `r = 0` admitted, `(2π)^{+r/2}`, cone error `e^{−4π²/y}`, `(1+E)^r − 1` without `2^r`, `x ≥ 1` in `4e^{−x} ≤ 1`, `P_r` for `y ≤ 1`, saddle `3√(Am)`, `κ_r` without the 2, no reflection defect, every rate `c`, `√n` unshifted; the R6 eleven include the count at `n + 1`, `r + 1` colors, `F(q)²`, the closed disc `‖q‖ ≤ 1`, `Fin.cons p.2`, the recurrence with `cnt k p.1`, no `log c'_r` (`s9/cprime.out`), rate `c = 0`, rate `e^{−cn}`, the target with `r = 0` admitted (true there, tests the proof) and with `natDegree + 1`; the R7-1 ten include `∂_w bT s = bT s`, the base identity with `1 + M_1` and with `a ≥ −1/2`, `E_s ∈ S_{−2}`, `bT(s+2)` in the ratio, `Q_j ∈ S_{−j}`, `q₀ = 0`, `log M ∈ S_{1/4}`, `(log M)''` positive, `A = 0`; the R7-2 nine include the end terms with `+`, `N = 0`, the remainder without `1/N!`, `F N` integrability dropped, `F k → 0` for `k = 0` only, the sum from `n = 1`, `bernoulli` for `bernoulli'`, `|P_N| ≤ 1` (false at `N = 20`), the bound by `‖∫ g‖`; the R7-3 eight include `(a/p + 1/2) log τ`, `π²/(6τ)` without `p`, `J = 0`, `a = 0` (η: coefficient `+1/2`), `exp(−∑ lf)`, `a ≤ p` in the generating function, `∫ lf(sw) = π²w/6`, `π²/(3w)` in the `w`-expansion; the R7-4 eight include the per-factor saving doubled, `q^a/(1−q)`, `γ` for every `m` (`m = 0`), saving `c/y²`, `θ = 0` admitted, coprimality dropped (`p = 4, a = 2, θ = π`), norm saving `e^{−c/y²}`, the prime form with `a ≤ p`; the R7-5 eight include the Cauchy formula without `(2π)⁻¹`, `∫e^{ikθ} = 2π` for every `k`, Taylor with `e₀ = 0`, `Re exp L(y) < 0`, `e^{−A/τ}`, `partsMain … (J+1)`, the rung with `a ≤ p` and with `p ≥ 2` not prime (`p = 4, a = 2`); the R7-6 six include the count at `m + 1` and with residue `a + 1`, `n^e → 0` and the log bound with `e ≤ 0`, the target with `a ≤ p` admitted (true there, tests the proof) and with `natDegree + 1`). Regenerate the audit with
`python3 controls/gen_audit.py`. Verdicts in `verdicts/`.
