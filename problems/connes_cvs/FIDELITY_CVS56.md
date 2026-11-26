# CvS Theorem 5.6(ii) in Lean: statement fidelity and proof route (route 1, 2026-11-16)

Status: DONE 2026-11-16. Lean proof `ConnesCvS/Theorem56.lean`; lean-batch PASS at 6f789159 (`verdicts/VERDICT_lean-batch_6f789159.txt`); planted control `controls/thm56_plant.sh` red 5 of 5.

## Source

Connes–van Suijlekom, *Quadratic forms, real zeros and echoes of the spectral action*, arXiv:2511.23257
(Commun. Math. Phys. 406:312, 2025). Text read from the arXiv PDF (pdftotext -layout, 2026-11-16), §5:
Lemma 5.1 (eq. 16), Lemma 5.2, Lemma 5.3 (eq. 17, 18), Theorem 5.6 and its proof.

## Statement side by side

| CvS Thm 5.6 | Lean `ConnesCvS.CvSTheorem56` / `GroundState` | match |
|---|---|---|
| `Q` real symmetric, form (11): `q_ii = a_i`, `q_ij = (b_i − b_j)/(i − j)` | `cvsMatrix a b` (symmetric by its form) | yes |
| `a_{−j} = a_j`, `b_{−j} = −b_j` (§5 preamble) | fields `a_even`, `b_odd` | yes |
| `Q` positive (semidefinite) | `nonneg : ∀ v, 0 ≤ qform N a b v` | yes |
| kernel one-dimensional | `ker_iff`: `Qv = 0 ↔ v ∈ ℝ·ξ` on `{−N..N}` | yes |
| kernel even under `γ` | `even : ξ(−i) = ξ(i)` | yes |
| "let `ξ ∈ ker Q`" | `ξ` spans the kernel, `ne_zero` | Lean adds `ξ ≠ 0` (CvS's proof takes it; false for `ξ = 0`, see `cvsHat_zero_vec`) |
| (ii) `ξ̂(z) = ∫_0^1 ∑ ξ_k e^{2πikx} e^{−izx} dx` entire, all zeros real | `cvsHat N ξ z = 0 → z.im = 0` | yes (entire is `differentiable_cvsHat`) |

No mismatch beyond the `ξ ≠ 0` field already recorded in README.md.

## Proof route used in Lean (a reorganisation of CvS's proof, not a new idea)

CvS prove (i) by making `D' = D − |Dξ⟩⟨η|` Q-selfadjoint and comparing characteristic polynomials (18), then
deduce (ii). The Lean proof uses the same two identities, applied to one vector instead of the whole spectrum:

1. Off the real axis, `e^{−iz} ≠ 1`, and `e^{i(2πk − z)} − 1 = e^{−iz} − 1` for every `k`, so
   `ξ̂(z) = (e^{−iz} − 1) ∑_k ξ_k / (i(2πk − z))`. A non-real zero `z` gives `∑ ξ_k/(k − s) = 0` with
   `s = z/2π`, `Im s ≠ 0`.
2. Put `v_k = ξ_k/(k − s)` (complex). Then `∑ v_k = 0` and `k v_k = s v_k + ξ_k`.
3. Write `H = ∑ q_ij conj(v_i) v_j`. From `Qξ = 0` and symmetry: `v* Q D v = s H` and `v* D Q v = s̄ H`.
   From (16) in the form `q_ij (j − i) = b_j − b_i`: `v*(QD − DQ)v = (∑ conj v)(∑ b v) − (∑ b conj v)(∑ v) = 0`.
   So `(s − s̄) H = 0`, hence `H = 0`. (This is CvS Lemma 5.2(ii) evaluated at `v`.)
4. `Re H = Q(Re v) + Q(Im v)` and `Q ≥ 0`, so both vanish; a PSD form vanishing at `x` has `Qx = 0`; the
   kernel is `ℝ·ξ`, so `v = cξ`.
5. `(k − s) c ξ_k = ξ_k` for every `k`: all `k` with `ξ_k ≠ 0` equal one index `k0`, and `c ≠ 0`; then
   `0 = ∑ v_k = c ∑ ξ_k = c ξ_{k0} ≠ 0`. Contradiction.

## Observation: the evenness hypotheses are not used

Steps 1–5 never use `a_even`, `b_odd` or `even`. CvS use evenness to get `⟨β|ξ⟩ = 0` and the normalisation
`⟨η|ξ⟩ = 1`; step 5 replaces the normalisation. So the Lean proof gives the conclusion for every PSD matrix of form
(11) with a one-dimensional kernel. Numerical check (not a proof): `controls/cvs_nosym.py`, random non-symmetric
`a, b`, diagonal shifted so `λ_min = 0`: 0 non-real roots of `P(s)` in 3,000 cases (control: random `ξ` gives a
non-real root in 380 of 500). The Lean theorem is stated for `GroundState` exactly as before, so nothing downstream
changes; the stronger form is `cvsHat_real_zeros_of_kernel`. This is a remark about the proof,
not a claim of new mathematics (the selfadjointness identity is CvS's).
