/-
**Euler's idoneal numbers, conditional on the Dirichlet 7/8 half-plane: skeleton of the full chain** (session F1).

`idoneal_lt_d0`: under openai/math's `OAIDirichletSevenEighths`, every idoneal n satisfies n < d0, where
d0 = exp(`IdonealConsts.d0Exponent`) (`IdonealConsts.d0`; the exponent is generated from the red-team cover output by
scripts/gen_idoneal_consts.py, never retyped).
`idoneal_mem_list65`: adding the finite search certificate, every idoneal n is one of Euler's 65 numbers.

Proved here: the assembly. The analytic input is the proved bound
`IdonealL1.exp_le_L_one_re_of_oai_primitive_odd` (L(1, χ) ≥ exp(RHS) for primitive odd real χ). The arithmetic and
numeric inputs are carried as named Props, each with its textbook source; `IDONEAL_FULL_PLAN.md` gives the plan and
session estimates to prove or certify each:

* `ClassNumberFormulaForms`: Dirichlet's class number formula for forms of discriminant −4n, through the primitive
  character χ₀ of the fundamental discriminant D₀ (−4n = D₀ f²).
* `GenusBound`: genus theory. If n is idoneal, h(−4n) = number of genera ≤ 2^(r+1), with r the number of odd primes
  dividing n.
* `IdonealNumericCover`: the interval-arithmetic cover (problems/idoneal/d0_cover.py: for n ≥ d0 the
  analytic lower bound for h(−4n) exceeds 2^(r+1).
* `IdonealSearchCertificate`: the finite search. Every idoneal n < d0 is in Euler's list.

Idoneal is defined from first principles (`IsIdoneal`): every reduced primitive positive definite form of
discriminant −4n is ambiguous (b = 0, a = b or a = c). By Gauss this is "every form class has order ≤ 2", which is
Euler's idoneal property (one class per genus).
-/
import LeanClassics.IdonealPositivity
import LeanClassics.IdonealConsts

open Complex

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealList

open LeanClassics.IdonealConsts LeanClassics.IdonealL1

/-- (a, b, c) is a reduced primitive positive definite form ax² + bxy + cy² of discriminant −4n:
b² − 4ac = −4n, |b| ≤ a ≤ c, b ≥ 0 if |b| = a or a = c, gcd(a, b, c) = 1 (Cox, *Primes of the form x² + ny²*,
§2.A, Theorem 2.8 for the reduction conditions). -/
def IsReducedForm (n : ℕ) (a b c : ℤ) : Prop :=
  b ^ 2 - 4 * a * c = -4 * (n : ℤ) ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b) ∧
    Int.gcd (Int.gcd a b) c = 1

/-- **Idoneal (Euler's convenient numbers), from first principles**: n ≥ 1 and every reduced primitive form of
discriminant −4n is ambiguous (b = 0, a = b or a = c). A reduced form has order ≤ 2 in the form class group iff it
is of one of these shapes (Cox, Lemma 3.10), and n is idoneal iff every class has order ≤ 2, i.e. every genus is
one class (Cox, Theorem 3.22). -/
def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧ ∀ a b c : ℤ, IsReducedForm n a b c → b = 0 ∨ a = b ∨ a = c

/-- h(−4n): the number of reduced primitive positive definite forms of discriminant −4n, which is the form class
number (each class has exactly one reduced form, Cox Theorem 2.8). -/
def formClassNumber (n : ℕ) : ℕ :=
  Set.ncard {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2}

/-- r(n): the number of odd primes dividing n. -/
def oddPrimeCount (n : ℕ) : ℕ := (n.primeFactors.filter (· ≠ 2)).card

/-- The right side of `IdonealL1.log_L_one_ge_of_oai_primitive_odd` (g = 1/8) as a function of δ and the modulus q. -/
def oaiRHS (δ : ℝ) (q : ℕ) : ℝ :=
  Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + IdonealL1.digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8))

/-- **Dirichlet's class number formula for forms of discriminant −4n, through the primitive character.** For n ≥ 2
let −4n = D₀ f² with D₀ a fundamental discriminant and χ₀ = (D₀/·) the primitive real odd character mod q = |D₀|. Then
h(−4n) = (2√n/π) L(1, χ₀) ∏_{p | f} (1 − χ₀(p)/p) ≥ (2√n/π) L(1, χ₀) φ(f)/f.
Sources: Cox, Theorem 7.24 (h(O) = h(O_K) f/[O_K* : O*] ∏_{p | f}(1 − (d_K/p)/p)) and Corollary 7.28; Dirichlet's
formula h(D₀) = (w√|D₀|/2π) L(1, χ₀) (Davenport, *Multiplicative Number Theory*, ch. 6). The unit index cancels w for
D₀ = −3, −4 (checked numerically for n ≤ 5000 in, classgroup_checks.py T6). -/
def ClassNumberFormulaForms : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (f : ℕ),
    1 < q ∧ 0 < f ∧ q * f ^ 2 = 4 * n ∧ χ.IsPrimitive ∧ χ.Odd ∧ χ ^ 2 = 1 ∧
      2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction χ 1).re * ((Nat.totient f : ℝ) / f)
        ≤ formClassNumber n

/-- **Genus theory.** If n is idoneal, each genus of forms of discriminant −4n is a single class, so h(−4n) equals
the number of genera 2^(μ−1), and μ ≤ r + 2 with r the number of odd primes dividing n, so h(−4n) ≤ 2^(r+1).
Sources: Cox, Proposition 3.11 (the value of μ) and Theorem 3.15 (number of genera); Theorem 3.22. -/
def GenusBound : Prop :=
  ∀ n : ℕ, IsIdoneal n → formClassNumber n ≤ 2 ^ (oddPrimeCount n + 1)

/-- **The interval-arithmetic cover.** For every n ≥ d0 there is δ > 0 such that for every modulus q ≤ 4n and every
f with f² ≤ 4n, (2√n/π) · exp(oaiRHS δ q) · φ(f)/f > 2^(r(n)+1). This is the inequality certified by
problems/idoneal/d0_cover.py (mpmath.iv, outward rounding; δ from a 19-point grid; pieces of ln n ∈ [26, 1000]).
The tail n ≥ e^1000 is NOT interval-certified: it is a hand monotonicity argument (the lower bound minus
(r+1) log 2 increases in ln n) checked numerically at x = ln n = 1000 (margin 322, slope ≥ 0.3327); audited
2026-11-10, holds. Its cited input is Rosser–Schoenfeld 1962, Thm 12: ψ(x) < 1.03883 x. The script takes
φ(f)/f ≥ min_{m ≤ 2√n} φ(m)/m, log(q/π) ≤ log(4n/π), and r(n) ≤ r_max(n). d0 = exp(27.219378126) is one unit in the
last printed place above the cover's printed (rounded) endpoint 27.219378125, so n ≥ d0 lies in the certified
range. -/
def IdonealNumericCover : Prop :=
  ∀ n : ℕ, d0 ≤ n → ∃ δ : ℝ, 0 < δ ∧ ∀ q f : ℕ, 1 < q → q ≤ 4 * n → 0 < f → f ^ 2 ≤ 4 * n →
    (2 : ℝ) ^ (oddPrimeCount n + 1)
      < 2 * Real.sqrt n / Real.pi * Real.exp (oaiRHS δ q) * ((Nat.totient f : ℝ) / f)

/-- **The finite search.** Every idoneal n < d0 is one of Euler's 65. Coverage (survivors = n with no odd prime
p < √n, p ∤ n, −n a square mod p; every survivor gets a full class-group check):
* head search n ≤ 10⁹: 64 idoneal, set-equal to A000926 ∩ [2, 10⁹], with an independent sieve;
* gap search (10⁹, 662560774041] (, runs/gap_hi.txt): 0 survivors;
* extension [662560774041, 662560775000] (`idoneal_cert/`: head_search.c from commit 59817307, visited = 960,
  survivors = 0; plants at 662560774100 and 662560775000 both reported).
Together these cover every n < e^27.219378126 = 662560774702.93…, i.e. every n < d0. -/
def IdonealSearchCertificate : Prop :=
  ∀ n : ℕ, (n : ℝ) < d0 → IsIdoneal n → n ∈ idonealList65

theorem two_le_d0 : (2 : ℝ) ≤ d0 := by
  have h1 : (1 : ℝ) ≤ (d0Exponent : ℝ) := by
    unfold d0Exponent; push_cast; norm_num
  have := Real.add_one_le_exp (d0Exponent : ℝ)
  unfold d0
  linarith

/-- **Every idoneal number is below d0**, under the 7/8 half-plane and the named class-number, genus and numeric
inputs. -/
theorem idoneal_lt_d0 (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hCNF : ClassNumberFormulaForms) (hG : GenusBound) (hN : IdonealNumericCover)
    {n : ℕ} (hn : IsIdoneal n) : (n : ℝ) < d0 := by
  by_contra hlt
  push Not at hlt
  have hn2 : 2 ≤ n := by exact_mod_cast two_le_d0.trans hlt
  obtain ⟨q, hq0, χ, f, hq1, hf0, hqf, hprim, hodd, hχ2, hh⟩ := hCNF n hn2
  obtain ⟨δ, hδ, hcov⟩ := hN n hlt
  have hqle : q ≤ 4 * n := by
    rw [← hqf]; exact Nat.le_mul_of_pos_right _ (pow_pos hf0 2)
  have hfle : f ^ 2 ≤ 4 * n := by
    rw [← hqf]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcv := hcov q f hq1 hqle hf0 hfle
  have hL : Real.exp (oaiRHS δ q) ≤ (DirichletCharacter.LFunction χ 1).re :=
    exp_le_L_one_re_of_oai_primitive_odd H hq1 hprim hodd hχ2 hδ
  have hc : 0 ≤ 2 * Real.sqrt n / Real.pi := by positivity
  have hφ : 0 ≤ (Nat.totient f : ℝ) / f := by positivity
  have hmono : 2 * Real.sqrt n / Real.pi * Real.exp (oaiRHS δ q) * ((Nat.totient f : ℝ) / f)
      ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction χ 1).re * ((Nat.totient f : ℝ) / f) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hc) hφ
  have hgen : (formClassNumber n : ℝ) ≤ (2 : ℝ) ^ (oddPrimeCount n + 1) := by exact_mod_cast hG n hn
  linarith

/-- **Every idoneal number is one of Euler's 65**, under the 7/8 half-plane, the named inputs, and the finite
search certificate. -/
theorem idoneal_mem_list65 (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hCNF : ClassNumberFormulaForms) (hG : GenusBound) (hN : IdonealNumericCover)
    (hS : IdonealSearchCertificate) {n : ℕ} (hn : IsIdoneal n) : n ∈ idonealList65 :=
  hS n (idoneal_lt_d0 H hCNF hG hN hn) hn

end LeanClassics.IdonealList
