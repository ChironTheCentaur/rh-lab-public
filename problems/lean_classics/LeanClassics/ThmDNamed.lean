/-
Theorem D (pair-gap / N* bound and distinct-zero share, under RH) with its literature inputs as NAMED
Prop hypotheses. Path 5 of the 2026-11-12 critic review, rung 1.

Source for every quoted statement: Chirre, Gonçalves, de Laat, "Pair correlation estimates for the zeros
of the zeta function via semidefinite programming", arXiv:1810.08843v2 (PDF sha256 1f39a719…a035; TeX
LPBandZETAV_17.tex sha256 33d16ad0…6ea7). Section numbers and page numbers refer to that PDF.

What is PROVED here (no sorry, no new axiom):
* `two_Nsimple_le` : 2 N_s(T) ≤ N*(T) − 5 N(T) + 6 N_d(T), for every T, unconditionally
  (CGdL p. 3, eq. (7), "an argument of Ghosh": Σ_ρ m_ρ·(m_ρ−2)(m_ρ−3)/m_ρ ≥ 2 N_s, written over DISTINCT zeros
  as Σ (m−2)(m−3) ≥ 2·#{m = 1}, which holds for every natural m, m = 0 included).
* `distinct_share_of_bounds` : from N* ≤ (c + o(1)) N and N_s ≥ (s − o(1)) N,
  N_d ≥ ((2s + 5 − c)/6 − o(1)) N.
* `thmD_of_named` : Theorem D for ANY test function f in CGdL's class A_LP with Z(f) ≤ c, from the
  named hypotheses `CGdLLemma8` and `BuiHeathBrown` and RH.

What is CARRIED as a named Prop (a gap, stated, never sorry):
* `CGdLLemma8` : CGdL Lemma 8, RH part, verbatim in content (PDF p. 7).
* `BuiHeathBrown` : N_s(T) ≥ (19/27 + o(1)) N(T) under RH (Bui–Heath-Brown 2013, as quoted on CGdL p. 3).
* `MontgomeryF`, `FNonneg` : the two pair-correlation inputs CGdL's PROOF of Lemma 8 uses (PDF p. 6–7):
  the Goldston–Montgomery uniform asymptotic (CGdL (9)) and the non-negativity of F (Mueller,
  Heath-Brown). Stated here so the next rung (`CGdLLemma8` from them) has fixed targets; nothing below
  uses them yet.
* The certificate facts (f_cert ∈ A_LP, Z(f_cert) ≤ claim) are a hypothesis of `thmD_of_named`'s
  instantiation, discharged outside Lean by problems/pair_gap_constants/nstar/{verify_b,lemma8_check,vca}.py.

"o(1)" is rendered as Zeta23's convention: X ≤ (c + o(1)) Y  ↦  ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, X ≤ (c + ε) Y.
(For Y ≥ 0 the two are equivalent.)
-/
import Mathlib
import Zeta23.Statement.SeamClosed

open Complex Real MeasureTheory Set Zeta23
open scoped BigOperators ComplexOrder

noncomputable section

namespace LeanClassics.ThmD

/-! ## 1. Counting functions (zeros with 0 < Im ρ ≤ T; Zeta23's `zerosIn`, `zeroMult`) -/

/-- CGdL's N*(T) := Σ_{0<γ≤T} m_ρ, "the sum over zeros repeated according to multiplicity" (CGdL p. 2,
footnote 1). Over DISTINCT zeros this is Σ m_ρ². -/
def Nstar (T : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn 0 T, zeroMult ρ ^ 2

/-- CGdL's N_s(T) := Σ_{0<γ≤T, m_ρ=1} 1, the number of simple zeros. -/
def Nsimple (T : ℝ) : ℕ := (zerosIn 0 T ∩ {ρ | zeroMult ρ = 1}).ncard

/-- N(T) (with multiplicity) and N_d(T) (distinct) are Zeta23's `Ncount 0 T` and `Ndist 0 T`. -/
abbrev N (T : ℝ) : ℕ := Ncount 0 T

/-! ## 2. The unconditional counting inequality (CGdL eq. (7), p. 3) -/

lemma two_Nsimple_le (T : ℝ) :
    2 * (Nsimple T : ℤ) ≤ (Nstar T : ℤ) - 5 * (N T : ℤ) + 6 * (Ndist 0 T : ℤ) := by
  set S := zerosIn 0 T
  have hS : S.Finite := zerosIn_finite 0 T
  have hsub : (S ∩ {ρ | zeroMult ρ = 1}).Finite := hS.subset inter_subset_left
  -- rewrite every count as a Finset sum over hS.toFinset
  have hNs : (Nsimple T : ℤ) = ∑ ρ ∈ hS.toFinset, (if zeroMult ρ = 1 then (1 : ℤ) else 0) := by
    unfold Nsimple
    rw [ncard_eq_toFinset_card _ hsub, Finset.sum_boole]
    congr 2
    ext ρ; simp [S]
  have hNstar : (Nstar T : ℤ) = ∑ ρ ∈ hS.toFinset, ((zeroMult ρ : ℤ) ^ 2) := by
    unfold Nstar
    rw [finsum_mem_eq_finite_toFinset_sum _ hS]
    push_cast; rfl
  have hN : (N T : ℤ) = ∑ ρ ∈ hS.toFinset, (zeroMult ρ : ℤ) := by
    show ((∑ᶠ ρ ∈ zerosIn 0 T, zeroMult ρ : ℕ) : ℤ) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hS]
    push_cast; rfl
  have hNd : (Ndist 0 T : ℤ) = ∑ ρ ∈ hS.toFinset, (1 : ℤ) := by
    unfold Ndist
    rw [ncard_eq_toFinset_card _ hS]
    simp
  rw [hNs, hNstar, hN, hNd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  -- pointwise: 2·[m = 1] ≤ m² − 5m + 6 = (m − 2)(m − 3), for every natural m
  rcases Nat.lt_or_ge (zeroMult ρ) 4 with h | h
  · interval_cases (zeroMult ρ) <;> norm_num
  · have h1 : (4 : ℤ) ≤ zeroMult ρ := by exact_mod_cast h
    have hne : zeroMult ρ ≠ 1 := by omega
    simp only [hne, ite_false]
    nlinarith

/-! ## 3. From an N* bound and a simple-zero bound to the distinct share -/

/-- `X ≤ (c + o(1)) Y` in Zeta23's ε-form. -/
def LeAsymp (X Y : ℝ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, X T ≤ (c + ε) * Y T

/-- `X ≥ (c − o(1)) Y` in Zeta23's ε-form. -/
def GeAsymp (X Y : ℝ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (c - ε) * Y T ≤ X T

theorem distinct_share_of_bounds (c s : ℝ)
    (hstar : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c)
    (hsimple : GeAsymp (fun T => (Nsimple T : ℝ)) (fun T => (N T : ℝ)) s) :
    GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * s + 5 - c) / 6) := by
  intro ε hε
  obtain ⟨T₁, h₁⟩ := hstar (2 * ε) (by positivity)
  obtain ⟨T₂, h₂⟩ := hsimple (2 * ε) (by positivity)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have a := h₁ T (le_trans (le_max_left _ _) hT)
  have b := h₂ T (le_trans (le_max_right _ _) hT)
  have key : (2 * (Nsimple T : ℝ)) ≤ (Nstar T : ℝ) - 5 * (N T : ℝ) + 6 * (Ndist 0 T : ℝ) := by
    exact_mod_cast two_Nsimple_le T
  have hN0 : (0 : ℝ) ≤ (N T : ℝ) := Nat.cast_nonneg _
  simp only at a b
  nlinarith

/-! ## 4. CGdL's class A_LP, the last sign change r(f), and the functional Z (CGdL §3, p. 6) -/

/-- The Fourier transform in CGdL's normalisation f̂(ξ) = ∫ f(y) e^{−2πiξy} dy (CGdL p. 3; the displayed
formula there drops the `i`, which the rest of the paper uses). Equal to Mathlib's `𝓕` by
`fourier_real_eq_integral_exp_smul`. -/
def fhat (f : ℝ → ℝ) (ξ : ℝ) : ℂ := ∫ y : ℝ, Complex.exp (↑(-2 * π * y * ξ) * Complex.I) * (f y : ℂ)

/-- CGdL p. 6: "Let A_LP be the class of even continuous functions f ∈ L¹(ℝ) satisfying the following
conditions: (1) f̂(0) = f(0) = 1; (2) f̂ ≥ 0; (3) f is eventually non-positive. By eventually
non-positive we mean that f(x) ≤ 0 for all sufficiently large |x|."  (f̂ ≥ 0 is read in ℂ's order:
f̂(ξ) is real and non-negative.) -/
structure InALP (f : ℝ → ℝ) : Prop where
  even : ∀ x, f (-x) = f x
  continuous : Continuous f
  integrable : Integrable f
  f_zero : f 0 = 1
  fhat_zero : fhat f 0 = 1
  fhat_nonneg : ∀ ξ, 0 ≤ fhat f ξ
  eventually_nonpos : ∃ R : ℝ, ∀ x, R ≤ |x| → f x ≤ 0

/-- CGdL p. 6: r(f) = inf{r > 0 : f(x) ≤ 0 for |x| ≥ r}. -/
def lastSignChange (f : ℝ → ℝ) : ℝ := sInf {r : ℝ | 0 < r ∧ ∀ x, r ≤ |x| → f x ≤ 0}

/-- CGdL p. 6: Z(f) = r(f) + (2/r(f)) ∫₀^{r(f)} f(x) x dx. -/
def Zfun (f : ℝ → ℝ) : ℝ :=
  lastSignChange f + 2 / lastSignChange f * ∫ x in (0 : ℝ)..lastSignChange f, f x * x

/-! ## 5. The named literature inputs -/

/-- **CGdL Lemma 8, RH part** (arXiv:1810.08843v2, PDF p. 7): "Let f ∈ A_LP. Assuming RH, we have
N*(T) ≤ (Z(f) + o(1)) N(T)."  The GRH part (with Z̃) is not used and not stated. -/
def CGdLLemma8 : Prop :=
  RiemannHypothesis → ∀ f : ℝ → ℝ, InALP f →
    LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) (Zfun f)

/-- **Bui–Heath-Brown** (Bull. LMS 45 (2013); quoted on CGdL p. 3 as "still assuming RH, Bui and
Heath-Brown improved the result to 19/27", and used there in the form N_s(T) ≥ (19/27 + o(1)) N(T)).
The source paper itself has NOT been read in this project (critic-review O5). -/
def BuiHeathBrown : Prop :=
  RiemannHypothesis → GeAsymp (fun T => (Nsimple T : ℝ)) (fun T => (N T : ℝ)) (19 / 27)

/-- Montgomery's weight w(u) = 4/(4 + u²) (CGdL p. 6). -/
def wM (u : ℝ) : ℝ := 4 / (4 + u ^ 2)

/-- Montgomery's F(x, T) = (1/N(T)) Σ_{0<γ,γ'≤T} T^{ix(γ−γ')} w(γ−γ') (CGdL p. 6), pairs of ordinates
counted with multiplicity, i.e. over distinct zeros weighted by m_ρ m_ρ'. Real-valued by symmetry; the
real part is taken (T^{iy} + T^{−iy} = 2 cos(y log T)). -/
def Fpc (x T : ℝ) : ℝ :=
  (1 / (N T : ℝ)) * ∑ᶠ (p : ℂ × ℂ) (_ : p ∈ zerosIn 0 T ×ˢ zerosIn 0 T),
    (zeroMult p.1 : ℝ) * (zeroMult p.2 : ℝ) *
      Real.cos (x * Real.log T * (p.1.im - p.2.im)) * wM (p.1.im - p.2.im)

/-- **Goldston–Montgomery** [GM, Lemma 8] as quoted in CGdL's proof of Lemma 8 (PDF p. 7, eq. (9)):
assuming RH, "F(x, T) = (T^{−2|x|} log T + |x|)(1 + o(1)), uniformly for |x| ≤ 1." The GM paper itself
has NOT been read in this project. -/
def MontgomeryF : Prop :=
  RiemannHypothesis → ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ x : ℝ, |x| ≤ 1 →
    |Fpc x T - (T ^ (-2 * |x|) * Real.log T + |x|)| ≤ ε * (T ^ (-2 * |x|) * Real.log T + |x|)

/-- F(x, T) ≥ 0 for all x, T ("as observed independently by Mueller and Heath-Brown", CGdL p. 6). -/
def FNonneg : Prop := ∀ x T : ℝ, 0 ≤ Fpc x T

/-! ## 6. Theorem D from the named inputs -/

/-- **Theorem D (named-hypothesis form).** Assume RH, CGdL's Lemma 8 and Bui–Heath-Brown. For every
test function f ∈ A_LP with Z(f) ≤ c:
  N*(T) ≤ (c + o(1)) N(T)   and   N_d(T) ≥ ((2·19/27 + 5 − c)/6 − o(1)) N(T). -/
theorem thmD_of_named (hL8 : CGdLLemma8) (hBHB : BuiHeathBrown) (hRH : RiemannHypothesis)
    (f : ℝ → ℝ) (hf : InALP f) (c : ℝ) (hZ : Zfun f ≤ c) :
    LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c ∧
      GeAsymp (fun T => (Ndist 0 T : ℝ)) (fun T => (N T : ℝ)) ((2 * (19 / 27) + 5 - c) / 6) := by
  have hstar : LeAsymp (fun T => (Nstar T : ℝ)) (fun T => (N T : ℝ)) c := by
    intro ε hε
    obtain ⟨T₀, h⟩ := hL8 hRH f hf ε hε
    refine ⟨T₀, fun T hT => (h T hT).trans ?_⟩
    have hN0 : (0 : ℝ) ≤ (N T : ℝ) := Nat.cast_nonneg _
    simp only
    nlinarith
  exact ⟨hstar, distinct_share_of_bounds c (19 / 27) hstar (hBHB hRH)⟩

end LeanClassics.ThmD
