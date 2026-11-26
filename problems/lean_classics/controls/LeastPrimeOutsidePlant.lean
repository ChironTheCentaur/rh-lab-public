import LeanClassics.LeastPrimeOutsideConsts
-- Control for LeastPrimeOutsideCore/Consts: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_least_prime_outside.sh); the positive controls after it MUST NOT.
open LeanClassics.LeastPrimeOutside
open scoped Chebyshev
set_option exponentiation.threshold 600

-- 1. criterion with C doubled (2·C0lit) at the same A = 2^62: false, the numerical step must fail
example : 4 * (2 * C0lit + 4) * (17 + 8 * Real.log Alp) ^ 2 < Alp := by
  have hlog : Real.log Alp = mA * Real.log 2 := by rw [Alp, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : 17 + 8 * Real.log Alp ≤ 17 + 8 * (mA * 0.6931471808) := by
    rw [hlog]; have : (0 : ℝ) ≤ mA := by positivity
    nlinarith
  have h0' : 0 ≤ 17 + 8 * Real.log Alp := by rw [hlog]; positivity
  have hsq := pow_le_pow_left₀ h0' hle 2
  have hnum : 4 * (2 * C0lit + 4) * (17 + 8 * (mA * 0.6931471808)) ^ 2 < Alp := by
    norm_num [C0lit, Alp, mA]
  have hC : 0 ≤ 4 * (2 * C0lit + 4) := by norm_num [C0lit]
  nlinarith
-- 2. one bit smaller, A = 2^61: the numerical step must fail
example : 4 * (C0lit + 4) * (17 + 8 * (61 * 0.6931471808)) ^ 2 < (2 : ℝ) ^ 61 := by
  norm_num [C0lit]
-- 3. exponent 15 instead of 16
example (hψ : PsiChiBound C0lit) {q : ℕ} (hq0 : 0 < q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ hpq : p.Coprime q, ZMod.unitOfCoprime p hpq ∉ H ∧
      (p : ℝ) ≤ Klp * Real.log q ^ 15 :=
  exists_prime_not_mem_lit hψ hq0 H hH
-- 4. H = ⊤ allowed (hypothesis H ≠ ⊤ dropped)
example (hψ : PsiChiBound C0lit) {q : ℕ} (hq0 : 0 < q) (H : Subgroup (ZMod q)ˣ) :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ hpq : p.Coprime q, ZMod.unitOfCoprime p hpq ∉ H ∧
      (p : ℝ) ≤ Klp * Real.log q ^ 16 :=
  exists_prime_not_mem_lit hψ hq0 H (by assumption)
-- 5. ψ(x) against ψ(x, χ) without the prime powers sharing a factor with q
example {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ)
    (h1 : ∀ p : ℕ, p.Prime → p ≤ ⌊x⌋₊ → p.Coprime q → χ (p : ZMod q) = 1) :
    ψ x ≤ ‖psiChiSum χ x‖ :=
  psi_le_norm_add χ x h1
-- 6. Chebyshev lower bound x/3 by the same route (log z ≤ z/e is too weak for it)
example {x : ℝ} (hx : 20 ≤ x) : x / 3 ≤ ψ x := by
  have h := Chebyshev.psi_ge' (by linarith : (0 : ℝ) ≤ x)
  have hl2 := Real.log_two_gt_d9
  have he := Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog : Real.log (x + 2) ≤ (x + 2) / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (x + 2) / Real.exp 1 by positivity)
    rw [Real.log_div (by linarith) hepos.ne', Real.log_exp] at h1
    linarith
  have hdiv : (x + 2) / Real.exp 1 ≤ (x + 2) / 2.7182818283 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) he.le
  have hm : (x - 1) * 0.6931471803 ≤ (x - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by linarith)
  have hd : (x + 2) / 2.7182818283 ≤ 0.368 * (x + 2) := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith
-- 7. the one-character theorem applied to the trivial character (needs χ ≠ 1; `rfl` proves χ = 1 instead)
--
example {C A : ℝ} (hC : 0 ≤ C) (hψ : PsiChiBound C) (hA1 : 1 ≤ A)
    (hA : 4 * (C + 4) * (17 + 8 * Real.log A) ^ 2 < A) {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime q ∧ (1 : DirichletCharacter ℂ q) (p : ZMod q) ≠ 1 ∧
      (p : ℝ) ≤ A ^ 8 * Real.log q ^ 16 :=
  exists_prime_ne_one hC hψ hA1 hA hq 1 rfl

-- Positive controls
example : 4 * (C0lit + 4) * (17 + 8 * Real.log Alp) ^ 2 < Alp := crit
example : Klp < 10 ^ 150 := Klp_lt
example (hψ : PsiChiBound C0lit) {q : ℕ} (hq0 : 0 < q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ hpq : p.Coprime q, ZMod.unitOfCoprime p hpq ∉ H ∧
      (p : ℝ) ≤ Klp * Real.log q ^ 16 :=
  exists_prime_not_mem_lit hψ hq0 H hH
example (hψ : PsiChiBound C0lit) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧ ¬ IsSquare (p : ZMod ℓ) ∧ (p : ℝ) ≤ Alp ^ 8 * Real.log ℓ ^ 16 :=
  exists_prime_nonsquare C0lit_nonneg hψ one_le_Alp crit hℓ
