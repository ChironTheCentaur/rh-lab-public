import LeanClassics.Hecke.InfTypeGrowth
-- Control for HeckeInfTypeGrowth: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_hecke_inftype_growth.sh); the positive controls after it MUST NOT.
open HeckeInfType Complex

-- 1. 1/Γ claimed to grow like e^{|t|} (the π dropped)
example (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| → ‖(Complex.Gamma s)⁻¹‖ ≤ M * Real.exp |s.im| := norm_inv_Gamma_le a b
-- 2. the lower shift bound claimed without Im z ≠ 0
example (z : ℂ) (n : ℕ) : |z.im| ^ n * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + n)‖ := le_norm_Gamma_add_nat z n
-- 3. the upper shift bound claimed with the smaller factor ‖z‖ ^ n
example (z : ℂ) (n : ℕ) (h : ∀ j : ℕ, j < n → z + j ≠ 0) : ‖Complex.Gamma (z + n)‖ ≤ ‖z‖ ^ n * ‖Complex.Gamma z‖ := norm_Gamma_add_nat_le z n h
-- 4. (1 + x)^A ≤ e^{Ax} claimed for every real A
example {x A : ℝ} (hx : 0 ≤ x) : (1 + x) ^ A ≤ Real.exp (A * x) := one_add_rpow_le_exp hx
-- 5. Phragmén–Lindelöf claimed without the growth hypothesis
example {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b A K c : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hc0 : 0 ≤ c) (hc : c < Real.pi / (b - a)) (ha : ∀ t : ℝ, ‖F (a + t * I)‖ ≤ K * (1 + |t|) ^ A) (hb : ∀ t : ℝ, ‖F (b + t * I)‖ ≤ K * (1 + |t|) ^ A) {σ t₀ : ℝ} (hσa : a ≤ σ) (hσb : σ ≤ b) : ‖F (σ + t₀ * I)‖ ≤ K * Real.exp (a ^ 2 + b ^ 2 + A ^ 2 / 4) * (1 + |t₀|) ^ A := strip_poly_of_lines hF hA hK hc0 hc ha hb hσa hσb
-- 6. sin claimed bounded by e^{|Re z|}
example (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.re| := norm_sin_le_exp z

-- Positive controls (retyped true statements; MUST be accepted)
example (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| → ‖(Complex.Gamma s)⁻¹‖ ≤ M * Real.exp (Real.pi * |s.im|) := norm_inv_Gamma_le a b
example (z : ℂ) (n : ℕ) (h : z.im ≠ 0) : |z.im| ^ n * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + n)‖ := le_norm_Gamma_add_nat z n h
example {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) : (1 + x) ^ A ≤ Real.exp (A * x) := one_add_rpow_le_exp hx hA
example (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := norm_sin_le_exp z
