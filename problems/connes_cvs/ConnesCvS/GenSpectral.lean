import ConnesCvS.Spectral

/-!
# Chain step L2d, part a: the generalized eigenproblem `B a = l W a`, `W = diag(w)`, `w > 0`

Reduction to `Spectral.simple_ground` for `E = W^{-1/2} B W^{-1/2}`. Every hypothesis and conclusion is stated in the
original coordinates, so no square root appears in them.
-/

open Matrix Finset

namespace ConnesCvS.GenSpectral

variable {n : ℕ}

/-- `Σ_k w_k y_k z_k`. -/
def wdot (w y z : Fin n → ℝ) : ℝ := ∑ k, w k * y k * z k

/-- **Generalized simple ground state with enclosure.** -/
theorem gen_simple_ground (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsSymm) (w : Fin n → ℝ) (hw : ∀ k, 0 < w k)
    (u : Fin n → ℝ) {m c μ R : ℝ}
    (G1 : ∀ y, m * wdot w y y ≤ y ⬝ᵥ (B *ᵥ y))
    (G2 : ∀ y, wdot w u y = 0 → c * wdot w y y ≤ y ⬝ᵥ (B *ᵥ y))
    (G3 : u ⬝ᵥ (B *ᵥ u) < c * wdot w u u)
    (hμ : μ < c) (G4 : ∑ k, ((B *ᵥ u) k - μ * w k * u k) ^ 2 / w k ≤ R ^ 2) :
    ∃ (l : ℝ) (a : Fin n → ℝ), (∀ k, (B *ᵥ a) k = l * w k * a k) ∧ a ≠ 0 ∧ m ≤ l ∧ l < c ∧
      (∀ (l' : ℝ) (b : Fin n → ℝ), (∀ k, (B *ᵥ b) k = l' * w k * b k) → b ≠ 0 →
        l ≤ l' ∧ (l' < c → l' = l ∧ ∃ s : ℝ, b = s • a)) ∧
      wdot w (u - a) (u - a) * (c - μ) ^ 2 ≤ R ^ 2 := by
  set r : Fin n → ℝ := fun k => Real.sqrt (w k)
  have hr : ∀ k, 0 < r k := fun k => Real.sqrt_pos.mpr (hw k)
  have hr2 : ∀ k, r k ^ 2 = w k := fun k => Real.sq_sqrt (hw k).le
  set E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B i j / (r i * r j)
  have hBij : ∀ i j, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB i) j; rwa [transpose_apply] at this
  have hE : E.IsHermitian := by
    ext i j; simp only [E, conjTranspose_apply, of_apply, star_trivial]
    rw [hBij]; ring
  -- coordinates: x = r ⊙ y
  have toE : ∀ y : Fin n → ℝ, (E *ᵥ (fun k => r k * y k)) = fun i => (B *ᵥ y) i / r i := by
    intro y; ext i; simp only [mulVec, dotProduct, E, of_apply]
    rw [sum_div]; exact sum_congr rfl fun j _ => by field_simp [(hr i).ne', (hr j).ne']
  have quadE : ∀ y : Fin n → ℝ, (fun k => r k * y k) ⬝ᵥ (E *ᵥ (fun k => r k * y k)) = y ⬝ᵥ (B *ᵥ y) := by
    intro y; rw [toE]; simp only [dotProduct]
    exact sum_congr rfl fun k _ => by field_simp [(hr k).ne']
  have nrmE : ∀ y z : Fin n → ℝ, (fun k => r k * y k) ⬝ᵥ (fun k => r k * z k) = wdot w y z := by
    intro y z; simp only [dotProduct, wdot]
    exact sum_congr rfl fun k _ => by rw [← hr2 k]; ring
  have surj : ∀ x : Fin n → ℝ, x = fun k => r k * (x k / r k) := fun x => by
    ext k; field_simp [(hr k).ne']
  set uE : Fin n → ℝ := fun k => r k * u k
  obtain ⟨l, v, hv, hvne, hml, hlc, hmin, hdk⟩ := Spectral.simple_ground hE uE (m := m) (c := c) (μ := μ) (R := R)
    (fun x => by rw [surj x, quadE, nrmE]; exact G1 _)
    (fun x hx => by rw [surj x, quadE, nrmE]; rw [surj x, nrmE] at hx; exact G2 _ hx)
    (by rw [quadE, nrmE]; exact G3) hμ
    (by
      have : E *ᵥ uE - μ • uE = fun k => r k * (((B *ᵥ u) k - μ * w k * u k) / w k) := by
        rw [toE]; ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uE]
        rw [← hr2 k]; field_simp [(hr k).ne']
      rw [this, nrmE]; simp only [wdot]
      refine le_trans (le_of_eq ?_) G4
      exact sum_congr rfl fun k _ => by field_simp [(hw k).ne'])
  set a : Fin n → ℝ := fun k => v k / r k
  have hva : v = fun k => r k * a k := surj v
  have eig : ∀ (l' : ℝ) (b : Fin n → ℝ), (∀ k, (B *ᵥ b) k = l' * w k * b k) ↔
      E *ᵥ (fun k => r k * b k) = l' • (fun k => r k * b k) := by
    intro l' b; rw [toE]; constructor
    · intro h; ext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [h k, ← hr2 k]; field_simp [(hr k).ne']
    · intro h k; have := congrFun h k; simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [← hr2 k]; field_simp [(hr k).ne'] at this; linarith
  have nz : ∀ b : Fin n → ℝ, b ≠ 0 ↔ (fun k => r k * b k) ≠ 0 := by
    intro b; constructor
    · intro h h'; apply h; ext k; have := congrFun h' k; simp only [Pi.zero_apply] at this ⊢
      exact (mul_eq_zero.mp this).resolve_left (hr k).ne'
    · intro h h'; apply h; ext k; simp [h']
  refine ⟨l, a, (eig l a).mpr (by rw [← hva]; exact hv), (nz a).mpr (by rw [← hva]; exact hvne), hml, hlc, ?_, ?_⟩
  · intro l' b hb hbne
    obtain ⟨h1, h2⟩ := hmin l' _ ((eig l' b).mp hb) ((nz b).mp hbne)
    refine ⟨h1, fun hl' => ?_⟩
    obtain ⟨hl, s, hs⟩ := h2 hl'
    refine ⟨hl, s, ?_⟩
    ext k; have := congrFun hs k; rw [hva] at this; simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    have := (hr k).ne'; field_simp at *; nlinarith [this]
  · have : uE - v = fun k => r k * (u - a) k := by
      rw [hva]; ext k; simp [uE]; ring
    rw [this, nrmE] at hdk; exact hdk

end ConnesCvS.GenSpectral
